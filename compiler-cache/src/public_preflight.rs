//! The Make publisher uses the observed install lock and resolved package list before rejecting a public write.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 00e216b850693ed1a79971fc9189be884cfb5594c3a30554b8a9832e845e2d8f Embed the public preflight observer with include_str.
fn observer() -> &'static str {
    include_str!("../public_preflight.py")
}

pub mod runtime {
    use crate::publication_policy::{
        PublicPreflight, commit_id, public_preflight, resolved_mathlib,
    };
    #[cfg(not(verus_keep_ghost))]
    use serde::Deserialize;
    #[cfg(not(verus_keep_ghost))]
    use std::ffi::OsString;
    #[cfg(not(verus_keep_ghost))]
    use std::io::{self, BufRead, Write};
    #[cfg(not(verus_keep_ghost))]
    use std::os::unix::process::CommandExt;
    #[cfg(not(verus_keep_ghost))]
    use std::process::{Command, ExitCode};

    #[cfg(verus_keep_ghost)]
    use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
    struct Package {
        name: Vec<u8>,
        revision: Vec<u8>,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn folded(c:u8)->int{
        if 65<=c<=90 { c+32 } else { c as int }
    }
    spec fn same_repo(a:Seq<u8>, b:Seq<u8>)->bool{
        a.len()==b.len() && forall|i:int|0<=i<a.len() ==> folded(#[trigger] a[i])==folded(b[i])
    }
    spec fn unique(rows:Seq<Package>,i:int)->bool{
        &&& 0<=i<rows.len()
        &&& rows[i].name@ == "mathlib".spec_bytes()
        &&& forall|j:int|0<=j<rows.len() && i!=j ==> (#[trigger] rows[j]).name@ != "mathlib".spec_bytes()
    }
    spec fn revision_ok(s:Seq<u8>)->bool{
        s.len()==40 && forall|i:int| 0<=i<s.len() ==> (48 <= (#[trigger] s[i]) <= 57 || 97 <= s[i] <= 102)
    }
    spec fn resolved(rows:Seq<Package>)->bool{
        exists|i:int| #[trigger] unique(rows,i) && revision_ok(rows[i].revision@)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==folded(c),))]
    fn fold(c: u8) -> u8 {
        if b'A' <= c && c <= b'Z' { c + 32 } else { c }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==same_repo(a@,b@),))]
    fn shared_destination(a: &[u8], b: &[u8]) -> bool {
        if a.len() != b.len() {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=a.len()==b.len(),forall|k:int|0<=k<i ==> folded(#[trigger] a@[k])==folded(b@[k]),
            decreases a.len()-i,
        ))]
        while i < a.len() {
            if fold(a[i]) != fold(b[i]) {
                #[cfg(verus_keep_ghost)]
                proof! {assert(folded(a@[i as int])!=folded(b@[i as int]));}
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==resolved(rows@),))]
    fn valid_revision(rows: &[Package]) -> bool {
        let mut names: Vec<&[u8]> = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i==names.len()<=rows.len(),
                forall|j:int|0<=j<i ==> (#[trigger] names@[j])@ == rows@[j].name@,
            decreases rows.len()-i,
        ))]
        while i < rows.len() {
            names.push(rows[i].name.as_slice());
            i += 1;
        }
        let Some(index) = resolved_mathlib(names.as_slice()) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                if resolved(rows@){
                    let k=choose|k:int| #[trigger] unique(rows@,k) && revision_ok(rows@[k].revision@);
                    assert(names@[k]@=="mathlib".spec_bytes());
                    let j=choose|j:int| 0<=j<names.len() && j!=k && names@[j]@=="mathlib".spec_bytes();
                    assert(rows@[j].name@=="mathlib".spec_bytes());
                }
            }
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int| 0<=j<rows.len() && j!=index implies (#[trigger] rows@[j]).name@!="mathlib".spec_bytes() by {
                assert(names@[j]@!="mathlib".spec_bytes());
            }
            assert(unique(rows@,index as int));
            if resolved(rows@){
                let k=choose|k:int| #[trigger] unique(rows@,k) && revision_ok(rows@[k].revision@);
                assert(k==index);
            }
        }
        commit_id(rows[index].revision.as_slice())
    }

    const DEST: &str = "public production preflight requires the shared destination";
    const EXPLICIT: &str = "explicit source parameters require verification mode";
    const READ: &str = "read-manifest";
    const BAD_ROWS: &str = "manifest packages must be an array of objects";
    const INVALID: &str =
        "manifest requires exactly one mathlib package with a resolved 40-hex revision";
    const SHARED: &str = "shared Lean cache publication requires Cache Release Publish";
    const BEFORE: &str = "unexpected public preflight before reading manifest";
    const AFTER: &str = "unexpected public preflight after reading manifest";

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Host:Sized{
        type Arg;
        type Error;
        spec fn bytes(arg:&Self::Arg)->Seq<u8>;
        spec fn bound()->Seq<u8>;
        spec fn configured(self,key:Seq<char>)->(Self,Option<Self::Arg>);
        spec fn printed(self,s:Seq<char>)->Self;
        spec fn flushed(self)->(Self,Result<(),Self::Error>);
        spec fn input(self)->(Self,Result<String,Self::Error>);
        spec fn decoded(line:Seq<char>)->Result<Option<Vec<Package>>,Self::Error>;
        fn raw(arg:&Self::Arg)->(b:&[u8]) ensures b@==Self::bytes(arg);
        fn repo()->(b:&'static [u8]) ensures b@==Self::bound();
        fn variable(&mut self,key:&str)->(r:Option<Self::Arg>) ensures (*final(self),r)==old(self).configured(key@);
        fn line(&mut self,s:&str) ensures *final(self)==old(self).printed(s@);
        fn flush(&mut self)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).flushed();
        fn read(&mut self)->(r:Result<String,Self::Error>) ensures (*final(self),r)==old(self).input();
        fn decode(line:&str)->(r:Result<Option<Vec<Package>>,Self::Error>) ensures r==Self::decoded(line@);
        fn invalid(s:&'static str)->Self::Error;
    }
    spec fn answer(rows:Option<Vec<Package>>)->Seq<char>{
        match rows {
            None=>BAD_ROWS@,
            Some(packages)=>if resolved(packages@){SHARED@}else{INVALID@},
        }
    }
    spec fn inspected<H:Host>(host:H)->(H,Result<(),H::Error>){
        match host.printed(READ@).flushed(){
            (next,Err(e))=>(next,Err(e)),
            (next,Ok(()))=>match next.input(){
                (end,Err(e))=>(end,Err(e)),
                (end,Ok(s))=>match H::decoded(s@){
                    Err(e)=>(end,Err(e)),
                    Ok(v)=>(end.printed(answer(v)),Ok(())),
                },
            },
        }
    }
    spec fn decision<H:Host>(host:H,reference:&H::Arg,source:&H::Arg)->(H,Result<(),H::Error>){
        let (next,value)=host.configured("STRATALINT_CACHE_REPO"@);
        if value is Some && !same_repo(H::bytes(&value->Some_0),H::bound()){
            (next.printed(DEST@),Ok(()))
        }else if H::bytes(reference).len()>0 || H::bytes(source).len()>0{
            (next.printed(EXPLICIT@),Ok(()))
        }else{ inspected(next) }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Host {
        type Arg;
        type Error;
        fn raw(arg: &Self::Arg) -> &[u8];
        fn repo() -> &'static [u8];
        fn variable(&mut self, key: &str) -> Option<Self::Arg>;
        fn line(&mut self, s: &str);
        fn flush(&mut self) -> Result<(), Self::Error>;
        fn read(&mut self) -> Result<String, Self::Error>;
        fn decode(line: &str) -> Result<Option<Vec<Package>>, Self::Error>;
        fn invalid(s: &'static str) -> Self::Error;
    }

    #[cfg(not(verus_keep_ghost))]
    type Outcome<T> = Result<T, Box<dyn std::error::Error>>;
    #[cfg(not(verus_keep_ghost))]
    struct Native;
    #[cfg(not(verus_keep_ghost))]
    impl Host for Native {
        type Arg = OsString;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 82c0fa82fd52f8b2117a65e5ed80397f4de9eed2be98e74f495983e792346d7b Borrow the native argument bytes without UTF-8 conversion.
        fn raw(arg: &OsString) -> &[u8] {
            arg.as_encoded_bytes()
        }
        // verus-boundary ea9e88b1b7746484a5146674ec32125637edcdd88b6f8dcef84a04e76b047fc1 Borrow the repository bytes fixed at build time.
        fn repo() -> &'static [u8] {
            crate::publication_policy::REPO.as_bytes()
        }
        // verus-boundary f5338bfcf80591455431a8bf091f3558f7614ab6a3f6bace9506476bd141441a Observe the optional native environment value.
        fn variable(&mut self, key: &str) -> Option<OsString> {
            std::env::var_os(key)
        }
        // verus-boundary a0c8d5303c314ac2392d82063d7b84f8f0f5ddeeac36e5fd3e18cef16d8b830b Print the supplied line to native stdout.
        fn line(&mut self, s: &str) {
            println!("{s}")
        }
        // verus-boundary 1d7efa732f1062a341c2f8f9eb16a3a673ec6a395d77ba46f52df9cd1df81a64 Flush stdout and propagate any I/O failure.
        fn flush(&mut self) -> Outcome<()> {
            Ok(io::stdout().flush()?)
        }
        // verus-boundary 0f43ad819fa49f5a303891b64f31cff1332b092ca1f99b15c7bebdb2754948cc Read one line using the locked standard input stream.
        fn read(&mut self) -> Outcome<String> {
            let mut line = String::new();
            io::stdin().lock().read_line(&mut line)?;
            Ok(line)
        }
        // verus-boundary 8f5fbfcf466c2083483359e67d7dd6638921dca19380bef7a3a5b12a940d3e42 Parse the optional package array with the existing serde representation.
        fn decode(line: &str) -> Outcome<Option<Vec<Package>>> {
            Ok(serde_json::from_str(line)?)
        }
        // verus-boundary 43bd222ad0e552f2d4b6c5d54dfbd3d40e06274b1ae4e9e40f8ba3af0d8ff393 Convert an unreachable policy mismatch to the original native error.
        fn invalid(s: &'static str) -> Self::Error {
            s.into()
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==inspected(*old(io)),))]
    fn inspect<H: Host>(io: &mut H) -> Result<(), H::Error> {
        io.line(READ);
        io.flush()?;
        let line = io.read()?;
        let packages = H::decode(&line)?;
        let valid = match &packages {
            Some(rows) => valid_revision(rows.as_slice()),
            None => false,
        };
        let message = match public_preflight(true, false, true, packages.is_some(), valid) {
            PublicPreflight::MalformedPackages => BAD_ROWS,
            PublicPreflight::InvalidMathlib => INVALID,
            PublicPreflight::SharedPublication => SHARED,
            _ => return Err(H::invalid(AFTER)),
        };
        io.line(message);
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==decision(*old(io),reference,source),))]
    fn decide<H: Host>(io: &mut H, reference: &H::Arg, source: &H::Arg) -> Result<(), H::Error> {
        let shared = match io.variable("STRATALINT_CACHE_REPO") {
            Some(destination) => shared_destination(H::raw(&destination), H::repo()),
            None => true,
        };
        let explicit = !H::raw(reference).is_empty() || !H::raw(source).is_empty();
        match public_preflight(shared, explicit, false, false, false) {
            PublicPreflight::WrongDestination => io.line(DEST),
            PublicPreflight::ExplicitSource => io.line(EXPLICIT),
            PublicPreflight::ReadManifest => return inspect(io),
            _ => return Err(H::invalid(BEFORE)),
        }
        Ok(())
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(args: &[OsString], internal: bool) -> ExitCode {
        if internal {
            let [reference, source] = args else {
                return ExitCode::from(2);
            };
            return match decide(&mut Native, reference, source) {
                Ok(()) => ExitCode::SUCCESS,
                Err(error) => {
                    eprintln!("{error}");
                    ExitCode::from(2)
                }
            };
        }
        let [root, reference, source] = args else {
            eprintln!("public-production-preflight requires REPOSITORY SOURCE_REF SOURCE_COMMIT");
            return ExitCode::from(2);
        };
        let exe = match std::env::current_exe() {
            Ok(exe) => exe,
            Err(error) => {
                eprintln!("could not locate public cache preflight: {error}");
                return ExitCode::from(2);
            }
        };
        let error = Command::new("python3")
            .args(["-I", "-B", "-c", super::observer()])
            .arg(exe)
            .args([root, reference, source])
            .exec();
        eprintln!("could not observe public cache preflight: {error}");
        ExitCode::from(2)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        fn package(name: &[u8], revision: &[u8]) -> Package {
            Package {
                name: name.to_vec(),
                revision: revision.to_vec(),
            }
        }
        #[test]
        fn destination_matches_ascii_case_only_and_keeps_raw_path_bytes() {
            let repo = crate::publication_policy::REPO;
            assert!(shared_destination(
                repo.as_bytes(),
                repo.to_ascii_uppercase().as_bytes()
            ));
            assert!(!shared_destination(b"", repo.as_bytes()));
            assert!(!shared_destination(
                format!("{repo}/").as_bytes(),
                repo.as_bytes()
            ));
            for i in 0..=255u8 {
                for j in 0..=255u8 {
                    assert_eq!(shared_destination(&[i], &[j]), i.eq_ignore_ascii_case(&j));
                }
            }
        }
        #[test]
        fn manifest_needs_one_exact_mathlib_name_and_checks_only_its_revision() {
            let good = || package(b"mathlib", &[b'0'; 40]);
            let other = || package(b"Mathlib", b"not a revision");
            assert!(!valid_revision(&[]));
            assert!(!valid_revision(&[other()]));
            assert!(valid_revision(&[other(), good(), package(&[255], b"")]));
            assert!(!valid_revision(&[good(), other(), good()]));
            assert!(!valid_revision(&[package(b"mathlib", b""), good()]));
        }
        #[test]
        fn revision_is_forty_lowercase_hex_bytes_without_trimming() {
            for (bytes, ok) in [
                (vec![b'a'; 40], true),
                (vec![b'F'; 40], false),
                (vec![b'f'; 39], false),
                (vec![b'0'; 41], false),
                (vec![0xff; 40], false),
            ] {
                assert_eq!(valid_revision(&[package(b"mathlib", &bytes)]), ok);
            }
        }

        #[derive(Default)]
        struct Mock {
            destination: Option<OsString>,
            lines: Vec<String>,
            row: String,
            fail: &'static str,
        }
        impl Host for Mock {
            type Arg = OsString;
            type Error = Box<dyn std::error::Error>;
            fn raw(arg: &OsString) -> &[u8] {
                Native::raw(arg)
            }
            fn repo() -> &'static [u8] {
                Native::repo()
            }
            fn variable(&mut self, key: &str) -> Option<OsString> {
                assert_eq!(key, "STRATALINT_CACHE_REPO");
                self.lines.push("destination".into());
                self.destination.clone()
            }
            fn line(&mut self, s: &str) {
                self.lines.push(s.into())
            }
            fn flush(&mut self) -> Outcome<()> {
                self.lines.push("flush".into());
                if self.fail == "flush" {
                    Err("flush failure".into())
                } else {
                    Ok(())
                }
            }
            fn read(&mut self) -> Outcome<String> {
                self.lines.push("read".into());
                if self.fail == "read" {
                    Err("read failure".into())
                } else {
                    Ok(self.row.clone())
                }
            }
            fn decode(line: &str) -> Outcome<Option<Vec<Package>>> {
                Native::decode(line)
            }
            fn invalid(s: &'static str) -> Self::Error {
                Native::invalid(s)
            }
        }
        #[test]
        fn destination_precedes_explicit_inputs_and_does_not_treat_empty_as_unset() {
            use std::os::unix::ffi::OsStringExt;
            for dest in [
                OsString::new(),
                "other/project".into(),
                OsString::from_vec(vec![255]),
            ] {
                let mut io = Mock {
                    destination: Some(dest),
                    ..Mock::default()
                };
                decide(&mut io, &"ref".into(), &"src".into()).unwrap();
                assert_eq!(
                    io.lines,
                    [
                        "destination",
                        "public production preflight requires the shared destination"
                    ]
                );
            }
        }
        #[test]
        fn either_explicit_argument_blocks_reads_for_default_and_configured_destinations() {
            use std::os::unix::ffi::OsStringExt;
            for dest in [
                None,
                Some(crate::publication_policy::REPO.to_ascii_uppercase().into()),
            ] {
                for (a, b) in [
                    ("ref".into(), "".into()),
                    ("".into(), OsString::from_vec(vec![255])),
                ] {
                    let mut io = Mock {
                        destination: dest.clone(),
                        ..Mock::default()
                    };
                    decide(&mut io, &a, &b).unwrap();
                    assert_eq!(
                        io.lines,
                        [
                            "destination",
                            "explicit source parameters require verification mode"
                        ]
                    );
                }
            }
        }
        fn mathlib(revision: &[u8]) -> serde_json::Value {
            serde_json::json!({"name":b"mathlib","revision":revision})
        }
        #[test]
        fn manifest_command_flushes_once_and_null_is_distinct_from_empty_or_unresolved_rows() {
            use serde_json::json;
            let good = mathlib(&[b'3'; 40]);
            let bad = mathlib(&[b'A'; 40]);
            for (data, last) in [
                (json!(null), "manifest packages must be an array of objects"),
                (json!([]), INVALID),
                (json!([bad]), INVALID),
                (json!([good, good]), INVALID),
                (
                    json!([{"name":[255],"revision":[]},good]),
                    "shared Lean cache publication requires Cache Release Publish",
                ),
            ] {
                let mut io = Mock {
                    row: data.to_string(),
                    ..Mock::default()
                };
                decide(&mut io, &"".into(), &"".into()).unwrap();
                assert_eq!(
                    io.lines,
                    ["destination", "read-manifest", "flush", "read", last]
                );
            }
        }
        #[test]
        fn read_and_flush_errors_precede_decode_errors_and_emit_no_final_message() {
            for (fail, message) in [("flush", "flush failure"), ("read", "read failure")] {
                let mut io = Mock {
                    fail,
                    row: "invalid".into(),
                    ..Mock::default()
                };
                assert_eq!(
                    decide(&mut io, &"".into(), &"".into())
                        .unwrap_err()
                        .to_string(),
                    message
                );
                let n = if fail == "flush" { 3 } else { 4 };
                assert_eq!(
                    io.lines,
                    &["destination", "read-manifest", "flush", "read"][..n]
                );
            }
            for row in [
                "",
                "{",
                "[{}]",
                "[{\"name\":[256],\"revision\":[]}]",
                "null\n[]",
            ] {
                let mut io = Mock {
                    row: row.into(),
                    ..Mock::default()
                };
                assert!(
                    decide(&mut io, &"".into(), &"".into())
                        .unwrap_err()
                        .is::<serde_json::Error>()
                );
                assert_eq!(io.lines, ["destination", "read-manifest", "flush", "read"]);
            }
        }
    }
}
