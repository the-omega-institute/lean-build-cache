#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "../operation_budget.rs"]
mod operation_budget;
#[path = "../route_policy.rs"]
mod route_policy;

use route_policy::Route;
#[cfg(not(verus_keep_ghost))]
use serde_json::json;
#[cfg(test)]
use std::ffi::OsStr;
#[cfg(not(verus_keep_ghost))]
use std::ffi::OsString;
#[cfg(not(verus_keep_ghost))]
use std::io;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::process::CommandExt;
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, ExitCode};

const TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";

// CI installs these exact adapter sources beside the native executables.
type Scripts = [(&'static str, &'static [u8]); 7];

// include_bytes! supplies the build inputs. The installer verifies each write against this table.
#[cfg_attr(verus_keep_ghost, verifier::external)]
const SCRIPTS: Scripts = [
    ("fetch.py", include_bytes!("../../fetch.py")),
    ("approved_seed.py", include_bytes!("../../approved_seed.py")),
    (
        "approved_seed_inputs.py",
        include_bytes!("../../approved_seed_inputs.py"),
    ),
    ("exact.py", include_bytes!("../../exact.py")),
    ("restore.py", include_bytes!("../../restore.py")),
    ("report.py", include_bytes!("../../report.py")),
    (
        "ModuleArtifactHashes.lean",
        include_bytes!("../../ModuleArtifactHashes.lean"),
    ),
];

trait Platform: Sized {
    type Arg: Word;
    type Error;
}

#[cfg(verus_keep_ghost)]
verus! {
trait Install: Platform {

    spec fn written(self, dest: Self::Arg, name: Seq<char>, data: Seq<u8>)
        -> (Self, Result<(), Self::Error>);
    fn write(&mut self, dest: &Self::Arg, name: &str, data: &[u8]) -> (r: Result<(), Self::Error>)
        ensures (*final(self), r) == old(self).written(*dest, name@, data@);
}

spec fn installed<I: Install>(io: I, dest: I::Arg, files: Scripts, n: nat)
    -> (I, Result<(), I::Error>)
    decreases n,
{
    if n == 0 { (io, Ok(())) }
    else {
        let (prior, status) = installed(io, dest, files, (n-1) as nat);
        let (name, data) = files@[n-1];
        match status {
            Err(e) => (prior, Err(e)),
            Ok(()) => prior.written(dest, name@, data@),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Install: Platform {
    fn write(&mut self, dest: &Self::Arg, name: &str, data: &[u8]) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (*final(io), r) == installed(*old(io), *dest, *files, 7),
))]
fn package_scripts<I: Install>(io: &mut I, dest: &I::Arg, files: &Scripts) -> Result<(), I::Error> {
    let mut i = 0;
    let mut result = Ok(());
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 7, (*io, result) == installed(*old(io), *dest, *files, i as nat),
        decreases 7 - i,
    ))]
    while i < files.len() {
        if result.is_ok() {
            let (name, bytes) = files[i];
            result = io.write(dest, name, bytes);
        }
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(installed, 2); }
        i += 1;
    }
    result
}

#[cfg(not(verus_keep_ghost))]
struct Native;

#[cfg(not(verus_keep_ghost))]
impl Platform for Native {
    type Arg = OsString;
    type Error = io::Error;
}
#[cfg(not(verus_keep_ghost))]
impl Install for Native {
    // verus-boundary bc1d75ab24adea4ebef4832a3fd215c7f84d360d45fa22fe1a82d3432df406b6 Join the native path and forward the filesystem write result.
    fn write(&mut self, dest: &OsString, name: &str, data: &[u8]) -> io::Result<()> {
        std::fs::write(Path::new(dest).join(name), data)
    }
}

#[cfg(test)]
mod package_tests {
    use super::*;

    #[derive(Default)]
    struct Directory {
        writes: Vec<(PathBuf, Vec<u8>)>,
        fail_at: Option<usize>,
    }

    impl Platform for Directory {
        type Arg = OsString;
        type Error = usize;
    }
    impl Install for Directory {
        fn write(&mut self, dest: &OsString, name: &str, data: &[u8]) -> Result<(), usize> {
            let index = self.writes.len();
            self.writes
                .push((Path::new(dest).join(name), data.to_owned()));
            if self.fail_at == Some(index) {
                Err(index)
            } else {
                Ok(())
            }
        }
    }

    #[test]
    fn installs_exact_adapter_names_bytes_and_order() {
        use std::os::unix::ffi::OsStringExt;
        let dest = OsString::from_vec(b"build/\xff".to_vec());
        let mut io = Directory::default();
        package_scripts(&mut io, &dest, &SCRIPTS).unwrap();
        let expected: [(&str, &[u8]); 7] = [
            ("fetch.py", include_bytes!("../../fetch.py")),
            ("approved_seed.py", include_bytes!("../../approved_seed.py")),
            (
                "approved_seed_inputs.py",
                include_bytes!("../../approved_seed_inputs.py"),
            ),
            ("exact.py", include_bytes!("../../exact.py")),
            ("restore.py", include_bytes!("../../restore.py")),
            ("report.py", include_bytes!("../../report.py")),
            (
                "ModuleArtifactHashes.lean",
                include_bytes!("../../ModuleArtifactHashes.lean"),
            ),
        ];
        assert_eq!(io.writes.len(), expected.len());
        for ((path, bytes), (name, data)) in io.writes.iter().zip(expected) {
            assert_eq!(*path, Path::new(&dest).join(name));
            assert!(bytes == data, "incorrect content for {name}");
        }
    }

    #[test]
    fn returns_the_first_write_error_without_attempting_later_files() {
        let dest = OsString::from("bin");
        for i in 0..SCRIPTS.len() {
            let mut io = Directory {
                fail_at: Some(i),
                ..Directory::default()
            };
            assert_eq!(package_scripts(&mut io, &dest, &SCRIPTS), Err(i));
            assert_eq!(io.writes.len(), i + 1);
            assert_eq!(io.writes[i].0, Path::new(&dest).join(SCRIPTS[i].0));
        }
    }
}

// Keep the original test input visible to the registered route proof root.
#[cfg(any(test, verus_keep_ghost))]
const ROUTE_FIXTURES: &str = include_str!("../../tests/route.py");

#[cfg(test)]
#[test]
fn checks_the_tag_and_checkout_before_addressed_routing() {
    let sources = ROUTE_FIXTURES
        .lines()
        .find_map(|line| line.strip_prefix("COMPATIBILITY_SOURCES = "))
        .expect("missing route fixtures");
    let [invalid, mismatched]: [String; 2] = serde_json::from_str(sources).unwrap();
    let request = |source: &str| Request {
        tag: format!("lean-modules-{source}"),
        ..Request::default()
    };
    assert_eq!(request(&invalid).source(), None);
    assert_eq!(request(&mismatched).source(), Some(mismatched.as_str()));
    let checkout = "a".repeat(40);
    let decide = |req: Request| {
        route_policy::route(
            req.source().is_some(),
            true,
            false,
            false,
            false,
            req.source() == Some(&checkout),
        )
    };
    assert!(matches!(decide(request(&invalid)), Route::Compatibility));
    assert!(matches!(decide(request(&mismatched)), Route::Compatibility));
    assert!(matches!(decide(request(&checkout)), Route::Addressed));
}

#[cfg(test)]
#[test]
fn selects_the_numeric_release_operation_budget() {
    use operation_budget::operation_timeout;

    assert_eq!(operation_timeout(None), Some(1800));
    for (input, seconds) in [
        (b"1".as_slice(), 1),
        (b"00001", 1),
        (b"21600", 21600),
        (b"00021600", 21600),
    ] {
        assert_eq!(operation_timeout(Some(input)), Some(seconds));
    }
    for input in [
        b"".as_slice(),
        b"0",
        b"00000",
        b"21601",
        b"99999999999999999999",
        b"+1",
        b"1\n",
        "１".as_bytes(),
        &[0xff],
    ] {
        assert_eq!(operation_timeout(Some(input)), None);
    }
    // The Python adapter applies the active interpreter's digit limit.
    let leading_zeros = format!("{}1", "0".repeat(5000));
    assert_eq!(operation_timeout(Some(leading_zeros.as_bytes())), Some(1));
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(test)]
type Request = Query<OsString>;

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
struct Query<A> {
    root: A,
    mode: A,
    tag: String,
    targets: Vec<A>,
    source_ref: A,
    source_commit: A,
    indexed: bool,
    approved: bool,
}

const MODULES: &str = "lean-modules-";

#[cfg(verus_keep_ghost)]
verus! {
trait Word: Sized {
    spec fn decoded(&self) -> Option<&str>;
    spec fn encoded(text: Seq<char>) -> Self;

    fn text(&self) -> (out: Option<&str>) ensures out == self.decoded();
    fn native(text: &str) -> (out: Self) ensures out == Self::encoded(text@);
    fn duplicate(&self) -> (out: Self) ensures out == *self;
    fn suffix<'a>(tag: &'a str, prefix: &str) -> (out: Option<&'a str>)
        requires tag.spec_bytes().len() >= prefix.spec_bytes().len(),
            tag.spec_bytes().take(prefix.spec_bytes().len() as int) == prefix.spec_bytes(),
        ensures out is Some,
            out.unwrap().spec_bytes() == tag.spec_bytes().skip(prefix.spec_bytes().len() as int),
            out.unwrap()@ == tag@.skip(prefix@.len() as int);
}

struct Fields<A> {
    root: A,
    mode: A,
    tag: Seq<char>,
    targets: Seq<A>,
    source_ref: A,
    source_commit: A,
    indexed: bool,
    approved: bool,
}

spec fn fields<A>(q: Query<A>) -> Fields<A> {
    Fields { root:q.root, mode:q.mode, tag:q.tag@, targets:q.targets@,
        source_ref:q.source_ref, source_commit:q.source_commit, indexed:q.indexed, approved:q.approved }
}

spec fn defaults<A:Word>() -> Fields<A> {
    Fields { root:A::encoded("."@), mode:A::encoded("production"@), tag:Seq::empty(),
        targets:Seq::empty(), source_ref:A::encoded(""@), source_commit:A::encoded(""@),
        indexed:false, approved:false }
}

spec fn parameters<A:Word>(args:Seq<A>, i:int, q:Fields<A>) -> Option<Fields<A>>
    decreases args.len() - i,
{
    if i >= args.len() { Some(q) }
    else if args[i].decoded() is None { None }
    else {
        let flag = args[i].decoded().unwrap()@;
        if flag == "--indexed"@ { parameters(args, i+1, Fields { indexed:true, ..q }) }
        else if flag == "--refresh-stale"@ { parameters(args, i+1, q) }
        else if i+1 >= args.len() { None }
        else {
            let v = args[i+1];
            if flag == "--repository"@ { parameters(args, i+2, Fields { root:v, ..q }) }
            else if flag == "--mode"@ { parameters(args, i+2, Fields { mode:v, ..q }) }
            else if flag == "--tag"@ {
                match v.decoded() {
                    Some(t) => parameters(args, i+2, Fields { tag:t@, ..q }),
                    None => None,
                }
            } else if flag == "--target"@ { parameters(args, i+2, Fields { targets:q.targets.push(v), ..q }) }
            else if flag == "--source-ref"@ { parameters(args, i+2, Fields { source_ref:v, ..q }) }
            else if flag == "--source-commit"@ { parameters(args, i+2, Fields { source_commit:v, ..q }) }
            else if flag == "--approved-tag"@ || flag == "--approved-producer"@ || flag == "--local-assets"@ {
                parameters(args, i+2, Fields { approved:true, ..q })
            } else { None }
        }
    }
}

spec fn addressed(tag: Seq<u8>) -> bool {
    let prefix = MODULES.spec_bytes();
    tag.len() == prefix.len() + 40 && tag.take(prefix.len() as int) == prefix
        && forall|i:int| prefix.len() <= i < tag.len() ==>
            (48 <= #[trigger] tag[i] <= 57 || 97 <= tag[i] <= 102)
}
}

#[cfg(not(verus_keep_ghost))]
trait Word: Sized {
    fn text(&self) -> Option<&str>;
    fn native(text: &str) -> Self;
    fn duplicate(&self) -> Self;
    fn suffix<'a>(tag: &'a str, prefix: &str) -> Option<&'a str>;
}

#[cfg(not(verus_keep_ghost))]
impl Word for OsString {
    // verus-boundary ae0c9b20a20a3d7b4afaa8d0f7f0bd4e27537114aaf0d2fa98dec10fdf9ccd06 Borrow the original OS argument only if its bytes are UTF-8.
    fn text(&self) -> Option<&str> {
        self.to_str()
    }
    // verus-boundary b1139020de802e2458dd383ede81bcddcfeb90205ac490f5f343ba0d8c382bac Construct the native argument from the exact UTF-8 literal.
    fn native(text: &str) -> Self {
        text.into()
    }
    // verus-boundary a15b4b0318ac4ac0648d9170081189676b4417cc9a09a497b322ec23a43a2d1a Clone an OS argument without converting it to text.
    fn duplicate(&self) -> Self {
        self.clone()
    }
    // verus-boundary 80b4d4d46aaeda349359797cd30753e7129ce5fc377b544c566c3aa8ec074c67 Borrow the UTF-8 tail at the already verified prefix boundary.
    fn suffix<'a>(tag: &'a str, prefix: &str) -> Option<&'a str> {
        tag.get(prefix.len()..)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        (match out { Some(q) => Some(fields(q)), None => None }) == parameters(args@, 0, defaults()),
    ))]
fn parse<A: Word>(args: &[A]) -> Option<Query<A>> {
    let mut q = Query {
        root: A::native("."),
        mode: A::native("production"),
        tag: String::new(),
        targets: Vec::new(),
        source_ref: A::native(""),
        source_commit: A::native(""),
        indexed: false,
        approved: false,
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i <= args.len(),
                parameters(args@, i as int, fields(q)) == parameters(args@, 0, defaults()),
            decreases args.len()-i,
        ))]
    while i < args.len() {
        let flag = args[i].text()?;
        if flag == "--indexed" {
            q.indexed = true;
            i += 1;
        } else if flag == "--refresh-stale" {
            i += 1;
        } else {
            if i + 1 >= args.len() {
                return None;
            }
            let value = &args[i + 1];
            if flag == "--repository" {
                q.root = value.duplicate();
            } else if flag == "--mode" {
                q.mode = value.duplicate();
            } else if flag == "--tag" {
                q.tag = value.text()?.to_string();
            } else if flag == "--target" {
                q.targets.push(value.duplicate());
            } else if flag == "--source-ref" {
                q.source_ref = value.duplicate();
            } else if flag == "--source-commit" {
                q.source_commit = value.duplicate();
            } else if flag == "--approved-tag"
                || flag == "--approved-producer"
                || flag == "--local-assets"
            {
                // Local assets are valid only with an approved publication.
                q.approved = true;
            } else {
                return None;
            }
            i += 2;
        }
    }
    Some(q)
}

impl<A: Word> Query<A> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        (out is Some) == addressed(vstd::utf8::encode_utf8(self.tag@)),
        out is Some ==> out.unwrap()@ == self.tag@.skip(MODULES@.len() as int),
        out is Some ==> out.unwrap().spec_bytes() == vstd::utf8::encode_utf8(self.tag@).skip(MODULES.spec_bytes().len() as int),
    ))]
    fn source(&self) -> Option<&str> {
        let tag = self.tag.as_str();
        if route_policy::addressed_tag(tag.as_bytes(), MODULES.as_bytes()) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(tag.spec_bytes().take(MODULES.spec_bytes().len() as int) == MODULES.spec_bytes()); }
            A::suffix(tag, MODULES)
        } else {
            None
        }
    }
}

#[cfg(test)]
mod request_tests {
    use super::*;
    use std::os::unix::ffi::OsStringExt;

    #[test]
    fn original_defaults_and_last_scalar_keep_all_targets_in_order() {
        let defaults = parse::<OsString>(&[]).unwrap();
        assert_eq!(defaults.root, ".");
        assert_eq!(defaults.mode, "production");
        assert!(defaults.tag.is_empty() && defaults.targets.is_empty());
        assert!(defaults.source_ref.is_empty() && defaults.source_commit.is_empty());
        assert!(!defaults.approved && !defaults.indexed);
        let args = [
            "--mode",
            "candidate",
            "--repository",
            "first",
            "--tag",
            "first",
            "--target",
            "dup",
            "--indexed",
            "--mode",
            "production",
            "--refresh-stale",
            "--source-ref",
            "ref",
            "--target",
            "--indexed",
            "--source-commit",
            "rev",
            "--repository",
            "last",
            "--target",
            "dup",
            "--tag",
            "last",
            "--indexed",
        ]
        .map(OsString::from);
        let q = parse(&args).unwrap();
        assert!(q.indexed && !q.approved);
        assert_eq!(q.root, "last");
        assert_eq!(q.mode, "production");
        assert_eq!(q.tag, "last");
        assert_eq!(q.source_ref, "ref");
        assert_eq!(q.source_commit, "rev");
        assert_eq!(q.targets, ["dup", "--indexed", "dup"]);
    }

    #[test]
    fn only_option_names_and_tags_require_text_and_missing_values_decline() {
        let binary = OsString::from_vec(vec![0xff]);
        assert!(parse(std::slice::from_ref(&binary)).is_none());
        assert!(parse(&["--tag".into(), binary.clone()]).is_none());
        assert!(parse(&["--unknown".into(), binary.clone()]).is_none());
        let mut pairs = Vec::new();
        for flag in [
            "--repository",
            "--mode",
            "--target",
            "--source-ref",
            "--source-commit",
        ] {
            pairs.push(OsString::from(flag));
            assert!(parse(&pairs).is_none());
            pairs.push(binary.clone());
        }
        let q = parse(&pairs).unwrap();
        assert_eq!(
            [
                q.root,
                q.mode,
                q.source_ref,
                q.source_commit,
                q.targets[0].clone()
            ],
            std::array::from_fn::<_, 5, _>(|_| binary.clone())
        );
        assert!(!q.approved);
        for flag in ["--approved-tag", "--approved-producer", "--local-assets"] {
            assert!(parse(&[OsString::from(flag)]).is_none());
            let q = parse(&[flag.into(), binary.clone()]).unwrap();
            assert!(q.approved);
        }
        assert!(parse(&[OsString::from("--tag")]).is_none());
    }

    #[test]
    fn source_requires_the_exact_prefix_and_forty_lowercase_hex_bytes() {
        let id = "0123456789abcdef".repeat(2) + "01234567";
        for tag in [
            id.clone(),
            format!("lean-module-{id}"),
            format!("lean-modules-{id}0"),
            format!("lean-modules-{}", &id[..39]),
            format!("lean-modules-{}", id.to_uppercase()),
            format!("lean-modules-{}é", &id[..38]),
            format!("lean-modules-{id}-report"),
        ] {
            let q = parse(&[OsString::from("--tag"), tag.into()]).unwrap();
            assert_eq!(q.source(), None);
        }
        let q = parse(&[OsString::from("--tag"), format!("lean-modules-{id}").into()]).unwrap();
        assert_eq!(q.source(), Some(id.as_str()));
    }
}

type Reply = (bool, Vec<u8>, Vec<u8>);

#[cfg(verus_keep_ghost)]
verus! {
type Text = Seq<char>;

trait Git:Platform {
    type Root;
    spec fn invoked(self, program:Text, dir:Text, root:Self::Root, verb:Text, args:Seq<Text>)
        -> (Self, Result<Reply,Self::Error>);
    spec fn loss(bytes:Seq<u8>) -> Self::Error;
    spec fn decoded(bytes:Seq<u8>) -> Result<String,Self::Error>;

    fn capture(&mut self, program:&str, dir:&str, root:&Self::Root, verb:&str, args:&[&str])
        -> (r:Result<Reply,Self::Error>)
        ensures (*final(self),r) == old(self).invoked(program@,dir@,*root,verb@,args.deep_view());
    fn stderr(bytes:&[u8]) -> (e:Self::Error) ensures e == Self::loss(bytes@);
    fn stdout(bytes:Vec<u8>) -> (v:Result<String,Self::Error>) ensures v == Self::decoded(bytes@);
}

spec fn revision<G:Git>(io:G, root:G::Root, args:Seq<Text>) -> (G,Result<String,G::Error>) {
    let (next,reply)=io.invoked("git"@,"-C"@,root,"rev-parse"@,args);
    (next, match reply {
        Err(e) => Err(e),
        Ok((ok,output,error)) => if ok { G::decoded(output@) } else { Err(G::loss(error@)) }
    })
}
}

#[cfg(not(verus_keep_ghost))]
trait Git: Platform {
    type Root;
    fn capture(
        &mut self,
        program: &str,
        dir: &str,
        root: &Self::Root,
        verb: &str,
        args: &[&str],
    ) -> Result<Reply, Self::Error>;
    fn stderr(bytes: &[u8]) -> Self::Error;
    fn stdout(bytes: Vec<u8>) -> Result<String, Self::Error>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out) == revision(*old(io),*root,args.deep_view()),
))]
fn git<G: Git>(io: &mut G, root: &G::Root, args: &[&str]) -> Result<String, G::Error> {
    let (ok, output, error) = io.capture("git", "-C", root, "rev-parse", args)?;
    if !ok {
        return Err(G::stderr(&error));
    }
    G::stdout(output)
}

#[cfg(not(verus_keep_ghost))]
impl Git for Native {
    type Root = PathBuf;

    // verus-boundary 1ca5191a6541b31a425b08165e40fc8942284a0ad749c5539a6aa23e9d6f0017 Run the supplied native command and expose its status and both raw output streams.
    fn capture(
        &mut self,
        program: &str,
        dir: &str,
        root: &PathBuf,
        verb: &str,
        args: &[&str],
    ) -> io::Result<Reply> {
        let output = Command::new(program)
            .arg(dir)
            .arg(root)
            .arg(verb)
            .args(args)
            .output()?;
        Ok((output.status.success(), output.stdout, output.stderr))
    }
    // verus-boundary 8865affa0e3b6bd7272b59393d91ba183840ee24da2da9613905925434564f11 Decode native stderr lossily as an I/O error, preserving its whitespace.
    fn stderr(bytes: &[u8]) -> io::Error {
        io::Error::other(String::from_utf8_lossy(bytes))
    }
    // verus-boundary c03dfe03a60caa81a359cb94dfcc977fef9162dc5b6b5973d72c793b3b1f69da Use strict UTF-8 decoding and Rust trim_end for the revision text.
    fn stdout(bytes: Vec<u8>) -> io::Result<String> {
        Ok(String::from_utf8(bytes)
            .map_err(io::Error::other)?
            .trim_end()
            .to_owned())
    }
}

#[cfg(test)]
mod git_tests {
    use super::*;

    struct Runner(Option<io::Result<Reply>>);
    impl Platform for Runner {
        type Arg = OsString;
        type Error = io::Error;
    }
    impl Git for Runner {
        type Root = PathBuf;
        fn capture(
            &mut self,
            program: &str,
            dir: &str,
            root: &PathBuf,
            verb: &str,
            args: &[&str],
        ) -> io::Result<Reply> {
            assert_eq!((program, dir, verb), ("git", "-C", "rev-parse"));
            assert_eq!(root, Path::new("a b"));
            assert_eq!(args, ["--verify", "HEAD"]);
            self.0.take().unwrap()
        }
        fn stderr(bytes: &[u8]) -> io::Error {
            Native::stderr(bytes)
        }
        fn stdout(bytes: Vec<u8>) -> io::Result<String> {
            Native::stdout(bytes)
        }
    }

    fn head(reply: io::Result<Reply>) -> io::Result<String> {
        git(
            &mut Runner(Some(reply)),
            &PathBuf::from("a b"),
            &["--verify", "HEAD"],
        )
    }

    #[test]
    fn successful_revision_requires_utf8_and_only_trims_the_end() {
        assert_eq!(
            head(Ok((
                true,
                "  ref \t\n\u{2003}".as_bytes().to_vec(),
                vec![0xff]
            )))
            .unwrap(),
            "  ref"
        );
        let error = head(Ok((true, vec![0xff], b"unused".to_vec()))).unwrap_err();
        assert!(error.get_ref().unwrap().is::<std::string::FromUtf8Error>());
    }

    #[test]
    fn spawn_error_and_failed_status_preserve_distinct_diagnostics() {
        assert_eq!(
            head(Err(io::ErrorKind::NotFound.into()))
                .unwrap_err()
                .kind(),
            io::ErrorKind::NotFound
        );
        let error = head(Ok((false, vec![0xff], b"bad \xff\n".to_vec()))).unwrap_err();
        assert_eq!(error.to_string(), "bad �\n");
    }
}

const REPOSITORY: &str = "the-omega-institute/trureturing";

#[cfg(verus_keep_ghost)]
verus! {
trait Checkout:Git {
    spec fn variable(self, key:Text) -> (Self,Option<Self::Arg>);
    spec fn canonical(self, root:Self::Arg) -> (Self,Result<Self::Root,Self::Error>);
    spec fn at(top:Text, root:Self::Root) -> bool;

    fn env(&mut self,key:&str) -> (out:Option<Self::Arg>)
        ensures (*final(self),out) == old(self).variable(key@);
    fn resolve(&mut self,root:&Self::Arg) -> (out:Result<Self::Root,Self::Error>)
        ensures (*final(self),out) == old(self).canonical(*root);
    fn same_path(top:&str,root:&Self::Root) -> (b:bool) ensures b==Self::at(top@,*root);
}

spec fn is_text<A:Word>(arg:A,expected:Text) -> bool {
    match arg.decoded() {Some(v) => v@ == expected, None => false}
}
spec fn supplied(value:Seq<u8>) -> bool {
    (value.len()==1 && value[0]==49) || (value.len()==4 && (value[0]==116 || value[0]==84)
        && (value[1]==114 || value[1]==82) && (value[2]==117 || value[2]==85)
        && (value[3]==101 || value[3]==69))
}
spec fn flags<G:Checkout>(io:G, top:Text,root:G::Root,linked:bool,head:Text, tag:Text)
    -> (G, Result<Route,G::Error>) {
    let (c,ci)=io.variable("GITHUB_ACTIONS"@);
    let (d,seed)=c.variable("STRATALINT_ACTIONS_CACHE_SEEDED"@);
    let seeded=seed is Some && seed.unwrap().decoded() is Some
        && supplied(seed.unwrap().decoded().unwrap().spec_bytes());
    let source=tag.skip(MODULES@.len() as int);
    (d, Ok(if !G::at(top,root) {Route::Compatibility}
        else if ci is Some && is_text(ci.unwrap(),"true"@) {Route::SkipCi}
        else if linked {Route::RefuseLinked}
        else if seeded {Route::SkipSeeded}
        else if source==head {Route::Addressed}
        else {Route::Compatibility}))
}
spec fn checkout<G:Checkout>(io:G,root:G::Root,tag:Text) -> (G,Result<Route,G::Error>) {
    let (a,top)=revision(io,root,seq!["--show-toplevel"@]);
    if top is Err {(a,Err(top->Err_0))} else {
        let (b,common)=revision(a,root,seq!["--path-format=absolute"@,"--git-common-dir"@]);
        if common is Err {(b,Err(common->Err_0))} else {
            let (c,here)=revision(b,root,seq!["--absolute-git-dir"@]);
            if here is Err {(c,Err(here->Err_0))} else {
                let (d,head)=revision(c,root,seq!["--verify"@,"HEAD"@]);
                if head is Err {(d,Err(head->Err_0))} else {
                    flags(d,(top->Ok_0)@,root,(here->Ok_0)@ != (common->Ok_0)@,(head->Ok_0)@,tag)
                }
            }
        }
    }
}
spec fn allowed<A:Word>(q:Fields<A>,repo:Option<A>) -> bool {
    is_text(q.mode,"production"@) && q.indexed && is_text(q.source_ref,""@)
        && is_text(q.source_commit,""@) && addressed(vstd::utf8::encode_utf8(q.tag))
        && q.targets.len()==1 && (repo is None || is_text(repo.unwrap(),REPOSITORY@))
}
spec fn routing<G:Checkout>(io:G,q:Fields<G::Arg>) -> (G,Result<Route,G::Error>) {
    let (next,repo)=io.variable("STRATALINT_CACHE_REPO"@);
    if !allowed(q,repo){(next,Ok(Route::Compatibility))}else{
        match next.canonical(q.root){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(root))=>checkout(a,root,q.tag),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Checkout: Git {
    fn env(&mut self, key: &str) -> Option<Self::Arg>;
    fn resolve(&mut self, root: &Self::Arg) -> Result<Self::Root, Self::Error>;
    fn same_path(top: &str, root: &Self::Root) -> bool;
}

#[cfg(not(verus_keep_ghost))]
impl Checkout for Native {
    // verus-boundary 55ca76669c43dc36bc8597e62d4a894d7b6d74f93561c31becba9759110f492c Read the named environment variable as an OS string at each observation.
    fn env(&mut self, key: &str) -> Option<OsString> {
        std::env::var_os(key)
    }
    // verus-boundary e0dc06c03b41585973d74fb678deaf16c3e8f71ee89563491d6187f1cb4dd79a Canonicalize the original native path using filesystem semantics.
    fn resolve(&mut self, root: &OsString) -> io::Result<PathBuf> {
        Path::new(root).canonicalize()
    }
    // verus-boundary de268eaff9c6241d879f64ebc136902266761804c5f7b5a8fea48e06c4c7efee Compare native path components using Rust Path equality.
    fn same_path(top: &str, root: &PathBuf) -> bool {
        Path::new(top) == root
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==is_text(*arg,expected@)))]
fn matches_arg<A: Word>(arg: &A, expected: &str) -> bool {
    match arg.text() {
        Some(v) => v == expected,
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(
    value is Some && value.unwrap().decoded() is Some && supplied(value.unwrap().decoded().unwrap().spec_bytes())
)))]
fn seeded<A: Word>(value: Option<A>) -> bool {
    let Some(v) = value else {
        return false;
    };
    let Some(s) = v.text() else {
        return false;
    };
    let b = s.as_bytes();
    (b.len() == 1 && b[0] == b'1')
        || (b.len() == 4
            && (b[0] == b't' || b[0] == b'T')
            && (b[1] == b'r' || b[1] == b'R')
            && (b[2] == b'u' || b[2] == b'U')
            && (b[3] == b'e' || b[3] == b'E'))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
    addressed(vstd::utf8::encode_utf8(req.tag@)),
    ensures (*final(io),out)==checkout(*old(io),*root,req.tag@),
))]
fn inspect<G: Checkout>(
    io: &mut G,
    root: &G::Root,
    req: &Query<G::Arg>,
) -> Result<Route, G::Error> {
    let top_args: &[&str] = &["--show-toplevel"];
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(top_args.deep_view(),seq!["--show-toplevel"@]); }
    let top = git(io, root, top_args)?;
    let at_root = G::same_path(top.as_str(), root);
    let common_args: &[&str] = &["--path-format=absolute", "--git-common-dir"];
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(common_args.deep_view(),seq!["--path-format=absolute"@,"--git-common-dir"@]); }
    let common = git(io, root, common_args)?;
    let here_args: &[&str] = &["--absolute-git-dir"];
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(here_args.deep_view(),seq!["--absolute-git-dir"@]); }
    let here = git(io, root, here_args)?;
    let linked = here.as_str() != common.as_str();
    let head_args: &[&str] = &["--verify", "HEAD"];
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(head_args.deep_view(),seq!["--verify"@,"HEAD"@]); }
    let head = git(io, root, head_args)?;
    let ci = match io.env("GITHUB_ACTIONS") {
        Some(v) => matches_arg(&v, "true"),
        None => false,
    };
    let supplied = seeded(io.env("STRATALINT_ACTIONS_CACHE_SEEDED"));
    let producer = match req.source() {
        Some(s) => s == head.as_str(),
        None => false,
    };
    Ok(route_policy::route(
        true, at_root, ci, linked, supplied, producer,
    ))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==match request{
        Some(q)=>routing(*old(io),fields(*q)),
        None=>(*old(io),Ok(Route::Compatibility))
    },
    out==Ok(Route::Addressed) ==> request is Some && request.unwrap().targets.len()==1,
))]
fn route<G: Checkout>(io: &mut G, request: Option<&Query<G::Arg>>) -> Result<Route, G::Error> {
    let Some(req) = request else {
        return Ok(Route::Compatibility);
    };
    let repo = io.env("STRATALINT_CACHE_REPO");
    let eligible = route_policy::eligible(
        true,
        matches_arg(&req.mode, "production"),
        req.indexed,
        matches_arg(&req.source_ref, "") && matches_arg(&req.source_commit, ""),
        req.source().is_some(),
        req.targets.len(),
        match repo {
            Some(v) => matches_arg(&v, REPOSITORY),
            None => true,
        },
    );
    if !eligible {
        return Ok(Route::Compatibility);
    }
    let root = io.resolve(&req.root)?;
    inspect(io, &root, req)
}

#[cfg(test)]
mod checkout_tests {
    use super::*;
    use std::os::unix::ffi::OsStringExt;

    const ORDER: [&str; 8] = [
        "STRATALINT_CACHE_REPO",
        "canonical",
        "--show-toplevel",
        "--path-format=absolute --git-common-dir",
        "--absolute-git-dir",
        "--verify HEAD",
        "GITHUB_ACTIONS",
        "STRATALINT_ACTIONS_CACHE_SEEDED",
    ];

    #[derive(Default)]
    pub(super) struct CheckoutIo {
        next: usize,
        fail: Option<usize>,
        repository: Option<OsString>,
        ci: Option<OsString>,
        seed: Option<OsString>,
        below: bool,
        linked: bool,
        different: bool,
    }
    impl CheckoutIo {
        fn step(&mut self, key: &str) -> io::Result<()> {
            assert_eq!(ORDER[self.next], key);
            self.next += 1;
            if self.fail == Some(self.next - 1) {
                Err(io::Error::other(key.to_string()))
            } else {
                Ok(())
            }
        }
    }
    impl Platform for CheckoutIo {
        type Arg = OsString;
        type Error = io::Error;
    }
    impl Git for CheckoutIo {
        type Root = PathBuf;
        fn capture(
            &mut self,
            program: &str,
            dir: &str,
            root: &PathBuf,
            verb: &str,
            args: &[&str],
        ) -> io::Result<Reply> {
            assert_eq!((program, dir, verb), ("git", "-C", "rev-parse"));
            assert_eq!(root, Path::new("/repo"));
            self.step(&args.join(" "))?;
            let line = match args {
                ["--show-toplevel"] => {
                    if self.below {
                        "/".to_owned()
                    } else {
                        "/repo".to_owned()
                    }
                }
                ["--path-format=absolute", "--git-common-dir"] => "/repo/.git".to_owned(),
                ["--absolute-git-dir"] => {
                    if self.linked {
                        "/linked".to_owned()
                    } else {
                        "/repo/.git".to_owned()
                    }
                }
                ["--verify", "HEAD"] => {
                    if self.different {
                        "b".repeat(40)
                    } else {
                        "a".repeat(40)
                    }
                }
                _ => panic!("unexpected {args:?}"),
            };
            Ok((true, format!("{line}\n").into_bytes(), vec![]))
        }
        fn stderr(bytes: &[u8]) -> io::Error {
            Native::stderr(bytes)
        }
        fn stdout(bytes: Vec<u8>) -> io::Result<String> {
            Native::stdout(bytes)
        }
    }
    impl Checkout for CheckoutIo {
        fn env(&mut self, key: &str) -> Option<OsString> {
            self.step(key).unwrap();
            match key {
                "STRATALINT_CACHE_REPO" => self.repository.clone(),
                "GITHUB_ACTIONS" => self.ci.clone(),
                "STRATALINT_ACTIONS_CACHE_SEEDED" => self.seed.clone(),
                _ => panic!("unexpected {key}"),
            }
        }
        fn resolve(&mut self, root: &OsString) -> io::Result<PathBuf> {
            assert_eq!(root, "workspace");
            self.step("canonical")?;
            Ok("/repo".into())
        }
        fn same_path(top: &str, root: &PathBuf) -> bool {
            Native::same_path(top, root)
        }
    }
    fn request() -> Request {
        Request {
            root: "workspace".into(),
            mode: "production".into(),
            targets: vec!["D5.Test".into()],
            tag: format!("lean-modules-{}", "a".repeat(40)),
            indexed: true,
            ..Request::default()
        }
    }
    #[test]
    fn invalid_requests_and_repository_overrides_never_probe_the_checkout() {
        let mut io = CheckoutIo::default();
        assert!(matches!(route(&mut io, None), Ok(Route::Compatibility)));
        assert_eq!(io.next, 0);
        for q in [
            Request {
                mode: "candidate".into(),
                ..request()
            },
            Request {
                indexed: false,
                ..request()
            },
            Request {
                source_ref: "main".into(),
                ..request()
            },
            Request {
                source_commit: "override".into(),
                ..request()
            },
            Request {
                tag: "lean-modules-short".to_string(),
                ..request()
            },
            Request {
                targets: vec![],
                ..request()
            },
            Request {
                targets: vec!["A".into(), "A".into()],
                ..request()
            },
        ] {
            let mut io = CheckoutIo::default();
            assert!(matches!(route(&mut io, Some(&q)), Ok(Route::Compatibility)));
            assert_eq!(io.next, 1);
        }
        for repository in [
            OsString::from(""),
            OsString::from("other/repo"),
            OsString::from_vec(vec![0xff]),
        ] {
            let mut io = CheckoutIo {
                repository: Some(repository),
                ..CheckoutIo::default()
            };
            assert!(matches!(
                route(&mut io, Some(&request())),
                Ok(Route::Compatibility)
            ));
            assert_eq!(io.next, 1);
        }
    }
    #[test]
    fn checkout_propagates_each_failure_before_the_next_observation() {
        for index in 1..=5 {
            let mut io = CheckoutIo {
                fail: Some(index),
                below: true,
                linked: true,
                ci: Some("true".into()),
                ..CheckoutIo::default()
            };
            assert_eq!(
                route(&mut io, Some(&request())).err().unwrap().to_string(),
                ORDER[index]
            );
            assert_eq!(io.next, index + 1);
        }
    }
    #[test]
    fn root_ci_linked_seed_and_head_have_the_original_precedence() {
        for flags in 0u8..32 {
            let mut io = CheckoutIo {
                below: flags & 1 != 0,
                linked: flags & 4 != 0,
                different: flags & 16 != 0,
                repository: Some("the-omega-institute/trureturing".into()),
                ci: Some(if flags & 2 != 0 { "true" } else { "TRUE" }.into()),
                seed: Some(if flags & 8 != 0 { "TrUe" } else { "true " }.into()),
                ..CheckoutIo::default()
            };
            let got = route(&mut io, Some(&request())).unwrap();
            assert_eq!(io.next, 8);
            let expected = match flags.trailing_zeros() {
                0 | 4 => Route::Compatibility,
                1 => Route::SkipCi,
                2 => Route::RefuseLinked,
                3 => Route::SkipSeeded,
                _ => Route::Addressed,
            };
            assert_eq!(
                std::mem::discriminant(&got),
                std::mem::discriminant(&expected),
                "flags {flags}"
            );
        }
        for (seed, skip) in [
            (None, false),
            (Some("1".into()), true),
            (Some("01".into()), false),
            (Some(OsString::from_vec(vec![0xff])), false),
        ] {
            let mut io = CheckoutIo {
                seed,
                ..CheckoutIo::default()
            };
            let got = route(&mut io, Some(&request())).unwrap();
            assert_eq!(matches!(got, Route::SkipSeeded), skip);
            assert_eq!(matches!(got, Route::Addressed), !skip);
        }
    }
}

const PREFIX: &str = "LEAN_CACHE_FETCH";
const CI_REASON: &str = "CI does not consume Release seeds";
const LINKED_REASON: &str = "linked worktree: release archive disabled";
const SEEDED_REASON: &str = "Actions supplied an applicable seed";

#[cfg(verus_keep_ghost)]
verus! {
trait Console:Platform {
    spec fn emitted(self,prefix:Text,status:Text,reason:Text)->Self;
    spec fn explanation(error:Self::Error)->Text;
    fn print(&mut self,prefix:&str,status:&str,reason:&str)
        ensures *final(self)==old(self).emitted(prefix@,status@,reason@);
    fn describe(error:&Self::Error)->(msg:String)
        ensures msg@==Self::explanation(*error);
}

spec fn reported<I:Console>(io:I,route:Route)->(I,u8){
    match route {
        Route::SkipCi=>(io.emitted(PREFIX@,"skipped"@,CI_REASON@),0),
        Route::RefuseLinked=>(io.emitted(PREFIX@,"refused"@,LINKED_REASON@),1),
        Route::SkipSeeded=>(io.emitted(PREFIX@,"skipped"@,SEEDED_REASON@),0),
        _=>(io,0)
    }
}
spec fn finished<I:Console>(io:I,result:Result<u8,I::Error>)->(I,u8){
    match result {
        Ok(code)=>(io,code),
        Err(e)=>(io.emitted(PREFIX@,"miss"@,I::explanation(e)),1)
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Console: Platform {
    fn print(&mut self, prefix: &str, status: &str, reason: &str);
    fn describe(error: &Self::Error) -> String;
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>requires
    route != Route::Compatibility, route != Route::Addressed,
    ensures (*final(io),code)==reported(*old(io),route),
))]
fn receipt<I: Console>(io: &mut I, route: Route) -> u8 {
    match route {
        Route::SkipCi => io.print(PREFIX, "skipped", CI_REASON),
        Route::RefuseLinked => {
            io.print(PREFIX, "refused", LINKED_REASON);
            return 1;
        }
        Route::SkipSeeded => io.print(PREFIX, "skipped", SEEDED_REASON),
        _ => unreachable!(),
    }
    0
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
    (*final(io),code)==finished(*old(io),result),
))]
fn finish<I: Console>(io: &mut I, result: Result<u8, I::Error>) -> u8 {
    match result {
        Ok(code) => code,
        Err(error) => {
            let reason = I::describe(&error);
            io.print(PREFIX, "miss", reason.as_str());
            1
        }
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 335cdc47327adc0cd5b92f986433f914bacdcc388bbbfabd390a19b1c47df20d Serialize the status and reason with the existing serde_json wire format.
fn formatted(prefix: &str, status: &str, reason: &str) -> String {
    let record = json!({"status":status, "reason":reason});
    format!("{prefix} {record}")
}

#[cfg(not(verus_keep_ghost))]
impl Console for Native {
    // verus-boundary 54d8ec86d681ebeb6e84e959d185fe4ee899175280d40b7e5135ac9198798382 Print the serialized record with the original newline.
    fn print(&mut self, prefix: &str, status: &str, reason: &str) {
        println!("{}", formatted(prefix, status, reason));
    }
    // verus-boundary d9cd97f5bd54af6fd340715e8ea34404cc02e8236deaca420b52241bd1e65603 Render the native I/O error with its Display implementation.
    fn describe(error: &io::Error) -> String {
        error.to_string()
    }
}

#[cfg(test)]
mod receipt_tests {
    use super::*;
    #[derive(Default)]
    struct Messages(Vec<String>);
    impl Platform for Messages {
        type Arg = OsString;
        type Error = io::Error;
    }
    impl Console for Messages {
        fn print(&mut self, prefix: &str, status: &str, reason: &str) {
            self.0.push(formatted(prefix, status, reason));
        }
        fn describe(error: &io::Error) -> String {
            Native::describe(error)
        }
    }

    #[test]
    fn receipt_matches_each_original_status_reason_and_exit() {
        for (route, code, line) in [
            (
                Route::SkipCi,
                0,
                r#"LEAN_CACHE_FETCH {"reason":"CI does not consume Release seeds","status":"skipped"}"#,
            ),
            (
                Route::RefuseLinked,
                1,
                r#"LEAN_CACHE_FETCH {"reason":"linked worktree: release archive disabled","status":"refused"}"#,
            ),
            (
                Route::SkipSeeded,
                0,
                r#"LEAN_CACHE_FETCH {"reason":"Actions supplied an applicable seed","status":"skipped"}"#,
            ),
        ] {
            let mut io = Messages::default();
            let result = receipt(&mut io, route);
            assert_eq!(finish(&mut io, Ok(result)), code);
            assert_eq!(io.0, [line]);
        }
    }

    #[test]
    fn prints_one_escaped_miss_for_io_errors_and_none_for_install_exits() {
        let mut io = Messages::default();
        assert_eq!(finish(&mut io, Ok(47)), 47);
        assert!(io.0.is_empty());
        assert_eq!(finish(&mut io, Err(io::Error::other("fault\n\"λ\""))), 1);
        assert_eq!(
            io.0,
            [r#"LEAN_CACHE_FETCH {"reason":"fault\n\"λ\"","status":"miss"}"#]
        );
    }
}

const COMPONENT: &str = "TRURETURING_COMPILER_CACHE_COMPONENT";

#[cfg(verus_keep_ghost)]
verus! {
trait Legacy:Install {
    type Dir;
    type Command;
    spec fn file(self,name:Text)->(Self,bool);
    spec fn status(self,program:Text,target:Text)->(Self,Result<(bool,Option<i32>),Self::Error>);
    spec fn command(program:Text,entry:Text,action:Text,args:Seq<Self::Arg>)->Self::Command;
    spec fn component(cmd:Self::Command,key:Text,path:Option<Self::Dir>)->Self::Command;
    spec fn executed(self,cmd:Self::Command)->(Self,Self::Error);

    fn is_file(&mut self,name:&str)->(r:bool) ensures (*final(self),r)==old(self).file(name@);
    fn make(&mut self,program:&str,target:&str)->(r:Result<(bool,Option<i32>),Self::Error>)
        ensures (*final(self),r)==old(self).status(program@,target@);
    fn reader(program:&str,entry:&str,action:&str,args:&[Self::Arg])->(cmd:Self::Command)
        ensures cmd==Self::command(program@,entry@,action@,args@);
    fn clear(cmd:&mut Self::Command,key:&str)
        ensures *final(cmd)==Self::component(*old(cmd),key@,None);
    fn set(cmd:&mut Self::Command,key:&str,path:&Self::Dir)
        ensures *final(cmd)==Self::component(*old(cmd),key@,Some(*path));
    fn exec(&mut self,cmd:Self::Command)->(e:Self::Error)
        ensures (*final(self),e)==old(self).executed(cmd);
}

spec fn fallback<I:Legacy>(io:I,dir:I::Dir,args:Seq<I::Arg>,legacy:bool)->(I,Result<u8,I::Error>) {
    let (a,manifest)=io.file("Meta/tools-release.json"@);
    let (b,makefile)=if manifest {a.file("Makefile"@)} else {(a,false)};
    let (c,status)=if makefile {b.status("make"@,"install-tools"@)} else {(b,Ok((true,None)))};
    match status{
        Err(e)=>(c,Err(e)),
        Ok((false,code))=>(c,Ok(match code{Some(n)=>n as u8,None=>1u8})),
        Ok((true,_))=>{
            let cmd=I::command("/bin/bash"@,"tools/scripts/worktree/lean-cache-publish.sh"@,"fetch"@,args);
            let path=if legacy {None} else {Some(dir)};
            let (end,error)=c.executed(I::component(cmd,COMPONENT@,path));
            (end,Err(error))
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Legacy: Install {
    type Dir;
    type Command;
    fn is_file(&mut self, name: &str) -> bool;
    fn make(&mut self, program: &str, target: &str) -> Result<(bool, Option<i32>), Self::Error>;
    fn reader(program: &str, entry: &str, action: &str, args: &[Self::Arg]) -> Self::Command;
    fn clear(cmd: &mut Self::Command, key: &str);
    fn set(cmd: &mut Self::Command, key: &str, path: &Self::Dir);
    fn exec(&mut self, cmd: Self::Command) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==fallback(*old(io),*component,args@,legacy),
))]
fn compatibility<I: Legacy>(
    io: &mut I,
    component: &I::Dir,
    args: &[I::Arg],
    legacy: bool,
) -> Result<u8, I::Error> {
    if io.is_file("Meta/tools-release.json") && io.is_file("Makefile") {
        let (success, code) = io.make("make", "install-tools")?;
        if !success {
            return Ok(match code {
                Some(n) => n as u8,
                None => 1,
            });
        }
    }
    let mut reader = I::reader(
        "/bin/bash",
        "tools/scripts/worktree/lean-cache-publish.sh",
        "fetch",
        args,
    );
    if legacy {
        I::clear(&mut reader, COMPONENT);
    } else {
        I::set(&mut reader, COMPONENT, component);
    }
    Err(io.exec(reader))
}

#[cfg(not(verus_keep_ghost))]
impl Legacy for Native {
    type Dir = PathBuf;
    type Command = Command;
    // verus-boundary 5126e79e8caedafb57b1b3f4f9c154791f6deb6e69f64178c1f0b2a999dac804 Forward the filesystem regular-file query.
    fn is_file(&mut self, name: &str) -> bool {
        Path::new(name).is_file()
    }
    // verus-boundary 04d0be261a81321fe68a24ca9ef8c67a8934dc3a4a8ef1e0b8147d5615b765c1 Run the supplied install command and return its raw process status and code.
    fn make(&mut self, program: &str, target: &str) -> io::Result<(bool, Option<i32>)> {
        let status = Command::new(program).arg(target).status()?;
        Ok((status.success(), status.code()))
    }
    // verus-boundary 707eec87fd17b36507240c8de4e7d341f8855b597203c3c1eba7dde2dbb79a00 Construct the process command with the unmodified native arguments.
    fn reader(program: &str, entry: &str, action: &str, args: &[OsString]) -> Command {
        let mut cmd = Command::new(program);
        cmd.arg(entry).arg(action).args(args);
        cmd
    }
    // verus-boundary 7aff3de5f5588207f03c59efa9adc4f9985993d109a15bb27d49f462f8f82fee Remove the named variable on the child command.
    fn clear(cmd: &mut Command, key: &str) {
        cmd.env_remove(key);
    }
    // verus-boundary 594663b8a21b384c7c6dca5b78a4c6901d7478c7dd7dddc393c820ddac397504 Assign the supplied component path to the child command.
    fn set(cmd: &mut Command, key: &str, path: &PathBuf) {
        cmd.env(key, path);
    }
    // verus-boundary a7958ab5461b378bc72a2b94e0dfc8450c3f41f41c691fc06af7bb2032c7b7a2 Replace this process, returning only the OS failure.
    fn exec(&mut self, mut cmd: Command) -> io::Error {
        cmd.exec()
    }
}

#[cfg(test)]
mod legacy_tests {
    use super::*;
    use std::os::unix::ffi::OsStringExt;

    #[derive(Default)]
    struct Host {
        files: Vec<bool>,
        seen: Vec<String>,
        make: Option<io::Result<(bool, Option<i32>)>>,
        command: Option<Command>,
        checkout: checkout_tests::CheckoutIo,
        mode: Option<OsString>,
        exe: Option<io::Result<PathBuf>>,
        records: Vec<String>,
    }
    impl Platform for Host {
        type Arg = OsString;
        type Error = io::Error;
    }
    impl Install for Host {
        fn write(&mut self, dest: &OsString, name: &str, data: &[u8]) -> io::Result<()> {
            assert_eq!(dest, "out");
            let (file, bytes) = SCRIPTS[self.seen.len()];
            assert_eq!(file, name);
            assert!(bytes == data);
            self.seen.push(name.into());
            Ok(())
        }
    }
    impl Git for Host {
        type Root = PathBuf;
        fn capture(
            &mut self,
            program: &str,
            dir: &str,
            root: &PathBuf,
            verb: &str,
            args: &[&str],
        ) -> io::Result<Reply> {
            self.checkout.capture(program, dir, root, verb, args)
        }
        fn stderr(bytes: &[u8]) -> io::Error {
            Native::stderr(bytes)
        }
        fn stdout(bytes: Vec<u8>) -> io::Result<String> {
            Native::stdout(bytes)
        }
    }
    impl Checkout for Host {
        fn env(&mut self, key: &str) -> Option<OsString> {
            self.seen.push(key.into());
            match key {
                "LEAN_COMPILER_CACHE" => self.mode.take(),
                "LEAN_CACHE_INDEXED" => None,
                "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS" => Some("00009".into()),
                _ => self.checkout.env(key),
            }
        }
        fn resolve(&mut self, root: &OsString) -> io::Result<PathBuf> {
            self.checkout.resolve(root)
        }
        fn same_path(top: &str, root: &PathBuf) -> bool {
            Native::same_path(top, root)
        }
    }
    impl Console for Host {
        fn print(&mut self, prefix: &str, status: &str, reason: &str) {
            self.records.push(formatted(prefix, status, reason));
        }
        fn describe(error: &io::Error) -> String {
            Native::describe(error)
        }
    }
    impl System for Host {
        fn current_exe(&mut self) -> io::Result<PathBuf> {
            self.seen.push("exe".into());
            self.exe.take().expect("unexpected executable lookup")
        }
        fn parent(exe: &PathBuf) -> Option<PathBuf> {
            Native::parent(exe)
        }
    }
    #[test]
    fn package_is_exactly_two_arguments_and_precedes_executable_lookup() {
        let mut io = Host::default();
        assert_eq!(
            command(
                &mut io,
                &["--package-scripts".into(), "out".into()],
                &SCRIPTS
            ),
            0
        );
        assert_eq!(io.seen.len(), 7);
        assert!(io.records.is_empty());
        for args in [
            vec!["--package-scripts".into()],
            vec!["--package-scripts".into(), "out".into(), "extra".into()],
        ] {
            let mut io = Host {
                exe: Some(Err(io::Error::other("location"))),
                ..Host::default()
            };
            assert_eq!(command(&mut io, &args, &SCRIPTS), 1);
            assert_eq!(io.seen, ["exe"]);
            assert_eq!(
                io.records,
                [r#"LEAN_CACHE_FETCH {"reason":"location","status":"miss"}"#]
            );
        }
        let mut io = Host {
            exe: Some(Ok("/".into())),
            ..Host::default()
        };
        assert_eq!(command(&mut io, &[], &SCRIPTS), 1);
        assert_eq!(io.seen, ["exe"]);
        assert_eq!(
            io.records,
            [r#"LEAN_CACHE_FETCH {"reason":"missing installation directory","status":"miss"}"#]
        );
    }
    #[test]
    fn explicit_reader_precedes_bundle_and_unparsed_requests_preserve_native_arguments() {
        for (explicit, bundle) in [(true, true), (false, true), (false, false)] {
            let mut io = Host {
                exe: Some(Ok("/dir/exe".into())),
                files: vec![false],
                mode: bundle.then(|| "bundle".into()),
                ..Host::default()
            };
            let mut args = vec!["--unknown".into(), OsString::from_vec(vec![0xff])];
            if explicit {
                args.insert(0, "--compatibility-reader".into());
            }
            assert_eq!(command(&mut io, &args, &SCRIPTS), 1);
            let mut expected = vec!["exe"];
            if !explicit {
                expected.push("LEAN_COMPILER_CACHE");
            }
            expected.push("Meta/tools-release.json");
            assert_eq!(io.seen, expected);
            let cmd = io.command.unwrap();
            assert_eq!(
                cmd.get_args().skip(2).collect::<Vec<_>>(),
                args[usize::from(explicit)..]
            );
            let dir = if bundle && !explicit {
                None
            } else {
                Some(OsStr::new("/dir"))
            };
            assert_eq!(cmd.get_envs().next().unwrap().1, dir);
            assert_eq!(
                io.records,
                [r#"LEAN_CACHE_FETCH {"reason":"exec failed","status":"miss"}"#]
            );
        }
    }
    #[test]
    fn selected_reader_reads_timeout_last_and_only_for_an_addressed_checkout() {
        let mut io = Host {
            exe: Some(Ok("/dir/exe".into())),
            ..Host::default()
        };
        let tag = format!("lean-modules-{}", "a".repeat(40));
        let args = [
            "--repository",
            "workspace",
            "--tag",
            &tag,
            "--target",
            "D5.Test",
            "--indexed",
        ]
        .map(OsString::from);
        assert_eq!(command(&mut io, &args, &SCRIPTS), 1);
        assert_eq!(
            io.seen,
            [
                "exe",
                "LEAN_COMPILER_CACHE",
                "LEAN_CACHE_INDEXED",
                "STRATALINT_CACHE_REPO",
                "GITHUB_ACTIONS",
                "STRATALINT_ACTIONS_CACHE_SEEDED",
                "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS"
            ]
        );
        let cmd = io.command.unwrap();
        let actual = cmd.get_args().collect::<Vec<_>>();
        assert_eq!(
            actual[..7],
            [
                "/dir/fetch.py",
                "workspace",
                &tag,
                "D5.Test",
                "9",
                "5",
                "/dir/exe"
            ]
        );
        assert_eq!(actual[7..], args);
        assert_eq!(
            io.records,
            [r#"LEAN_CACHE_FETCH {"reason":"exec failed","status":"miss"}"#]
        );
        let mut io = Host {
            exe: Some(Ok("/dir/exe".into())),
            ..Host::default()
        };
        let args = [
            "--mode",
            "candidate",
            "--tag",
            "lean-cache-v2-tag",
            "--source-commit",
            "ref",
        ]
        .map(OsString::from);
        assert_eq!(command(&mut io, &args, &SCRIPTS), 1);
        assert_eq!(
            io.seen,
            ["exe", "LEAN_COMPILER_CACHE", "LEAN_CACHE_INDEXED"]
        );
        assert_eq!(
            io.command.unwrap().get_args().nth(2).unwrap(),
            "/dir/approved_seed.py"
        );
    }
    impl Legacy for Host {
        type Dir = PathBuf;
        type Command = Command;
        fn is_file(&mut self, name: &str) -> bool {
            self.seen.push(name.into());
            self.files.remove(0)
        }
        fn make(&mut self, program: &str, target: &str) -> io::Result<(bool, Option<i32>)> {
            assert_eq!((program, target), ("make", "install-tools"));
            self.make.take().unwrap()
        }
        fn reader(program: &str, entry: &str, action: &str, args: &[OsString]) -> Command {
            Native::reader(program, entry, action, args)
        }
        fn clear(cmd: &mut Command, key: &str) {
            Native::clear(cmd, key);
        }
        fn set(cmd: &mut Command, key: &str, path: &PathBuf) {
            Native::set(cmd, key, path);
        }
        fn exec(&mut self, cmd: Command) -> io::Error {
            assert!(self.command.replace(cmd).is_none());
            io::Error::other("exec failed")
        }
    }
    #[test]
    fn missing_tools_metadata_or_makefile_skips_install_and_preserves_arguments() {
        let component = PathBuf::from(OsString::from_vec(vec![0xff]));
        let target = OsString::from_vec(vec![0xfe]);
        for files in [vec![false], vec![true, false]] {
            let mut io = Host {
                files: files.clone(),
                ..Host::default()
            };
            let args = ["--target".into(), target.clone()];
            assert_eq!(
                compatibility(&mut io, &component, &args, false)
                    .unwrap_err()
                    .to_string(),
                "exec failed"
            );
            assert_eq!(
                io.seen,
                ["Meta/tools-release.json", "Makefile"][..files.len()]
            );
            let cmd = io.command.unwrap();
            assert_eq!(cmd.get_program(), "/bin/bash");
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                [
                    OsStr::new("tools/scripts/worktree/lean-cache-publish.sh"),
                    OsStr::new("fetch"),
                    OsStr::new("--target"),
                    target.as_os_str()
                ]
            );
            assert_eq!(
                cmd.get_envs().collect::<Vec<_>>(),
                [(
                    OsStr::new("TRURETURING_COMPILER_CACHE_COMPONENT"),
                    Some(component.as_os_str())
                )]
            );
        }
    }
    #[test]
    fn install_failure_and_signal_return_before_exec() {
        for (code, expected) in [(None, 1), (Some(7), 7), (Some(260), 4)] {
            let mut io = Host {
                files: vec![true, true],
                make: Some(Ok((false, code))),
                ..Host::default()
            };
            assert_eq!(
                compatibility(&mut io, &"bin".into(), &[], true).unwrap(),
                expected
            );
            assert!(io.command.is_none());
        }
        let mut io = Host {
            files: vec![true, true],
            make: Some(Err(io::ErrorKind::PermissionDenied.into())),
            ..Host::default()
        };
        assert_eq!(
            compatibility(&mut io, &"bin".into(), &[], false)
                .unwrap_err()
                .kind(),
            io::ErrorKind::PermissionDenied
        );
        assert!(io.command.is_none());
    }
    #[test]
    fn bundle_removes_the_component_only_after_successful_install() {
        let mut io = Host {
            files: vec![true, true],
            make: Some(Ok((true, Some(0)))),
            ..Host::default()
        };
        assert_eq!(
            compatibility(&mut io, &"bin".into(), &[], true)
                .unwrap_err()
                .to_string(),
            "exec failed"
        );
        assert!(io.make.is_none());
        assert_eq!(
            io.command.unwrap().get_envs().collect::<Vec<_>>(),
            [(OsStr::new("TRURETURING_COMPILER_CACHE_COMPONENT"), None)]
        );
    }
    impl Seed for Host {
        fn approved(
            program: &str,
            flags: &[&str],
            dir: &PathBuf,
            script: &str,
            root: &OsString,
            args: &[OsString],
        ) -> Command {
            Native::approved(program, flags, dir, script, root, args)
        }
    }
    fn try_reader(input: &[&str], index: Option<&str>) -> Option<Command> {
        let args: Vec<OsString> = input.iter().map(OsString::from).collect();
        let req = parse(&args).unwrap();
        let mut io = Host {
            files: vec![false],
            ..Host::default()
        };
        let r = try_seed(
            &mut io,
            &"/component".into(),
            &req,
            &args,
            index.map(OsString::from),
        );
        if let Some(result) = r {
            assert_eq!(result.unwrap_err().to_string(), "exec failed");
            assert!(io.command.is_some());
        } else {
            assert!(io.command.is_none() && io.seen.is_empty());
        }
        io.command
    }
    #[test]
    fn approved_seed_needs_explicit_nonindexed_production_and_preserves_argv() {
        let args = ["--repository", "workspace", "--approved-tag", "release"];
        for index in [None, Some("1")] {
            assert_eq!(try_reader(&args, index).unwrap().get_program(), "/bin/bash");
        }
        for index in ["", "0", "true"] {
            let cmd = try_reader(&args, Some(index)).unwrap();
            assert_eq!(cmd.get_program(), "python3");
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                [
                    "-I",
                    "-B",
                    "/component/approved_seed.py",
                    "workspace",
                    "--repository",
                    "workspace",
                    "--approved-tag",
                    "release"
                ]
            );
        }
        for option in [vec!["--indexed"], vec!["--mode", "candidate"]] {
            let mut full = args.to_vec();
            full.extend(option);
            assert_eq!(
                try_reader(&full, Some("0")).unwrap().get_program(),
                "/bin/bash"
            );
        }
    }
    #[test]
    fn candidate_accepts_only_plain_requests_for_the_two_original_prefixes() {
        for tag in ["lean-cache-verify-v1-", "lean-cache-v2-x"] {
            let args = [
                "--mode",
                "candidate",
                "--source-commit",
                "ref",
                "--tag",
                tag,
            ];
            for index in [None, Some("0")] {
                let cmd = try_reader(&args, index).unwrap();
                assert_eq!(cmd.get_program(), "python3");
                assert_eq!(cmd.get_args().nth(3).unwrap(), ".");
            }
            assert!(try_reader(&args, Some("1")).is_none());
            for option in [
                vec!["--target", "M"],
                vec!["--indexed"],
                vec!["--source-ref", "r"],
                vec!["--source-commit", ""],
                vec!["--mode", "production"],
                vec!["--tag", "lean-cache-verify-v1"],
                vec!["--tag", "lean-cache-v3-x"],
            ] {
                let mut full = args.to_vec();
                full.extend(option);
                assert!(try_reader(&full, None).is_none());
            }
        }
    }
    impl Fetch for Host {
        fn bytes(arg: &OsString) -> &[u8] {
            Native::bytes(arg)
        }
        fn error(text: &str) -> io::Error {
            Native::error(text)
        }
        fn fetch(
            program: &str,
            component: &PathBuf,
            script: &str,
            root: &OsString,
            tag: &str,
            target: &OsString,
            seconds: u32,
            digits: usize,
            executable: &PathBuf,
            args: &[OsString],
        ) -> Command {
            Native::fetch(
                program, component, script, root, tag, target, seconds, digits, executable, args,
            )
        }
    }

    fn download_attempt(env: Option<OsString>) -> (Option<Command>, String) {
        let mut io = Host::default();
        let root = OsString::from_vec(vec![0xfe]);
        let target = OsString::from_vec(vec![0xff]);
        let error = fetch_release(
            &mut io,
            &"/d".into(),
            &"/d/tool".into(),
            &root,
            "tag",
            &target,
            &["--target".into(), target.clone()],
            env,
        );
        (io.command, error.to_string())
    }
    #[test]
    fn fetch_forwards_seconds_and_the_original_decimal_width() {
        for (input, seconds, width) in [
            (None, "1800", "0"),
            (Some(OsString::from("00021600")), "21600", "8"),
            (
                Some(OsString::from(format!("{}1", "0".repeat(5000)))),
                "1",
                "5001",
            ),
        ] {
            let (cmd, error) = download_attempt(input);
            assert_eq!(error, "exec failed");
            let cmd = cmd.unwrap();
            assert_eq!(cmd.get_program(), "python3");
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                [
                    OsString::from("/d/fetch.py"),
                    OsString::from_vec(vec![0xfe]),
                    "tag".into(),
                    OsString::from_vec(vec![0xff]),
                    seconds.into(),
                    width.into(),
                    "/d/tool".into(),
                    "--target".into(),
                    OsString::from_vec(vec![0xff]),
                ]
            );
        }
    }
    #[test]
    fn invalid_native_timeout_stops_before_building_or_running_the_fetch() {
        for input in [
            OsString::from_vec(vec![0xff]),
            "".into(),
            "0".into(),
            "21601".into(),
            " 1".into(),
        ] {
            let (cmd, error) = download_attempt(Some(input));
            assert!(cmd.is_none());
            assert_eq!(
                error,
                "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600"
            );
        }
    }
}

const INVALID_BUDGET: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600";

#[cfg(verus_keep_ghost)]
verus! {
trait Fetch:Legacy {
    spec fn octets(a:Self::Arg)->Seq<u8>;
    spec fn issue(text:Text)->Self::Error;
    spec fn launch(program:Text,component:Self::Dir,script:Text,root:Self::Arg,
        tag:Text,target:Self::Arg,seconds:u32,digits:usize,executable:Self::Dir,args:Seq<Self::Arg>)->Self::Command;

    fn bytes(arg:&Self::Arg)->(r:&[u8]) ensures r@==Self::octets(*arg);
    fn error(text:&str)->(e:Self::Error) ensures e==Self::issue(text@);
    fn fetch(program:&str,component:&Self::Dir,script:&str,root:&Self::Arg,
        tag:&str,target:&Self::Arg,seconds:u32,digits:usize,executable:&Self::Dir,args:&[Self::Arg])->(cmd:Self::Command)
        ensures cmd==Self::launch(program@,*component,script@,*root,tag@,*target,seconds,digits,*executable,args@);
}

spec fn budget(raw:Option<Seq<u8>>) -> Option<(u32,usize)> {
    match raw {
        None=>Some((1800u32,0usize)),
        Some(bytes)=>match operation_budget::timeout_prefix(bytes,bytes.len()){
            Some(n) if n>0=>Some((n as u32,bytes.len() as usize)),
            _=>None,
        }
    }
}
spec fn download<I:Fetch>(io:I,component:I::Dir,exe:I::Dir,root:I::Arg,
    tag:Text,target:I::Arg,args:Seq<I::Arg>,env:Option<I::Arg>)->(I,I::Error) {
    let bytes=match env { Some(a)=>Some(I::octets(a)),None=>None };
    match budget(bytes){
        None=>(io,I::issue(INVALID_BUDGET@)),
        Some((seconds,digits))=>io.executed(I::launch("python3"@,component,"fetch.py"@,root,tag,target,seconds,digits,exe,args)),
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Fetch: Legacy {
    fn bytes(arg: &Self::Arg) -> &[u8];
    fn error(text: &str) -> Self::Error;
    fn fetch(
        program: &str,
        component: &Self::Dir,
        script: &str,
        root: &Self::Arg,
        tag: &str,
        target: &Self::Arg,
        seconds: u32,
        digits: usize,
        executable: &Self::Dir,
        args: &[Self::Arg],
    ) -> Self::Command;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==budget(match raw { Some(bytes)=>Some(bytes@),None=>None }),
    out is Some ==> 1<=out.unwrap().0<=21600,
))]
fn release_budget(raw: Option<&[u8]>) -> Option<(u32, usize)> {
    let seconds = operation_budget::operation_timeout(raw)?;
    let digits = match raw {
        Some(bytes) => bytes.len(),
        None => 0,
    };
    Some((seconds, digits))
}

#[cfg_attr(verus_keep_ghost,verus_spec(e=>ensures
    (*final(io),e)==download(*old(io),*component,*exe,*root,tag@,*target,args@,env),
))]
fn fetch_release<I: Fetch>(
    io: &mut I,
    component: &I::Dir,
    exe: &I::Dir,
    root: &I::Arg,
    tag: &str,
    target: &I::Arg,
    args: &[I::Arg],
    env: Option<I::Arg>,
) -> I::Error {
    let raw = match &env {
        Some(arg) => Some(I::bytes(arg)),
        None => None,
    };
    let Some((seconds, digits)) = release_budget(raw) else {
        return I::error(INVALID_BUDGET);
    };
    let reader = I::fetch(
        "python3", component, "fetch.py", root, tag, target, seconds, digits, exe, args,
    );
    io.exec(reader)
}

#[cfg(not(verus_keep_ghost))]
impl Fetch for Native {
    // verus-boundary ed3c342eed679b8257245b5e12335bfdb3bf037e044b793c2472e4023f24f159 Borrow the native OS byte representation without normalization.
    fn bytes(arg: &OsString) -> &[u8] {
        arg.as_encoded_bytes()
    }
    // verus-boundary 02b7dd0b89654d465284486a073b8375e6abb0a94b4fefa97031ef8d7056c0ef Wrap the exact diagnostic as an I/O error.
    fn error(text: &str) -> io::Error {
        io::Error::other(text.to_string())
    }
    // verus-boundary e5a0ba75aed1de3f1b6b399e2d5c3056763082f95613544a7650addf7f3742f4 Construct the native reader command with decimal seconds and original width, without executing it.
    fn fetch(
        program: &str,
        component: &PathBuf,
        script: &str,
        root: &OsString,
        tag: &str,
        target: &OsString,
        seconds: u32,
        digits: usize,
        executable: &PathBuf,
        args: &[OsString],
    ) -> Command {
        // Keep the guard and its children in the process that receives cancellation.
        let mut cmd = Command::new(program);
        cmd.arg(component.join(script))
            .arg(root)
            .arg(tag)
            .arg(target)
            .arg(seconds.to_string())
            .arg(digits.to_string())
            .arg(executable)
            .args(args);
        cmd
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Seed: Legacy {
    spec fn adapter(program:Text,flags:Seq<Text>,dir:Self::Dir,script:Text,root:Self::Arg,args:Seq<Self::Arg>)->Self::Command;
    fn approved(program:&str,flags:&[&str],dir:&Self::Dir,script:&str,root:&Self::Arg,args:&[Self::Arg])->(cmd:Self::Command)
        ensures cmd==Self::adapter(program@,flags.deep_view(),*dir,script@,*root,args@);
}

spec fn begins(tag:Seq<u8>,prefix:Seq<u8>)->bool {
    tag.len()>=prefix.len() && tag.take(prefix.len() as int)==prefix
}
spec fn eligible_seed<A:Word>(q:Fields<A>,index:Option<A>)->bool {
    let indexed=q.indexed || (index is Some && is_text(index.unwrap(),"1"@));
    let approved=q.approved && is_text(q.mode,"production"@) && !indexed && index is Some;
    let tag=vstd::utf8::encode_utf8(q.tag);
    let candidate=is_text(q.mode,"candidate"@)
        && (begins(tag,"lean-cache-verify-v1-".spec_bytes()) || begins(tag,"lean-cache-v2-".spec_bytes()))
        && !is_text(q.source_commit,""@) && !indexed && !q.approved
        && q.targets.len()==0 && is_text(q.source_ref,""@);
    approved || candidate
}

spec fn seed_result<I:Seed>(io:I,dir:I::Dir,q:Fields<I::Arg>,args:Seq<I::Arg>,index:Option<I::Arg>)
    -> (I,Option<Result<u8,I::Error>>) {
    if eligible_seed(q,index) {
        let cmd=I::adapter("python3"@,seq!["-I"@,"-B"@],dir,"approved_seed.py"@,q.root,args);
        let (end,e)=io.executed(cmd);
        (end,Some(Err(e)))
    } else if q.approved {
        let (end,r)=fallback(io,dir,args,false);
        (end,Some(r))
    } else {(io,None)}
}
}

#[cfg(not(verus_keep_ghost))]
trait Seed: Legacy {
    fn approved(
        program: &str,
        flags: &[&str],
        dir: &Self::Dir,
        script: &str,
        root: &Self::Arg,
        args: &[Self::Arg],
    ) -> Self::Command;
}

#[cfg(not(verus_keep_ghost))]
impl Seed for Native {
    // verus-boundary 2f87c25b9151048ab4d4ebeb9e06edfa541a38064ed247ea11bc31c8e5bed96e Construct the isolated adapter command with the native checkout and original arguments.
    fn approved(
        program: &str,
        flags: &[&str],
        dir: &PathBuf,
        script: &str,
        root: &OsString,
        args: &[OsString],
    ) -> Command {
        let mut cmd = Command::new(program);
        cmd.args(flags).arg(dir.join(script)).arg(root).args(args);
        cmd
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==begins(tag@,prefix@)))]
fn prefixed(tag: &[u8], prefix: &[u8]) -> bool {
    if tag.len() < prefix.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=prefix.len()<=tag.len(), forall|j:int| 0<=j<i ==> (#[trigger] tag@[j])==prefix@[j],
        decreases prefix.len()-i,
    ))]
    while i < prefix.len() {
        if tag[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(tag@.take(prefix.len() as int),prefix@);}
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==seed_result(*old(io),*dir,fields(*req),args@,index),
))]
fn try_seed<I: Seed>(
    io: &mut I,
    dir: &I::Dir,
    req: &Query<I::Arg>,
    args: &[I::Arg],
    index: Option<I::Arg>,
) -> Option<Result<u8, I::Error>> {
    let indexed = req.indexed
        || match &index {
            Some(value) => matches_arg(value, "1"),
            None => false,
        };
    let approved = route_policy::approved_seed(
        req.approved,
        matches_arg(&req.mode, "production"),
        indexed || index.is_none(),
    );
    let tag = req.tag.as_str().as_bytes();
    let candidate = route_policy::candidate_seed(
        matches_arg(&req.mode, "candidate"),
        prefixed(tag, "lean-cache-verify-v1-".as_bytes())
            || prefixed(tag, "lean-cache-v2-".as_bytes()),
        !matches_arg(&req.source_commit, ""),
        !indexed && !req.approved && req.targets.is_empty() && matches_arg(&req.source_ref, ""),
    );
    if approved || candidate {
        let flags: &[&str] = &["-I", "-B"];
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(flags.deep_view(),seq!["-I"@,"-B"@]);}
        let cmd = I::approved("python3", flags, dir, "approved_seed.py", &req.root, args);
        return Some(Err(io.exec(cmd)));
    }
    if req.approved {
        return Some(compatibility(io, dir, args, false));
    }
    None
}

const MISSING: &str = "missing installation directory";

#[cfg(verus_keep_ghost)]
verus! {
trait System: Checkout + Console + Seed + Fetch {
    spec fn binary(self)->(Self,Result<Self::Dir,Self::Error>);
    spec fn directory(exe:Self::Dir)->Option<Self::Dir>;
    fn current_exe(&mut self)->(out:Result<Self::Dir,Self::Error>)
        ensures (*final(self),out)==old(self).binary();
    fn parent(exe:&Self::Dir)->(out:Option<Self::Dir>)
        ensures out==Self::directory(*exe);
}

spec fn dispatched<I:System>(io:I,exe:I::Dir,dir:I::Dir,args:Seq<I::Arg>,q:Fields<I::Arg>)
    -> (I,Result<u8,I::Error>) {
    let (next,route)=routing(io,q);
    match route {
        Err(e)=>(next,Err(e)),
        Ok(Route::Compatibility)=>fallback(next,dir,args,false),
        Ok(Route::Addressed)=>{
            let (before,env)=next.variable(TIMEOUT@);
            let (end,error)=download(before,dir,exe,q.root,q.tag,q.targets[0],args,env);
            (end,Err(error))
        }
        Ok(kind)=>{let (end,code)=reported(next,kind);(end,Ok(code))}
    }
}

spec fn selection<I:System>(io:I,exe:I::Dir,dir:I::Dir,args:Seq<I::Arg>)
    -> (I,Result<u8,I::Error>) {
    if args.len()>0 && is_text(args[0],"--compatibility-reader"@){
        fallback(io,dir,args.skip(1),false)
    }else{
        let (a,mode)=io.variable("LEAN_COMPILER_CACHE"@);
        if mode is Some && is_text(mode.unwrap(),"bundle"@){
            fallback(a,dir,args,true)
        }else{
            match parameters(args,0,defaults()) {
                None=>fallback(a,dir,args,false),
                Some(q)=>{
                    let (b,index)=a.variable("LEAN_CACHE_INDEXED"@);
                    let (c,out)=seed_result(b,dir,q,args,index);
                    match out {
                        Some(r)=>(c,r),
                        None=>dispatched(c,exe,dir,args,q),
                    }
                }
            }
        }
    }
}

spec fn invoked<I:System>(io:I,args:Seq<I::Arg>,files:Scripts)->(I,Result<u8,I::Error>){
    if args.len()==2 && is_text(args[0],"--package-scripts"@){
        let (end,r)=installed(io,args[1],files,7);
        (end,match r {Ok(())=>Ok(0u8),Err(e)=>Err(e)})
    }else{
        match io.binary(){
            (next,Err(e))=>(next,Err(e)),
            (next,Ok(exe))=>match I::directory(exe){
                None=>(next,Err(I::issue(MISSING@))),
                Some(dir)=>selection(next,exe,dir,args),
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait System: Checkout + Console + Seed + Fetch {
    fn current_exe(&mut self) -> Result<Self::Dir, Self::Error>;
    fn parent(exe: &Self::Dir) -> Option<Self::Dir>;
}

#[cfg(not(verus_keep_ghost))]
impl System for Native {
    // verus-boundary 409d06856b9b6a9dc3b32a5a45b06f7020463648710f5b069726f8a1798a42c6 Query the current executable via the operating system.
    fn current_exe(&mut self) -> io::Result<PathBuf> {
        std::env::current_exe()
    }
    // verus-boundary 738ea218e5518867ba72277177c0005942e00823d4bd299ceff724a2c9aef496 Borrow the parent path and materialize the native directory when present.
    fn parent(exe: &PathBuf) -> Option<PathBuf> {
        exe.parent().map(Path::to_path_buf)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==dispatched(*old(io),*exe,*component,args@,fields(*req)),
))]
fn dispatch<I: System>(
    io: &mut I,
    exe: &I::Dir,
    component: &I::Dir,
    args: &[I::Arg],
    req: &Query<I::Arg>,
) -> Result<u8, I::Error> {
    let kind = route(io, Some(req))?;
    match kind {
        Route::Compatibility => compatibility(io, component, args, false),
        Route::Addressed => {
            let configured = io.env(TIMEOUT);
            Err(fetch_release(
                io,
                component,
                exe,
                &req.root,
                req.tag.as_str(),
                &req.targets[0],
                args,
                configured,
            ))
        }
        _ => Ok(receipt(io, kind)),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==selection(*old(io),*exe,*component,args@),
))]
fn select<I: System>(
    io: &mut I,
    exe: &I::Dir,
    component: &I::Dir,
    args: &[I::Arg],
) -> Result<u8, I::Error> {
    if !args.is_empty() && matches_arg(&args[0], "--compatibility-reader") {
        return compatibility(io, component, &args[1..args.len()], false);
    }
    if let Some(mode) = io.env("LEAN_COMPILER_CACHE") {
        if matches_arg(&mode, "bundle") {
            return compatibility(io, component, args, true);
        }
    }
    let Some(req) = parse(args) else {
        return compatibility(io, component, args, false);
    };
    let index = io.env("LEAN_CACHE_INDEXED");
    if let Some(result) = try_seed(io, component, &req, args, index) {
        return result;
    }
    dispatch(io, exe, component, args, &req)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==invoked(*old(io),args@,*files),
))]
fn run<I: System>(io: &mut I, args: &[I::Arg], files: &Scripts) -> Result<u8, I::Error> {
    if args.len() == 2 && matches_arg(&args[0], "--package-scripts") {
        package_scripts(io, &args[1], files)?;
        return Ok(0);
    }
    let executable = io.current_exe()?;
    let Some(component) = I::parent(&executable) else {
        return Err(I::error(MISSING));
    };
    select(io, &executable, &component, args)
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
    (*final(io),code)==({let (end,result)=invoked(*old(io),args@,*files);finished(end,result)}),
))]
fn command<I: System>(io: &mut I, args: &[I::Arg], files: &Scripts) -> u8 {
    let result = run(io, args, files);
    finish(io, result)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1c59234d032ff9bbcbf55f4a08d5b2dda87310ef06d30d7ba04b9140800e8f98 Collect native arguments after argv[0], invoke the verified command with the embedded sources and convert its byte to ExitCode.
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    ExitCode::from(command(&mut Native, &args, &SCRIPTS))
}
