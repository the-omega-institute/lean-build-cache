#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "../operation_budget.rs"]
mod operation_budget;
#[path = "../route_policy.rs"]
mod route_policy;

#[cfg(not(verus_keep_ghost))]
use route_policy::Route;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::ffi::{OsStr, OsString};
#[cfg(not(verus_keep_ghost))]
use std::io;
#[cfg(not(verus_keep_ghost))]
use std::os::unix::process::CommandExt;
#[cfg(not(verus_keep_ghost))]
use std::path::{Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, ExitCode};

#[cfg(not(verus_keep_ghost))]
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

#[cfg(verus_keep_ghost)]
verus! {
trait Install: Sized {
    type Arg;
    type Error;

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
trait Install {
    type Arg;
    type Error;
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
impl Install for Native {
    type Arg = OsString;
    type Error = io::Error;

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

    impl Install for Directory {
        type Arg = OsString;
        type Error = usize;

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

#[cfg(not(verus_keep_ghost))]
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
            out.unwrap().spec_bytes() == tag.spec_bytes().skip(prefix.spec_bytes().len() as int);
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

trait Git: Sized {
    type Root;
    type Error;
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
trait Git {
    type Root;
    type Error;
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
    type Error = io::Error;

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
    impl Git for Runner {
        type Root = PathBuf;
        type Error = io::Error;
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

#[cfg(not(verus_keep_ghost))]
fn route(request: Option<&Request>) -> io::Result<Route> {
    let Some(req) = request else {
        return Ok(Route::Compatibility);
    };
    let repo = std::env::var_os("STRATALINT_CACHE_REPO");
    let eligible = route_policy::eligible(
        true,
        req.mode == "production",
        req.indexed,
        req.source_ref.is_empty() && req.source_commit.is_empty(),
        req.source().is_some(),
        req.targets.len(),
        repo.as_deref()
            .is_none_or(|value| value == OsStr::new("the-omega-institute/trureturing")),
    );
    if !eligible {
        return Ok(Route::Compatibility);
    }
    let root = Path::new(&req.root).canonicalize()?;
    let at_root = Path::new(&git(&mut Native, &root, &["--show-toplevel"])?) == root;
    let common = git(
        &mut Native,
        &root,
        &["--path-format=absolute", "--git-common-dir"],
    )?;
    let linked = git(&mut Native, &root, &["--absolute-git-dir"])? != common;
    let head = git(&mut Native, &root, &["--verify", "HEAD"])?;
    let ci = std::env::var_os("GITHUB_ACTIONS").as_deref() == Some(OsStr::new("true"));
    let seeded = std::env::var("STRATALINT_ACTIONS_CACHE_SEEDED")
        .is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
    Ok(route_policy::route(
        eligible,
        at_root,
        ci,
        linked,
        seeded,
        req.source() == Some(&head),
    ))
}

#[cfg(not(verus_keep_ghost))]
fn receipt(record: Value) {
    println!("LEAN_CACHE_FETCH {record}");
}

#[cfg(not(verus_keep_ghost))]
fn compatibility(component: &Path, args: &[OsString], legacy: bool) -> io::Result<ExitCode> {
    if Path::new("Meta/tools-release.json").is_file() && Path::new("Makefile").is_file() {
        let install = Command::new("make").arg("install-tools").status()?;
        if !install.success() {
            return Ok(ExitCode::from(install.code().unwrap_or(1) as u8));
        }
    }
    let mut reader = Command::new("/bin/bash");
    reader
        .arg("tools/scripts/worktree/lean-cache-publish.sh")
        .arg("fetch")
        .args(args);
    if legacy {
        reader.env_remove("TRURETURING_COMPILER_CACHE_COMPONENT");
    } else {
        reader.env("TRURETURING_COMPILER_CACHE_COMPONENT", component);
    }
    Err(reader.exec())
}

#[cfg(not(verus_keep_ghost))]
fn run() -> io::Result<ExitCode> {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.len() == 2 && args[0] == "--package-scripts" {
        package_scripts(&mut Native, &args[1], &SCRIPTS)?;
        return Ok(ExitCode::SUCCESS);
    }
    let executable = std::env::current_exe()?;
    let component = executable
        .parent()
        .ok_or_else(|| io::Error::other("missing installation directory"))?;
    if args
        .first()
        .is_some_and(|arg| arg == "--compatibility-reader")
    {
        return compatibility(component, &args[1..], false);
    }
    if std::env::var_os("LEAN_COMPILER_CACHE").as_deref() == Some(OsStr::new("bundle")) {
        return compatibility(component, &args, true);
    }
    let request = parse(&args);
    if let Some(req) = request.as_ref() {
        let configured_index = std::env::var_os("LEAN_CACHE_INDEXED");
        let indexed = req.indexed || configured_index.as_deref() == Some(OsStr::new("1"));
        let approved = route_policy::approved_seed(
            req.approved,
            req.mode == "production",
            indexed || configured_index.is_none(),
        );
        let candidate = route_policy::candidate_seed(
            req.mode == "candidate",
            req.tag.starts_with("lean-cache-verify-v1-") || req.tag.starts_with("lean-cache-v2-"),
            !req.source_commit.is_empty(),
            !indexed && !req.approved && req.targets.is_empty() && req.source_ref.is_empty(),
        );
        if approved || candidate {
            return Err(Command::new("python3")
                .args(["-I", "-B"])
                .arg(component.join("approved_seed.py"))
                .arg(&req.root)
                .args(&args)
                .exec());
        }
        if req.approved {
            return compatibility(component, &args, false);
        }
    }
    match route(request.as_ref())? {
        Route::Compatibility => return compatibility(component, &args, false),
        Route::SkipCi => {
            receipt(json!({"status":"skipped", "reason":"CI does not consume Release seeds"}))
        }
        Route::RefuseLinked => {
            receipt(
                json!({"status":"refused", "reason":"linked worktree: release archive disabled"}),
            );
            return Ok(ExitCode::FAILURE);
        }
        Route::SkipSeeded => {
            receipt(json!({"status":"skipped", "reason":"Actions supplied an applicable seed"}))
        }
        Route::Addressed => {
            let request = request.expect("addressed requests have parsed arguments");
            let configured = std::env::var_os(TIMEOUT);
            let raw = configured.as_deref().map(OsStr::as_encoded_bytes);
            let seconds = operation_budget::operation_timeout(raw)
                .ok_or_else(|| io::Error::other(format!("{TIMEOUT} must be 1..21600")))?;
            let digits = raw.map_or(0, <[u8]>::len);
            // Keep the cache guard and its children in the process that receives cancellation.
            return Err(Command::new("python3")
                .arg(component.join("fetch.py"))
                .arg(request.root)
                .arg(&request.tag)
                .arg(&request.targets[0])
                .arg(seconds.to_string())
                .arg(digits.to_string())
                .arg(&executable)
                .args(&args)
                .exec());
        }
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    run().unwrap_or_else(|error| {
        receipt(json!({"status":"miss","reason":error.to_string()}));
        ExitCode::FAILURE
    })
}
