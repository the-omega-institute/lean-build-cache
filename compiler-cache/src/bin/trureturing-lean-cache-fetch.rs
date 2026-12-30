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

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
struct Request {
    root: PathBuf,
    mode: OsString,
    tag: String,
    targets: Vec<OsString>,
    source_ref: OsString,
    source_commit: OsString,
    indexed: bool,
    approved: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Request {
    fn parse(args: &[OsString]) -> Option<Self> {
        let mut request = Self {
            root: ".".into(),
            mode: "production".into(),
            ..Self::default()
        };
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            match arg.to_str()? {
                "--repository" => request.root = args.next()?.into(),
                "--mode" => request.mode = args.next()?.clone(),
                "--tag" => request.tag = args.next()?.to_str()?.to_owned(),
                "--target" => request.targets.push(args.next()?.clone()),
                "--source-ref" => request.source_ref = args.next()?.clone(),
                "--source-commit" => request.source_commit = args.next()?.clone(),
                "--approved-tag" | "--approved-producer" => {
                    args.next()?;
                    request.approved = true;
                }
                "--local-assets" => {
                    args.next()?;
                    // Local assets are valid only with an approved publication.
                    request.approved = true;
                }
                "--indexed" => request.indexed = true,
                "--refresh-stale" => (),
                _ => return None,
            }
        }
        Some(request)
    }

    fn source(&self) -> Option<&str> {
        let prefix = "lean-modules-";
        if route_policy::addressed_tag(self.tag.as_bytes(), prefix.as_bytes()) {
            self.tag.get(prefix.len()..)
        } else {
            None
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, args: &[&str]) -> io::Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .arg("rev-parse")
        .args(args)
        .output()?;
    if !output.status.success() {
        return Err(io::Error::other(String::from_utf8_lossy(&output.stderr)));
    }
    Ok(String::from_utf8(output.stdout)
        .map_err(io::Error::other)?
        .trim_end()
        .to_owned())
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
    let root = req.root.canonicalize()?;
    let at_root = Path::new(&git(&root, &["--show-toplevel"])?) == root;
    let common = git(&root, &["--path-format=absolute", "--git-common-dir"])?;
    let linked = git(&root, &["--absolute-git-dir"])? != common;
    let head = git(&root, &["--verify", "HEAD"])?;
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
    let request = Request::parse(&args);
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
