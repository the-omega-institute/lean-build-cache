//! Local producer and exact reader of Lake's native artifact mappings.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Step {
    Build,
    Stage,
    CheckTargets,
    Unstage,
    Replay,
    Compare,
}

#[cfg(verus_keep_ghost)]
verus! {

spec fn name_byte(c: u8) -> bool {
    65 <= c <= 90 || 97 <= c <= 122 || 48 <= c <= 57 ||
        c == 95 || c == 45 || c == 39 || c == 46
}

trait Process {
    spec fn history(&self) -> Seq<(Step, u8)>;

    fn step(&mut self, step: Step) -> (code: u8)
        ensures final(self).history() == old(self).history().push((step, code));
}

spec fn continue_with(history: Seq<(Step, u8)>, code: u8, step: Step, out: u8)
    -> Seq<(Step, u8)>
{
    if code == 0 { history.push((step, out)) } else { history }
}

spec fn staged_steps(history: Seq<(Step, u8)>, build: u8, code: u8) -> Seq<(Step, u8)> {
    continue_with(history.push((Step::Build, build)), build, Step::Stage, code)
}

spec fn restored_steps(history: Seq<(Step, u8)>, checked: u8, imported: u8, replay: u8, code: u8)
    -> Seq<(Step, u8)>
{
    let history = history.push((Step::CheckTargets, checked));
    if checked != 0 { history } else {
        let history = history.push((Step::Unstage, imported));
        if imported != 0 { history } else {
            continue_with(history.push((Step::Replay, replay)), replay, Step::Compare, code)
        }
    }
}

}

#[cfg(not(verus_keep_ghost))]
trait Process {
    fn step(&mut self, step: Step) -> u8;
}

/// Names are interpreted by Lake as package, target, or module names.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (name@.len() > 0 && name@[0] != 45 &&
    forall|i: int| 0 <= i < name@.len() ==> name_byte(#[trigger] name@[i]))))]
fn plain_name(name: &[u8]) -> bool {
    if name.is_empty() || name[0] == b'-' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= name.len(),
            forall|j: int| 0 <= j < i ==> name_byte(#[trigger] name@[j]),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let c = name[i];
        if !(b'A' <= c && c <= b'Z'
            || b'a' <= c && c <= b'z'
            || b'0' <= c && c <= b'9'
            || c == b'_'
            || c == b'-'
            || c == b'\''
            || c == b'.')
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == if module {
    facet@ == "o"@ || facet@ == "c.o"@ || facet@ == "bc.o"@ || facet@ == "dynlib"@
} else {
    facet@ == "static"@ || facet@ == "shared"@ || facet@ == "exe"@
}))]
fn native_facet(module: bool, facet: &str) -> bool {
    if module {
        facet == "o" || facet == "c.o" || facet == "bc.o" || facet == "dynlib"
    } else {
        facet == "static" || facet == "shared" || facet == "exe"
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures final(p).history() == continue_with(old(p).history(), code, next, out),
        code != 0 ==> out == code,
))]
fn after<P: Process>(p: &mut P, code: u8, next: Step) -> u8 {
    if code == 0 { p.step(next) } else { code }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    exists |build: u8| final(p).history() == #[trigger] staged_steps(old(p).history(), build, code) &&
        (build != 0 ==> code == build),
))]
fn stage<P: Process>(p: &mut P) -> u8 {
    let build = p.step(Step::Build);
    let code = after(p, build, Step::Stage);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(p.history() == staged_steps(old(p).history(), build, code));
    }
    code
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    exists |checked: u8, imported: u8, replay: u8|
        final(p).history() == #[trigger] restored_steps(old(p).history(), checked, imported, replay, code) &&
        (checked != 0 ==> code == checked) &&
        (checked == 0 && imported != 0 ==> code == imported) &&
        (checked == 0 && imported == 0 && replay != 0 ==> code == replay),
))]
fn restore<P: Process>(p: &mut P) -> u8 {
    let checked = p.step(Step::CheckTargets);
    let imported = after(p, checked, Step::Unstage);
    let replay = after(p, imported, Step::Replay);
    let code = after(p, replay, Step::Compare);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(p.history() == restored_steps(old(p).history(), checked, imported, replay, code));
    }
    code
}

// Only the replay is eligible for Lake's missing or stale exit.
#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    code == if raw == Some(0i32) { 0u8 } else if step is Replay && raw == Some(3i32) { 3u8 } else { 1u8 },
))]
fn exit_code(step: Step, raw: Option<i32>) -> u8 {
    match raw {
        Some(0) => 0,
        Some(3) if matches!(step, Step::Replay) => 3,
        _ => 1,
    }
}

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{Process, Step, exit_code, native_facet, plain_name, restore, stage};
    use serde::{Deserialize, Serialize};
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeMap,
        ffi::OsString,
        fs, io,
        path::{Path, PathBuf},
        process::{Command, ExitCode, Stdio},
    };

    const MAPPING: &str = "outputs.jsonl";
    const RECEIPT: &str = "artifact-facets.json";
    const USAGE: &str =
        "compiler-artifact-facets stage|restore PACKAGE SCRATCH STAGED TARGET:FACET...";

    #[derive(Serialize, Deserialize)]
    struct Receipt {
        targets: Vec<String>,
        sha256: BTreeMap<String, String>,
    }

    struct Workspace<'a> {
        package: &'a str,
        scratch: PathBuf,
        staged: PathBuf,
        targets: Vec<String>,
    }

    impl Process for Workspace<'_> {
        // verus-boundary def5ee85239963b743f9565df7c43e75607aee4a8a38cf0439b3c03c92d07d0d Execute the selected Lake operation or compare the actual mappings emitted by Lake. Forward the command diagnostics.
        fn step(&mut self, step: Step) -> u8 {
            let result = match step {
                Step::Compare => {
                    return match same_outputs(
                        &self.scratch.join(MAPPING),
                        &self.staged.join(MAPPING),
                    ) {
                        Ok(true) => 0,
                        Ok(false) => {
                            eprintln!(
                                "artifact facets: replay outputs differ from the staged mappings"
                            );
                            3
                        }
                        Err(error) => {
                            eprintln!("artifact facets: {error}");
                            1
                        }
                    };
                }
                Step::Build | Step::Replay => {
                    lake_build(self, matches!(step, Step::Replay)).status()
                }
                Step::Stage => stage_outputs(self),
                Step::CheckTargets => {
                    return match check_receipt(self) {
                        Ok(true) => 0,
                        Ok(false) => {
                            eprintln!(
                                "artifact facets: staging targets or payload differ from the receipt"
                            );
                            1
                        }
                        Err(error) => {
                            eprintln!("artifact facets: {error}");
                            1
                        }
                    };
                }
                Step::Unstage => lake(self)
                    .args(["cache", "unstage", "--wfail"])
                    .arg(&self.staged)
                    .arg(self.package)
                    .status(),
            };
            match result {
                Ok(status) => exit_code(step, status.code()),
                Err(error) => {
                    eprintln!("artifact facets: {error}");
                    1
                }
            }
        }
    }

    // verus-boundary 098311d516fdd132552266cf80aedc975e3cbebfb27265f38714ba2a3ca85e1a Configure the real Lake child with the caller's private cache and closed stdin.
    fn lake(workspace: &Workspace<'_>) -> Command {
        let mut command = Command::new("lake");
        command
            .arg("--no-cache")
            .env("LAKE_CACHE_DIR", &workspace.scratch)
            .env("LAKE_ARTIFACT_CACHE", "true")
            .env("LAKE_RESTORE_ARTIFACTS", "true")
            .stdin(Stdio::null());
        command
    }

    // verus-boundary 22c80f7e596c0b247810594a909821a2ceed54473e946eb7a5fab77d7de4ef86 Pass the package, ordered target list, and mapping path to the Lake command.
    fn lake_build(workspace: &Workspace<'_>, no_build: bool) -> Command {
        let mut command = lake(workspace);
        if no_build {
            command.arg("--no-build");
        }
        command
            .args(["build", "--package", workspace.package, "-o"])
            .arg(workspace.scratch.join(MAPPING))
            .args(&workspace.targets);
        command
    }

    // verus-boundary 95227beb722fce8e5325d5c06e794c9a0de6f420391db4dd0a44d29c80953059 Read the local map emitted by Lake, reserve a staging directory, and delegate copying the named native outputs to Lake.
    fn stage_outputs(workspace: &Workspace<'_>) -> io::Result<std::process::ExitStatus> {
        let mapping = workspace.scratch.join(MAPPING);
        if fs::read_to_string(&mapping)?.lines().nth(1).is_none() {
            return Err(io::Error::other("Lake emitted no artifact mappings"));
        }
        fs::create_dir(&workspace.staged)?;
        let status = lake(workspace)
            .args(["cache", "stage", "--wfail"])
            .arg(mapping)
            .arg(&workspace.staged)
            .status()?;
        if status.success() {
            let receipt = Receipt {
                targets: workspace.targets.clone(),
                sha256: digests(&workspace.staged)?,
            };
            serde_json::to_writer(
                fs::File::create_new(workspace.staged.join(RECEIPT))?,
                &receipt,
            )?;
        }
        Ok(status)
    }

    // verus-boundary 337052d5bd126c3674bd420c35233da015ef8042d4c3252339cf34d9d915e8d4 Read the isolated Lake staging directory and hash the exact bytes of each regular staged file.
    fn digests(staged: &Path) -> io::Result<BTreeMap<String, String>> {
        let mut digests = BTreeMap::new();
        for entry in fs::read_dir(staged)? {
            let entry = entry?;
            if !entry.file_type()?.is_file() {
                return Err(io::Error::other("Lake staging contains a non-regular file"));
            }
            let name = entry
                .file_name()
                .into_string()
                .map_err(|_| io::Error::other("invalid Lake staging file name"))?;
            if name == RECEIPT {
                continue;
            }
            let mut hash = Sha256::new();
            io::copy(&mut fs::File::open(entry.path())?, &mut hash)?;
            digests.insert(name, format!("{:x}", hash.finalize()));
        }
        Ok(digests)
    }

    // verus-boundary 939a8d9e90b4351a9bf9cef05627819ea4eeb2c66c692a98c2bb325d1367d507 Decode the staging receipt and read the actual payload digest observations for the requested Lake targets.
    fn check_receipt(workspace: &Workspace<'_>) -> io::Result<bool> {
        let observed = digests(&workspace.staged)?;
        let file = fs::File::open(workspace.staged.join(RECEIPT))?;
        let receipt: Receipt = serde_json::from_reader(file)?;
        Ok(receipt.targets == workspace.targets && receipt.sha256 == observed)
    }

    // verus-boundary 4999f8259abadf88a8214e62806910d9f771b809253567644eead638633db3fe Read and compare Lake JSONL records with their order ignored, retaining the first line as the schema.
    fn same_outputs(replay: &Path, staged: &Path) -> io::Result<bool> {
        let observed = fs::read_to_string(replay)?;
        let expected = fs::read_to_string(staged)?;
        let mut observed = observed.lines();
        let mut expected = expected.lines();
        if observed.next() != expected.next() {
            return Ok(false);
        }
        let mut observed: Vec<_> = observed.collect();
        let mut expected: Vec<_> = expected.collect();
        observed.sort_unstable();
        expected.sort_unstable();
        Ok(!observed.is_empty() && observed == expected)
    }

    // verus-boundary 59dba5336aac5bcf0d21413c8f9068ae16785ef91d83503b7887988342ebdc4f Decode a UTF-8 Lake target into the module marker, name and explicit facet. Apply the verified allowlist and render Lake's package-qualified syntax.
    fn qualify(package: &str, selector: &OsString) -> Option<String> {
        let (target, facet) = selector.to_str()?.split_once(':')?;
        let module = target.starts_with('+');
        let name = target.strip_prefix('+').unwrap_or(target);
        if plain_name(name.as_bytes()) && native_facet(module, facet) {
            Some(format!("@{package}/{target}:{facet}"))
        } else {
            None
        }
    }

    // verus-boundary 82795680018ede0312dc7b788f3419fe9b43ff468ec9d7a8a7d78018897cc5ab Decode OS arguments, reserve the caller's scratch cache and forward the verified stage or restore result to the process exit code.
    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let [verb, package, scratch, staged, targets @ ..] = args else {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        };
        let Some(package) = package.to_str().filter(|p| plain_name(p.as_bytes())) else {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        };
        let Some(targets) = targets
            .iter()
            .map(|item| qualify(package, item))
            .collect::<Option<Vec<_>>>()
        else {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        };
        if targets.is_empty() || (verb != "stage" && verb != "restore") {
            eprintln!("{USAGE}");
            return ExitCode::from(2);
        }
        let paths = std::path::absolute(scratch).and_then(|cache| {
            let stage = std::path::absolute(staged)?;
            fs::create_dir(&cache)?;
            Ok((cache, stage))
        });
        let (scratch, staged) = match paths {
            Ok(paths) => paths,
            Err(error) => {
                eprintln!("artifact facets: {error}");
                return ExitCode::from(1);
            }
        };
        let mut workspace = Workspace {
            package,
            scratch,
            staged,
            targets,
        };
        ExitCode::from(if verb == "stage" {
            stage(&mut workspace)
        } else {
            restore(&mut workspace)
        })
    }

    #[cfg(test)]
    mod artifact_facet_tests {
        use super::*;
        use std::collections::VecDeque;

        struct Fake(VecDeque<(Step, u8)>);

        impl Process for Fake {
            fn step(&mut self, actual: Step) -> u8 {
                let (expected, code) = self.0.pop_front().expect("extra step");
                assert_eq!(actual, expected);
                code
            }
        }

        #[test]
        fn facet_targets_and_restore_arguments() {
            let package = "facet_fixture";
            let targets = [
                ("+Facet:o", "@facet_fixture/+Facet:o"),
                ("Facet:static", "@facet_fixture/Facet:static"),
                ("Facet:shared", "@facet_fixture/Facet:shared"),
                ("probe:exe", "@facet_fixture/probe:exe"),
            ];
            let mut qualified = Vec::new();
            for (selector, expected) in targets {
                let actual = qualify(package, &selector.into()).unwrap();
                assert_eq!(actual, expected);
                qualified.push(actual);
            }
            for selector in [
                "probe",
                "probe:olean",
                "--update:exe",
                "@other/probe:exe",
                "Facet/Other:o",
                "+Facet:shared",
                "Facet:shared:exe",
            ] {
                assert!(qualify(package, &selector.into()).is_none(), "{selector}");
            }
            let workspace = Workspace {
                package,
                scratch: "/private/test cache".into(),
                staged: "/private/test stage".into(),
                targets: qualified,
            };
            let command = lake_build(&workspace, true);
            assert_eq!(command.get_program(), "lake");
            let observed: Vec<_> = command.get_args().collect();
            assert_eq!(
                observed,
                [
                    "--no-cache",
                    "--no-build",
                    "build",
                    "--package",
                    package,
                    "-o",
                    "/private/test cache/outputs.jsonl",
                    "@facet_fixture/+Facet:o",
                    "@facet_fixture/Facet:static",
                    "@facet_fixture/Facet:shared",
                    "@facet_fixture/probe:exe",
                ]
            );
            assert_eq!(
                command.get_envs().collect::<Vec<_>>(),
                [
                    ("LAKE_ARTIFACT_CACHE".as_ref(), Some("true".as_ref())),
                    (
                        "LAKE_CACHE_DIR".as_ref(),
                        Some("/private/test cache".as_ref())
                    ),
                    ("LAKE_RESTORE_ARTIFACTS".as_ref(), Some("true".as_ref())),
                ]
            );
        }

        #[test]
        fn facet_steps_stop_at_first_failure() {
            let cases: &[(&[(Step, u8)], u8)] = &[
                (&[(Step::CheckTargets, 1)], 1),
                (&[(Step::CheckTargets, 0), (Step::Unstage, 1)], 1),
                (
                    &[
                        (Step::CheckTargets, 0),
                        (Step::Unstage, 0),
                        (Step::Replay, 3),
                    ],
                    3,
                ),
                (
                    &[
                        (Step::CheckTargets, 0),
                        (Step::Unstage, 0),
                        (Step::Replay, 0),
                        (Step::Compare, 3),
                    ],
                    3,
                ),
                (
                    &[
                        (Step::CheckTargets, 0),
                        (Step::Unstage, 0),
                        (Step::Replay, 0),
                        (Step::Compare, 0),
                    ],
                    0,
                ),
            ];
            for &(sequence, expected) in cases {
                let mut fake = Fake(sequence.iter().copied().collect());
                assert_eq!(restore(&mut fake), expected);
                assert!(fake.0.is_empty());
            }
            let mut fake = Fake([(Step::Build, 1)].into());
            assert_eq!(stage(&mut fake), 1);
            assert!(fake.0.is_empty());
            let mut fake = Fake([(Step::Build, 0), (Step::Stage, 0)].into());
            assert_eq!(stage(&mut fake), 0);
            assert!(fake.0.is_empty());
            assert_eq!(exit_code(Step::Replay, Some(3)), 3);
            assert_eq!(exit_code(Step::Unstage, Some(3)), 1);
            assert_eq!(exit_code(Step::Replay, None), 1);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::run;
