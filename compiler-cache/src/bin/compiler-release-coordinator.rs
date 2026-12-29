//! Apache-2.0. Port of .github/scripts/compiler-release-coordinator.py at
//! 22368a348c494f2659568ee1ad264788e1609cbf. The reader, scheduler and verifier
//! come from the same installed compiler-cache package as this executable.
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (plan && directory == prepare && pending != prepare)
))]
fn valid_inputs(plan: bool, prepare: bool, directory: bool, pending: bool) -> bool {
    plan && if prepare {
        directory && !pending
    } else {
        pending && !directory
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (n > 0)))]
fn positive(n: u64) -> bool {
    n >= 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!resume || pending)
))]
fn reader_options(pending: bool, resume: bool) -> bool {
    !resume || pending
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde_json::Value;
    use std::env;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitCode, Stdio};

    pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Debug)]
    pub struct Options {
        pub plan: PathBuf,
        pub prepare_only: bool,
        pub matrix: bool,
        pub directory: Option<PathBuf>,
        pub pending: Option<PathBuf>,
        pub max_active: Option<u64>,
        pub units_per_batch: u64,
        pub shards_per_batch: u64,
    }

    pub fn parse(args: impl IntoIterator<Item = impl AsRef<str>>) -> Result<Options> {
        let mut args = args.into_iter();
        let (mut plan, mut directory, mut pending) = (None, None, None);
        let (mut prepare_only, mut matrix) = (false, false);
        let (mut max_active, mut units_per_batch, mut shards_per_batch) = (None, 3, 1);
        while let Some(arg) = args.next() {
            let raw = arg.as_ref();
            match raw {
                "--prepare-only" => {
                    prepare_only = true;
                    continue;
                }
                "--matrix" => {
                    matrix = true;
                    continue;
                }
                _ => {}
            }
            let separate;
            let (flag, value) = if let Some(pair) = raw.split_once('=') {
                pair
            } else {
                separate = args
                    .next()
                    .ok_or_else(|| format!("missing value for {raw}"))?;
                let next = separate.as_ref();
                if next.starts_with("--") {
                    return Err(format!("missing value for {raw}").into());
                }
                (raw, next)
            };
            match flag {
                "--plan" => plan = Some(PathBuf::from(value)),
                "--directory" => directory = Some(PathBuf::from(value)),
                "--pending" => pending = Some(PathBuf::from(value)),
                "--max-active" | "--units-per-batch" | "--shards-per-batch" => {
                    let n = value.trim().parse::<u64>()?;
                    if !positive(n) {
                        return Err("expected a positive integer".into());
                    }
                    match flag {
                        "--max-active" => max_active = Some(n),
                        "--units-per-batch" => units_per_batch = n,
                        _ => shards_per_batch = n,
                    }
                }
                _ => return Err(format!("unrecognized argument {flag}").into()),
            }
        }
        if !valid_inputs(
            plan.is_some(),
            prepare_only,
            directory.is_some(),
            pending.is_some(),
        ) {
            return Err(if plan.is_none() {
                "expected --plan"
            } else if prepare_only {
                "--prepare-only requires --directory"
            } else {
                "dispatch requires --pending"
            }
            .into());
        }
        Ok(Options {
            plan: plan.unwrap(),
            prepare_only,
            matrix,
            directory,
            pending,
            max_active,
            units_per_batch,
            shards_per_batch,
        })
    }

    pub fn cache(
        operation: &str,
        plan: &Path,
        output: &Path,
        resume: Option<&Path>,
        run: impl FnOnce(&str, &Path, &[&str]) -> Result<Vec<u8>>,
    ) -> Result<()> {
        if !reader_options(operation == "compiler-pending-shards", resume.is_some()) {
            return Err("unexpected compiler reader options".into());
        }
        if let Some(resume) = resume {
            let pair: Value = serde_json::from_slice(&run(operation, plan, &["--resume"])?)?;
            let pending = pair.get("pending").ok_or("missing pending")?;
            let resumed = pair.get("resume_plan").ok_or("missing resume_plan")?;
            fs::write(resume, serde_json::to_vec(resumed)?)?;
            fs::write(output, serde_json::to_vec(pending)?)?;
        } else {
            fs::write(output, run(operation, plan, &[])?)?;
        }
        Ok(())
    }

    fn publication() -> Result<Command> {
        Ok(Command::new(
            env::current_exe()?.with_file_name("trureturing-compiler-publication"),
        ))
    }
    fn reader(operation: &str, plan: &Path, flags: &[&str]) -> Result<Vec<u8>> {
        let result = publication()?
            .arg(operation)
            .arg(plan)
            .args(flags)
            .stderr(Stdio::inherit())
            .output()?;
        if !result.status.success() {
            return Err(format!("{operation} failed: {}", result.status).into());
        }
        Ok(result.stdout)
    }

    fn execute(opts: Options) -> Result<()> {
        if let Some(directory) = &opts.directory {
            fs::create_dir_all(directory)?;
            return cache(
                "compiler-pending-shards",
                &opts.plan,
                &directory.join("pending.json"),
                Some(&directory.join("module-plan.json")),
                reader,
            );
        }
        Err("dispatch requires the coordinator transport".into())
    }

    pub fn entry() -> ExitCode {
        let opts = match parse(env::args().skip(1)) {
            Ok(args) => args,
            Err(e) => {
                eprintln!("compiler-release-coordinator: {e}");
                return ExitCode::from(2);
            }
        };
        match execute(opts) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("compiler-release-coordinator: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::entry()
}
