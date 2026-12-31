//! Compiler operations from run.mjs:874–880,944–957,1179–1192 at
//! the-omega-institute/trureturing@22368a348c494f2659568ee1ad264788e1609cbf.
//! Copyright 2026 The Omega Institute. Apache-2.0.
//! The two profiles now use the same installed publisher. That program still
//! owns the Release, digest checks and final job summary.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) enum Action {
    Stage,
    Promote,
}

#[cfg(verus_keep_ghost)]
verus! {
enum Call {
    Authorize(bool, Result<(), i32>),
    Stage(Seq<char>, Seq<char>, Seq<char>, Seq<char>, Result<(), i32>),
    Rename(Seq<char>, Seq<char>, Result<(), i32>),
    Promote(Seq<char>, Seq<char>, Seq<char>, usize, Result<Vec<u8>, i32>),
    Report(Seq<char>, Seq<char>, Seq<char>, Seq<u8>, Result<(), i32>),
}

trait Publisher {
    spec fn calls(&self) -> Seq<Call>;
    fn authorize(&mut self, report: bool) -> (r: Result<(), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Authorize(report, r));
    fn stage(&mut self, cmd: &str, plan: &str, partial: &str, cache: &str) -> (r: Result<(), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Stage(cmd@, plan@, partial@, cache@, r));
    fn rename(&mut self, from: &str, to: &str) -> (r: Result<(), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Rename(from@, to@, r));
    fn promote(&mut self, cmd: &str, kind: &str, version: &str, limit: usize) -> (r: Result<Vec<u8>, i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Promote(cmd@, kind@, version@, limit, r));
    fn report(&mut self, cmd: &str, operation: &str, status: &str, bytes: &[u8]) -> (r: Result<(), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Report(cmd@, operation@, status@, bytes@, r));
}

spec fn staged(log: Seq<Call>, start: int, out: Result<(), i32>) -> bool {
    let n = log.len() - start;
    n >= 1 && match log[start] {
        Call::Authorize(false, Err(e)) => n == 1 && out == Err(e),
        Call::Authorize(false, Ok(())) => n >= 2 && match log[start + 1] {
            Call::Stage(cmd, plan, partial, cache, r) =>
                cmd == "stage-module-index"@ && plan == "module-plan.json"@
                && partial == "module-index.json.partial"@ && cache == "1"@
                && match r {
                    Err(e) => n == 2 && out == Err(e),
                    Ok(()) => n == 3 && log[start + 2] == Call::Rename(partial, "module-index.json"@, out),
                },
            _ => false,
        },
        _ => false,
    }
}

spec fn promoted(log: Seq<Call>, start: int, version: &str, out: Result<(), i32>) -> bool {
    let n = log.len() - start;
    n >= 1 && match log[start] {
        Call::Promote(cmd, kind, tag, limit, r) =>
            cmd == "promote-module-index"@ && kind == "compiler"@
            && tag == version@ && limit == 1048576
            && match r {
                Err(e) => n == 1 && out == Err(e),
                Ok(data) => n == 2 && log[start + 1] == Call::Report(
                    "module-result"@, "module-promote"@, "0"@, data@, out),
            },
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Publisher {
    fn authorize(&mut self, report: bool) -> Result<(), i32>;
    fn stage(&mut self, cmd: &str, plan: &str, partial: &str, cache: &str) -> Result<(), i32>;
    fn rename(&mut self, from: &str, to: &str) -> Result<(), i32>;
    fn promote(
        &mut self,
        cmd: &str,
        kind: &str,
        version: &str,
        limit: usize,
    ) -> Result<Vec<u8>, i32>;
    fn report(&mut self, cmd: &str, operation: &str, status: &str, bytes: &[u8])
    -> Result<(), i32>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    match action {
        Action::Stage => if kind@ == ""@ || kind@ == "compiler"@ {
            staged(final(io).calls(), old(io).calls().len() as int, out)
        } else { final(io).calls() == old(io).calls() && out == Err::<(), i32>(1) },
        Action::Promote => if kind@ == "compiler"@ && version@ != ""@ {
            promoted(final(io).calls(), old(io).calls().len() as int, version, out)
        } else { final(io).calls() == old(io).calls() && out == Err::<(), i32>(1) },
    },
))]
fn run<P: Publisher>(io: &mut P, action: Action, kind: &str, version: &str) -> Result<(), i32> {
    match action {
        Action::Stage => {
            if kind != "" && kind != "compiler" {
                return Err(1);
            }
            io.authorize(false)?;
            let partial = "module-index.json.partial";
            io.stage("stage-module-index", "module-plan.json", partial, "1")?;
            io.rename(partial, "module-index.json")
        }
        Action::Promote => {
            if kind != "compiler" || version == "" {
                return Err(1);
            }
            let bytes = io.promote("promote-module-index", kind, version, 1024 * 1024)?;
            io.report("module-result", "module-promote", "0", bytes.as_slice())
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use std::{
        env, fs,
        io::Write,
        path::PathBuf,
        process::{Command, ExitCode, ExitStatus, Stdio},
    };

    struct Installed {
        exe: PathBuf,
        temp: Option<PathBuf>,
    }

    // verus-boundary 7cc1a4add4e5874796cf6ba39221231d6014468cdcd2986bcbe9e8b380690d65 Print an OS or publisher error on stderr with the CLI failure status.
    fn failed(error: impl std::fmt::Display) -> i32 {
        eprintln!("{error}");
        1
    }

    // verus-boundary da9962abe520720e31515ae86f8631008a3bd2da48baa577355b51d375601ee1 Decode the OS exit status and map a signal to an unsuccessful action.
    fn status(exit: ExitStatus) -> Result<(), i32> {
        if exit.success() {
            Ok(())
        } else {
            Err(exit.code().unwrap_or(1))
        }
    }

    impl Publisher for Installed {
        // verus-boundary 3a9b0fd6f0608e31cf3d3024886b411bbc59fac18af5d97ace628c1e695b95cc Read the protected publisher environment through the existing check_writer adapter.
        fn authorize(&mut self, report: bool) -> Result<(), i32> {
            crate::module_publication::runtime::check_publisher(report).map_err(failed)
        }

        // verus-boundary 532ccbeeba68f3a22efe7d2a6363777a2894d8e6c43946dcf5fab18a9d4255c3 Stream stdout to the runner file, join the process and drop its file handle before returning.
        fn stage(&mut self, cmd: &str, plan: &str, partial: &str, cache: &str) -> Result<(), i32> {
            let temp = self
                .temp
                .as_ref()
                .ok_or_else(|| failed("missing RUNNER_TEMP"))?;
            let output = fs::File::create(temp.join(partial)).map_err(failed)?;
            let exit = Command::new(&self.exe)
                .arg(cmd)
                .arg(temp.join(plan))
                .env("LEAN_MODULE_ACTIONS_CACHE", cache)
                .stdin(Stdio::null())
                .stdout(output)
                .status()
                .map_err(failed)?;
            status(exit)
        }

        // verus-boundary 0914bf0ef930b3d9234e7304bebfa4a72d190eb754c5ce5d6b74130373f90408 Return the filesystem result of renaming the supplied paths in the runner directory.
        fn rename(&mut self, from: &str, to: &str) -> Result<(), i32> {
            let temp = self
                .temp
                .as_ref()
                .ok_or_else(|| failed("missing RUNNER_TEMP"))?;
            fs::rename(temp.join(from), temp.join(to)).map_err(failed)
        }

        // verus-boundary 58c42456b3c44c3fa63fdf3c39ee56192d5d414544993dcd9fd87d15fae290cf Invoke the installed executable with inherited stdin and stderr and the supplied stdout limit.
        fn promote(
            &mut self,
            cmd: &str,
            kind: &str,
            version: &str,
            limit: usize,
        ) -> Result<Vec<u8>, i32> {
            crate::plan_action::runtime::capture_stdout(
                Command::new(&self.exe)
                    .args([cmd, kind, version])
                    .stdin(Stdio::inherit()),
                limit,
            )
        }

        // verus-boundary a65c066cd5797bc72c162f6b4c6f71bf31a82f6f3e903d543e6215029707f262 Write the supplied bytes to child stdin, close the pipe and wait for the child even on a write error.
        fn report(
            &mut self,
            cmd: &str,
            operation: &str,
            code: &str,
            bytes: &[u8],
        ) -> Result<(), i32> {
            let mut child = Command::new(&self.exe)
                .args([cmd, operation, code])
                .stdin(Stdio::piped())
                .spawn()
                .map_err(failed)?;
            let written = child.stdin.take().unwrap().write_all(bytes);
            let exit = child.wait().map_err(failed)?;
            written.map_err(failed)?;
            status(exit)
        }
    }

    // verus-boundary 69d2f314648f64452169a364c60f3c493abe3548b937242ce065df981c6c9e66 Resolve the executable and environment, pass the operation to run and return its process code.
    pub(crate) fn job(action: Action) -> ExitCode {
        use crate::module_publication::runtime::input;
        let invoke = || {
            let mut io = Installed {
                exe: env::current_exe().map_err(failed)?,
                temp: env::var_os("RUNNER_TEMP").map(PathBuf::from),
            };
            let kind = input("INPUT_KIND").map_err(failed)?;
            let version = input("INPUT_VERSION").map_err(failed)?;
            run(&mut io, action, &kind, &version)
        };
        match invoke() {
            Ok(()) => ExitCode::SUCCESS,
            Err(code) => ExitCode::from(u8::try_from(code).unwrap_or(1)),
        }
    }
}

// test-generation.mjs:954–975,1102–1143. The process boundary records the
// actual arguments and bytes. The original result parser has its own CLI test.
#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
mod tests {
    use super::*;

    #[derive(Default)]
    struct Mock {
        fail: Option<&'static str>,
        calls: Vec<&'static str>,
        output: Vec<u8>,
    }

    impl Mock {
        fn step(&mut self, name: &'static str) -> Result<(), i32> {
            self.calls.push(name);
            if self.fail == Some(name) {
                Err(17)
            } else {
                Ok(())
            }
        }
    }

    impl Publisher for Mock {
        fn authorize(&mut self, report: bool) -> Result<(), i32> {
            assert!(!report);
            self.step("authorize")
        }
        fn stage(&mut self, cmd: &str, plan: &str, partial: &str, cache: &str) -> Result<(), i32> {
            assert_eq!(
                (cmd, plan, partial, cache),
                (
                    "stage-module-index",
                    "module-plan.json",
                    "module-index.json.partial",
                    "1"
                )
            );
            self.step("stage")
        }
        fn rename(&mut self, from: &str, to: &str) -> Result<(), i32> {
            assert_eq!(
                (from, to),
                ("module-index.json.partial", "module-index.json")
            );
            self.step("rename")
        }
        fn promote(
            &mut self,
            cmd: &str,
            kind: &str,
            version: &str,
            limit: usize,
        ) -> Result<Vec<u8>, i32> {
            assert_eq!(
                (cmd, kind, version, limit),
                ("promote-module-index", "compiler", "v", 1048576)
            );
            self.step("promote")?;
            Ok(self.output.clone())
        }
        fn report(&mut self, cmd: &str, op: &str, code: &str, bytes: &[u8]) -> Result<(), i32> {
            assert_eq!((cmd, op, code), ("module-result", "module-promote", "0"));
            assert_eq!(bytes, self.output.as_slice());
            self.step("result")
        }
    }

    #[test]
    fn stage_only_renames_after_success() {
        let steps = ["authorize", "stage", "rename"];
        for (i, &step) in steps.iter().enumerate() {
            let mut io = Mock {
                fail: Some(step),
                ..Mock::default()
            };
            assert_eq!(run(&mut io, Action::Stage, "compiler", ""), Err(17));
            assert_eq!(io.calls, steps[..=i]);
        }
        for kind in ["compiler", ""] {
            let mut io = Mock::default();
            assert_eq!(run(&mut io, Action::Stage, kind, ""), Ok(()));
            assert_eq!(io.calls, steps);
        }
    }

    #[test]
    fn promotion_forwards_successful_stdout_exactly_once() {
        for status in ["published", "superseded"] {
            for fail in [None, Some("promote"), Some("result")] {
                let mut io = Mock {
                    fail,
                    output: format!(
                        "first line\n {{ \"version\": \"v\", \"status\": \"{status}\" }}\r\n"
                    )
                    .into_bytes(),
                    ..Mock::default()
                };
                let result = run(&mut io, Action::Promote, "compiler", "v");
                assert_eq!(result, if fail.is_some() { Err(17) } else { Ok(()) });
                if fail == Some("promote") {
                    assert_eq!(io.calls, ["promote"]);
                } else {
                    assert_eq!(io.calls, ["promote", "result"]);
                }
            }
        }
    }

    #[test]
    fn invalid_kind_or_missing_version_never_reaches_the_publisher() {
        let mut io = Mock::default();
        for (action, kind, version) in [
            (Action::Stage, "report", ""),
            (Action::Stage, "invalid", ""),
            (Action::Promote, "report", "v"),
            (Action::Promote, "", "v"),
            (Action::Promote, "compiler", ""),
        ] {
            assert_eq!(run(&mut io, action, kind, version), Err(1));
        }
        assert!(io.calls.is_empty());
    }
}
