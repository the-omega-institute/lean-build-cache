//! Compiler branch of run.mjs:844–942. Copyright 2026 The Omega Institute.
//! Apache-2.0. Translated from the-omega-institute/trureturing at
//! 22368a348c494f2659568ee1ad264788e1609cbf.
//! The worker invokes its own fixed publication binary in the original order.
//! JSON, process status and filesystem operations are runtime observations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Ghost observations record the returned values of the I/O calls. No call
// is assumed to succeed. Parsing precedes persistence and field access follows it.
#[cfg(verus_keep_ghost)]
verus! {
pub enum Call<S> {
    Which(Result<String, i32>),
    Request(Result<(Vec<String>, bool), i32>),
    Replay(Result<Vec<u8>, i32>),
    Parse(Result<S, i32>),
    Write(Result<(), i32>),
    Rename(Result<(), i32>),
    Counts(S, Result<(usize, usize), i32>),
    Checkout(Result<(), i32>),
}

pub open spec fn action<S>(log: Seq<Call<S>>, start: int, kind: &str, out: Result<Option<(usize, usize)>, i32>) -> bool {
    let n = log.len() - start;
    if kind@ != ""@ && kind@ != "compiler"@ {
        n == 0 && out == Err::<Option<(usize, usize)>, i32>(1)
    } else {
        n >= 1 && match log[start] {
            Call::Which(Err(code)) => n == 1 && out == Err(code),
            Call::Which(Ok(path)) => {
                let bytes = vstd::utf8::encode_utf8(path@);
                if bytes.len() == 0 || bytes[0] != 47 {
                    n == 1 && out == Err(1i32)
                } else {
                    n >= 2 && match log[start+1] {
                        Call::Request(Err(code)) => n == 2 && out == Err(code),
                        Call::Request(Ok((args, checkout))) => {
                            if args@.len() == 0 || args@[0]@ != "plan"@ {
                                n == 2 && out == Err(1i32)
                            } else {
                                after_request(log, start+2, checkout, out)
                            }
                        },
                        _ => false,
                    }
                }
            },
            _ => false,
        }
    }
}

pub open spec fn after_request<S>(log: Seq<Call<S>>, start: int, checkout: bool, out: Result<Option<(usize, usize)>, i32>) -> bool {
    let n = log.len() - start;
    n >= 1 && match log[start] {
        Call::Replay(Err(3)) => if !checkout { n == 1 && out == Err(1i32) } else { n == 2 && match log[start+1] {
            Call::Checkout(r) => checkout && out == match r { Ok(()) => Ok(None), Err(e) => Err(e) },
            _ => false,
        }},
        Call::Replay(Err(code)) => n == 1 && out == Err(code),
        Call::Replay(Ok(data)) => if data@.len() > 134217728 { n == 1 && out == Err(1i32) }
            else { n >= 2 && match log[start+1] {
                Call::Parse(Err(code)) => n == 2 && out == Err(code),
                Call::Parse(Ok(saved)) => n >= 3 && match log[start+2] {
                    Call::Write(Err(code)) => n == 3 && out == Err(code),
                    Call::Write(Ok(())) => n >= 4 && match log[start+3] {
                        Call::Rename(Err(code)) => n == 4 && out == Err(code),
                        Call::Rename(Ok(())) => n == 5 && match log[start+4] {
                            Call::Counts(parsed, r) => parsed == saved && out == match r {
                                Ok(counts) => Ok(Some(counts)), Err(e) => Err(e),
                            },
                            _ => false,
                        },
                        _ => false,
                    },
                    _ => false,
                },
                _ => false,
            }},
        _ => false,
    }
}
}

// The original action delegates command I/O, parsing and persistence.
#[cfg(verus_keep_ghost)]
verus! {
pub trait PlanPublisher {
    type Saved;
    spec fn calls(&self) -> Seq<Call<Self::Saved>>;
    fn which(&mut self, profile: &str) -> (r: Result<String, i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Which(r));
    fn module_request(&mut self, tool: &str, operation: &str) -> (r: Result<(Vec<String>, bool), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Request(r));
    fn replay_compiler_plan(&mut self, tool: &str, kind: &str, max_buffer: usize) -> (r: Result<Vec<u8>, i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Replay(r));
    fn parse(&mut self, bytes: &[u8]) -> (r: Result<Self::Saved, i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Parse(r));
    fn counts(&mut self, saved: Self::Saved) -> (r: Result<(usize, usize), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Counts(saved, r));
    fn write_file(&mut self, name: &str, data: &[u8]) -> (r: Result<(), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Write(r));
    fn rename(&mut self, from: &str, to: &str) -> (r: Result<(), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Rename(r));
    fn plan_compiler_checkout(&mut self, tool: &str, kind: &str, actions_cache: &str) -> (r: Result<(), i32>)
        ensures final(self).calls() == old(self).calls().push(Call::Checkout(r));
}
}

#[cfg(not(verus_keep_ghost))]
pub trait PlanPublisher {
    type Saved;
    fn which(&mut self, profile: &str) -> Result<String, i32>;
    fn module_request(&mut self, tool: &str, operation: &str) -> Result<(Vec<String>, bool), i32>;
    fn replay_compiler_plan(
        &mut self,
        tool: &str,
        kind: &str,
        max_buffer: usize,
    ) -> Result<Vec<u8>, i32>;
    fn parse(&mut self, bytes: &[u8]) -> Result<Self::Saved, i32>;
    fn counts(&mut self, saved: Self::Saved) -> Result<(usize, usize), i32>;
    fn write_file(&mut self, name: &str, data: &[u8]) -> Result<(), i32>;
    fn rename(&mut self, from: &str, to: &str) -> Result<(), i32>;
    fn plan_compiler_checkout(
        &mut self,
        tool: &str,
        kind: &str,
        actions_cache: &str,
    ) -> Result<(), i32>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == match resolved {
        Err(code) => Err::<String, i32>(code),
        Ok(path) => if vstd::utf8::encode_utf8(path@).len() > 0 && vstd::utf8::encode_utf8(path@)[0] == 47 { Ok(path) } else { Err(1i32) },
    },
))]
fn plan_publisher(resolved: Result<String, i32>) -> Result<String, i32> {
    let path = resolved?;
    if path.as_str().as_bytes().len() == 0 || path.as_str().as_bytes()[0] != b'/' {
        return Err(1);
    }
    Ok(path)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == match output {
        Err(3) => Ok(None),
        Err(code) => Err(code),
        Ok(data) => if data@.len() > 134217728 { Err(1i32) } else { Ok(Some(data)) },
    },
))]
fn replay_compiler_plan(output: Result<Vec<u8>, i32>) -> Result<Option<Vec<u8>>, i32> {
    match output {
        Err(3) => Ok(None),
        Err(code) => Err(code),
        Ok(data) if data.len() > 128 * 1024 * 1024 => Err(1),
        Ok(data) => Ok(Some(data)),
    }
}

// Keep the original bytes, including whitespace and JSON field order.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires data@.len() <= 134217728,
    ensures
        0 < out@.len() <= data@.len() + 1,
        out@.last() == 10,
        out@.drop_last() == data@.take(out@.len() - 1),
        out@.len() > 1 ==> out@[out@.len()-2] != 10 && out@[out@.len()-2] != 13,
        forall|i:int| out@.len() - 1 <= i < data@.len() ==>
            #[trigger] data@[i] == 10 || data@[i] == 13,
))]
fn single_lf(data: Vec<u8>) -> Vec<u8> {
    let mut bytes = data;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@.len() <= data@.len() <= 134217728,
            bytes@ == data@.take(bytes@.len() as int),
            forall|i:int| bytes@.len() <= i < data@.len() ==>
                #[trigger] data@[i] == 10 || data@[i] == 13,
        decreases bytes@.len(),
    ))]
    while bytes.len() > 0 && (bytes[bytes.len() - 1] == 10 || bytes[bytes.len() - 1] == 13) {
        bytes.pop();
        #[cfg(verus_keep_ghost)]
        proof! { vstd::assert_seqs_equal!(bytes@, data@.take(bytes@.len() as int)); }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(bytes@.len() == 0 || (bytes@.last() != 10 && bytes@.last() != 13)); }
    bytes.push(10);
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(bytes@.drop_last(), data@.take(bytes@.len() - 1)); }
    bytes
}

/// A replay returns the logged counts. A successful cold plan returns None.
/// Only replay-compiler-plan has a nonfatal exit status of three.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        action(final(io).calls(), old(io).calls().len() as int, kind, result),
        kind@ != ""@ && kind@ != "compiler"@ ==> result == Err::<Option<(usize, usize)>, i32>(1),
        result.is_ok() ==> kind@ == ""@ || kind@ == "compiler"@,
))]
fn run_module_cache<P: PlanPublisher>(
    io: &mut P,
    kind: &str,
) -> Result<Option<(usize, usize)>, i32> {
    if kind != "" && kind != "compiler" {
        return Err(1);
    }
    let tool = plan_publisher(io.which("module-plan"))?;
    let (args, checkout) = io.module_request(tool.as_str(), "module-plan")?;
    if args.len() == 0 || args[0].as_str() != "plan" {
        return Err(1);
    }
    let output = io.replay_compiler_plan(tool.as_str(), "compiler", 128 * 1024 * 1024);
    if let Some(data) = replay_compiler_plan(output)? {
        let parsed = io.parse(data.as_slice())?;
        let saved = single_lf(data);
        io.write_file("module-plan.json.partial", saved.as_slice())?;
        io.rename("module-plan.json.partial", "module-plan.json")?;
        return Ok(Some(io.counts(parsed)?));
    }
    if checkout {
        io.plan_compiler_checkout(tool.as_str(), "compiler", "1")?;
    } else {
        // The old Python fallback requires the original workspace and is unavailable here.
        return Err(1);
    }
    Ok(None)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use serde_json::Value;
    use std::{
        env, fs,
        io::Read,
        path::PathBuf,
        process::{Command, ExitCode, Stdio},
    };

    struct Publisher(PathBuf);

    // verus-boundary 9355a9658585b1ceb754dc3d806975f374014d28634c3a0c2b06785ce08e1cb8 Forward a process, filesystem or JSON diagnostic to stderr and return the action failure code.
    fn failed(error: impl std::fmt::Display) -> i32 {
        eprintln!("module-plan: {error}");
        1
    }

    // verus-boundary 9dc6b1e1ef3a6dc6804287cb1e9cc2be47bf13ec26ed94e3555aba41b425699e Use a closed stdin for planning and dispatch and forward the command to the shared pipe reader.
    pub(crate) fn capture(command: &mut Command, limit: usize) -> Result<Vec<u8>, i32> {
        capture_stdout(command.stdin(Stdio::null()), limit)
    }

    // execFileSync captures stdout only. Always close the pipe and join the child
    // before accepting any bytes or considering the replay-miss exit status.
    // verus-boundary ade94679be8ab32ceebbd69dddcc54e966efc8aa013db86db81c87f177863e01 Bound the child stdout pipe, reap the process and return its bytes or the observed exit or I/O error.
    pub(crate) fn capture_stdout(command: &mut Command, limit: usize) -> Result<Vec<u8>, i32> {
        let mut process = command
            .stdout(Stdio::piped())
            .spawn()
            .map_err(failed)?;
        let mut bytes = Vec::new();
        let read = process
            .stdout
            .take()
            .unwrap()
            .take(limit as u64 + 1)
            .read_to_end(&mut bytes);
        if read.is_err() || bytes.len() > limit {
            let _ = process.kill();
        }
        let status = process.wait().map_err(failed)?;
        read.map_err(failed)?;
        if bytes.len() > limit {
            return Err(failed("command output exceeds buffer"));
        }
        if !status.success() {
            return Err(status.code().unwrap_or(1));
        }
        Ok(bytes)
    }

    impl PlanPublisher for Publisher {
        type Saved = Value;

        // verus-boundary 2b2854e49313e014863b76d6630342c6bcf643cffa5a35d594f20d3e685928d8 Return the current executable's OS path as UTF-8 for the verified absolute-path check.
        fn which(&mut self, _: &str) -> Result<String, i32> {
            env::current_exe()
                .map_err(failed)?
                .into_os_string()
                .into_string()
                .map_err(|_| failed("invalid publication binary path"))
        }

        // verus-boundary 5c4bd9d6dcb4ab1414d1d1858ea80ae30f81176d9da0c5adc8f9ad012f8610a1 Invoke the pinned module-request process and decode its args and checkout fields for run_module_cache.
        fn module_request(
            &mut self,
            tool: &str,
            operation: &str,
        ) -> Result<(Vec<String>, bool), i32> {
            let bytes = capture(
                Command::new(tool).args(["module-request", operation]),
                1024 * 1024,
            )?;
            let mut planned: Value = serde_json::from_slice(&bytes).map_err(failed)?;
            let args = serde_json::from_value(planned["args"].take()).map_err(failed)?;
            Ok((args, planned["checkout"] == true))
        }

        // verus-boundary 4fbeac102bcf04a2bbe9e925cacb91c7e0c94e873cb747a830123baef7e6aa9f Capture the pinned replay command's stdout and status with the supplied maximum buffer.
        fn replay_compiler_plan(
            &mut self,
            tool: &str,
            kind: &str,
            max_buffer: usize,
        ) -> Result<Vec<u8>, i32> {
            capture(
                Command::new(tool)
                    .arg("replay-compiler-plan")
                    .env("INPUT_KIND", kind),
                max_buffer,
            )
        }

        // verus-boundary b32e31db41aedf5bbc064085fec33024bbbb6b2fd3f1b238b594b9a240e7b4ea Deserialize the observed bytes through serde_json before any plan file operation.
        fn parse(&mut self, bytes: &[u8]) -> Result<Self::Saved, i32> {
            serde_json::from_slice(bytes).map_err(failed)
        }

        // verus-boundary b273890210cffd974ce846e8780f6ffe5b62f114580ec43502c608114e415442 Decode the persisted JSON object and array lengths for the action output.
        fn counts(&mut self, saved: Self::Saved) -> Result<(usize, usize), i32> {
            let shards = saved["shards"]
                .as_object()
                .ok_or_else(|| failed("invalid saved shards"))?;
            let lanes = saved["lanes"]
                .as_array()
                .ok_or_else(|| failed("invalid saved lanes"))?;
            Ok((shards.len(), lanes.len()))
        }

        // verus-boundary 4b7ec2effc00cc9d3460c5bfec8b8897f11891c6489a5236db2adef977e02ab8 Write the supplied bytes to the runner temporary file selected by run_module_cache.
        fn write_file(&mut self, name: &str, data: &[u8]) -> Result<(), i32> {
            fs::write(self.0.join(name), data).map_err(failed)
        }

        // verus-boundary 0d1be8d9559d75562306bcd7ea5b34dd781631fdbd143307077dbc7a8cf4d5cb Atomically rename the temporary plan in the runner directory and forward the OS result.
        fn rename(&mut self, from: &str, to: &str) -> Result<(), i32> {
            fs::rename(self.0.join(from), self.0.join(to)).map_err(failed)
        }

        // verus-boundary 42e61cfd933a6d5ac12aefe99c62707f0f9d42ba9a9d35897a2be156e2ba32d5 Run the pinned checkout command with the supplied environment and forward its exit status.
        fn plan_compiler_checkout(
            &mut self,
            tool: &str,
            kind: &str,
            actions_cache: &str,
        ) -> Result<(), i32> {
            let status = Command::new(tool)
                .arg("plan-compiler-checkout")
                .env("INPUT_KIND", kind)
                .env("LEAN_MODULE_ACTIONS_CACHE", actions_cache)
                .status()
                .map_err(failed)?;
            if status.success() {
                Ok(())
            } else {
                Err(status.code().unwrap_or(1))
            }
        }
    }

    // verus-boundary f6da605ef207c94d9b7e2ac691df9f07f6bc5ae15ba18ad29c67050d0eaf619d Adapt runner environment strings and print the verified run_module_cache return value as action output or exit code.
    pub(crate) fn job() -> ExitCode {
        let Some(temp) = env::var_os("RUNNER_TEMP") else {
            eprintln!("module-plan: missing runner temp");
            return ExitCode::FAILURE;
        };
        let kind = env::var("INPUT_KIND").unwrap_or_default();
        match run_module_cache(&mut Publisher(temp.into()), &kind) {
            Ok(Some((shards, lanes))) => {
                println!("{{\"shards\":{shards},\"lanes\":{lanes}}}");
                ExitCode::SUCCESS
            }
            Ok(None) => ExitCode::SUCCESS,
            Err(code) => {
                eprintln!("module-plan: compiler planning failed or native checkout unavailable");
                ExitCode::from(u8::try_from(code).unwrap_or(1))
            }
        }
    }
}

#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
mod tests {
    use super::*;
    // Copyright 2026 The Omega Institute. Apache-2.0.
    // Compiler-only cases from test-generation.mjs:944–1012,1032–1069 at
    // 22368a348c494f2659568ee1ad264788e1609cbf. Mock command and filesystem observations.
    // See also compiler-cache/tests/publication.rs:34–132 and staged_compiler.rs:3563–3606,
    // 5542–5608 at 0932320c4d359c3a8f4b163cf10eb75c6f08add1.
    const TOOL: &str = "/workspace/bin/plan-reader";
    const PLAN: &str = "module-plan.json";
    const PARTIAL: &str = "module-plan.json.partial";
    const ACTIVE: &[u8] = b"{\"lanes\":[[\"a\"]], \"shards\":{\"a\":{}}} ";
    const SAVED: &[u8] = b"{\"shards\":{},\"lanes\":[]}";
    #[derive(Default)]
    struct Mock {
        case: &'static str,
        calls: Vec<&'static str>,
        partial: Option<Vec<u8>>,
        plan: Option<Vec<u8>>,
    }

    impl PlanPublisher for Mock {
        type Saved = serde_json::Value;
        fn which(&mut self, profile: &str) -> Result<String, i32> {
            self.calls.push("which");
            assert_eq!(profile, "module-plan");
            match self.case {
                "lookup-error" => Err(3),
                "relative" => Ok("plan-reader".into()),
                _ => Ok(TOOL.into()),
            }
        }

        fn module_request(
            &mut self,
            tool: &str,
            operation: &str,
        ) -> Result<(Vec<String>, bool), i32> {
            self.calls.push("request");
            assert_eq!((tool, operation), (TOOL, "module-plan"));
            if self.case == "denied" {
                return Err(3);
            }
            if self.case == "empty" {
                return Ok((vec![], true));
            }
            let mut args = [
                "plan",
                "--kind",
                "compiler",
                "--capacity",
                "33554432",
                "--output",
                PLAN,
                "--prepare-release",
                "--compiler-dag",
                "--legacy-checkpoints",
                "--workers",
                "500",
            ]
            .map(str::to_string);
            if self.case == "wrong-command" {
                args[0] = "finish".into();
            }
            Ok((args.into(), self.case != "legacy"))
        }

        fn replay_compiler_plan(
            &mut self,
            tool: &str,
            kind: &str,
            max_buffer: usize,
        ) -> Result<Vec<u8>, i32> {
            self.calls.push("replay");
            assert_eq!(
                (tool, kind, max_buffer),
                (TOOL, "compiler", 128 * 1024 * 1024)
            );
            match self.case {
                "broken" => Err(2),
                "missing" | "legacy" | "fail-checkout" => Err(3),
                "corrupt" => Ok(b"{".to_vec()),
                "missing-shards" => Ok(br#"{"lanes":[]}"#.to_vec()),
                "missing-lanes" => Ok(br#"{"shards":{}}"#.to_vec()),
                "crlf" => Ok([SAVED, b"\r\n\n\r"].concat()),
                "bare" => Ok(SAVED.to_vec()),
                "work" => Ok([ACTIVE, b"\r\n"].concat()),
                _ => Ok([SAVED, b"\n"].concat()),
            }
        }
        fn parse(&mut self, bytes: &[u8]) -> Result<Self::Saved, i32> {
            self.calls.push("parse");
            serde_json::from_slice(bytes).map_err(|_| 1)
        }
        fn counts(&mut self, saved: Self::Saved) -> Result<(usize, usize), i32> {
            self.calls.push("counts");
            Ok((
                saved["shards"].as_object().ok_or(1)?.len(),
                saved["lanes"].as_array().ok_or(1)?.len(),
            ))
        }
        fn write_file(&mut self, name: &str, data: &[u8]) -> Result<(), i32> {
            self.calls.push("write");
            assert_eq!(name, PARTIAL);
            if self.case == "write-error" {
                return Err(3);
            }
            self.partial = Some(data.to_vec());
            Ok(())
        }
        fn rename(&mut self, from: &str, to: &str) -> Result<(), i32> {
            self.calls.push("rename");
            assert_eq!((from, to), (PARTIAL, PLAN));
            if self.case == "rename-error" {
                return Err(3);
            }
            self.plan = self.partial.take();
            Ok(())
        }
        fn plan_compiler_checkout(
            &mut self,
            tool: &str,
            kind: &str,
            actions_cache: &str,
        ) -> Result<(), i32> {
            self.calls.push("checkout");
            assert_eq!((tool, kind, actions_cache), (TOOL, "compiler", "1"));
            if self.case == "fail-checkout" {
                return Err(3);
            }
            self.plan = Some(b"native-compiler".to_vec());
            Ok(())
        }
    }
    #[test]
    fn replay_normalizes_only_the_final_line_ending_before_rename() {
        for (case, bytes, counts) in [
            ("hit", SAVED, (0, 0)),
            ("crlf", SAVED, (0, 0)),
            ("bare", SAVED, (0, 0)),
            ("work", ACTIVE, (1, 1)),
        ] {
            let mut io = Mock {
                case,
                ..Mock::default()
            };
            assert_eq!(run_module_cache(&mut io, "compiler"), Ok(Some(counts)));
            assert_eq!(
                io.calls,
                [
                    "which", "request", "replay", "parse", "write", "rename", "counts"
                ]
            );
            assert_eq!(io.plan.unwrap(), [bytes, b"\n"].concat());
            assert!(io.partial.is_none());
        }
    }

    #[test]
    fn only_a_replay_miss_runs_the_requested_planner() {
        let mut io = Mock {
            case: "missing",
            ..Mock::default()
        };
        assert_eq!(run_module_cache(&mut io, "compiler"), Ok(None));
        assert_eq!(io.calls, ["which", "request", "replay", "checkout"]);
        assert_eq!(io.plan.unwrap(), b"native-compiler");
    }
    #[test]
    fn failure_never_publishes_a_partial_or_falls_back_to_a_different_planner() {
        for (case, code, last) in [
            ("lookup-error", 3, "which"),
            ("relative", 1, "which"),
            ("denied", 3, "request"),
            ("wrong-command", 1, "request"),
            ("empty", 1, "request"),
            ("broken", 2, "replay"),
            ("corrupt", 1, "parse"),
            ("write-error", 3, "write"),
            ("rename-error", 3, "rename"),
            ("fail-checkout", 3, "checkout"),
            ("legacy", 1, "replay"),
        ] {
            let mut io = Mock {
                case,
                ..Mock::default()
            };
            assert_eq!(run_module_cache(&mut io, "compiler"), Err(code), "{case}");
            assert_eq!(io.calls.last(), Some(&last));

            assert_eq!(io.calls.contains(&"checkout"), case == "fail-checkout");
            assert!(io.plan.is_none());
        }
        let mut io = Mock::default();
        assert!(run_module_cache(&mut io, "report").is_err());
        assert!(io.calls.is_empty());
    }

    #[test]
    fn replay_parses_before_writing_but_counts_after_rename() {
        for (case, bytes) in [
            ("missing-shards", b"{\"lanes\":[]}\n".as_slice()),
            ("missing-lanes", b"{\"shards\":{}}\n".as_slice()),
        ] {
            let mut io = Mock {
                case,
                ..Mock::default()
            };
            assert_eq!(run_module_cache(&mut io, "compiler"), Err(1));
            assert_eq!(io.plan.as_deref(), Some(bytes));
            assert_eq!(
                io.calls,
                [
                    "which", "request", "replay", "parse", "write", "rename", "counts"
                ]
            );
        }
        let mut io = Mock {
            case: "corrupt",
            ..Mock::default()
        };
        assert_eq!(run_module_cache(&mut io, "compiler"), Err(1));
        assert_eq!(io.calls, ["which", "request", "replay", "parse"]);
        assert!(io.plan.is_none() && io.partial.is_none());
    }
}
