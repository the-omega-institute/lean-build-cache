//! Copyright 2026 The Omega Institute. Apache-2.0.
//! Compiler-only cases from test-generation.mjs:944–1012,1032–1069 at
//! 22368a348c494f2659568ee1ad264788e1609cbf. Mock command and filesystem observations.
//! See also compiler-cache/tests/publication.rs:34–132 and staged_compiler.rs:3563–3606,
//! 5542–5608 at 0932320c4d359c3a8f4b163cf10eb75c6f08add1.

use lean_build_cache::admission::{PublisherEnv, PublisherRefs};
use lean_build_cache::plan::{
    PlanPublisher,
    module_promotion::{missing_plan, saved_plan},
    module_publication::{capacity, checkout_capable, request, valid_workers},
    run_module_cache,
};

const REFS: PublisherRefs<'static> = PublisherRefs {
    branch: "refs/heads/dev",
    publisher: "cache-release-publish.yml",
    child: "ci-lean-generation-compile.yml",
};
const ENV: PublisherEnv<'static> = PublisherEnv {
    repository: "example/project",
    event: "push",
    git_ref: "refs/heads/dev",
    workflow_ref: "example/project/.github/workflows/cache-release-publish.yml@refs/heads/dev",
    ref_protected: "true",
    cache_writes: "true",
};
const TOOL: &str = "/workspace/bin/plan-reader";
const PLAN: &str = "module-plan.json";
const PARTIAL: &str = "module-plan.json.partial";
const ACTIVE: &[u8] = b"{\"lanes\":[[\"a\"]], \"shards\":{\"a\":{}}} ";
const SAVED: &[u8] = b"{\"shards\":{},\"lanes\":[]}";

#[test]
fn module_plan_bounds_match_the_action() {
    assert_eq!(
        request(&REFS, &ENV, "", None, None, true, false),
        Ok((268435456, 500, false))
    );
    for (mib, bytes) in [(1, 1048576), (32, 33554432), (2047, 2146435072)] {
        assert_eq!(capacity(mib), Some(bytes));
        assert_eq!(
            request(&REFS, &ENV, "compiler", Some(mib), Some(501), true, false),
            Ok((bytes, 501, true))
        );
    }
    for bad in [0, 2048] {
        assert_eq!(capacity(bad), None);
        assert!(request(&REFS, &ENV, "compiler", Some(bad), None, false, false).is_err());
    }
    for good in [4, 501, 9_007_199_254_740_991] {
        assert!(valid_workers(good));
    }
    for bad in [0, 9_007_199_254_740_992] {
        assert!(!valid_workers(bad));
        assert!(request(&REFS, &ENV, "compiler", None, Some(bad), false, false).is_err());
    }
}

#[test]
fn compiler_request_checkout() {
    assert!(checkout_capable(true, true, true, false));
    assert!(!checkout_capable(true, true, false, false));
    assert!(!checkout_capable(true, true, true, true));
    assert!(!checkout_capable(false, true, true, false));
    assert!(!checkout_capable(true, false, true, false));
    assert_eq!(
        request(&REFS, &ENV, "compiler", None, None, true, true),
        Ok((268435456, 500, false))
    );
    for invalid in [
        PublisherEnv {
            repository: "",
            workflow_ref: "/.github/workflows/cache-release-publish.yml@refs/heads/dev",
            ..ENV
        },
        PublisherEnv {
            event: "pull_request",
            ..ENV
        },
        PublisherEnv {
            cache_writes: "false",
            ..ENV
        },
        PublisherEnv {
            workflow_ref: "",
            ..ENV
        },
    ] {
        assert!(request(&REFS, &invalid, "compiler", None, None, true, false).is_err());
    }
    assert!(request(&REFS, &ENV, "report", None, None, true, false).is_err());
}

#[test]
fn replay_saved_compiler_plan() {
    let source = &[b'a'; 40];
    assert!(missing_plan(false, false, u64::MAX));
    assert!(missing_plan(true, true, 0));
    assert!(!missing_plan(true, false, 0));
    assert!(!missing_plan(true, true, 1));
    assert!(saved_plan(true, true, true, source, source));
    assert!(!saved_plan(false, true, true, source, source));
    assert!(!saved_plan(true, false, true, source, source));
    assert!(!saved_plan(true, true, false, source, source));
    assert!(!saved_plan(true, true, true, source, &[b'b'; 40]));
    assert!(!saved_plan(true, true, true, b"short", b"short"));
}

#[derive(Default)]
struct Mock {
    case: &'static str,
    calls: Vec<&'static str>,
    partial: Option<Vec<u8>>,
    plan: Option<Vec<u8>>,
}

impl PlanPublisher for Mock {
    fn which(&mut self, profile: &str) -> Result<String, i32> {
        self.calls.push("which");
        assert_eq!(profile, "module-plan");
        match self.case {
            "lookup-error" => Err(3),
            "relative" => Ok("plan-reader".into()),
            _ => Ok(TOOL.into()),
        }
    }

    fn module_request(&mut self, tool: &str, operation: &str) -> Result<(Vec<String>, bool), i32> {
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
        Ok((args.into(), !matches!(self.case, "legacy" | "fail-plan")))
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
            "missing" | "legacy" | "fail-checkout" | "fail-plan" => Err(3),
            "corrupt" => Ok(b"{".to_vec()),
            "crlf" => Ok([SAVED, b"\r\n\n\r"].concat()),
            "bare" => Ok(SAVED.to_vec()),
            "work" => Ok([ACTIVE, b"\r\n"].concat()),
            _ => Ok([SAVED, b"\n"].concat()),
        }
    }
    fn parse(&mut self, bytes: &[u8]) -> Result<(usize, usize), i32> {
        self.calls.push("parse");
        if bytes == b"{" {
            return Err(1);
        }
        if self.case == "work" {
            assert_eq!(bytes, [ACTIVE, b"\r\n"].concat());
            return Ok((1, 1));
        }
        assert!(bytes.starts_with(SAVED));
        Ok((0, 0))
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
    fn plan(&mut self, args: &[String], actions_cache: &str) -> Result<(), i32> {
        self.calls.push("plan");
        assert_eq!(actions_cache, "1");
        assert_eq!(
            args,
            [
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
                "500"
            ]
        );
        if self.case == "fail-plan" {
            return Err(3);
        }
        self.plan = Some(b"compiler".to_vec());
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
            ["which", "request", "replay", "parse", "write", "rename"]
        );
        assert_eq!(io.plan.unwrap(), [bytes, b"\n"].concat());
        assert!(io.partial.is_none());
    }
}

#[test]
fn only_a_replay_miss_runs_the_requested_planner() {
    for (case, last, plan) in [
        ("missing", "checkout", "native-compiler"),
        ("legacy", "plan", "compiler"),
    ] {
        let mut io = Mock {
            case,
            ..Mock::default()
        };
        assert_eq!(run_module_cache(&mut io, "compiler"), Ok(None));
        assert_eq!(io.calls, ["which", "request", "replay", last]);
        assert_eq!(io.plan.unwrap(), plan.as_bytes());
    }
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
        ("fail-plan", 3, "plan"),
    ] {
        let mut io = Mock {
            case,
            ..Mock::default()
        };
        assert_eq!(run_module_cache(&mut io, "compiler"), Err(code), "{case}");
        assert_eq!(io.calls.last(), Some(&last));
        assert_eq!(io.calls.contains(&"plan"), case == "fail-plan");
        assert_eq!(io.calls.contains(&"checkout"), case == "fail-checkout");
        assert!(io.plan.is_none());
    }
    let mut io = Mock::default();
    assert!(run_module_cache(&mut io, "report").is_err());
    assert!(io.calls.is_empty());
}
