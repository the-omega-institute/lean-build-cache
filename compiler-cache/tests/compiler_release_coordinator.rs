//! Apache-2.0. Rust translation of test-compiler-release-coordinator.py
//! at 22368a348c494f2659568ee1ad264788e1609cbf. The reader is a process double.
#![cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../src/bin/compiler-release-coordinator.rs"]
mod controller;

use controller::runtime::{cache, parse};
use serde_json::json;
use std::fs;
use std::path::{Path, PathBuf};

struct Work(PathBuf);
impl Work {
    fn new(name: &str) -> Self {
        let p = std::env::temp_dir().join(format!(
            "compiler-coordinator-{}-{name}",
            std::process::id()
        ));
        fs::create_dir(&p).unwrap();
        Self(p)
    }
}
impl Drop for Work {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn read_and_resume_with_installed_compiler() {
    let work = Work::new("resume");
    let plan = work.0.join("plan");
    let output = work.0.join("pending");
    let resume = work.0.join("resumed");
    let pair = json!({"pending":{"lanes":[0]}, "resume_plan":{"source":"a".repeat(40)}});
    let mut calls = Vec::new();
    cache(
        "compiler-pending-shards",
        &plan,
        &output,
        Some(&resume),
        |cmd, input, flags| {
            calls.push((
                cmd.to_owned(),
                input.to_path_buf(),
                flags.iter().map(|f| f.to_string()).collect::<Vec<_>>(),
            ));
            Ok(serde_json::to_vec(&pair)?)
        },
    )
    .unwrap();
    assert_eq!(
        calls,
        vec![(
            "compiler-pending-shards".into(),
            plan.clone(),
            vec!["--resume".to_string()]
        )]
    );
    for (file, field) in [(&resume, "resume_plan"), (&output, "pending")] {
        assert_eq!(
            fs::read(file).unwrap(),
            serde_json::to_vec(&pair[field]).unwrap()
        );
    }
    for command in ["compiler-receipts", "compiler-pending-shards"] {
        cache(command, &plan, &output, None, |cmd, input, flags| {
            assert_eq!(cmd, command);
            assert_eq!(input, plan);
            assert!(flags.is_empty());
            Ok(b"{\"x\":1}\n".to_vec())
        })
        .unwrap();
        assert_eq!(fs::read(&output).unwrap(), b"{\"x\":1}\n");
    }
}

#[test]
fn reader_failure_does_not_invoke_tools() {
    let work = Work::new("failure");
    let output = work.0.join("result");
    let mut calls = 0;
    let error = cache(
        "compiler-receipts",
        Path::new("plan"),
        &output,
        None,
        |_, _, _| {
            calls += 1;
            Err("compiler-receipts failed".into())
        },
    )
    .unwrap_err();
    assert_eq!(calls, 1);
    assert_eq!(error.to_string(), "compiler-receipts failed");
    assert!(!output.exists());
}

#[test]
fn failed_or_incomplete_resume_never_supplies_an_empty_plan() {
    let work = Work::new("broken");
    let output = work.0.join("pending.json");
    let resume = work.0.join("module-plan.json");
    for data in [
        b"bad".as_slice(),
        br#"{"pending":{}}"#,
        br#"{"resume_plan":{}}"#,
    ] {
        assert!(
            cache(
                "compiler-pending-shards",
                Path::new("plan"),
                &output,
                Some(&resume),
                |_, _, _| Ok(data.to_vec())
            )
            .is_err()
        );
        assert!(!output.exists() && !resume.exists());
    }
    assert!(
        cache(
            "compiler-receipts",
            Path::new("plan"),
            &output,
            Some(&resume),
            |_, _, _| panic!("bad options must not invoke the reader")
        )
        .is_err()
    );
}

#[test]
fn prepared_inputs_cross_the_first_attempt_job_boundary() {
    let a = parse([
        "--prepare-only",
        "--plan",
        "module-plan.json",
        "--directory",
        "compiler-resume",
    ])
    .unwrap();
    assert!(a.prepare_only);
    assert_eq!(a.directory.as_deref(), Some(Path::new("compiler-resume")));
    assert!(parse(["--prepare-only", "--plan", "p"]).is_err());
    assert!(
        parse([
            "--prepare-only",
            "--plan",
            "p",
            "--directory",
            "d",
            "--pending",
            "x"
        ])
        .is_err()
    );
    assert!(parse(["--plan", "p", "--directory", "d"]).is_err());
    assert!(parse(["--plan", "p", "--pending", "x", "--max-active", "0"]).is_err());
    let request = parse(["--plan", "p", "--pending", "x", "--matrix"]).unwrap();
    assert!(request.matrix);
    assert_eq!(
        (
            request.max_active,
            request.units_per_batch,
            request.shards_per_batch
        ),
        (None, 3, 1)
    );
}

use controller::runtime::{Group, Result, Schedule, admission};
use serde_json::Value;

fn key(n: usize) -> String {
    format!("{n:064x}")
}
fn example(dependencies: &[&[usize]], lanes: &[&[usize]]) -> (Value, Value) {
    let mut units = json!({});
    for (n, deps) in dependencies.iter().enumerate() {
        let name = format!("compiler-unit-{}.tar.gz", key(n));
        units[key(n)] = json!({"key":name,"asset":name,"fingerprint":key(n),"members":[format!("M{n}")],
            "artifact_kind":"compiler","rank":deps.len(),"deps":deps.iter().copied().map(key).collect::<Vec<_>>()});
    }
    let mut shards = json!({});
    let mut lane_units = json!({});
    for (i, deps) in lanes.iter().enumerate() {
        shards[i.to_string()] =
            json!({"members":deps.iter().map(|n|format!("M{n}")).collect::<Vec<_>>()});
        lane_units[i.to_string()] = json!(deps.iter().copied().map(key).collect::<Vec<_>>());
    }
    let source = "a".repeat(40);
    let plan = json!({"kind":"compiler","source":source,"version":format!("lean-modules-{source}"),"shards":shards,
        "lanes":(0..lanes.len()).map(|i|[i.to_string()]).collect::<Vec<_>>(),"compiler_dag":{"units":units}});
    let pending = json!({"units":(0..dependencies.len()).map(key).collect::<Vec<_>>(),"lanes":(0..lanes.len()).collect::<Vec<_>>(),"lane_units":lane_units});
    (plan, pending)
}

fn admit(cmd: &str, _: &Value) -> Result<Value> {
    assert_eq!(cmd, "check-compiler-schedule");
    Ok(Value::Null)
}

#[test]
fn dispatch_rejects_mismatched_source_before_loading_receipts() {
    let (mut plan, _) = example(&[&[]], &[&[0]]);
    plan["version"] = json!(format!("lean-modules-{}", "b".repeat(40)));
    let err = admission(&plan, &mut |cmd, req| {
        assert_eq!(cmd, "check-compiler-release");
        assert_eq!(
            req,
            &json!({"kind":"compiler","version":plan["version"],"source":plan["source"]})
        );
        Err("invalid pinned compiler release".into())
    })
    .unwrap_err();
    assert_eq!(err.to_string(), "invalid pinned compiler release");
}

#[test]
fn whole_wave_does_not_claim_receipts() {
    let (plan, pending) = example(&[&[], &[], &[0, 1]], &[&[], &[2]]);
    let mut schedule = Schedule::new(&plan, pending, json!({}), &mut admit).unwrap();
    let groups: Vec<Group> = serde_json::from_value(json!([
        ["shards", [0]],
        ["units", [key(0)]],
        ["units", [key(1)]]
    ]))
    .unwrap();
    let scopes = schedule
        .receipt_groups(&groups, &mut |cmd, request| {
            assert_eq!(cmd, "compiler-receipt-scopes");
            assert_eq!(request["groups"], json!(groups));
            assert_eq!(request["lanes"], plan["lanes"]);
            assert_eq!(request["units"][key(2)]["deps"], json!([key(0), key(1)]));
            Ok(json!([[], [], []]))
        })
        .unwrap();
    let assigned = schedule.assign(0, groups, scopes).unwrap();
    assert_eq!(assigned.len(), 3);
    assert_eq!(assigned[2].0, 3);
    assert_eq!(schedule.waiting, [key(2)].into());
    assert_eq!(schedule.lanes, [1].into());
    assert!(schedule.receipts.is_empty());
    assert!(schedule.finished.is_empty());
}

#[test]
fn rejected_batch_preserves_accepted_state() {
    let (plan, pending) = example(&[&[]], &[&[0]]);
    let mut schedule = Schedule::new(&plan, pending, json!({}), &mut admit).unwrap();
    let mut reject = |cmd: &str, request: &Value| -> Result<Value> {
        assert_eq!(cmd, "check-compiler-batch");
        assert_eq!(request["assignment"].as_array().unwrap().len(), 1);
        Err("rejected".into())
    };
    assert!(
        schedule
            .accept("units", &[json!(key(0))], json!({key(0):{}}), &mut reject)
            .is_err()
    );
    assert!(
        schedule
            .accept("shards", &[json!(0)], json!({"lanes":[0]}), &mut reject)
            .is_err()
    );
    assert!(schedule.receipts.is_empty() && schedule.finished.is_empty());
}

#[test]
fn retry_scopes_keep_order_and_reject_missing_or_duplicate_ids() {
    let (plan, pending) = example(&[&[], &[0]], &[&[1]]);
    let schedule = Schedule::new(&plan, pending, json!({key(0):{"anchor":1}}), &mut admit).unwrap();
    let groups = vec![("units".to_owned(), vec![json!(key(1))]); 257];
    let mut sizes = Vec::new();
    let scopes = schedule
        .receipt_groups(&groups, &mut |_, req| {
            assert!(req.get("shards").is_none());
            let n = req["groups"].as_array().unwrap().len();
            sizes.push(n);
            Ok(json!(vec![vec![key(0)]; n]))
        })
        .unwrap();
    assert_eq!(sizes, [256, 1]);
    assert_eq!(scopes.len(), 257);
    assert_eq!(scopes[256], json!({key(0):{"anchor":1}}));
    for invalid in [
        json!([]),
        json!([[key(0), key(0)]]),
        json!([[key(1)]]),
        json!([[1]]),
    ] {
        assert!(
            schedule
                .receipt_groups(&groups[..1], &mut |_, _| Ok(invalid.clone()))
                .is_err()
        );
    }
}

use controller::runtime::{Api, Exec, Output};
use std::collections::VecDeque;

#[derive(Default)]
struct Fake {
    calls: Vec<(String, Vec<String>, Option<Vec<u8>>, u64)>,
    replies: VecDeque<Option<Output>>,
    delays: Vec<u64>,
}
fn response(success: bool, out: &str, err: &str) -> Option<Output> {
    Some(Output {
        success,
        stdout: out.as_bytes().to_owned(),
        stderr: err.as_bytes().to_owned(),
    })
}
impl Exec for Fake {
    fn command(
        &mut self,
        name: &str,
        args: &[String],
        input: Option<&[u8]>,
        timeout: u64,
    ) -> Result<Option<Output>> {
        self.calls.push((
            name.to_string(),
            args.to_vec(),
            input.map(<[u8]>::to_vec),
            timeout,
        ));
        Ok(self
            .replies
            .pop_front()
            .expect("unexpected external invocation"))
    }
    fn pause(&mut self, seconds: u64) {
        self.delays.push(seconds)
    }
    fn now(&self) -> i64 {
        100
    }
}
fn api(replies: Vec<Option<Output>>) -> Api<Fake> {
    Api::new(
        "owner/repo".into(),
        Fake {
            replies: replies.into(),
            ..Fake::default()
        },
    )
}
#[test]
fn revalidate_only_the_same_run_page() -> Result<()> {
    let mut client = api(vec![
        response(true, "HTTP/2.0 200 OK\r\nETag: W/\"alpha\"\r\n\r\n[1]", ""),
        response(
            false,
            "HTTP/2.0 304 Not Modified\r\nETag: \"alpha\"\r\n\r\n",
            "gh: HTTP 304",
        ),
        response(
            false,
            "HTTP/2.0 304 Not Modified\r\nETag: \"other\"\r\n\r\n",
            "",
        ),
        response(true, "HTTP/2.0 200 OK\r\nETag: \"new\"\r\n\r\n[2]", ""),
        response(true, "HTTP/2.0 200 OK\n\n[3]", ""),
    ]);
    for (path, expected) in [("runs", 1), ("runs", 1), ("runs", 2), ("other", 3)] {
        assert_eq!(client.get(path, false, true)?.0, json!([expected]));
    }
    for (i, (name, args, data, timeout)) in client.exec.calls.iter().enumerate() {
        assert_eq!(name, "gh");
        assert_eq!(*timeout, 120);
        assert!(data.is_none());
        assert_eq!(
            args.contains(&"If-None-Match: W/\"alpha\"".into()),
            i == 1 || i == 2
        );
    }
    Ok::<(), Box<dyn std::error::Error>>(())
}
#[test]
fn unsolicited_304_and_permission_denial_never_become_success() {
    for line in ["304 Not Modified", "403 Forbidden"] {
        let mut client = api(vec![response(
            false,
            &format!("HTTP/2 {line}\nX-RateLimit-Remaining: 900\n\n{{}}"),
            "denied",
        )]);
        assert!(client.get("runs", false, true).is_err());
        assert!(client.exec.delays.is_empty());
        assert_eq!(client.exec.calls.len(), 1);
    }
}
#[test]
fn rate_reset_and_transient_read_timeout_preserve_binary_body() {
    let mut client = api(vec![
        response(
            false,
            "HTTP/2.0 403 Forbidden\r\nX-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 701\r\n\r\n{}",
            "denied",
        ),
        None,
        response(false, "HTTP/2 404 Not Found\n\n{}", "not found"),
        response(true, "HTTP/2.0 200 OK\n\nPK\0\n", ""),
    ]);
    assert_eq!(client.read("artifact", false, false).unwrap().0, b"PK\0\n");
    assert_eq!(client.exec.delays, [602, 2, 4]);
}

#[test]
fn timed_out_submission_or_classifier_does_not_repost() {
    for responses in [vec![None], vec![response(true, "HTTP/2 204\n\n", ""), None]] {
        let mut client = api(responses);
        assert_eq!(
            client
                .post("dispatches", &json!({}), "/pin/chrono-ci")
                .unwrap(),
            None
        );
        assert_eq!(client.exec.calls.iter().filter(|v| v.0 == "gh").count(), 1);
        assert!(client.exec.delays.is_empty());
    }
}

#[test]
fn only_confirmed_rate_rejection_can_retry_post() {
    let mut client = api(vec![
        response(false, "HTTP/2 429\n\n", "rate limit"),
        response(true, r#"{"action":"retry","seconds":8}"#, ""),
        response(true, "HTTP/2 200\n\n{}", ""),
        response(true, r#"{"action":"run","id":74}"#, ""),
    ]);
    assert_eq!(
        Some(74),
        client
            .post("dispatches", &json!({"ref":"dev"}), "/pin/chrono-ci")
            .unwrap()
    );
    assert_eq!(client.exec.delays, [8]);
    assert_eq!(client.exec.calls[0], client.exec.calls[2]);
    for i in [1, 3] {
        let (name, args, input, timeout) = &client.exec.calls[i];
        assert_eq!(name, "/pin/chrono-ci");
        assert_eq!(args, &["classify-workflow-dispatch"]);
        assert_eq!(*timeout, 30);
        let v: Value = serde_json::from_slice(input.as_deref().unwrap()).unwrap();
        assert_eq!(v["attempt"], (i + 1) / 2);
        assert_eq!(v["now"], 100);
    }
}

use controller::runtime::{Active, GitHub, recover_dispatch};

#[test]
fn failed_physical_worker_can_have_completed_a_lane() {
    let (plan, pending) = example(&[&[]], &[&[0]]);
    let mut schedule = Schedule::new(&plan, pending, json!({}), &mut admit).unwrap();
    schedule.lanes.clear();
    let failed = vec![(2000, 1, "shards".into(), vec![json!(0)], "failure".into())];
    let mut refreshed = 0;
    let state=recover_dispatch(&mut schedule,&failed,&Active::new(),json!({}),false,&mut |phase|{
        refreshed+=1;
        assert_eq!(phase,"shards");
        Ok((json!({}),Some(json!({"lanes":[]}))))
    },&mut |cmd,req|{
        assert_eq!(cmd,"recover-compiler-dispatch");
        assert_eq!(req["pending"],json!([]));
        assert_eq!(req["failed"],json!(failed));
        Ok(json!({"received":[],"waiting":[],"lanes":[],"finished":[0],"error":null,"counts":[0],"attempts":{}}))
    }).unwrap();
    assert_eq!(state, json!({}));
    assert_eq!(refreshed, 1);
    assert_eq!(schedule.finished, [0].into());
    assert!(schedule.lanes.is_empty());
}

#[test]
fn lost_dispatch_recovers_only_by_observation() {
    let mut github = GitHub::from_api(
        api(vec![
            None,
            response(true, r#"[{"workflow_runs":[{"id":71}]}]"#, ""),
        ]),
        1,
        1,
        74,
    );
    let mut polls = Vec::new();
    let child = github
        .submit(
            &json!({"ref":"dev"}),
            "title",
            "/pin/chrono-ci",
            &mut |cmd, req| {
                assert_eq!(cmd, "resolve-compiler-dispatch");
                polls.push(req["poll"].clone());
                if req["poll"] == 0 {
                    return Ok(json!({"delay":2,"poll":1}));
                }
                assert_eq!(req["rows"], json!([{"id":71}]));
                Ok(json!({"identifier":71}))
            },
        )
        .unwrap();
    assert_eq!(child, 71);
    assert_eq!(polls, [json!(0), json!(1)]);
    assert_eq!(github.api.exec.calls.len(), 2);
    assert_eq!(
        github
            .api
            .exec
            .calls
            .iter()
            .filter(|v| v.1.iter().any(|a| a == "POST"))
            .count(),
        1
    );
    assert!(
        github.api.exec.calls[1]
            .1
            .last()
            .unwrap()
            .contains("branch=dev")
    );
}

#[test]
fn jobs_retry_a_later_page_without_repeating_the_first() {
    let mut github = GitHub::from_api(
        api(vec![
            response(
                true,
                "HTTP/2 200\nLink: <a>; rel=\"next\"\n\n{\"jobs\":[1]}",
                "",
            ),
            response(false, "HTTP/2 429\nRetry-After: 8\n\n{}", "limited"),
            response(true, "HTTP/2 200\n\n{\"jobs\":[2]}", ""),
        ]),
        1,
        1,
        74,
    );
    assert_eq!(github.jobs(71).unwrap(), json!([1, 2]));
    assert_eq!(github.api.exec.delays, [8]);
    assert_eq!(github.api.exec.calls[1], github.api.exec.calls[2]);
    assert!(
        github.api.exec.calls[2]
            .1
            .last()
            .unwrap()
            .ends_with("&page=2")
    );
}

use controller::runtime::Snapshot;
#[test]
fn progress_eta_samples_recent_completions_and_stops_extrapolating() {
    let mut report = Snapshot::new([10, 10], [0, 0], 10);
    for (t, counts, expected) in [
        (0, [0, 0], "sampling"),
        (30, [1, 1], "sampling"),
        (60, [2, 2], "~4m at recent unit/lane rates"),
        (400, [2, 2], "sampling"),
        (401, [1, 2], "sampling"),
        (402, [10, 10], "0m"),
    ] {
        assert_eq!(report.eta(t as f64, counts), expected);
    }
}

#[test]
fn empty_and_hot_schedules_and_failed_dispatch_report_only_confirmed_work() {
    for total in [0, 1] {
        let mut report = Snapshot::new([0, total], [0, total], 1);
        let message = report.lines(0.0, Some("complete"));
        assert!(message.contains("scheduling complete"));
        assert!(message.contains(&format!("{total}/{total} (100.0%)")));
    }
    let mut outstanding = Snapshot::new([1, 0], [0, 0], 1);
    let text = outstanding.lines(1.0, Some("failed"));
    assert!(text.contains("scheduling failed") && text.contains("scheduling ETA stopped"));
    assert!(text.contains("0/1 (0.0%) | recovered at start 0 | in flight 0 | waiting 1"));
    outstanding.flying = [1, 0];
    let text = outstanding.lines(60.0, None);
    assert!(text.contains("elapsed 0:01:00"));
    assert!(text.contains("0/1 (0.0%) | recovered at start 0 | in flight 1 | waiting 0"));
}

#[test]
fn unusable_validator_and_oversized_page_still_return_fresh_rows() {
    for etag in [
        "",
        "\"broken",
        "not-quoted",
        "\"tab\there\"",
        "W/\"a b\"",
        "\"\u{7f}\"",
        "\"a\"b\"",
    ] {
        let mut client = api(vec![
            response(
                true,
                &format!("HTTP/2.0 200 OK\r\nETag: {etag}\r\n\r\n[1]"),
                "",
            ),
            response(true, "HTTP/2.0 200 OK\n\n[2]", ""),
        ]);
        assert_eq!(client.get("runs", false, true).unwrap().0, json!([1]));
        assert_eq!(client.get("runs", false, true).unwrap().0, json!([2]));
        assert!(
            !client.exec.calls[1]
                .1
                .iter()
                .any(|a| a.starts_with("If-None-Match"))
        );
    }
    for n in [4 * 1024 * 1024, 4 * 1024 * 1024 + 1] {
        let mut client = api(vec![
            response(
                true,
                &format!("HTTP/2 200\nETag: \"etag\"\n\n{}", "x".repeat(n)),
                "",
            ),
            response(true, "HTTP/2 200\n\n{}", ""),
        ]);
        assert_eq!(client.read("runs", false, true).unwrap().0.len(), n);
        client.get("runs", false, true).unwrap();
        assert_eq!(
            client.exec.calls[1]
                .1
                .iter()
                .any(|a| a.starts_with("If-None-Match")),
            n == 4 * 1024 * 1024
        );
    }
}
#[test]
fn dispatch_explicit_rejection_stops_and_never_recovers_a_phantom_run() {
    let mut client = api(vec![
        response(false, "HTTP/2 403 Forbidden\n\n{}", "denied"),
        response(
            true,
            r#"{"action":"reject","diagnostic":"X-GitHub-Request-Id: AB"}"#,
            "",
        ),
    ]);
    let error = client
        .post("dispatches", &json!({}), "/pin/chrono-ci")
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("X-GitHub-Request-Id: AB: denied")
    );
    assert!(client.exec.delays.is_empty());
    assert_eq!(client.exec.calls.len(), 2);
}

#[test]
fn reads_recover_from_diagnostics_and_retry_date_or_fail_at_the_bound() {
    let mut client = api(vec![
        response(false, "", "not found HTTP 404"),
        response(false, "", "TLS handshake timeout"),
        response(true, "[[1]]", ""),
    ]);
    assert_eq!(client.get("pages", true, false).unwrap().0, json!([[1]]));
    assert_eq!(client.exec.delays, [1, 2]);
    let mut client = api(vec![
        response(
            false,
            "HTTP/2 429\nRetry-After: Thu, 01 Jan 1970 00:02:00 GMT\n\n{}",
            "limited",
        ),
        None,
        None,
        None,
    ]);
    assert!(client.get("runs", false, false).is_err());
    assert_eq!(client.exec.delays, [20, 2, 4]);
}

#[test]
fn http_header_delimiter_precedes_every_byte_in_the_binary_archive() {
    // The original reader splits once on the first CR? LF CR? LF.
    let archive = b"PK\x03\x04\xff\r\n\r\nHTTP/2 429\n\n\x00";
    for divider in ["\r\n\r\n", "\n\n", "\r\n\n", "\n\r\n"] {
        let mut bytes = b"HTTP/2 200 OK\nContent-Type: application/zip".to_vec();
        bytes.extend_from_slice(divider.as_bytes());
        bytes.extend_from_slice(archive);
        let mut client = api(vec![Some(Output {
            success: true,
            stdout: bytes,
            stderr: Vec::new(),
        })]);
        let (body, headers) = client
            .read("actions/artifacts/7/zip", false, false)
            .unwrap();
        assert_eq!(body, archive, "divider {divider:?}");
        assert_eq!(headers["content-type"], "application/zip");
    }
    let mut client = api(vec![response(
        true,
        "HTTP/2 200 OK\r\nContent-Type: application/zip",
        "",
    )]);
    assert!(
        client
            .read("actions/artifacts/7/zip", false, false)
            .is_err()
    );
}

#[test]
fn nondecimal_rate_hint_uses_the_original_fallback_delay() {
    let mut client = api(vec![
        response(false, "HTTP/2 429\nRetry-After: +1\n\n{}", "limited"),
        response(true, "HTTP/2 200\n\n[]", ""),
    ]);
    client.get("runs", false, false).unwrap();
    assert_eq!(client.exec.delays, [60]);
}

#[test]
fn dispatch_attempt_budget_requires_an_explicit_positive_retry_every_time() {
    for (classification, attempts) in [
        (r#"{"action":"retry","seconds":1}"#, 4),
        (r#"{"action":"retry","seconds":0}"#, 1),
        (r#"{"action":"retry","seconds":"1"}"#, 1),
        (r#"{"action":"run","id":0}"#, 1),
        (r#"{"action":"run","id":true}"#, 1),
        (r#"{"action":"unknown","seconds":5}"#, 1),
        ("not json", 1),
    ] {
        let mut replies = Vec::new();
        for _ in 0..attempts {
            replies.push(response(false, "HTTP/2 429\n\n{}", "busy"));
            replies.push(response(true, classification, ""));
        }
        let mut client = api(replies);
        let submit = json!({"ref":"main","inputs":{"batch":"9"}});
        assert_eq!(
            client
                .post("dispatches", &submit, "/pin/chrono-ci")
                .unwrap(),
            None
        );
        assert_eq!(client.exec.delays, vec![1; attempts - 1]);
        assert_eq!(client.exec.calls.len(), 2 * attempts);
        for (i, calls) in client.exec.calls.chunks_exact(2).enumerate() {
            assert_eq!(calls[0], client.exec.calls[0]);
            let entry: Value = serde_json::from_slice(calls[1].2.as_ref().unwrap()).unwrap();
            assert_eq!(entry["attempt"], i + 1);
        }
    }
}

#[test]
fn jobs_permission_denial_never_returns_partial_rows() {
    let mut client = GitHub::from_api(
        api(vec![
            response(
                true,
                "HTTP/2 200\nLink: <a>; rel=\"next\"\n\n{\"jobs\":[{\"id\":1}],\"total_count\":2}",
                "",
            ),
            response(
                false,
                "HTTP/2 403\nX-RateLimit-Remaining: 900\n\n{}",
                "denied",
            ),
        ]),
        5,
        2,
        71,
    );
    assert!(
        client
            .jobs(91)
            .unwrap_err()
            .to_string()
            .contains("HTTP 403")
    );
    let path = "repos/owner/repo/actions/runs/91/attempts/1/jobs?per_page=100";
    assert_eq!(
        client
            .api
            .exec
            .calls
            .iter()
            .map(|c| c.1.last().unwrap().as_str())
            .collect::<Vec<_>>(),
        vec![path, &format!("{path}&page=2")]
    );
    assert!(client.api.exec.delays.is_empty());
}

#[test]
fn jobs_stop_at_a_full_page_without_a_next_link() {
    let jobs: Vec<_> = (1..=100).map(|id| json!({"id":id})).collect();
    let page = json!({"jobs":jobs,"total_count":100});
    let mut client = GitHub::from_api(
        api(vec![response(true, &format!("HTTP/2 200\n\n{page}"), "")]),
        5,
        2,
        71,
    );
    assert_eq!(client.jobs(91).unwrap(), json!(jobs));
    assert_eq!(client.api.exec.calls.len(), 1);
    assert!(client.api.exec.delays.is_empty());
}

#[test]
fn uncertain_dispatch_accepts_the_last_poll_or_exhausts_without_reposting() {
    // The pinned resolve-compiler-dispatch command supplies the observation delays.
    let delays = [1u64, 4, 10, 20, 40];
    for found in [true, false] {
        let mut replies = vec![response(false, "HTTP/2 429\n\n", ""), None];
        for i in 1..=5 {
            let rows = if i == 5 && found {
                json!([{"id":91}])
            } else {
                json!([])
            };
            replies.push(response(
                true,
                &json!([{"workflow_runs":rows}]).to_string(),
                "",
            ));
        }
        let mut client = GitHub::from_api(api(replies), 5, 2, 71);
        let result=client.submit(&json!({"ref":"main"}),"Compiler release 5/2/1 matrix","/pin/chrono-ci",
            &mut |op,input|{
                assert_eq!(op,"resolve-compiler-dispatch");
                assert_eq!(input["dispatch"],json!({"repo":"owner/repo","title":"Compiler release 5/2/1 matrix","workflow_id":71}));
                let poll=input["poll"].as_u64().unwrap() as usize;
                if let Some(delay)=delays.get(poll) {
                    assert_eq!(input["rows"],json!([]));
                    return Ok(json!({"delay":delay,"poll":poll+1}));
                }
                assert_eq!(poll,5);
                if found {
                    assert_eq!(input["rows"],json!([{"id":91}]));
                    Ok(json!({"identifier":91}))
                } else {
                    Ok(json!({"error":"cannot identify the child run"}))
                }
            });
        if found {
            assert_eq!(result.unwrap(), 91)
        } else {
            assert!(
                result
                    .unwrap_err()
                    .to_string()
                    .contains("cannot identify the child run")
            )
        }
        assert_eq!(client.api.exec.delays, delays);
        assert_eq!(client.api.exec.calls.len(), 7);
        assert_eq!(
            client
                .api
                .exec
                .calls
                .iter()
                .filter(|(_, a, _, _)| a.iter().any(|arg| arg == "POST"))
                .count(),
            1
        );
        for call in &client.api.exec.calls[2..] {
            assert!(
                call.1
                    .last()
                    .unwrap()
                    .contains("event=workflow_dispatch&branch=main")
            );
            assert!(call.1.iter().any(|a| a == "--paginate"));
            assert!(call.2.is_none());
        }
    }
}

#[test]
fn ambiguous_dispatch_never_selects_the_first_row_or_dispatches_again() {
    let mut client = GitHub::from_api(
        api(vec![
            None,
            response(true, r#"[{"workflow_runs":[{"id":91},{"id":91}]}]"#, ""),
        ]),
        5,
        2,
        71,
    );
    let failure = client
        .submit(
            &json!({"ref":"main"}),
            "title",
            "/pin/chrono-ci",
            &mut |_, input| {
                if input["poll"] == 0 {
                    return Ok(json!({"poll":1,"delay":1}));
                }
                assert_eq!(input["rows"], json!([{"id":91},{"id":91}]));
                Err("multiple workflow runs match dispatch title".into())
            },
        )
        .unwrap_err();
    assert!(failure.to_string().contains("multiple workflow runs"));
    assert_eq!(client.api.exec.calls.len(), 2);
    assert_eq!(client.api.exec.delays, [1]);
}

#[test]
fn resume_output_persistence_follows_successful_reader_and_plan_write() {
    let dir = Work::new("persist");
    let input = dir.0.join("saved");
    let pending = dir.0.join("pending.json");
    let plan = dir.0.join("resume-plan.json");
    let original = br#"{"units":["previous"]}"#;
    let prepared = br#"{"pending":{"units":["waiting"]},"resume_plan":{"source":"saved"}}"#;
    fs::write(&pending, original).unwrap();
    let mut calls = 0;
    fs::create_dir(&plan).unwrap();
    let mut run = |command: &str, path: &Path, flags: &[&str]| -> Result<Vec<u8>> {
        calls += 1;
        assert_eq!(command, "compiler-pending-shards");
        assert_eq!(path, input);
        assert_eq!(flags, ["--resume"]);
        Ok(prepared.to_vec())
    };
    assert!(
        cache(
            "compiler-pending-shards",
            &input,
            &pending,
            Some(&plan),
            &mut run
        )
        .is_err()
    );
    assert_eq!(fs::read(&pending).unwrap(), original);
    fs::remove_dir(&plan).unwrap();
    fs::remove_file(&pending).unwrap();
    fs::create_dir(&pending).unwrap();
    assert!(
        cache(
            "compiler-pending-shards",
            &input,
            &pending,
            Some(&plan),
            &mut run
        )
        .is_err()
    );
    assert_eq!(fs::read(&plan).unwrap(), br#"{"source":"saved"}"#);
    assert_eq!(calls, 2);
}

#[test]
fn child_artifact_listing_timeout_resumes_only_the_pinned_assignment() {
    let (plan, pending) = example(&[&[], &[0]], &[&[0, 1]]);
    let pinned = serde_json::to_vec(&plan).unwrap();
    let saved = json!({key(0):{"marker":"saved"}});
    let row = json!({"id":133,"name":"compiler-result-2-1","expired":false,
                     "workflow_run":{"id":91},"digest":format!("sha256:{}",key(1))});
    let result = json!({key(1):{"marker":"accepted"}});
    let endpoint = "actions/runs/91/artifacts?name=compiler-result-2-1";
    let opts = parse(["--plan", "saved", "--pending", "inventory", "--matrix"]).unwrap();
    // Compare immediate, last-budget and exhausted observations of the same assignment.
    for failures in [0, 3, 4] {
        let work = Work::new("child-artifact-timeout");
        let file = work.0.join("module-plan.json");
        fs::write(&file, &pinned).unwrap();
        let frozen: Value = serde_json::from_slice(&fs::read(&file).unwrap()).unwrap();
        let mut schedule =
            Schedule::new(&frozen, pending.clone(), saved.clone(), &mut admit).unwrap();
        assert_eq!(schedule.waiting, [key(1)].into());
        let group: Vec<Group> = serde_json::from_value(json!([["units", [key(1)]]])).unwrap();
        let scopes = schedule
            .receipt_groups(&group, &mut |op, req| {
                assert_eq!(op, "compiler-receipt-scopes");
                assert_eq!(req["received"], json!([key(0)]));
                Ok(json!([[key(0)]]))
            })
            .unwrap();
        let jobs = schedule.assign(0, group, scopes).unwrap();
        assert_eq!(jobs.len(), 1);
        assert_eq!(jobs[0].0, 1);
        let mut replies: Vec<Option<Output>> = (0..failures).map(|_| None).collect();
        if failures < 4 {
            replies.push(response(true, &json!({"artifacts":[row]}).to_string(), ""));
            replies.push(response(true, "PK\0saved", ""));
        }
        let mut client = GitHub::from_api(api(replies), 5, 2, 71);
        let mut validations = 0;
        let observed = client.result(91, 1, &work.0, |op, request, archive, root| {
            assert_eq!(op, "compiler-result-artifact");
            assert_eq!(
                *request,
                json!({"identifier":91,"attempt":2,"batch":1,"artifacts":[row]})
            );
            validations += 1;
            if let Some(path) = archive {
                assert_eq!(path, root.join("result.zip"));
                assert_eq!(fs::read(path).unwrap(), b"PK\0saved");
                Ok(result.clone())
            } else {
                Ok(json!(133))
            }
        });
        let exec = &client.api.exec;
        assert!(exec.replies.is_empty());
        assert_eq!(exec.delays, [1u64, 2, 4][..failures.min(3)]);
        let list_count = (failures + 1).min(4);
        assert_eq!(exec.calls.len(), list_count + usize::from(failures < 4));
        for (i, (name, args, input, timeout)) in exec.calls.iter().enumerate() {
            assert_eq!(name, "gh");
            let path = if i < list_count {
                endpoint
            } else {
                "actions/artifacts/133/zip"
            };
            assert_eq!(
                args,
                &[
                    "api",
                    "--allow-escape-sequences",
                    "--include",
                    &format!("repos/owner/repo/{path}")
                ]
            );
            assert!(input.is_none());
            assert_eq!(*timeout, 120);
        }
        assert_eq!(fs::read(&file).unwrap(), pinned);
        assert_eq!(schedule.plan["source"], "a".repeat(40));
        assert_eq!(
            schedule.plan["version"],
            format!("lean-modules-{}", "a".repeat(40))
        );
        if failures == 4 {
            assert_eq!(
                observed.unwrap_err().to_string(),
                format!("GitHub {endpoint} timed out")
            );
            assert_eq!(validations, 0);
            assert_eq!(json!(schedule.receipts), saved);
            assert!(!work.0.join("result.zip").exists());
            assert!(schedule.finished.is_empty());
            let retry = Schedule::new(&frozen, pending.clone(), saved.clone(), &mut admit).unwrap();
            assert_eq!(retry.waiting, [key(1)].into());
            continue;
        }
        assert_eq!(validations, 2);
        schedule
            .accept(
                "units",
                &[json!(key(1))],
                observed.unwrap(),
                &mut |op, req| {
                    assert_eq!(op, "check-compiler-batch");
                    assert_eq!(req["receipts"], result);
                    assert_eq!(req["assignment"], json!([key(1)]));
                    assert_eq!(req["units"][key(1)], plan["compiler_dag"]["units"][key(1)]);
                    Ok(Value::Null)
                },
            )
            .unwrap();
        let next = serde_json::to_value(schedule.request(&opts, 0, 1, 1)).unwrap();
        assert_eq!(next["graph"]["received"], json!([key(0), key(1)]));
        assert_eq!(next["graph"]["waiting"], json!([]));
        assert_eq!(next["graph"]["lanes"], json!({"0":[key(0),key(1)]}));
        assert_eq!(schedule.receipts[&key(0)], saved[key(0)]);
        assert_eq!(schedule.receipts[&key(1)], result[key(1)]);
        assert!(schedule.finished.is_empty());
    }
}

#[test]
fn only_missing_artifacts_are_retried_before_download() {
    let work = Work::new("absent-result");
    let row = json!({"id":133,"name":"compiler-result-2-1","expired":false});
    for (rows, calls) in [
        (json!([]), 4),
        (json!([row, row]), 1),
        (
            json!([{"id":133,"name":"compiler-result-2-1","expired":true}]),
            1,
        ),
    ] {
        let list = json!({"artifacts":rows}).to_string();
        let replies = (0..calls).map(|_| response(true, &list, "")).collect();
        let mut client = GitHub::from_api(api(replies), 5, 2, 71);
        let mut metadata = 0;
        let result = client.result(91, 1, &work.0, |operation, request, archive, root| {
            assert_eq!(operation, "compiler-result-artifact");
            assert_eq!(root, work.0);
            assert_eq!(
                *request,
                json!({"identifier":91,"attempt":2,"batch":1,"artifacts":rows})
            );
            assert!(archive.is_none());
            metadata += 1;
            // These are the original CLI's missing and rejected wire responses.
            if rows == json!([]) {
                Ok(Value::Null)
            } else {
                Err("child 91 has no unique live result artifact".into())
            }
        });
        assert!(
            result
                .unwrap_err()
                .to_string()
                .contains("no unique live result")
        );
        assert_eq!(metadata, calls);
        assert_eq!(client.api.exec.calls.len(), calls);
        assert_eq!(client.api.exec.delays, [2u64, 4, 8][..calls - 1]);
        assert!(!work.0.join("result.zip").exists());
    }
}

#[test]
fn result_download_checks_the_same_observation_before_acceptance() {
    for rejected in [true, false] {
        let work = Work::new(if rejected { "bad-archive" } else { "archive" });
        let row = json!({"id":133,"name":"compiler-result-2-1","expired":false,
            "workflow_run":{"id":91},"digest":format!("sha256:{}",key(1))});
        let list = json!({"artifacts":[row]});
        let archive = b"PK\x03\x04\xff\r\n\r\ncache";
        let mut client = GitHub::from_api(
            api(vec![
                response(true, r#"{"artifacts":[]}"#, ""),
                response(true, &list.to_string(), ""),
                Some(Output {
                    success: true,
                    stdout: archive.to_vec(),
                    stderr: vec![],
                }),
            ]),
            5,
            2,
            71,
        );
        let mut observed = Vec::new();
        let result = client.result(91, 1, &work.0, |cmd, req, zip, root| {
            assert_eq!(cmd, "compiler-result-artifact");
            assert_eq!(root, work.0);
            observed.push(req.clone());
            if let Some(zip) = zip {
                assert_eq!(zip, root.join("result.zip"));
                assert_eq!(fs::read(zip).unwrap(), archive);
                if rejected {
                    return Err("invalid child result digest".into());
                }
                return Ok(json!({"lanes":[0]}));
            }
            Ok(if req["artifacts"] == json!([]) {
                Value::Null
            } else {
                json!(133)
            })
        });
        if rejected {
            assert_eq!(
                result.unwrap_err().to_string(),
                "invalid child result digest"
            )
        } else {
            assert_eq!(result.unwrap(), json!({"lanes":[0]}))
        }
        assert_eq!(observed.len(), 3);
        assert_eq!(observed[1], observed[2]);
        assert_eq!(
            observed[2],
            json!({"identifier":91,"attempt":2,"batch":1,"artifacts":[row]})
        );
        let calls = &client.api.exec.calls;
        assert_eq!(calls.len(), 3);
        assert_eq!(calls[0], calls[1]);
        assert_eq!(
            calls[0].1.last().unwrap(),
            "repos/owner/repo/actions/runs/91/artifacts?name=compiler-result-2-1"
        );
        assert_eq!(
            calls[2].1.last().unwrap(),
            "repos/owner/repo/actions/artifacts/133/zip"
        );
        assert_eq!(client.api.exec.delays, [2]);
    }
}

#[test]
fn read_delay_respects_quota_and_the_original_retry_hint() {
    for (hint, remaining, reset, seconds) in [
        ("10", "0", "130", 31),
        ("45", "0", "130", 45),
        ("0", "1", "300", 1),
        ("3", "0", "+130", 3),
        ("Thu, 01 Jan 1970 00:00:00 GMT", "2", "200", 1),
        ("bad date", "0", "130", 60),
        ("", "0", "90", 60),
    ] {
        let header = format!(
            "HTTP/2 429\nRetry-After: {hint}\nX-RateLimit-Remaining: {remaining}\nX-RateLimit-Reset: {reset}\n\n{{}}"
        );
        let mut client = api(vec![
            response(false, &header, "limited"),
            response(true, "HTTP/2 200\n\n[]", ""),
        ]);
        client.get("actions/runs", false, false).unwrap();
        assert_eq!(client.exec.delays, [seconds]);
    }
    let mut client = api(vec![
        response(false, "HTTP/2 502\nRetry-After: 500\n\n{}", ""),
        response(true, "HTTP/2 200\n\n[]", ""),
    ]);
    client.get("actions/runs", false, false).unwrap();
    assert_eq!(client.exec.delays, [1]);
}

#[test]
fn paginated_read_extracts_only_a_complete_http_status() {
    for reason in [
        "αHTTP 429",
        "HTTP 429x",
        "HTTP 502_",
        "HTTP 5027",
        "HTTP 4二",
        "HTTP 50",
    ] {
        let mut client = api(vec![response(false, "", reason)]);
        assert!(client.get("pages", true, false).is_err());
        assert!(client.exec.delays.is_empty());
    }
    let mut client = api(vec![
        response(false, "", "xHTTP 429; original error (HTTP 502)"),
        response(true, "[[1]]", ""),
    ]);
    assert_eq!(client.get("pages", true, false).unwrap().0, json!([[1]]));
    assert_eq!(client.exec.delays, [1]);
}

#[test]
fn pending_run_metadata_can_arrive_after_dispatch() {
    let mut github = GitHub::from_api(
        api(vec![
            response(
                true,
                "HTTP/2 200\n\n{\"id\":71,\"status\":\"in_progress\"}",
                "",
            ),
            response(
                true,
                "HTTP/2 200\n\n{\"jobs\":[{\"name\":\"compiler batch 7\"}]}",
                "",
            ),
        ]),
        1,
        1,
        74,
    );
    let mut steps = 0;
    let title = "Compiler release 1/1/7 matrix";
    let done = github
        .results(
            71,
            title,
            &[7, 8].into(),
            Some(&json!({"display_title":null})),
            true,
            &mut |cmd, input| {
                steps += 1;
                assert_eq!(cmd, "compiler-job-results");
                assert_eq!(input["identifier"], 71);
                assert_eq!(
                    input["dispatch"],
                    json!({"repo":"owner/repo","workflow_id":74,"title":title})
                );
                assert_eq!(input["matrix"], true);
                assert_eq!(input["batches"], json!([7, 8]));
                if steps == 1 {
                    assert_eq!(input["row"], json!({"display_title":null}));
                    assert!(input.get("exact").is_none());
                    return Ok(json!({"fetch":"run"}));
                }
                assert_eq!(input["row"], json!({"id":71,"status":"in_progress"}));
                assert_eq!(input["exact"], true);
                if steps == 2 {
                    assert!(input.get("jobs").is_none());
                    return Ok(json!({"fetch":"jobs"}));
                }
                assert_eq!(input["jobs"], json!([{"name":"compiler batch 7"}]));
                Ok(json!({"results":[[7,"success"]]}))
            },
        )
        .unwrap();
    assert_eq!(done, vec![(7, "success".to_owned())]);
    assert_eq!(steps, 3);
    let calls = &github.api.exec.calls;
    assert_eq!(calls.len(), 2);
    assert_eq!(
        calls[0].1.last().unwrap(),
        "repos/owner/repo/actions/runs/71"
    );
    assert_eq!(
        calls[1].1.last().unwrap(),
        "repos/owner/repo/actions/runs/71/attempts/1/jobs?per_page=100"
    );
}

#[test]
fn jobs_resolution_stops_on_untrusted_metadata_and_never_guesses_completion() {
    for fetch in ["run", "jobs", ""] {
        let mut github = GitHub::from_api(
            api(match fetch {
                "run" => vec![response(true, "HTTP/2 200\n\n{\"id\":99}", "")],
                "jobs" => vec![response(true, "HTTP/2 200\n\n{\"jobs\":[]}", "")],
                _ => vec![],
            }),
            1,
            1,
            74,
        );
        let mut calls = 0;
        let result = github.results(71, "title", &[7].into(), None, true, &mut |_, input| {
            calls += 1;
            if fetch.is_empty() {
                return Ok(json!({"results":[]}));
            }
            if calls == 1 {
                return Ok(json!({"fetch":fetch}));
            }
            assert_eq!(input["identifier"], 71);
            if fetch == "run" {
                assert_eq!(input["row"]["id"], 99);
                return Err("untrusted compiler workflow run 71".into());
            }
            assert!(input.get("exact").is_none());
            assert_eq!(input["jobs"], json!([]));
            Ok(json!({"fetch":"jobs"}))
        });
        if fetch.is_empty() {
            assert!(result.unwrap().is_empty());
        } else {
            assert!(result.is_err());
        }
        assert_eq!(calls, 1 + usize::from(!fetch.is_empty()));
        assert!(github.api.exec.replies.is_empty());
    }
}

#[test]
fn numbering_failures_do_not_consume_waiting_units_or_lanes() {
    let (plan, pending) = example(&[&[], &[]], &[&[]]);
    let mut schedule = Schedule::new(&plan, pending, json!({}), &mut admit).unwrap();
    let groups: Vec<Group> =
        serde_json::from_value(json!([["units", [key(0)]], ["shards", [0]]])).unwrap();
    let scopes = vec![json!({}), json!({key(1):{"cache":"x"}})];
    let waiting = schedule.waiting.clone();
    let lanes = schedule.lanes.clone();
    for (serial, supplied, message) in [
        (u64::MAX, vec![], "incomplete compiler receipt scopes"),
        (u64::MAX - 1, scopes.clone(), "batch id overflow"),
    ] {
        let err = schedule
            .assign(serial, groups.clone(), supplied)
            .unwrap_err();
        assert_eq!(err.to_string(), message);
        assert_eq!(schedule.waiting, waiting);
        assert_eq!(schedule.lanes, lanes);
    }
    let assigned = schedule
        .assign(u64::MAX - 2, groups.clone(), scopes.clone())
        .unwrap();
    for (i, (number, phase, values, scope)) in assigned.into_iter().enumerate() {
        assert_eq!(number, u64::MAX - 1 + i as u64);
        assert_eq!((phase, values), groups[i]);
        assert_eq!(scope, scopes[i]);
    }
    assert_eq!(schedule.waiting, [key(1)].into());
    assert!(schedule.lanes.is_empty());
}

#[test]
fn completed_jobs_update_only_the_validated_phase() {
    let (plan, pending) = example(&[&[], &[]], &[&[0], &[1]]);
    let mut schedule = Schedule::new(&plan, pending, json!({}), &mut admit).unwrap();
    let mut calls = Vec::new();
    let mut check = |cmd: &str, req: &Value| -> Result<Value> {
        assert_eq!(cmd, "check-compiler-batch");
        calls.push(req.clone());
        Ok(Value::Null)
    };
    // A later sibling may finish first. The publisher receives only its own
    // assignment and the matching slice of the original plan.
    let second = json!({key(1):{"cache_id":"second"}});
    schedule
        .accept("units", &[json!(key(1))], second.clone(), &mut check)
        .unwrap();
    assert_eq!(schedule.receipts, second.as_object().unwrap().clone());
    assert!(schedule.finished.is_empty());
    schedule
        .accept("shards", &[json!(1)], json!({"lanes":[1]}), &mut check)
        .unwrap();
    assert_eq!(schedule.receipts, second.as_object().unwrap().clone());
    assert_eq!(schedule.finished, [1].into());
    let expected = plan["compiler_dag"]["units"][key(1)].clone();
    assert_eq!(
        calls,
        vec![
            json!({"phase":"units","assignment":[key(1)],"units":{key(1):expected},"receipts":second}),
            json!({"phase":"shards","assignment":[1],"units":{},"receipts":{"lanes":[1]}}),
        ]
    );
    let before = schedule.receipts.clone();
    assert!(
        schedule
            .accept(
                "shards",
                &[json!(0), json!("bad")],
                Value::Null,
                &mut |_, _| Ok(Value::Null)
            )
            .is_err()
    );
    assert!(
        schedule
            .accept("units", &[json!(key(0))], json!([]), &mut |_, _| Ok(
                Value::Null
            ))
            .is_err()
    );
    assert_eq!(schedule.receipts, before);
    assert_eq!(schedule.finished, [1].into());
}

// A conditional read may start a fresh four-attempt GET only after discarding
// its validator. The second sequence cannot validate against the old page.
#[test]
fn mismatched_validator_allows_only_one_unconditional_restart() {
    for last in [
        response(false, "HTTP/2 304\nETag: \"old\"\n\n", ""),
        None,
        response(true, "HTTP/2 200\n\n[3]", ""),
    ] {
        let fresh = last.as_ref().is_some_and(|v| v.success);
        let mut c = api(vec![
            response(true, "HTTP/2 200\nETag: \"old\"\n\n[1]", ""),
            None,
            None,
            None,
            response(false, "HTTP/2 304\nETag: \"different\"\n\n", ""),
            None,
            None,
            None,
            last,
        ]);
        assert_eq!(c.get("runs", false, true).unwrap().0, json!([1]));
        let observed = c.get("runs", false, true);
        if fresh {
            assert_eq!(observed.unwrap().0, json!([3]));
        } else {
            assert!(observed.is_err());
        }
        assert_eq!(c.exec.delays, [1, 2, 4, 1, 2, 4]);
        assert_eq!(c.exec.calls.len(), 9);
        for (n, (_cmd, args, body, timeout)) in c.exec.calls.iter().enumerate() {
            assert_eq!(
                args.iter().any(|v| v == "If-None-Match: \"old\""),
                (1..=4).contains(&n)
            );
            assert!(body.is_none());
            assert_eq!(*timeout, 120);
        }
    }
}

#[test]
fn transport_failure_and_page_decoding_do_not_turn_into_rate_retries() {
    let mut c = api(vec![response(true, "HTTP/2 200\ntruncated", "")]);
    assert!(c.read("runs", true, true).is_err());
    assert!(c.exec.calls.is_empty());
    assert!(c.read("runs", false, false).is_err());
    assert_eq!(c.exec.calls.len(), 1);
    assert!(c.exec.delays.is_empty());
}

#[test]
fn jobs_follow_the_link_even_after_an_empty_page_and_stop_on_decode_failure() {
    for (last, valid) in [(r#"{"jobs":[4,5]}"#, true), (r#"{"jobs":null}"#, false)] {
        let mut client = GitHub::from_api(
            api(vec![
                response(
                    true,
                    "HTTP/2 200\nLink: <path>; rel=\"next\"\n\n{\"jobs\":[1,2]}",
                    "",
                ),
                response(
                    true,
                    "HTTP/2 200\nLink: <prev>; rel=\"prev\", <more>; rel=\"next\"\n\n{\"jobs\":[]}",
                    "",
                ),
                response(
                    true,
                    &format!("HTTP/2 200\nLink: <prev>; rel=\"prev\"\n\n{last}"),
                    "",
                ),
            ]),
            19,
            2,
            71,
        );
        let result = client.jobs(99);
        if valid {
            assert_eq!(result.unwrap(), json!([1, 2, 4, 5]));
        } else {
            assert_eq!(result.unwrap_err().to_string(), "expected a compiler list");
        }
        assert_eq!(client.api.exec.calls.len(), 3);
        for (i, (_, args, _, _)) in client.api.exec.calls.iter().enumerate() {
            let suffix = ["", "&page=2", "&page=3"][i];
            assert_eq!(
                args.last().unwrap(),
                &format!("repos/owner/repo/actions/runs/99/attempts/1/jobs?per_page=100{suffix}")
            );
            assert!(!args.iter().any(|a| a == "--paginate" || a == "-H"));
        }
    }
}

#[test]
fn unconfirmed_dispatch_cannot_acknowledge_an_empty_listing_or_repeat_poll() {
    // resolve-compiler-dispatch sees no rows at poll zero. Its original
    // five-read protocol requires the next observation, never a child id.
    for malformed in [
        json!({"identifier":0}),
        json!({"identifier":99}),
        json!({"poll":0,"delay":1}),
        json!({"poll":2,"delay":1}),
    ] {
        let mut client = GitHub::from_api(
            api(vec![None, response(true, r#"[{"workflow_runs":[]}]"#, "")]),
            5,
            2,
            71,
        );
        let mut queries = 0;
        let result = client.submit(
            &json!({"ref":"main"}),
            "title",
            "/pin/chrono-ci",
            &mut |_, req| {
                queries += 1;
                if queries > 1 {
                    return Err("duplicate observation".into());
                }
                assert_eq!(req["poll"], 0);
                assert_eq!(req["rows"], json!([]));
                Ok(malformed.clone())
            },
        );
        assert!(result.is_err());
        assert_eq!(client.api.exec.calls.len(), 1);
        assert_eq!(queries, 1);
        assert!(client.api.exec.delays.is_empty());
    }
}

#[test]
fn a_sixth_lookup_is_never_started_even_if_the_resolver_asks() {
    let mut replies = vec![None];
    replies.extend((0..5).map(|_| response(true, r#"[{"workflow_runs":[]}]"#, "")));
    let mut client = GitHub::from_api(api(replies), 5, 2, 71);
    let mut polls = Vec::new();
    let result = client.submit(
        &json!({"ref":"main"}),
        "title",
        "/pin/chrono-ci",
        &mut |_, req| {
            let p = req["poll"].as_u64().unwrap();
            polls.push(p);
            Ok(json!({"poll":p+1,"delay":1}))
        },
    );
    assert_eq!(
        result.unwrap_err().to_string(),
        "invalid compiler run observation"
    );
    assert_eq!(polls, [0, 1, 2, 3, 4, 5]);
    assert_eq!(client.api.exec.delays, [1; 5]);
    assert_eq!(client.api.exec.calls.len(), 6);
    assert_eq!(
        client
            .api
            .exec
            .calls
            .iter()
            .filter(|c| c.1.iter().any(|a| a == "POST"))
            .count(),
        1
    );
}

#[test]
fn observation_reads_every_page_in_order_and_rejects_partial_listings() {
    for (pages, valid) in [
        (
            json!([{"workflow_runs":[{"id":4}]},{"workflow_runs":[]},{"workflow_runs":[{"id":8},{"id":4}]}]),
            true,
        ),
        (
            json!([{"workflow_runs":[{"id":4}]},{"workflow_runs":null}]),
            false,
        ),
        (json!([{"workflow_runs":[{"id":4}]},{}]), false),
        (json!({"workflow_runs":[{"id":4}]}), false),
    ] {
        let mut client = GitHub::from_api(
            api(vec![None, response(true, &pages.to_string(), "")]),
            5,
            2,
            71,
        );
        let mut polls = Vec::new();
        let result = client.submit(
            &json!({"ref":"main"}),
            "title",
            "/pin/chrono-ci",
            &mut |op, req| {
                assert_eq!(op, "resolve-compiler-dispatch");
                polls.push(req["poll"].as_u64().unwrap());
                if req["poll"] == 0 {
                    assert_eq!(req["rows"], json!([]));
                    return Ok(json!({"poll":1,"delay":1}));
                }
                assert_eq!(req["rows"], json!([{"id":4},{"id":8},{"id":4}]));
                Ok(json!({"identifier":8}))
            },
        );
        if valid {
            assert_eq!(polls, [0, 1]);
            assert_eq!(result.unwrap(), 8);
        } else {
            assert_eq!(polls, [0]);
            assert_eq!(result.unwrap_err().to_string(), "expected a compiler list");
        }
        assert_eq!(client.api.exec.calls.len(), 2);
        assert_eq!(client.api.exec.delays, [1]);
    }
}

#[test]
fn encode_inlines_or_uploads_one_exact_file_before_dispatch() {
    let work = Work::new("handoff");
    let source = json!("a".repeat(40));
    let digest = "3".repeat(64);
    let payload = json!({"ref":"main","inputs":{"batch":"82"}});
    for matrix in [false, true] {
        let mut assignments = vec![(
            82,
            "units".to_string(),
            vec![json!(key(2))],
            json!({"scope": [key(1)]}),
        )];
        if matrix {
            assignments.push((83, "shards".to_string(), vec![json!(7)], json!({})));
        }
        let file = work.0.join(if matrix {
            "compiler-matrix.json"
        } else {
            "receipts.json"
        });
        for mode in [
            "inline",
            "large",
            "put_failed",
            "too_large",
            "no_digest",
            "no_payload",
        ] {
            let client = GitHub::from_api(api(vec![]), 5, 2, 71);
            let mut commands = Vec::new();
            let mut puts = 0;
            let mut publisher = |op: &str,
                                 request: &serde_json::Value,
                                 path: Option<&Path>,
                                 root: &Path|
             -> controller::runtime::Result<serde_json::Value> {
                commands.push(op.to_owned());
                assert_eq!(root, work.0);
                assert_eq!(path, Some(file.as_path()));
                if op == "compose-compiler-matrix" {
                    assert!(matrix);
                    assert_eq!(*request, json!(assignments));
                    fs::write(&file, b"combined")?;
                    return Ok(json!([{"batch":82},{"batch":83}]));
                }
                assert_eq!(op, "encode-compiler-dispatch");
                let (phase, assignment) = if matrix {
                    ("matrix", json!([{"batch":82},{"batch":83}]))
                } else {
                    ("units", json!([key(2)]))
                };
                assert_eq!(
                    *request,
                    json!({"parent_run":"5","parent_attempt":"2","source":source,"batch":82,"phase":phase,"assignment":assignment,"inline_limit":67108864,"dispatch_limit":65535})
                );
                if !matrix {
                    assert_eq!(fs::read(&file)?, serde_json::to_vec(&assignments[0].3)?);
                }
                match mode {
                    "too_large" => Err("dispatch limit".into()),
                    "inline" => Ok(json!({"payload":payload,"digest":null})),
                    "no_payload" => Ok(json!({"digest":digest})),
                    "no_digest" => Ok(json!({"payload":payload})),
                    _ => Ok(json!({"payload":payload,"digest":digest})),
                }
            };
            let mut upload =
                |op: &str, sha: &str, path: &Path| -> controller::runtime::Result<()> {
                    assert_eq!(op, "compiler-receipts-put");
                    puts += 1;
                    assert_eq!(sha, digest);
                    assert_eq!(path, file);
                    if mode == "put_failed" {
                        Err("write refused".into())
                    } else {
                        Ok(())
                    }
                };
            let outcome = client.encode(
                &source,
                &assignments,
                matrix,
                &work.0,
                &mut publisher,
                &mut upload,
            );
            match mode {
                "inline" | "large" => assert_eq!(outcome.unwrap(), payload),
                "put_failed" => assert_eq!(outcome.unwrap_err().to_string(), "write refused"),
                "too_large" => assert_eq!(outcome.unwrap_err().to_string(), "dispatch limit"),
                _ => assert!(outcome.is_err(), "accepted {mode}"),
            }
            assert_eq!(puts, usize::from(matches!(mode, "large" | "put_failed")));
            assert_eq!(
                commands,
                if matrix {
                    vec!["compose-compiler-matrix", "encode-compiler-dispatch"]
                } else {
                    vec!["encode-compiler-dispatch"]
                }
            );
            assert!(client.api.exec.calls.is_empty());
        }
    }
}

#[test]
fn resume_excludes_only_completed_required_units_and_pending_lanes() {
    let (plan, mut pending) = example(&[&[], &[0], &[0], &[1, 2]], &[&[0], &[1, 2], &[3]]);
    pending["units"] = json!([key(3), key(1), key(2)]);
    pending["lanes"] = json!([2, 1]);
    pending["lane_units"].as_object_mut().unwrap().remove("0");
    for mask in 0..16 {
        let mut received = json!({});
        for index in 0..4 {
            if mask & (1 << index) != 0 {
                received[key(index)] = json!({"index":index});
            }
        }
        let mut calls = 0;
        let state = Schedule::new(&plan, pending.clone(), received.clone(), &mut |op, req| {
            calls += 1;
            assert_eq!(op, "check-compiler-schedule");
            assert_eq!(
                *req,
                json!({"pending":pending,"receipts":received,"lane_count":3,
                "units":plan["compiler_dag"]["units"]})
            );
            Ok(json!(null))
        })
        .unwrap();
        assert_eq!(calls, 1);
        assert_eq!(state.finished, [0].into());
        assert_eq!(state.lanes, [1, 2].into());
        assert_eq!(
            state.waiting,
            (1..=3).filter(|n| mask & (1 << n) == 0).map(key).collect()
        );
        assert_eq!(state.receipts, received.as_object().unwrap().clone());
    }
    let error = Schedule::new(&plan, pending, json!({}), &mut |_, _| {
        Err("schedule rejected".into())
    })
    .err()
    .unwrap();
    assert_eq!(error.to_string(), "schedule rejected");
}

#[test]
fn schedule_checks_the_owned_lane_inventory_without_copying_every_dependency() {
    let (plan, pending) = example(&[&[], &[0]], &[&[0, 1]]);
    let receipts = json!({key(0):{"members":["M0"]}});
    let original = pending["lane_units"]["0"][0].as_str().unwrap().as_ptr();
    let completed = receipts[key(0)]["members"][0].as_str().unwrap().as_ptr();
    let schedule = Schedule::new(&plan, pending, receipts, &mut |op, request| {
        assert_eq!(op, "check-compiler-schedule");
        assert_eq!(
            request["pending"]["lane_units"]["0"][0]
                .as_str()
                .unwrap()
                .as_ptr(),
            original
        );
        assert_eq!(
            request["receipts"][key(0)]["members"][0]
                .as_str()
                .unwrap()
                .as_ptr(),
            completed
        );
        Ok(Value::Null)
    })
    .unwrap();
    assert_eq!(schedule.waiting, [key(1)].into());
}

#[test]
fn dispatch_serializes_only_requested_lanes_and_does_not_duplicate_the_graph() {
    let (plan, pending) = example(&[&[], &[0], &[0]], &[&[0], &[1], &[2]]);
    let inventory = pending["lane_units"]["2"][0].as_str().unwrap().as_ptr();
    let mut schedule = Schedule::new(&plan, pending, json!({key(0):{"v":1}}), &mut admit).unwrap();
    schedule.lanes.remove(&1);
    let opts = parse([
        "--plan",
        "plan",
        "--pending",
        "pending",
        "--matrix",
        "--units-per-batch",
        "64",
        "--shards-per-batch",
        "4",
    ])
    .unwrap();
    let mut units = json!({});
    for (k, v) in plan["compiler_dag"]["units"].as_object().unwrap() {
        units[k] = json!({"rank":v["rank"],"deps":v["deps"]});
    }
    let wire = json!({
        "graph":{"units":units,"waiting":[key(1),key(2)],"received":[key(0)],"lanes":{"0":[key(0)],"2":[key(2)]}},
        "matrix":true,"maximum":null,"active":3,"serial":10,"sent":1,"unit_size":64,"shard_size":4});
    for _ in 0..2 {
        let req = schedule.request(&opts, 3, 10, 1);
        assert_eq!(
            serde_json::to_vec(&req).unwrap(),
            serde_json::to_vec(&wire).unwrap()
        );
        assert_eq!(
            req.graph.lanes["2"][0].as_str().unwrap().as_ptr(),
            inventory
        );
    }
}

#[test]
fn invalid_late_assignment_does_not_take_earlier_batches_from_waiting() {
    let (plan, pending) = example(&[&[], &[]], &[&[], &[]]);
    for (last, expected) in [
        (json!(["shards", [1, "bad"]]), "invalid compiler lane"),
        (json!(["units", [key(1), null]]), "invalid compiler unit"),
    ] {
        let mut schedule = Schedule::new(&plan, pending.clone(), json!({}), &mut admit).unwrap();
        let groups: Vec<Group> =
            serde_json::from_value(json!([["units", [key(0)]], ["shards", [0]], last])).unwrap();
        let failure = schedule.assign(0, groups, vec![json!({}); 3]).unwrap_err();
        assert_eq!(failure.to_string(), expected);
        assert_eq!(schedule.waiting, [key(0), key(1)].into());
        assert_eq!(schedule.lanes, [0, 1].into());
        assert!(schedule.finished.is_empty());
        assert!(schedule.receipts.is_empty());
    }
}

#[test]
fn projection_preserves_chunk_order_and_the_original_malformed_scope_errors() {
    let (plan, pending) = example(&[&[], &[0], &[1]], &[&[2]]);
    let receipts = json!({key(0):{"index":0},key(1):{"index":1}});
    let schedule = Schedule::new(&plan, pending, receipts.clone(), &mut admit).unwrap();
    let groups: Vec<Group> = (0..513)
        .map(|i| ("units".to_owned(), vec![json!(key(i))]))
        .collect();
    let mut pos = 0;
    let rows = schedule
        .receipt_groups(&groups, &mut |cmd, req| {
            assert_eq!(cmd, "compiler-receipt-scopes");
            let end = (pos + 256).min(groups.len());
            assert_eq!(req["groups"], json!(&groups[pos..end]));
            let rows: Vec<_> = (pos..end).map(|i| vec![key(i % 2)]).collect();
            pos = end;
            Ok(json!(rows))
        })
        .unwrap();
    assert_eq!(rows.len(), 513);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(*row, json!({key(i%2):{"index":i%2}}));
    }
    for (answer, expected) in [
        (json!(null), "incomplete compiler receipt scopes"),
        (json!([]), "incomplete compiler receipt scopes"),
        (json!([[]]), "incomplete compiler receipt scopes"),
        (json!([[], 42]), "invalid compiler receipt scope"),
        (json!([[], [null]]), "invalid compiler receipt scope"),
        (
            json!([[], [key(0), key(0)]]),
            "invalid compiler receipt scope",
        ),
        (json!([[], [key(2)]]), "invalid compiler receipt scope"),
    ] {
        let err = schedule
            .receipt_groups(&groups[..2], &mut |_, _| Ok(answer.clone()))
            .unwrap_err();
        assert_eq!(err.to_string(), expected);
        assert_eq!(schedule.receipts, receipts.as_object().unwrap().clone());
    }
    let mut queries = 0;
    let err = schedule
        .receipt_groups(&groups, &mut |_, _| {
            queries += 1;
            if queries == 1 {
                Ok(json!(vec![vec![key(1)]; 256]))
            } else {
                Err("missing second chunk".into())
            }
        })
        .unwrap_err();
    assert_eq!(queries, 2);
    assert_eq!(err.to_string(), "missing second chunk");
    assert!(
        schedule
            .receipt_groups(&[], &mut |_, _| panic!("empty group request"))
            .unwrap()
            .is_empty()
    );
}

#[test]
fn failed_matrix_only_revokes_unavailable_prerequisites_and_prefers_fresh_receipts() {
    let (plan, pending) = example(&[&[], &[], &[], &[0, 1], &[]], &[&[3]]);
    for matrix in [true, false] {
        let mut schedule = Schedule::new(
            &plan,
            pending.clone(),
            json!({key(0):"old",key(1):"stale",key(2):"sibling"}),
            &mut admit,
        )
        .unwrap();
        schedule.waiting.clear();
        let failed = vec![(
            123,
            4,
            "units".into(),
            vec![json!(key(3))],
            "failure".into(),
        )];
        let active = Active::from([(5, ("units".into(), vec![json!(key(4))]))]);
        let fresh = json!({key(0):"new"});
        let mut order = Vec::new();
        let mut refreshes = Vec::new();
        let result=recover_dispatch(&mut schedule,&failed,&active,json!({}),matrix,&mut |phase|{
            refreshes.push(phase.to_owned());
            Ok((fresh.clone(),None))
        },&mut |cmd,request|{
            order.push(cmd.to_owned());
            match cmd {
                "check-compiler-results"=>{
                    assert_eq!(request["receipts"],fresh);
                    assert_eq!(request["units"],json!({key(0):plan["compiler_dag"]["units"][key(0)]}));
                    Ok(Value::Null)
                }
                "compiler-receipt-scopes"=>{
                    assert!(matrix);
                    assert_eq!(request["groups"],json!([["units",[key(3)]]]));
                    Ok(json!([[key(0),key(1)]]))
                }
                "recover-compiler-dispatch"=>{
                    assert_eq!(request["affected"],if matrix{json!([key(0),key(1)])}else{json!([])});
                    assert_eq!(request["running"],json!([key(4)]));
                    assert_eq!(request["fresh"],json!([key(0)]));
                    assert_eq!(request["received"],json!([key(0),key(1),key(2)]));
                    assert_eq!(request["pending"],Value::Null);
                    let (received,waiting)=if matrix{(json!([key(0),key(2)]),json!([key(1),key(3)]))}else{(json!([key(0)]),json!([key(1),key(2),key(3)]))};
                    Ok(json!({"received":received,"waiting":waiting,"lanes":[0],"finished":[],"error":null,"counts":[1],"attempts":{format!("units/{}",key(3)):[123]}}))
                }
                _=>panic!("{cmd}"),
            }
        }).unwrap();
        assert_eq!(refreshes, ["units"]);
        assert_eq!(
            order,
            if matrix {
                vec![
                    "check-compiler-results",
                    "compiler-receipt-scopes",
                    "recover-compiler-dispatch",
                ]
            } else {
                vec!["check-compiler-results", "recover-compiler-dispatch"]
            }
        );
        assert_eq!(result, json!({format!("units/{}",key(3)):[123]}));
        assert_eq!(schedule.receipts[&key(0)], "new");
        assert!(!schedule.receipts.contains_key(&key(1)));
        assert_eq!(
            schedule.receipts.get(&key(2)),
            matrix.then_some(&json!("sibling"))
        );
        assert_eq!(
            schedule.waiting,
            if matrix {
                [key(1), key(3)].into()
            } else {
                [key(1), key(2), key(3)].into()
            }
        );
    }
}

#[test]
fn broken_recovery_reply_cannot_publish_a_partial_snapshot() {
    let (plan, pending) = example(&[&[], &[0]], &[&[1]]);
    for (field, bad) in [
        ("received", json!([key(9)])),
        ("received", json!([key(0), key(0)])),
        ("received", json!([1])),
        ("waiting", json!([0])),
        ("lanes", json!([-1])),
        ("finished", json!(["x"])),
        ("counts", json!([])),
        ("attempts", json!(null)),
        ("error", json!(false)),
    ] {
        let mut schedule = Schedule::new(
            &plan,
            pending.clone(),
            json!({key(0):"preserved"}),
            &mut admit,
        )
        .unwrap();
        schedule.lanes.clear();
        let failed = vec![(91, 8, "shards".into(), vec![json!(0)], "failure".into())];
        let mut state = json!({"received":[],"waiting":[key(0),key(1)],"lanes":[0],"finished":[],"error":null,"counts":[1],"attempts":{"shards/0":[91]}});
        state[field] = bad;
        let result = recover_dispatch(
            &mut schedule,
            &failed,
            &Active::new(),
            json!({}),
            false,
            &mut |_| Ok((json!({}), Some(json!({"lanes":[0]})))),
            &mut |cmd, _| {
                assert_eq!(cmd, "recover-compiler-dispatch");
                Ok(state.clone())
            },
        );
        assert!(result.is_err(), "{field}");
        assert_eq!(
            json!(schedule.receipts),
            json!({key(0):"preserved"}),
            "{field}"
        );
        assert_eq!(schedule.waiting, [key(1)].into(), "{field}");
        assert!(
            schedule.lanes.is_empty() && schedule.finished.is_empty(),
            "{field}"
        );
    }
}

#[test]
fn recovery_commits_validated_state_even_when_attempts_run_out() {
    let (plan, pending) = example(&[&[], &[]], &[&[1]]);
    let mut schedule = Schedule::new(&plan, pending, json!({}), &mut admit).unwrap();
    schedule.waiting.clear();
    schedule.lanes.clear();
    let failed = vec![
        (13, 4, "units".into(), vec![json!(key(0))], "failure".into()),
        (14, 5, "shards".into(), vec![json!(0)], "failure".into()),
    ];
    let msg = "compiler units batch 4 ended failure; child runs [11, 12, 13]";
    let attempts = json!({format!("units/{}",key(0)):[11,12]});
    let err=recover_dispatch(&mut schedule,&failed,&Active::new(),attempts.clone(),true,&mut |phase|{
        assert_eq!(phase,"shards");
        Ok((json!({key(1):"ok"}),Some(json!({"lanes":[]}))))
    },&mut |cmd,req|match cmd {
        "check-compiler-results"=>Ok(Value::Null),
        "compiler-receipt-scopes"=>Ok(json!([[],[]])),
        "recover-compiler-dispatch"=>{
            assert_eq!(req["attempts"],attempts);
            Ok(json!({"received":[key(1)],"waiting":[key(0)],"lanes":[],"finished":[0],"error":msg,"counts":[1,0],"attempts":{format!("units/{}",key(0)):[11,12,13]}}))
        },
        _=>panic!("{cmd}"),
    }).unwrap_err();
    assert_eq!(err.to_string(), msg);
    assert_eq!(schedule.receipts[&key(1)], "ok");
    assert_eq!(schedule.waiting, [key(0)].into());
    assert_eq!(schedule.finished, [0].into());
}

#[test]
fn validation_and_scope_faults_stop_before_recovery_selection() {
    let (plan, pending) = example(&[&[], &[0]], &[&[1]]);
    let failed = vec![(91, 8, "units".into(), vec![json!(key(1))], "failure".into())];
    let commands = [
        "check-compiler-results",
        "compiler-receipt-scopes",
        "recover-compiler-dispatch",
    ];
    for stop in 0..=commands.len() {
        let mut schedule = Schedule::new(
            &plan,
            pending.clone(),
            json!({key(0):"previous"}),
            &mut admit,
        )
        .unwrap();
        schedule.waiting.clear();
        let mut seen = 0;
        let err = recover_dispatch(
            &mut schedule,
            &failed,
            &Active::new(),
            json!({}),
            true,
            &mut |_| {
                if stop == 0 {
                    Err("refresh failed".into())
                } else {
                    Ok((json!({key(0):"new"}), None))
                }
            },
            &mut |cmd, _| {
                assert_eq!(cmd, commands[seen]);
                seen += 1;
                if seen == stop {
                    Err(cmd.to_owned().into())
                } else if seen == 1 {
                    Ok(Value::Null)
                } else {
                    Ok(json!([[key(0)]]))
                }
            },
        )
        .unwrap_err();
        assert_eq!(
            err.to_string(),
            if stop == 0 {
                "refresh failed"
            } else {
                commands[stop - 1]
            }
        );
        assert_eq!(seen, stop);
        assert_eq!(schedule.receipts[&key(0)], "previous");
        assert!(schedule.waiting.is_empty());
    }
}

#[test]
fn compiler_cli_preserves_positive_limits_and_mode_exclusivity() {
    let flags = parse([
        "--matrix",
        "--plan=first",
        "--units-per-batch=64",
        "--max-active",
        "4",
        "--shards-per-batch",
        "4",
        "--pending=work",
        "--plan",
        "last",
        "--max-active=17",
    ])
    .unwrap();
    assert_eq!(flags.plan, Path::new("last"));
    assert_eq!(flags.pending.as_deref(), Some(Path::new("work")));
    assert_eq!(
        (
            flags.matrix,
            flags.prepare_only,
            flags.max_active,
            flags.units_per_batch,
            flags.shards_per_batch
        ),
        (true, false, Some(17), 64, 4)
    );
    for flag in ["--max-active", "--units-per-batch", "--shards-per-batch"] {
        for invalid in ["-1", "0", "18446744073709551616", "", "abc", "--matrix"] {
            assert!(
                parse(["--plan", "p", "--pending", "q", flag, invalid]).is_err(),
                "{flag} {invalid}"
            );
        }
    }
    for mask in 0..16 {
        let mut args = Vec::new();
        if mask & 1 != 0 {
            args.push("--prepare-only");
        }
        if mask & 2 != 0 {
            args.push("--plan=p");
        }
        if mask & 4 != 0 {
            args.push("--directory=h");
        }
        if mask & 8 != 0 {
            args.push("--pending=q");
        }
        let parsed = parse(args);
        assert_eq!(parsed.is_ok(), matches!(mask, 7 | 10), "{mask}");
    }
    assert!(parse(["--plan", "p", "--pending", "q", "--matrix=false"]).is_err());
    assert!(parse(["--plan", "p", "--pending", "q", "--unknown", "1"]).is_err());
}

#[test]
fn coordinator_preparation_and_dispatch_use_disjoint_commands() {
    use controller::execute_mode;
    use std::cell::RefCell;
    let calls = RefCell::new(Vec::new());
    for (path, fail, expected) in [
        (None, false, vec!["dispatch"]),
        (Some("scratch"), true, vec!["mkdir"]),
        (Some("scratch"), false, vec!["mkdir", "prepare"]),
    ] {
        calls.borrow_mut().clear();
        let result = execute_mode(
            "plan",
            path,
            |p| {
                assert_eq!(*p, "scratch");
                calls.borrow_mut().push("mkdir");
                if fail { Err("full") } else { Ok(()) }
            },
            |source, p| {
                assert_eq!((source, *p), ("plan", "scratch"));
                calls.borrow_mut().push("prepare");
                Err("pending failed")
            },
            |source| {
                assert_eq!(source, "plan");
                calls.borrow_mut().push("dispatch");
                Ok(())
            },
        );
        assert_eq!(*calls.borrow(), expected);
        assert_eq!(
            result,
            if fail {
                Err("full")
            } else if path.is_some() {
                Err("pending failed")
            } else {
                Ok(())
            }
        );
    }
    for (parent, attempt) in [(0, 1), (1, 0), (0, 0), (1, 1), (u64::MAX, 4)] {
        assert_eq!(
            controller::valid_parent(parent, attempt),
            parent != 0 && attempt != 0
        );
    }
}

#[test]
fn progress_fraction_uses_the_full_integer_range_and_never_rounds_up() {
    let mut report = Snapshot::new([usize::MAX, 3], [usize::MAX - 1, 1], usize::MAX);
    let message = report.lines(30.0, None);
    assert!(message.contains("[###################-]") && message.contains("(99.9%)"));
    assert!(message.contains("[######--------------] 1/3 (33.3%)"));
    let mut early = Snapshot::new([4, 4], [1, 2], 4);
    early.flying = [2, 1];
    let message = early.lines(7323.999, Some("failed"));
    assert!(message.contains("elapsed 2:02:03 | scheduling ETA stopped"));
    assert!(message.contains("1/4 (25.0%) | recovered at start 1 | in flight 2 | waiting 1"));
    assert!(message.contains("2/4 (50.0%) | recovered at start 2 | in flight 1 | waiting 1"));
}

#[test]
fn scheduler_estimate_needs_recent_progress_for_each_unfinished_counter() {
    let mut s = Snapshot::new([6, 3], [0, 0], 6);
    for (now, counts, expected) in [
        (0.0, [0, 0], "sampling"),
        (29.999, [1, 1], "sampling"),
        (30., [1, 1], "sampling"),
        (59.999, [2, 1], "sampling"),
        (60., [2, 1], "~2m at recent unit/lane rates"),
        (300., [2, 1], "~10m at recent unit/lane rates"),
        (300.001, [2, 1], "sampling"),
        (331., [3, 2], "~6m at recent unit/lane rates"),
        (361., [3, 1], "sampling"),
        (421., [4, 3], "~2m at recent unit/lane rates"),
        (1021.1, [5, 3], "sampling"),
        (1022., [6, 3], "0m"),
    ] {
        assert_eq!(s.eta(now, counts), expected, "at {now}");
    }
    let mut t = Snapshot::new([10, 0], [2, 0], 10);
    assert_eq!(t.eta(0., [2, 0]), "sampling");
    assert_eq!(t.eta(300., [3, 0]), "~35m at recent unit/lane rates");
    assert_eq!(t.eta(600., [7, 0]), "~6m at recent unit/lane rates");
    assert_eq!(t.eta(601., [8, 0]), "~3m at recent unit/lane rates");
}

#[test]
fn heartbeat_does_not_infer_completions_or_hide_immediate_changes() {
    use controller::{begin_report, count_matches};
    let mut last = None;
    for (ns, changed, end, want) in [
        (0, false, false, true),
        (59_999_999_999, false, false, false),
        (60_000_000_000, false, false, true),
        (60_000_000_001, true, false, true),
        (60_000_000_002, false, true, true),
    ] {
        let before = last;
        assert_eq!(begin_report(&mut last, ns, changed, end), want);
        assert_eq!(last, if want { Some(ns) } else { before });
    }
    for (hits, done, active) in [
        (&[][..], 0, 0),
        (&[true, false, true, false, true][..], 3, 2),
        (&[true, true][..], 2, 0),
    ] {
        assert_eq!(count_matches(hits, true), done);
        assert_eq!(count_matches(hits, false), active);
    }
}

struct InventoryMock {
    events: Vec<&'static str>,
    embedded: Option<u8>,
    fail: Option<&'static str>,
}
impl InventoryMock {
    fn observe(&mut self, name: &'static str) -> std::result::Result<(), &'static str> {
        self.events.push(name);
        if self.fail == Some(name) {
            Err(name)
        } else {
            Ok(())
        }
    }
}

impl controller::InventoryIo for InventoryMock {
    type Row = u8;
    type Error = &'static str;
    fn check(&mut self) -> std::result::Result<(), Self::Error> {
        self.observe("check")
    }
    fn pending(&mut self) -> std::result::Result<(u8, Option<u8>), Self::Error> {
        self.observe("pending")?;
        Ok((11, self.embedded))
    }
    fn save_receipts(&mut self) -> std::result::Result<(), Self::Error> {
        self.observe("save")
    }
    fn read_receipts(&mut self) -> std::result::Result<u8, Self::Error> {
        self.observe("read")?;
        Ok(22)
    }
    fn lanes(&mut self) -> std::result::Result<u8, Self::Error> {
        self.observe("lanes")?;
        Ok(33)
    }
    fn resumed(&mut self) -> std::result::Result<(u8, u8), Self::Error> {
        self.observe("resume")?;
        Ok((44, 55))
    }
}

#[test]
fn dispatch_checks_source_before_pending_and_keeps_embedded_empty_receipts() {
    use controller::dispatch_inputs;
    for (embedded, expected, events) in [
        (Some(0), (11, 0, true), vec!["check", "pending"]),
        (Some(77), (11, 77, true), vec!["check", "pending"]),
        (
            None,
            (11, 22, false),
            vec!["check", "pending", "save", "read"],
        ),
    ] {
        for i in 0..=events.len() {
            let mut io = InventoryMock {
                events: vec![],
                embedded,
                fail: events.get(i).copied(),
            };
            let out = dispatch_inputs(&mut io);
            assert_eq!(out, io.fail.map_or(Ok(expected), Err));
            assert_eq!(io.events, events[..(i + 1).min(events.len())]);
        }
    }
}

#[test]
fn refresh_pins_the_prepared_shard_snapshot_but_unit_failures_only_read_receipts() {
    use controller::refresh_inventory;
    for (phase, prepared, expected, events) in [
        ("units", true, (22, None), vec!["save", "read"]),
        ("units", false, (22, None), vec!["save", "read"]),
        ("shards", true, (44, Some(55)), vec!["resume"]),
        (
            "shards",
            false,
            (22, Some(33)),
            vec!["save", "lanes", "read"],
        ),
    ] {
        for i in 0..=events.len() {
            let mut io = InventoryMock {
                events: vec![],
                embedded: None,
                fail: events.get(i).copied(),
            };
            let out = refresh_inventory(&mut io, phase, prepared);
            assert_eq!(out, io.fail.map_or(Ok(expected), Err));
            assert_eq!(io.events, events[..(i + 1).min(events.len())]);
        }
    }
}

struct SessionMock {
    events: Vec<&'static str>,
    fail: Vec<&'static str>,
}
impl SessionMock {
    fn record(&mut self, s: &'static str) -> std::result::Result<(), &'static str> {
        self.events.push(s);
        if self.fail.contains(&s) {
            Err(s)
        } else {
            Ok(())
        }
    }
}
impl controller::SessionIo for SessionMock {
    type Heartbeat = u64;
    type Error = &'static str;
    fn report(&mut self, label: Option<&'static str>) -> std::result::Result<(), Self::Error> {
        self.record(label.unwrap_or("initial"))
    }
    fn start(&mut self) -> u64 {
        self.events.push("start");
        901
    }
    fn assign(&mut self) -> std::result::Result<(), Self::Error> {
        self.record("work")
    }
    fn join(&mut self, h: u64) -> std::result::Result<(), Self::Error> {
        assert_eq!(h, 901);
        self.record("join")
    }
}

#[test]
fn session_stops_the_same_heartbeat_before_reporting_any_terminal_state() {
    use controller::run_session;
    for (waiting, lanes) in [(0, 0), (1, 0), (0, 1), (usize::MAX, usize::MAX)] {
        let mut session = SessionMock {
            events: vec![],
            fail: vec![],
        };
        assert_eq!(run_session(&mut session, waiting, lanes), Ok(()));
        if (waiting, lanes) == (0, 0) {
            assert_eq!(session.events, ["initial", "start", "join", "complete"]);
        } else {
            assert_eq!(
                session.events,
                ["initial", "start", "work", "join", "complete"]
            );
        }
    }
}

#[test]
fn failed_dispatch_is_joined_and_cannot_report_success() {
    use controller::run_session;
    for (fail, expected, events) in [
        (vec!["initial"], "initial", vec!["initial"]),
        (
            vec!["work"],
            "work",
            vec!["initial", "start", "work", "join", "failed"],
        ),
        (
            vec!["work", "join"],
            "join",
            vec!["initial", "start", "work", "join"],
        ),
        (
            vec!["join"],
            "join",
            vec!["initial", "start", "work", "join"],
        ),
        (
            vec!["complete"],
            "complete",
            vec!["initial", "start", "work", "join", "complete"],
        ),
        (
            vec!["work", "failed"],
            "failed",
            vec!["initial", "start", "work", "join", "failed"],
        ),
    ] {
        let mut session = SessionMock {
            events: vec![],
            fail,
        };
        assert_eq!(run_session(&mut session, 0, 1), Err(expected));
        assert_eq!(session.events, events);
    }
}

#[test]
fn only_owned_successful_jobs_fetch_and_accept_artifacts() {
    use controller::{JobFault::*, job_success, process_job};
    use std::cell::RefCell;
    for (owned, assigned, label, fault, expected, events) in [
        (false, true, "success", "", Err(Unexpected), vec![]),
        (true, false, "success", "", Err(Unassigned), vec!["remove"]),
        (true, true, "cancelled", "", Ok(Some(42)), vec!["remove"]),
        (true, true, "failure", "", Ok(Some(42)), vec!["remove"]),
        (
            true,
            true,
            "success",
            "read",
            Err(Artifact("read")),
            vec!["remove", "read"],
        ),
        (
            true,
            true,
            "success",
            "accept",
            Err(Artifact("accept")),
            vec!["remove", "read", "accept"],
        ),
        (
            true,
            true,
            "success",
            "",
            Ok(None),
            vec!["remove", "read", "accept"],
        ),
    ] {
        let log = RefCell::new(vec![]);
        let out = process_job(
            owned,
            job_success(label),
            || {
                log.borrow_mut().push("remove");
                assigned.then_some(42)
            },
            || {
                log.borrow_mut().push("read");
                if fault == "read" { Err("read") } else { Ok(77) }
            },
            |assignment, row| {
                log.borrow_mut().push("accept");
                assert_eq!((assignment, row), (42, 77));
                if fault == "accept" {
                    Err("accept")
                } else {
                    Ok(())
                }
            },
        );
        assert_eq!(out, expected);
        assert_eq!(log.into_inner(), events);
    }
}

struct WaveMock {
    log: Vec<&'static str>,
    fail: Option<&'static str>,
    duplicate: bool,
}
impl WaveMock {
    fn visit(&mut self, op: &'static str) -> std::result::Result<(), &'static str> {
        self.log.push(op);
        if self.fail == Some(op) {
            Err(op)
        } else {
            Ok(())
        }
    }
}
impl controller::WaveIo for WaveMock {
    type Group = u8;
    type Scopes = u8;
    type Jobs = u64;
    type Error = &'static str;
    fn scopes(&mut self, g: &[u8]) -> std::result::Result<u8, Self::Error> {
        self.visit("scopes")?;
        assert_eq!(g, [1, 3]);
        Ok(7)
    }
    fn assign(&mut self, serial: u64, g: Vec<u8>, s: u8) -> std::result::Result<u64, Self::Error> {
        self.visit("assign")?;
        assert_eq!((serial, g, s), (80, vec![1, 3], 7));
        Ok(81)
    }
    fn submit(&mut self, a: &u64, m: bool) -> std::result::Result<(u64, bool), Self::Error> {
        self.visit("submit")?;
        assert_eq!((*a, m), (81, true));
        Ok((991, self.duplicate))
    }
    fn remember(&mut self, a: u64, id: u64) -> std::result::Result<(u64, u64), Self::Error> {
        self.visit("remember")?;
        assert_eq!((a, id), (81, 991));
        Ok((82, 2))
    }
}
#[test]
fn duplicate_child_never_replaces_active_jobs_or_reposts() {
    use controller::{WaveFault::*, send_wave};
    let mut io = WaveMock {
        log: vec![],
        fail: None,
        duplicate: true,
    };
    assert_eq!(send_wave(&mut io, 80, vec![], true), Ok(None));
    assert_eq!(send_wave(&mut io, 80, vec![1, 3], false), Err(NotSingle));
    assert!(io.log.is_empty());
    assert_eq!(send_wave(&mut io, 80, vec![1, 3], true), Err(Duplicate));
    assert_eq!(io.log, ["scopes", "assign", "submit"]);
}

#[test]
fn waves_preserve_assignment_order_and_the_first_transport_failure() {
    use controller::{WaveFault::*, send_wave};
    let calls = ["scopes", "assign", "submit", "remember"];
    for i in 0..=calls.len() {
        let mut io = WaveMock {
            log: vec![],
            fail: calls.get(i).copied(),
            duplicate: false,
        };
        let r = send_wave(&mut io, 80, vec![1, 3], true);
        assert_eq!(r, io.fail.map_or(Ok(Some((82, 2))), |why| Err(Io(why))));
        assert_eq!(io.log, calls[..(i + 1).min(calls.len())]);
    }
}

#[derive(Default)]
struct RoundMock {
    events: Vec<&'static str>,
    requests: Vec<(u64, u64)>,
    fail: Option<usize>,
    reply: controller::Planned,
    completed: bool,
    failed: bool,
}
impl RoundMock {
    fn record(&mut self, name: &'static str) -> std::result::Result<(), &'static str> {
        self.events.push(name);
        if self.fail == Some(self.events.len()) {
            Err(name)
        } else {
            Ok(())
        }
    }
}
impl controller::RoundIo for RoundMock {
    type Error = &'static str;
    fn plan(&mut self, n: u64, k: u64) -> std::result::Result<controller::Planned, Self::Error> {
        self.requests.push((n, k));
        self.record("plan")?;
        Ok(self.reply)
    }
    fn progress(&mut self, changed: bool) -> std::result::Result<(), Self::Error> {
        self.record(if changed { "progress" } else { "unchanged" })
    }
    fn poll(&mut self) -> std::result::Result<(bool, bool), Self::Error> {
        self.record("poll")?;
        Ok((self.completed, self.failed))
    }
    fn recover(&mut self) -> std::result::Result<(), Self::Error> {
        self.record("recover")
    }
    fn pause(&mut self, seconds: u64) {
        assert_eq!(seconds, 30);
        self.events.push("pause");
    }
}

#[test]
fn again_appends_batches_before_polling_then_resets_only_the_wave_count() {
    use controller::{Cursor::*, dispatch_step};
    let mut io = RoundMock {
        reply: (Some((256, 256)), true, true),
        ..Default::default()
    };
    assert_eq!(dispatch_step(&mut io, Round(0), 0, 0, 0), Ok(None));
    assert_eq!(
        dispatch_step(&mut io, Round(0), 500, 0, 0),
        Ok(Some(Again(256, 256)))
    );
    assert_eq!(io.events, ["plan"]);
    io.reply = (Some((500, 500)), false, true);
    assert_eq!(
        dispatch_step(&mut io, Again(256, 256), 244, 0, 256),
        Ok(Some(Round(500)))
    );
    assert_eq!(
        io.events,
        ["plan", "plan", "progress", "poll", "unchanged", "pause"]
    );
    io.events.clear();
    io.reply = (None, true, true);
    io.completed = true;
    assert_eq!(
        dispatch_step(&mut io, Round(500), 0, 0, 500),
        Ok(Some(Round(500)))
    );
    assert_eq!(io.events, ["plan", "poll", "progress"]);
    assert_eq!(io.requests, [(0, 0), (256, 256), (500, 0)]);
}

#[test]
fn only_unfinished_quiet_waves_pause_and_failures_refresh_before_progress() {
    use controller::{Cursor::*, dispatch_step};
    for wait in [true, false] {
        for (completed, failed) in [(true, true), (true, false), (false, false)] {
            let mut io = RoundMock {
                reply: (Some((101, 1)), false, wait),
                completed,
                failed,
                ..Default::default()
            };
            assert_eq!(
                dispatch_step(&mut io, Round(100), 0, 1, 0),
                Ok(Some(Round(101)))
            );
            assert_eq!(io.requests, [(100, 0)]);
            let mut events = vec!["plan", "poll"];
            if failed {
                events.push("recover");
            }
            events.push(if completed { "progress" } else { "unchanged" });
            if wait && !completed {
                events.push("pause");
            }
            assert_eq!(io.events, events);
        }
    }
}

#[test]
fn any_wave_error_stops_before_the_next_round() {
    use controller::{Cursor::*, dispatch_step};
    let expected = ["plan", "progress", "poll", "recover", "progress"];
    for i in 0..expected.len() {
        let mut io = RoundMock {
            fail: Some(i + 1),
            reply: (Some((2, 2)), false, true),
            failed: true,
            completed: true,
            ..Default::default()
        };
        assert_eq!(dispatch_step(&mut io, Round(0), 7, 0, 0), Err(expected[i]));
        assert_eq!(io.events, expected[..=i]);
        assert_eq!(io.requests, [(0, 0)]);
    }
}

#[test]
fn partial_wave_retains_only_the_failed_job_for_refresh() {
    let mut failures = vec![];
    let mut completed = false;
    controller::record_outcome(
        &mut failures,
        &mut completed,
        52,
        7,
        "failure",
        Some(("units", vec![11, 12])),
    );
    assert!(completed);
    completed = false;
    controller::record_outcome(&mut failures, &mut completed, 52, 8, "success", None);
    assert!(completed);
    assert_eq!(failures, [(52, 7, "units", vec![11, 12], "failure")]);
}
