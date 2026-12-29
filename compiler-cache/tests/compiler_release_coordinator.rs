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
