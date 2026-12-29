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
