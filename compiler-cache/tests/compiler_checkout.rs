#![cfg(not(verus_keep_ghost))]

//! Exercise the publication binary with a private PATH containing only Rust mocks.
//! Receipt doubles from trureturing-harness-lean PRs #972 (d082fbc4) and #973 (b4e5aa48).
//! Retain the standalone lane and legacy worker cases from 0932320c.
#[path = "fixtures/checkout.rs"]
mod checkout;

use checkout::Fixture;
use serde_json::{Value, json};
use std::{
    env, fs,
    io::{self, Write},
    os::unix::fs::symlink,
    path::Path,
    process::{self, Command},
};

const REPO: &str = "the-omega-institute/trureturing";
const SOURCE: &str = "1234567890abcdef1234567890abcdef12345678";

fn fixture(case: &str) -> Fixture {
    let d = Fixture::new(case);
    for name in ["git", "gh", "node", "python3"] {
        symlink(env::current_exe().unwrap(), d.0.join(name)).unwrap();
    }
    d
}

fn command(d: &Fixture, op: &str) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
    cmd.current_dir(&d.0)
        .arg(op)
        .env_clear()
        .env("PATH", &d.0)
        .env("HOME", &d.0)
        .env("TMPDIR", &d.0)
        .env("RUNNER_TEMP", &d.0);
    cmd
}

fn pending_compiler_lanes() {
    let dir = fixture("pending-compiler");
    dir.file("Trureturing.lean", "");
    let source = SOURCE;
    let tag = format!("lean-modules-{source}");
    dir.file(
        "release",
        json!({"tag_name":tag,"draft":false,"assets":[]}).to_string(),
    );
    let run = |plan: &Value, resume: bool, success: bool| {
        let mut cmd = command(&dir, "compiler-pending-shards");
        cmd.arg(dir.file("plan", plan.to_string()));
        if resume {
            cmd.arg("--resume");
        }
        let result = cmd.output().unwrap();
        assert_eq!(result.status.success(), success, "{result:?}");
        if !success {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let mut plan = json!({"source":source,"version":tag,"schema":"lean-module-shards-v1","kind":"compiler",
        "mathlib":"mathlib","targets":{},"shards":{},"inherited":{},"lanes":[["A"],["B"],["C"]],
        "compiler_dag":{"units":{},"seeds":{"owners":{},"rows":{}}}});
    for (name, deps) in [("A", json!([])), ("B", json!(["A"])), ("C", json!(["B"]))] {
        let key = format!("mathlib-{name}.tar.gz");
        plan["targets"][name] = json!({"shard":name,"key":name});
        plan["shards"][name] =
            json!({"key":key,"asset":key,"members":[name],"fingerprint":"b".repeat(64)});
        plan["compiler_dag"]["units"][name] = json!({"deps":deps,"members":[name]});
    }
    let mut warm = plan["shards"]["B"].clone();
    warm["version"] = json!(tag);
    warm["sha256"] = json!("c".repeat(64));
    warm["bytes"] = json!(120);
    plan["inherited"]["B"] = warm.clone();
    let layout = |value: &Value, lane: &str, receipts: Value, ok: bool| {
        let result = command(&dir, "compiler-lane-layout")
            .arg(dir.file("lane-plan", value.to_string()))
            .arg(lane)
            .arg(dir.file("receipts", receipts.to_string()))
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{result:?}");
        if !ok {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let mut task = plan.clone();
    task["lanes"] = json!([["C", "B"], ["A"]]);
    let expected = json!({"lane":0,"assigned":["C","B"],"pending":["C"],"splits":{},
        "shards":{"C":task["shards"]["C"],"B":task["shards"]["B"]},"complete":{"B":warm}});
    assert_eq!(layout(&task, "0", json!({}), true), expected);
    for lane in ["-1", "2", "1.5"] {
        layout(&task, lane, json!({}), false);
    }
    layout(&task, "0", json!({"unknown":{}}), false);
    task["lanes"][0] = json!(["C", "C"]);
    layout(&task, "0", json!({}), false);
    task["lanes"][0] = json!(["unknown"]);
    layout(&task, "0", json!({}), false);
    task["lanes"][0] = json!(["B"]);
    task["compiler_dag"]["coherent"] = json!(true);
    let done = layout(&task, "0", json!({}), true);
    assert_eq!(done["pending"], json!([]));
    assert_eq!(done["shards"], json!({"B":warm}));
    let run_lane = |plan: &Value| {
        command(&dir, "run-compiler-shard-lane")
            .arg(dir.file("lane-plan", plan.to_string()))
            .arg("0")
            .arg(dir.file("receipts", "{}"))
            .output()
            .unwrap()
    };
    let empty = run_lane(&task);
    assert!(empty.status.success(), "{empty:?}");
    let batch = |input: &Value, assignment: Value, expected: bool| {
        let receipt = dir.0.join("batch-result.json");
        let prior = fs::read(&receipt).ok();
        let out = Command::new(
            std::env::var_os("STAGED_PUBLICATION_BINARY")
                .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-compiler-publication").into()),
        )
        .env_clear()
        .current_dir(&dir.0)
        .env("PATH", &dir.0)
        .env("HOME", &dir.0)
        .env("TMPDIR", &dir.0)
        .env("RUNNER_TEMP", &dir.0)
        .arg("run-compiler-shard-batch")
        .arg(dir.file("batch-plan", input.to_string()))
        .arg(dir.file("batch-assignment", assignment.to_string()))
        .arg(dir.file("receipts", "{}"))
        .arg(&receipt)
        .output()
        .unwrap();
        assert_eq!(out.status.success(), expected, "{out:?}");
        if let Some(bytes) = prior {
            assert!(!expected);
            assert_eq!(fs::read(&receipt).unwrap(), bytes);
            return;
        }
        assert_eq!(receipt.exists(), expected);
        if expected {
            assert_eq!(
                serde_json::from_slice::<Value>(&fs::read(&receipt).unwrap()).unwrap(),
                json!({"lanes":assignment})
            );
            fs::remove_file(receipt).unwrap();
        }
    };
    batch(&task, json!([0]), true);
    batch(&task, json!([0, 1]), false);
    for invalid in [
        json!([]),
        json!([0, 0]),
        json!([0, 2]),
        json!([-1]),
        json!(["0"]),
    ] {
        batch(&task, invalid, false);
    }
    batch(&plan, json!([0]), false);
    fs::create_dir_all(dir.0.join("tools/scripts/worktree")).unwrap();
    fs::create_dir_all(dir.0.join("Meta")).unwrap();
    dir.file(
        "Meta/tools-release.json",
        json!({"sha256":"d".repeat(64)}).to_string(),
    );
    dir.file("tools/scripts/worktree/lean_module_cache.py", "");
    dir.file("tools/.release-sha256", "e".repeat(64));
    batch(&plan, json!([0]), false);
    dir.file("tools/.release-sha256", format!("{}\n", "d".repeat(64)));
    batch(&plan, json!([0, 3]), false);
    let mut malformed = plan.clone();
    malformed["compiler_dag"]["coherent"] = json!("false");
    batch(&malformed, json!([0]), false);
    let existing = dir.file("batch-result.json", "original");
    batch(&plan, json!([1]), false);
    fs::remove_file(existing).unwrap();
    batch(&task, json!([0]), true);
    assert!(!dir.0.join("lanes").exists());
    batch(&plan, json!([1, 0]), true);
    batch(&plan, json!([0, 2, 1]), false);
    assert_eq!(
        fs::read_to_string(dir.0.join("lanes")).unwrap(),
        "1\n0\n0\n2\n"
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&empty.stdout).unwrap(),
        json!({"compiled_modules":0,"saved_shards":0})
    );
    for lanes in [json!([["B"], ["B"]]), json!([["C"]]), json!([["B", "C"]])] {
        let mut invalid = task.clone();
        invalid["lanes"] = lanes;
        let result = run_lane(&invalid);
        assert!(
            !result.status.success() && result.stdout.is_empty(),
            "{result:?}"
        );
    }
    let pending =
        json!({"lanes":[0,2],"units":["A","B","C"],"lane_units":{"0":["A"],"2":["A","B","C"]}});
    assert_eq!(run(&plan, false, true), pending);
    let resumed = run(&plan, true, true);
    assert_eq!(
        resumed["pending"],
        json!({"lanes":[0,2],"units":["A","C"],"lane_units":{"0":["A"],"2":["A","C"]}})
    );
    let dag = &resumed["resume_plan"]["compiler_dag"];
    assert_eq!(dag["units"]["C"]["deps"], json!(["A"]));
    assert_eq!(dag["units"]["A"]["next"], json!(["C"]));
    assert!(dag["units"].get("B").is_none());
    let owner = format!("{tag}/mathlib-B.tar.gz");
    assert_eq!(dag["seeds"]["owners"]["B"], owner);
    assert_eq!(dag["seeds"]["rows"][owner], warm);
    plan["compiler_dag"]["coherent"] = json!(true);
    let resumed = run(&plan, true, true);
    assert_eq!(resumed["resume_plan"], plan);
    let mut coherent = pending;
    coherent["receipts"] = json!({});
    assert_eq!(resumed["pending"], coherent);
    plan["compiler_dag"]["units"]["A"]["deps"] = json!(["C"]);
    run(&plan, true, false);
    plan["compiler_dag"]["coherent"] = json!(false);
    run(&plan, true, false);
    plan["source"] = json!("b".repeat(40));
    run(&plan, false, false);
}

fn compiler_unit_receipts() {
    let dir = fixture("unit-receipts");
    let source = SOURCE;
    let version = format!("lean-modules-{source}");
    let invoke = |plan: &Value| {
        command(&dir, "compiler-receipts")
            .arg(dir.file("plan", plan.to_string()))
            .output()
            .unwrap()
    };
    let run = |plan: &Value| {
        let result = invoke(plan);
        assert!(result.status.success(), "{result:?}");
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler","version":version,"source":source});
    dir.file("Trureturing.lean", "changed");
    let dirty = invoke(&plan);
    assert_eq!(dirty.status.code(), Some(1));
    assert!(dirty.stdout.is_empty());
    assert!(String::from_utf8_lossy(&dirty.stderr).contains("compiler inputs differ"));
    dir.file("Trureturing.lean", "");
    assert_eq!(run(&plan), json!({}));
    plan["compiler_dag"] = json!({"units":{},"coherent":true});
    assert_eq!(run(&plan), json!({}));
    let key = "e".repeat(64);
    let asset = format!("compiler-unit-{key}.tar.gz");
    let tag = format!("{version}-part-10000009");
    let digest = "b".repeat(64);
    plan["compiler_dag"] =
        json!({"units":{(key.clone()):{"asset":asset,"members":["C","A"],"part":10000002}}});
    dir.file(
        "receipt-units",
        json!([{"id":key,"sha256":digest,"bytes":12}]).to_string(),
    );
    let mut row = json!({"key":asset,"asset":asset,"fingerprint":key,"members":["A","C"],"artifact_kind":"compiler","version":"actions-cache","sha256":digest,"bytes":12});
    assert_eq!(run(&plan), json!({(key.clone()):row}));
    dir.file("receipt-units", "invalid");
    let invalid = invoke(&plan);
    assert_eq!(invalid.status.code(), Some(1));
    assert!(invalid.stdout.is_empty());
    dir.file("receipt-units", "[]");
    dir.file(
        "receipt-tags",
        json!([{"ref":format!("refs/tags/{tag}")}]).to_string(),
    );
    dir.file("release",json!({"tag_name":tag,"draft":false,"assets":[{"name":asset,"digest":format!("sha256:{digest}"),"state":"uploaded","size":52}]}).to_string());
    row["version"] = json!(tag);
    row["bytes"] = json!(52);
    for part in [10000009, 10000002, 10000001] {
        plan["compiler_dag"]["units"][&key]["part"] = json!(part);
        assert_eq!(
            run(&plan),
            if part == 10000001 {
                json!({})
            } else {
                json!({(key.clone()):row})
            }
        );
    }
}

fn append(file: &str, line: &str) {
    writeln!(
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(file)
            .unwrap(),
        "{line}"
    )
    .unwrap();
}

fn send(file: &str) {
    io::stdout().write_all(&fs::read(file).unwrap()).unwrap();
}

fn git(args: &[&str]) {
    match args {
        [
            "--no-optional-locks",
            "-C",
            ".",
            "rev-parse",
            "--verify",
            "HEAD",
        ] => println!("{SOURCE}"),
        [
            "--no-optional-locks",
            "-C",
            ".",
            "status",
            "--porcelain=v1",
            "--untracked-files=all",
            "--",
            paths @ ..,
        ] => {
            assert_eq!(
                paths,
                [
                    "*.lean",
                    "lean-toolchain",
                    "*lake-manifest.json",
                    "*lakefile.toml",
                    "Meta/tools-release.json",
                    "lean-report-inputs.json",
                    "src/D5Checks/*.py",
                    "src/OmegaChecks/*.py"
                ]
            );
            if !fs::read("Trureturing.lean").unwrap().is_empty() {
                println!(" M Trureturing.lean");
            }
        }
        _ => panic!("unexpected git {args:?}"),
    }
}

fn node(args: &[&str]) {
    match args {
        [
            ".github/actions/lean-cache-shards/run.mjs",
            "compiler-cache-list",
            "unit",
            path,
        ] => {
            if Path::new("receipt-units").exists() {
                fs::copy("receipt-units", path).unwrap();
            } else {
                fs::write(path, "[]").unwrap();
            }
        }
        _ => panic!("unexpected node {args:?}"),
    }
}

fn gh(args: &[&str]) {
    assert_eq!(env::var("GH_HOST").unwrap(), "github.com");
    assert_eq!(env::var("GH_PROMPT_DISABLED").unwrap(), "1");
    let tag = format!("lean-modules-{SOURCE}");
    match args {
        ["api", "--allow-escape-sequences", uri] => {
            let path = uri.strip_prefix(&format!("repos/{REPO}/")).unwrap();
            if Path::new("receipt-units").exists() {
                if path == format!("git/matching-refs/tags/{tag}-part-") {
                    send("receipt-tags");
                } else {
                    assert_eq!(path, format!("releases/tags/{tag}-part-10000009"));
                    send("release");
                }
                return;
            }
            if path == format!("git/matching-refs/tags/{tag}-part-") {
                print!("[]");
            } else {
                assert_eq!(path, format!("releases/tags/{tag}"));
                send("release");
            }
        }
        _ => panic!("unexpected gh {args:?}"),
    }
}

// #631 invokes the historical worker only for non-coherent plans.
fn historical_worker(args: &[&str]) {
    let [
        "-B",
        "tools/scripts/worktree/lean_module_cache.py",
        "worker",
        "--plan",
        plan,
        "--lane",
        lane,
        "--receipts",
        receipts,
        "--output",
        output,
    ] = args
    else {
        panic!("unexpected worker {args:?}");
    };
    let root = env::current_dir().unwrap();
    assert_eq!(Path::new(plan), root.join("batch-plan"));
    assert_eq!(Path::new(receipts), root.join("receipts"));
    assert_eq!(
        Path::new(output),
        root.join(format!("compiler-shards-{lane}"))
    );
    append("lanes", lane);
    if *lane == "2" {
        process::exit(1);
    }
}

fn main() {
    let argv: Vec<_> = env::args().collect();
    let args: Vec<_> = argv[1..].iter().map(String::as_str).collect();
    match Path::new(&argv[0]).file_name().unwrap().to_str().unwrap() {
        "git" => git(&args),
        "node" => node(&args),
        "gh" => gh(&args),
        "python3" => historical_worker(&args),
        name if name.starts_with("compiler_checkout-") => {
            compiler_unit_receipts();
            pending_compiler_lanes();
            println!("Compiler unit receipts and pending compiler lanes passed");
        }
        name => panic!("unexpected command {name}"),
    }
}
