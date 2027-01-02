#![cfg(not(verus_keep_ghost))]

//! Exercise the publication binary with a private PATH containing only Rust mocks.
//! Receipt doubles from trureturing-harness-lean PRs #972 (d082fbc4) and #973 (b4e5aa48).
//! Retain the standalone lane and legacy worker cases from 0932320c.
#[path = "fixtures/checkout.rs"]
mod checkout;
#[path = "fixtures/promotion.rs"]
mod promotion;
#[path = "fixtures/staged.rs"]
mod staged;

use checkout::Fixture;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{self, Write},
    os::unix::fs::symlink,
    path::Path,
    process::{self, Command},
};

const REPO: &str = match option_env!("LEAN_CACHE_REPOSITORY") {
    Some(repo) => repo,
    None => "the-omega-institute/trureturing",
};
const BRANCH: &str = match option_env!("LEAN_CACHE_BRANCH") {
    Some(branch) => branch,
    None => "dev",
};
const SOURCE: &str = "1234567890abcdef1234567890abcdef12345678";

fn fixture(case: &str) -> Fixture {
    let d = Fixture::new(case);
    for name in ["git", "gh", "node", "python3", "zstd", "curl"] {
        symlink(env::current_exe().unwrap(), d.0.join(name)).unwrap();
    }
    d
}

fn command(d: &Fixture, op: &str) -> Command {
    program_command(d, op, PUBLISHER)
}

fn program_command(d: &Fixture, op: &str, program: &str) -> Command {
    let mut cmd = Command::new(program);
    cmd.current_dir(&d.0)
        .arg(op)
        .env_clear()
        .env("GITHUB_REPOSITORY", REPO)
        .env("GITHUB_REF", format!("refs/heads/{BRANCH}"))
        .env("GITHUB_EVENT_NAME", "push")
        .env("GITHUB_REF_PROTECTED", "true")
        .env("STRATALINT_CACHE_WRITES", "true")
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/.github/workflows/cache-release-publish.yml@refs/heads/{BRANCH}"),
        )
        .env("PATH", &d.0)
        .env("HOME", &d.0)
        .env("TMPDIR", &d.0)
        .env("RUNNER_TEMP", &d.0);
    if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
        cmd.env(
            "LEAN_CACHE_ACTION_PATH",
            env::var_os("LEAN_CACHE_ACTION_PATH")
                .expect("bound replay requires the pinned actions/cache dist as input"),
        )
        .env("ACTIONS_CACHE_SERVICE_V2", "true")
        .env("ACTIONS_RESULTS_URL", "https://fixture.invalid")
        .env("ACTIONS_RUNTIME_TOKEN", "fixture");
    }
    cmd
}

// trureturing-harness-lean #1116, 66a89cea, compiler-only replay cases.
// Use the installed controller name and its repository and branch bindings.
const PLAN: &str = "compiler-plan-v2.json";
const LAYOUT: &str = "publication-layout.json";
const PLAN_ACTION: &str = "module-plan";
const PUBLISHER: &str = env!("CARGO_BIN_EXE_trureturing-compiler-publication");

fn check_action_inputs(d: &Fixture, compiler: &impl Fn() -> Command) {
    // A valid saved plan is available if any of these checks is skipped.
    let extra = compiler().arg("--unexpected").output().unwrap();
    assert!(
        matches!(extra.status.code(), Some(1 | 2)) && extra.stdout.is_empty(),
        "{extra:?}"
    );
    for (key, value) in [
        ("INPUT_KIND", None),
        ("INPUT_KIND", Some("")),
        ("INPUT_KIND", Some("other")),
        ("INPUT_KIND", Some("report")),
        ("GITHUB_REPOSITORY", Some("different/owner")),
        ("GITHUB_EVENT_NAME", Some("pull_request")),
        ("GITHUB_REF", Some("refs/heads/topic")),
        ("STRATALINT_CACHE_WRITES", Some("false")),
        ("LEAN_COMPILER_WORKERS", Some("0")),
        ("LEAN_COMPILER_WORKERS", Some("9007199254740992")),
    ] {
        let mut cmd = compiler();
        if let Some(value) = value {
            cmd.env(key, value);
        } else {
            cmd.env_remove(key);
        }
        let out = cmd.output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{key}={value:?}: {out:?}");
        assert!(out.stdout.is_empty());
    }
    assert!(!d.0.join("calls").exists());
    assert!(fs::read(d.0.join("outputs")).unwrap().is_empty());
}

fn replay_saved_compiler_plan(program: &str, op: &str) -> usize {
    let source = SOURCE;
    let tag = format!("lean-modules-{source}");
    let action = op == PLAN_ACTION;
    let mut cases = vec![
        ("work", 0),
        ("empty", 0),
        ("absent", 3),
        ("no-asset", 3),
        ("starter", 3),
        ("unprotected", 1),
        ("wrong-kind", 1),
        ("wrong-tag", 1),
        ("wrong-source", 1),
        ("non-object", 1),
        ("missing-source", 1),
        ("invalid-source", 1),
        ("wrong-schema", 1),
        ("bad-lanes", 1),
        ("bad-shards", 1),
        ("occupied", 1),
        ("corrupt", 1),
        ("wrong-digest", 1),
        ("above-old-limit", 1),
        ("at-plan-limit", 1),
        ("over-plan-limit", 1),
        ("unknown-size", 1),
        ("zero-uploaded", 1),
        ("failed", 1),
        ("bad-release", 1),
        ("bad-capacity", 1),
        ("dirty", 1),
        ("moved", 1),
        ("during-download", 1),
    ];
    if action {
        cases.extend([
            ("denied", 1),
            ("asset-error", 1),
            ("truncated", 1),
            ("short-json", 1),
            ("duplicate", 1),
            ("no-newline", 0),
        ]);
    }
    let mut passed = 0;
    for (case, code) in cases {
        let dir = fixture(&format!("replay-{case}"));
        let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler",
            "source":source,"version":tag,"shards":{"a":{}},"lanes":[["a"]]});
        match case {
            "empty" => plan["lanes"] = json!([]),
            "wrong-kind" => plan["kind"] = json!("report"),
            "wrong-source" => plan["source"] = json!("b".repeat(40)),
            "non-object" => plan = json!([]),
            "missing-source" => {
                plan.as_object_mut().unwrap().remove("source");
            }
            "invalid-source" => plan["source"] = json!(42),
            "wrong-tag" => plan["version"] = json!("other"),
            "wrong-schema" => plan["schema"] = json!("old"),
            "bad-lanes" => plan["lanes"] = json!(null),
            "bad-shards" => plan["shards"] = json!([]),
            _ => {}
        }
        // Preserve whitespace and field order even when replacing a longer local file.
        let bytes = match case {
            "work" if action => {
                plan["shards"]["b"] = json!({});
                plan["lanes"] = json!([["a", "b"]]);
                format!("  {plan:#} \t\r\n\n\r")
            }
            "no-newline" => format!("\t{plan} "),
            "short-json" => format!("{plan}").trim_end_matches('}').to_owned(),
            _ => format!("{plan}\n"),
        };
        dir.file("saved", &bytes);
        let mut asset = json!({"name":PLAN,"id":17,"state":"uploaded",
            "size":bytes.len(),"digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))});
        if matches!(case, "occupied" | "starter") {
            asset["state"] = json!("starter");
        }
        if case == "starter" {
            asset["size"] = json!(0);
        }
        // These declared lengths exercise the metadata gate. The mock always
        // returns a tiny payload, so an admitted length must still fail readback.
        match case {
            "wrong-digest" => asset["digest"] = json!(format!("sha256:{}", "0".repeat(64))),
            "above-old-limit" => asset["size"] = json!(134_217_729),
            "at-plan-limit" => asset["size"] = json!(1_073_741_824),
            "over-plan-limit" => asset["size"] = json!(1_073_741_825),
            "unknown-size" => {
                asset.as_object_mut().unwrap().remove("size");
            }
            "zero-uploaded" => asset["size"] = json!(0),
            _ => {}
        }
        let assets = match case {
            "no-asset" => vec![],
            "duplicate" => vec![asset.clone(), asset],
            _ => vec![asset],
        };
        dir.file(
            "release",
            json!({"tag_name":tag,"draft":false,"prerelease":false,
            "assets":assets})
            .to_string(),
        );
        dir.file(
            "reference",
            json!({"ref":format!("refs/tags/{tag}"),
            "object":{"type":"commit","sha":if case=="bad-release" {"other"} else {source}}})
            .to_string(),
        );
        dir.file("replay-case", case);
        let output = dir.file("outputs", "");
        let runner = dir.0.join("runner temp");
        let local = runner.join("module-plan.json");
        let run = || {
            let mut cmd = program_command(&dir, op, program);
            cmd.env("GITHUB_EVENT_NAME", "workflow_dispatch")
                .env("INPUT_KIND", "compiler")
                .env("GITHUB_OUTPUT", &output);
            if action {
                cmd.env("LEAN_MODULE_ACTIONS_CACHE", "1")
                    .env("RUNNER_TEMP", &runner);
            }
            cmd
        };
        let prior = "previous".repeat(128);
        if action {
            fs::create_dir(&runner).unwrap();
            fs::write(&local, &prior).unwrap();
            if case == "work" {
                check_action_inputs(&dir, &run);
                assert_eq!(fs::read_to_string(&local).unwrap(), prior);
            }
            // Replay takes precedence on current, mixed and absent checkout layouts.
            if code == 1 || matches!(case, "empty" | "no-newline") {
                fs::create_dir_all(dir.0.join("src/D5Checks")).unwrap();
                dir.file("src/D5Checks/host_lake.py", "");
            }
            if case == "empty" {
                fs::create_dir_all(dir.0.join("src/OmegaChecks")).unwrap();
                dir.file("src/OmegaChecks/strict_lake.py", "");
            }
        }
        let result = run()
            .env(
                "GITHUB_REF_PROTECTED",
                if case == "unprotected" {
                    "false"
                } else {
                    "true"
                },
            )
            .env(
                "SHARD_MIB",
                if case == "bad-capacity" {
                    "2048"
                } else {
                    "256"
                },
            )
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(if action && code == 3 { 1 } else { code }),
            "{op} {case}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        if matches!(case, "non-object" | "missing-source" | "invalid-source") {
            assert!(
                String::from_utf8_lossy(&result.stderr).contains("invalid source"),
                "{op} {case}"
            );
        }
        if matches!(case, "above-old-limit" | "at-plan-limit" | "wrong-digest") {
            assert!(
                String::from_utf8_lossy(&result.stderr)
                    .contains("Release asset readback differs from metadata"),
                "{op} {case}: {}",
                String::from_utf8_lossy(&result.stderr)
            );
        }
        let requests = match case {
            "unprotected" | "bad-capacity" | "dirty" | "moved" => 0,
            "absent" | "failed" | "denied" => 1,
            "bad-release" | "no-asset" | "starter" | "occupied" | "duplicate"
            | "over-plan-limit" | "unknown-size" | "zero-uploaded" => 2,
            _ => 3,
        };
        let calls = dir.0.join("calls");
        if requests == 0 {
            assert!(!calls.exists(), "{case}");
        } else {
            let expected = [
                format!("releases/tags/{tag}"),
                format!("git/ref/tags/{tag}"),
                "releases/assets/17".to_owned(),
            ];
            let actual = fs::read_to_string(calls).unwrap();
            assert!(
                actual
                    .lines()
                    .eq(expected[..requests].iter().map(String::as_str)),
                "{case}: {actual}"
            );
        }
        if code == 0 {
            if action {
                let expected = format!("{}\n", bytes.trim_end_matches(['\r', '\n']));
                assert_eq!(fs::read(&local).unwrap(), expected.as_bytes(), "{case}");
                let shards = plan["shards"].as_object().unwrap().len();
                let lanes = plan["lanes"].as_array().unwrap().len();
                let summary = format!("{{\"shards\":{shards},\"lanes\":{lanes}}}\n");
                assert_eq!(result.stdout, summary.as_bytes(), "{case}");
            } else {
                assert_eq!(result.stdout, bytes.as_bytes());
            }
            assert_eq!(
                fs::read_to_string(output).unwrap(),
                format!("matrix={{\"lane\": []}}\nhas_work={}\n", case != "empty")
            );
        } else {
            assert!(result.stdout.is_empty(), "{case}");
            assert!(fs::read(output).unwrap().is_empty(), "{case}");
            if action {
                assert_eq!(fs::read_to_string(&local).unwrap(), prior, "{case}");
            }
        }
        assert!(!dir.0.join("writes").exists(), "{case}");
        passed += 1;
    }
    passed
}

fn standalone_compiler() {
    for git_only in [false, true] {
        compiler_lock_case(git_only);
    }
}

fn compiler_lock_case(git_only: bool) {
    let d = fixture(if git_only { "git-inputs" } else { "standalone" });
    symlink(env::current_exe().unwrap(), d.0.join("lean")).unwrap();
    d.file("lean-toolchain", "leanprover/lean4:v4.35.0\n");
    const CONFIG: &str = "name='reader'\ndefaultTargets=['Reader']\n[[lean_lib]]\nname='Reader'\n";
    d.file("lakefile.toml", CONFIG);
    d.file("Reader.lean", "import Std\n");
    let lock = d.0.join("lake-manifest.json");
    let outputs = d.file("outputs", "");
    let writes = d.file("writes", "");
    let key = || {
        command(&d, "compiler-source-keys")
            .env("SAMPLE_PACKAGE", "1")
            .output()
            .unwrap()
    };
    let bound = option_env!("LEAN_CACHE_REPOSITORY").is_some();
    let plan = || {
        command(
            &d,
            if bound {
                PLAN_ACTION
            } else {
                "plan-compiler-checkout"
            },
        )
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env("INPUT_KIND", "compiler")
        .env("GITHUB_OUTPUT", &outputs)
        .env("LEAN_MODULE_ACTIONS_CACHE", "1")
        .env("COLD_PLAN", "1")
        .env("SAMPLE_PACKAGE", "1")
        .output()
        .unwrap()
    };
    let refused = || {
        for result in [key(), plan()] {
            assert_eq!(result.status.code(), Some(1), "{result:?}");
            assert!(result.stdout.is_empty());
        }
        assert_eq!(fs::read(&writes).unwrap(), b"");
        assert_eq!(fs::read(&outputs).unwrap(), b"");
        assert!(!d.0.join("module-plan.json").exists());
        assert!(!d.0.join(PLAN).exists());
    };
    if git_only {
        return git_compiler(&d, CONFIG, &lock, key, plan, refused);
    }
    refused();
    let rev = "b".repeat(40);
    let package = json!({"name":"mathlib","rev":rev,"inputRev":"v4.35.0"});
    for malformed in [
        json!({}),
        json!({"packages":null}),
        json!({"packages":[{}]}),
        json!({"packages":[{"name":"other","rev":rev}]}),
        json!({"packages":[{"name":"mathlib","rev":"no-packages"}]}),
        json!({"packages":[package,package]}),
    ] {
        fs::write(&lock, malformed.to_string()).unwrap();
        refused();
    }
    fs::write(&lock, r#"{"packages":[]}"#).unwrap();
    let keys = key();
    let cold = plan();
    assert!(
        keys.status.success() && cold.status.success(),
        "keys {keys:?}, cold {cold:?}"
    );
    let decoded = |out: process::Output| {
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let plain = decoded(keys);
    let saved = fs::read(d.0.join(PLAN)).unwrap();
    let snapshot: Value = serde_json::from_slice(&saved).unwrap();
    assert_eq!(snapshot["mathlib"], "no-packages");
    assert_eq!(snapshot["mathlib_version"], "no-packages");
    assert_eq!(
        snapshot["compiler_dag"]["environment"],
        plain["environment"]
    );
    assert_eq!(
        snapshot["targets"]["Reader"]["key"],
        plain["targets"]["Reader"]["key"]
    );
    assert_eq!(
        plain["targets"]["Reader"]["key"].as_str().unwrap().len(),
        64
    );
    assert!(
        plain["environment"][1]
            .as_array()
            .unwrap()
            .iter()
            .all(|s| s.as_str().unwrap().starts_with("no-packages/"))
    );
    let frozen = d.file("dag", snapshot["compiler_dag"].to_string());
    let worker = || {
        command(&d, "read-compiler-workers")
            .arg(&frozen)
            .output()
            .unwrap()
    };
    assert_eq!(decoded(worker())["Reader"]["source"], "Reader.lean");
    if bound {
        let before = fs::read(&writes).unwrap();
        assert_eq!(decoded(plan()), decoded(cold));
        assert_eq!(fs::read(&writes).unwrap(), before);
        assert_eq!(
            fs::read(d.0.join("module-plan.json")).unwrap(),
            [saved.as_slice(), b"\n"].concat()
        );
    }
    assert_eq!(decoded(key()), plain);
    for version in ["0.7.0", "0.7.1"] {
        d.file("lakefile.toml", format!("version='{version}'\n{CONFIG}"));
        assert_eq!(decoded(key()), plain);
        assert_eq!(decoded(worker())["Reader"]["source"], "Reader.lean");
        assert!(plan().status.success());
        let replanned: Value = serde_json::from_slice(&fs::read(d.0.join(PLAN)).unwrap()).unwrap();
        assert_eq!(replanned["targets"], snapshot["targets"]);
    }
    d.file(
        "lakefile.toml",
        format!("{CONFIG}\n[[require]]\nname='external'\n"),
    );
    let unresolved = key();
    assert_eq!(unresolved.status.code(), Some(1), "{unresolved:?}");
    assert!(unresolved.stdout.is_empty());
    assert_eq!(worker().status.code(), Some(1));
    d.file("lakefile.toml", CONFIG);
    fs::write(&lock, json!({"packages":[package]}).to_string()).unwrap();
    let locked = decoded(key());
    assert_ne!(
        locked["targets"]["Reader"]["key"],
        plain["targets"]["Reader"]["key"]
    );
    assert!(
        locked["environment"][1][0]
            .as_str()
            .unwrap()
            .starts_with(&format!("{rev}/"))
    );
    let mismatch = worker();
    assert_eq!(mismatch.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&mismatch.stderr)
            .contains("compiler environment differs from plan")
    );
    println!("Standalone compiler keys, cold plan, worker and lock isolation passed");

    // In a single-package checkout these are ordinary root names. There is
    // no secondary configuration to read, even if another TOML is present.
    fs::write(&lock, r#"{"packages":[]}"#).unwrap();
    for name in ["reg", "leanInspectorInterface", "regInspector", "leanInspector"] {
        let root = CONFIG.replace("'reader'", &format!("'{name}'"));
        d.file("lakefile.toml", &root);
        let initial = decoded(key());
        assert_eq!(initial["modules"]["Reader"]["package"], name);
        assert_eq!(initial["modules"]["Reader"]["build"], ".");
        let id = &initial["targets"]["Reader"]["key"];
        assert_eq!(id.as_str().unwrap().len(), 64);
        if name == "leanInspector" {
            fs::create_dir_all(d.0.join("tools/lean-inspector")).unwrap();
            d.file("tools/lean-inspector/lakefile.toml", CONFIG);
            assert_eq!(decoded(key()), initial);
        }
        d.file("lakefile.toml", format!("leanOptions.maxRecDepth=512\n{root}"));
        assert_ne!(&decoded(key())["targets"]["Reader"]["key"], id);
    }
    d.file("lakefile.toml", CONFIG);
    assert_eq!(decoded(key()), plain);
    println!("Standalone root package names and compiler settings passed");
}

fn git_compiler(
    d: &Fixture,
    config_prefix: &str,
    lock: &Path,
    key: impl Fn() -> process::Output,
    plan: impl Fn() -> process::Output,
    refused: impl Fn(),
) {
    // A Git-only root gets the complete lock pin, never either dependency's
    // commit. No request can go missing or silently resolve from another source.
    let left = "a".repeat(40);
    let right = "b".repeat(40);
    let alpha = json!({"name":"alpha","type":"git","url":"https://src/alpha","rev":left,"inputRev":left,"inherited":false});
    let beta = json!({"name":"beta","type":"git","url":"https://src/beta","rev":right,"inputRev":"v1","inherited":false});
    let first = format!("[[require]]\nname='alpha'\ngit='https://src/alpha'\nrev='{left}'\n");
    let second = "[[require]]\nname='beta'\ngit='https://src/beta'\nrev='v1'\n";
    let config = format!("{config_prefix}{first}{second}");
    let saved_lock = json!({"name":"reader","packages":[beta,alpha]});
    d.file("lakefile.toml", &config);
    for (field, bad) in [
        ("name", json!("alpha")),
        ("name", json!("third")),
        ("rev", json!("B".repeat(40))),
        ("rev", json!("a".repeat(64))),
        ("rev", Value::Null),
        ("type", json!("path")),
        ("url", json!("https://other/beta")),
        ("url", json!("")),
        ("inputRev", json!("v2")),
        ("inherited", json!(true)),
        ("scope", json!("other")),
        ("subDir", json!("other")),
    ] {
        let mut broken = saved_lock.clone();
        broken["packages"][0][field] = bad;
        fs::write(&lock, broken.to_string()).unwrap();
        refused();
    }
    let mut moved = saved_lock.clone();
    moved["packages"][1]["rev"] = json!(right);
    fs::write(&lock, moved.to_string()).unwrap();
    refused();
    fs::write(&lock, saved_lock.to_string()).unwrap();
    for invalid in [
        format!("{config_prefix}{first}{first}"),
        format!("{config_prefix}{second}"),
        format!("{config}path='local'\n"),
    ] {
        d.file("lakefile.toml", invalid);
        refused();
    }
    d.file("lakefile.toml", &config);
    let dsl = d.file("lakefile.lean", "");
    refused();
    fs::remove_file(dsl).unwrap();
    let git_keys = || {
        let out = key();
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let actual = git_keys();
    let wire = json!([{"name":"reader"}, [alpha,beta], [
        {"name":"alpha","git":"https://src/alpha","rev":left},
        {"name":"beta","git":"https://src/beta","rev":"v1"}
    ]]);
    let digest = format!("{:x}", Sha256::digest(wire.to_string()));
    assert!(
        actual["environment"][1][0]
            .as_str()
            .unwrap()
            .starts_with(&format!("{digest}/"))
    );
    let mut reordered = saved_lock.clone();
    reordered["packages"].as_array_mut().unwrap().reverse();
    fs::write(&lock, reordered.to_string()).unwrap();
    assert_eq!(git_keys(), actual);
    d.file("lakefile.toml", format!("{config_prefix}{second}{first}"));
    assert_ne!(git_keys()["environment"], actual["environment"]);
    d.file("lakefile.toml", &config);
    let mut updated = saved_lock.clone();
    updated["packages"][0]["rev"] = json!("c".repeat(40));
    fs::write(&lock, updated.to_string()).unwrap();
    let changed = git_keys();
    assert_ne!(changed["environment"], actual["environment"]);
    assert_ne!(
        changed["targets"]["Reader"]["key"],
        actual["targets"]["Reader"]["key"]
    );
    fs::write(&lock, saved_lock.to_string()).unwrap();
    let result = plan();
    assert!(result.status.success(), "{result:?}");
    let cold: Value = serde_json::from_slice(&fs::read(d.0.join(PLAN)).unwrap()).unwrap();
    assert_eq!(cold["mathlib"], digest);
    assert_eq!(cold["mathlib_version"], digest);
    assert_eq!(cold["compiler_dag"]["environment"], actual["environment"]);
    assert_eq!(
        cold["targets"]["Reader"]["key"],
        actual["targets"]["Reader"]["key"]
    );
    println!("Git-only compiler lock, ordered inputs and cold plan passed");
}

fn nested_compiler_sources() {
    let d = fixture("nested-lake");
    symlink(env::current_exe().unwrap(), d.0.join("lean")).unwrap();
    let top = d.0.canonicalize().unwrap();
    let other = top.join("work/check");
    for (root, shared, packages) in [
        (&top, "src", json!([])),
        (
            &other,
            "../../src",
            json!([{"name":"mathlib","rev":"b".repeat(40),"inputRev":"v4.35.0"}]),
        ),
    ] {
        fs::create_dir_all(root.join("src")).unwrap();
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n").unwrap();
        fs::write(
            root.join("lake-manifest.json"),
            json!({"packages":packages}).to_string(),
        )
        .unwrap();
        fs::write(
            root.join("lakefile.toml"),
            format!(
                "name='reader'\ndefaultTargets=['Core','Entry','Side']\n\
             [[lean_lib]]\nname='Core'\nsrcDir='{shared}'\n\
             [[lean_lib]]\nname='Entry'\nsrcDir='src'\n\
             [[lean_lib]]\nname='Side'\nsrcDir='src'\n"
            ),
        )
        .unwrap();
        fs::write(root.join("src/Entry.lean"), "import Core\n").unwrap();
        fs::write(root.join("src/Side.lean"), "").unwrap();
    }
    d.file("src/Core.lean", "def x := 0\n");
    let run = |root: &Path, op: &str| {
        let mut cmd = command(&d, op);
        cmd.current_dir(root)
            .env("TWO_WORKSPACES", &top)
            .env("RUNNER_TEMP", root);
        cmd
    };
    let success = |output: process::Output| {
        assert!(output.status.success(), "{output:?}");
        serde_json::from_slice::<Value>(&output.stdout).unwrap()
    };
    let keys = |root: &Path| success(run(root, "compiler-source-keys").output().unwrap());
    for (root, source) in [(&top, "src/Core.lean"), (&other, "../../src/Core.lean")] {
        let graph = success(run(root, "compiler-source-graph").output().unwrap());
        assert_eq!(
            graph["graph"],
            json!({"Core":[],"Entry":["Core"],"Side":[]})
        );
        assert_eq!(graph["modules"]["Core"]["source"], source);
        assert_eq!(graph["modules"]["Entry"]["source"], "src/Entry.lean");
        assert_eq!(graph["modules"]["Core"]["build"], ".");
    }
    let initial = keys(&top);
    let nested = keys(&other);
    assert_ne!(initial["environment"], nested["environment"]);
    assert_ne!(
        initial["targets"]["Side"]["key"],
        nested["targets"]["Side"]["key"]
    );
    d.file("src/Core.lean", "def x := 1\n");
    for (root, before) in [(&top, &initial), (&other, &nested)] {
        let after = keys(root);
        for name in ["Core", "Entry"] {
            assert_ne!(
                before["targets"][name]["key"],
                after["targets"][name]["key"]
            );
        }
        assert_eq!(before["targets"]["Side"], after["targets"]["Side"]);
    }
    d.file("src/Core.lean", "def x := 0\n");
    assert_eq!(keys(&other), nested);
    let plan = || {
        let mut cmd = run(&other, "plan-compiler-checkout");
        cmd.env("INPUT_KIND", "compiler")
            .env("GITHUB_OUTPUT", other.join("outputs"))
            .env("LEAN_MODULE_ACTIONS_CACHE", "1")
            .env("LEAN_COMPILER_WORKSPACE", "comparison")
            .env("COLD_PLAN", "1");
        cmd
    };
    let dirty = plan().env("DIRTY_OUTER", "1").output().unwrap();
    assert_eq!(dirty.status.code(), Some(1), "{dirty:?}");
    assert!(
        String::from_utf8_lossy(&dirty.stderr)
            .contains("compiler inputs differ from the checked-out commit"),
        "{dirty:?}"
    );
    assert!(!other.join(PLAN).exists());
    success(plan().output().unwrap());
    let saved: Value = serde_json::from_slice(&fs::read(other.join(PLAN)).unwrap()).unwrap();
    assert_eq!(saved["source"], SOURCE);
    assert_eq!(
        saved["version"],
        format!("lean-modules-{SOURCE}-workspace-comparison"),
        "planning a second workspace must leave the original root Release address available"
    );
    let mut dag = saved["compiler_dag"].clone();
    let worker = |dag: &Value| {
        fs::write(other.join("dag"), dag.to_string()).unwrap();
        run(&other, "read-compiler-workers")
            .arg("dag")
            .output()
            .unwrap()
    };
    let mut module = success(worker(&dag))["Core"].take();
    assert_eq!(module["source"], "../../src/Core.lean");
    for (field, path) in [
        (1, "../../src/Side.lean"),
        (1, "../../../outside.lean"),
        (2, "../../src"),
    ] {
        dag["modules"]["Core"][field] = json!(path);
        let err = worker(&dag);
        assert_eq!(err.status.code(), Some(1), "{err:?}");
        assert!(err.stdout.is_empty());
        dag = saved["compiler_dag"].clone();
    }
    // The source can be shared across workspaces. All build directories
    // remain local, and capture and replay must report the same first error.
    let capture = |module: &Value| {
        let request = json!({
            "plan":{"kind":"compiler","targets":{"Core":{}}},
            "modules":{"Core":module},"schedule":{"units":{}}
        });
        fs::write(other.join("capture"), request.to_string()).unwrap();
        run(&other, "snapshot-compiler-workers")
            .arg("capture")
            .output()
            .unwrap()
    };
    module["extra_builds"] = json!([".", "out/extra"]);
    module["shared_builds"] = json!(["./", "out/shared"]);
    module["conditional_backends"] = json!(true);
    module["plugin_input"] = json!(false);
    let mut snapshot = success(capture(&module));
    assert_eq!(
        snapshot["modules"]["Core"],
        json!([
            module["package"],
            "../../src/Core.lean",
            ".",
            [".", "out/extra"],
            true,
            ["./", "out/shared"],
            false
        ])
    );
    assert_eq!(success(worker(&snapshot))["Core"], module);
    for (field, index, invalid, reason) in [
        ("package", 0, json!(""), "missing compiler package"),
        (
            "shared_builds",
            5,
            json!([".", "../shared"]),
            "invalid source path ../shared",
        ),
        (
            "extra_builds",
            3,
            json!(["local", "../extra", "../later"]),
            "invalid source path ../extra",
        ),
        ("build", 2, json!(""), "invalid source path "),
        ("build", 2, json!("../main"), "invalid source path ../main"),
        (
            "source",
            1,
            json!("../../../outside.lean"),
            "Lake source outside checkout",
        ),
    ] {
        // Keep earlier faults in place to distinguish error precedence.
        module[field] = invalid.clone();
        snapshot["modules"]["Core"][index] = invalid;
        for result in [capture(&module), worker(&snapshot)] {
            assert_eq!(result.status.code(), Some(1), "{field}: {result:?}");
            assert!(result.stdout.is_empty());
            assert_eq!(
                result.stderr,
                format!("compiler workers: {reason}\n").as_bytes()
            );
        }
    }
    assert_eq!(saved["mathlib_version"], "v4.35.0");
    let layout = fs::read(other.join(LAYOUT)).unwrap();
    let writes = fs::read(other.join("writes")).unwrap();
    let rev = "b".repeat(40);
    let mut package = json!({
        "name":"mathlib", "type":"git", "rev":rev, "inherited":false,
        "url":"https://github.com/leanprover-community/mathlib4"
    });
    for (case, label) in [
        ("missing", None),
        ("null", Some(Value::Null)),
        ("sha", Some(json!(rev))),
    ] {
        if let Some(input) = label {
            package["inputRev"] = input;
        }
        fs::write(
            other.join("lake-manifest.json"),
            json!({"packages":[package]}).to_string(),
        )
        .unwrap();
        // A new checkout must not replace a saved tagged publication layout.
        let stale = plan().output().unwrap();
        assert_eq!(stale.status.code(), Some(1), "{stale:?}");
        assert!(
            String::from_utf8_lossy(&stale.stderr)
                .contains("module publication layout differs from checkout")
        );
        assert_eq!(fs::read(other.join(LAYOUT)).unwrap(), layout);
        assert_eq!(fs::read(other.join("writes")).unwrap(), writes);
        // The fixture serves release assets from the checkout, not RUNNER_TEMP.
        let fresh = fixture(case);
        symlink(env::current_exe().unwrap(), fresh.0.join("lean")).unwrap();
        fresh.file("lean-toolchain", "leanprover/lean4:v4.35.0\n");
        fresh.file(
            "lakefile.toml",
            "name='reader'\ndefaultTargets=['Reader']\n[[lean_lib]]\nname='Reader'\n",
        );
        fresh.file("Reader.lean", "import Std\n");
        fresh.file(
            "lake-manifest.json",
            json!({"packages":[package]}).to_string(),
        );
        success(
            command(&fresh, "plan-compiler-checkout")
                .env("INPUT_KIND", "compiler")
                .env("GITHUB_OUTPUT", fresh.0.join("outputs"))
                .env("LEAN_MODULE_ACTIONS_CACHE", "1")
                .env("COLD_PLAN", "1")
                .env("SAMPLE_PACKAGE", "1")
                .output()
                .unwrap(),
        );
        let current: Value =
            serde_json::from_slice(&fs::read(fresh.0.join(PLAN)).unwrap()).unwrap();
        assert_eq!(current["mathlib"], rev);
        assert_eq!(current["mathlib_version"], rev);
        assert_eq!(
            current["compiler_dag"]["environment"],
            saved["compiler_dag"]["environment"]
        );
    }
    println!("Nested Lake graph, keys, reverse dependencies, checkout and worker paths passed");
}

fn cold_plan_action(program: &str) {
    for miss in ["absent", "no-asset", "starter"] {
        let d = fixture(&format!("cold-{miss}"));
        // The bound checkout takes the root Lake file as its capability marker.
        // The unbound checkout uses the original package set and marker.
        let bound = option_env!("LEAN_CACHE_REPOSITORY").is_some();
        symlink(env::current_exe().unwrap(), d.0.join("lean")).unwrap();
        d.file("lean-toolchain", "leanprover/lean4:v4.35.0");
        d.file(
            "lake-manifest.json",
            json!({"packages":[{"name":"mathlib","rev":"1".repeat(40),"inputRev":"v4.35.0"}]})
                .to_string(),
        );
        d.file("Trureturing.lean", "");
        if !bound {
            for (dir, name) in [
                ("Reg", "reg"),
                ("tools/lean-inspector-interface", "leanInspectorInterface"),
                ("tools/lean-inspector-reg", "regInspector"),
            ] {
                fs::create_dir_all(d.0.join(dir)).unwrap();
                d.file(
                    &format!("{dir}/lakefile.toml"),
                    format!(
                        "name='{name}'\nbuildDir='{}{}.lake/build/{name}'",
                        "../",
                        if dir == "Reg" { "" } else { "../" }
                    ),
                );
            }
            for folder in ["D5", "src", "Meta"] {
                fs::create_dir(d.0.join(folder)).unwrap();
            }
            d.file("lakefile.toml", "name='trureturing'");
        }
        let run = || {
            let mut cmd = program_command(&d, PLAN_ACTION, program);
            cmd.env("GITHUB_EVENT_NAME", "workflow_dispatch")
                .env("INPUT_KIND", "compiler")
                .env("GITHUB_OUTPUT", d.0.join("outputs"))
                .env("LEAN_MODULE_ACTIONS_CACHE", "1")
                .env("COLD_PLAN", "1");
            cmd
        };
        let file = d.file("module-plan.json", "old");
        let outputs = d.file("outputs", "");
        let writes = d.file("writes", "");
        let read = |path: &Path| fs::read_to_string(path).unwrap();
        let (host, config) = if bound {
            (
                d.0.join("lakefile.toml"),
                "name='sample'\ndefaultTargets=['Trureturing']\n[[lean_lib]]\nname='Trureturing'\n",
            )
        } else {
            (d.0.join("src/D5Checks/host_lake.py"), "")
        };
        let overlay = d.0.join("src/OmegaChecks/strict_lake.py");
        fs::create_dir_all(host.parent().unwrap()).unwrap();
        fs::create_dir_all(overlay.parent().unwrap()).unwrap();
        if miss == "no-asset" {
            for strict in [false, true] {
                if strict {
                    fs::write(&host, config).unwrap();
                    fs::write(&overlay, "").unwrap();
                }
                let out = run().output().unwrap();
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                assert!(out.stdout.is_empty());
                assert_eq!(read(&file), "old");
                assert!(read(&outputs).is_empty() && read(&writes).is_empty());
            }
            fs::remove_file(&overlay).unwrap();
        }
        fs::write(&host, config).unwrap();
        if miss == "no-asset" {
            // The SDK can finalize a save and return different bytes on restore.
            // Neither that nor an interrupted legacy PUT may publish the layout.
            let failed = run().env("INTERRUPT", "catalog").output().unwrap();
            assert_eq!(failed.status.code(), Some(1), "{failed:?}");
            assert!(failed.stdout.is_empty() && read(&outputs).is_empty());
            assert_eq!(read(&file), "old");
            assert!(!d.0.join(LAYOUT).exists() && !d.0.join(PLAN).exists());
            if bound {
                assert!(
                    String::from_utf8_lossy(&failed.stderr).contains("Checksum"),
                    "{failed:?}"
                );
                assert_eq!(read(&d.0.join("events")), "put catalog\nget catalog\n");
                assert_eq!(read(&writes), "catalog\n");
                fs::write(&writes, "").unwrap();
            } else {
                assert!(read(&writes).is_empty());
            }

            // A layout is not a usable checkpoint until its readback succeeds.
            let corrupt = run().env("CORRUPT_LAYOUT_READBACK", "1").output().unwrap();
            assert_eq!(corrupt.status.code(), Some(1), "{corrupt:?}");
            assert!(
                String::from_utf8_lossy(&corrupt.stderr)
                    .contains("Release asset readback differs from metadata"),
                "{corrupt:?}"
            );
            assert!(corrupt.stdout.is_empty() && read(&outputs).is_empty());
            assert_eq!(read(&file), "old");
            assert_eq!(read(&writes), "catalog\npublication-layout.json\n");
            assert!(!d.0.join(PLAN).exists());
            fs::remove_file(d.0.join(LAYOUT)).unwrap();
            fs::write(&writes, "").unwrap();

            // The upload of the plan fails after the layout has been published.
            let interrupted = run().env("INTERRUPT", PLAN).output().unwrap();
            assert_eq!(interrupted.status.code(), Some(1), "{interrupted:?}");
            assert!(interrupted.stdout.is_empty() && read(&outputs).is_empty());
            assert_eq!(read(&file), "old");
            assert_eq!(read(&writes), "catalog\npublication-layout.json\n");
            assert!(!d.0.join(PLAN).exists());
            fs::write(&writes, "").unwrap();
        }

        // After the first lookup, the ordinary fake Release serves metadata
        // and reads back the assets written by the real cold planner.
        let lookup = d.file("first-lookup", miss);
        // Both Git readers now see a clean, valid B after the lookup for A.
        let changed = run().env("MOVE_AFTER_MISS", "1").output().unwrap();
        assert!(!lookup.exists());
        assert_eq!(changed.status.code(), Some(1), "{miss}: {changed:?}");
        let message = String::from_utf8_lossy(&changed.stderr);
        assert!(
            message.contains("compiler inputs differ from the checked-out commit"),
            "{miss}: {message}"
        );
        assert!(changed.stdout.is_empty());
        assert_eq!(read(&file), "old");
        assert!(read(&outputs).is_empty() && read(&writes).is_empty());
        fs::write(&lookup, miss).unwrap();
        let start = std::time::Instant::now();
        let cold = run().output().unwrap();
        let cold_us = start.elapsed().as_micros();
        assert!(cold.status.success(), "{miss}: {cold:?}");
        assert!(!lookup.exists());
        let saved = read(&d.0.join(PLAN));
        assert_eq!(read(&file), format!("{saved}\n"));
        let plan: Value = serde_json::from_str(&saved).unwrap();
        assert_eq!(plan["source"], SOURCE);
        assert_eq!(plan["compiler_dag"]["names"], json!(["Trureturing"]));
        let shards = plan["shards"].as_object().unwrap().len();
        let lanes = plan["lanes"].as_array().unwrap().len();
        assert_eq!((shards, lanes), (1, 1));
        assert_eq!(
            serde_json::from_slice::<Value>(&cold.stdout).unwrap(),
            json!({"shards":shards,"lanes":lanes})
        );
        let published = if miss == "no-asset" {
            "catalog\ncompiler-plan-v2.json\n"
        } else {
            "catalog\npublication-layout.json\ncompiler-plan-v2.json\n"
        };
        let matrix = "matrix={\"lane\": []}\nhas_work=true\n";
        assert_eq!(read(&writes), published);
        assert_eq!(read(&outputs), matrix);

        // A completed upload can be replayed after checkout support is lost.
        fs::remove_file(&host).unwrap();
        fs::remove_file(&file).unwrap();
        fs::write(&outputs, "earlier=kept\n").unwrap();
        if miss == "no-asset" {
            fs::create_dir(&file).unwrap();
            let blocked = run().output().unwrap();
            assert_eq!(blocked.status.code(), Some(1), "{blocked:?}");
            assert!(blocked.stdout.is_empty() && file.is_dir());
            assert_eq!(read(&outputs), "earlier=kept\n");
            assert!(!fs::read_dir(&d.0).unwrap().any(|entry| {
                entry
                    .unwrap()
                    .file_name()
                    .to_string_lossy()
                    .ends_with(".partial")
            }));
            fs::remove_dir(&file).unwrap();
            let denied = run().env("GITHUB_OUTPUT", &d.0).output().unwrap();
            assert_eq!(denied.status.code(), Some(1), "{denied:?}");
        }
        let start = std::time::Instant::now();
        let replay = run().output().unwrap();
        let replay_us = start.elapsed().as_micros();
        assert!(replay.status.success(), "{replay:?}");
        assert_eq!(replay.stdout, b"{\"shards\":1,\"lanes\":1}\n");
        assert_eq!(read(&file), format!("{saved}\n"));
        assert_eq!(read(&outputs), format!("earlier=kept\n{matrix}"));
        assert_eq!(read(&writes), published);
        println!(
            "Compiler plan fixture miss={miss} shards={shards} lanes={lanes} checkout_us={cold_us} replay_us={replay_us}"
        );
    }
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
    if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
        dir.file("limited", "");
        dir.file("second-page", "");
        dir.file("list-calls", "");
        let limited = invoke(&plan);
        assert!(limited.status.success(), "{limited:?}");
        assert!(String::from_utf8_lossy(&limited.stderr).contains("inventory page 1 rate limited"));
        assert_eq!(
            serde_json::from_slice::<Value>(&limited.stdout).unwrap(),
            json!({(key.clone()):row})
        );
        assert_eq!(
            fs::read_to_string(dir.0.join("list-calls")).unwrap(),
            "1\n1\n2\n"
        );
        fs::remove_file(dir.0.join("second-page")).unwrap();
        dir.file("gzip", "");
        assert_eq!(run(&plan), json!({(key.clone()):row}));
        dir.file("denied", "");
        let denied = invoke(&plan);
        assert_eq!(denied.status.code(), Some(1));
        assert!(denied.stdout.is_empty());
        assert!(String::from_utf8_lossy(&denied.stderr).contains("Forbidden (HTTP 403)"));
        fs::remove_file(dir.0.join("denied")).unwrap();
    }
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

fn stage_candidate_before_final_publication() {
    let source = "a".repeat(40);
    let repo = REPO;
    for ((case, writes, ok), via_action) in [
        ("initial", "upload\ncache\n", true),
        ("cold", "upload\ncache\n", true),
        ("cold-report", "upload\ncache\n", true),
        ("cold-split", "upload\ncache\n", true),
        ("cold-legacy", "upload\ncache\n", true),
        ("cold-changed", "", false),
        ("cold-repeated", "", false),
        ("cold-coherent", "", false),
        ("cold-dag", "upload\ncache\n", true),
        ("cold-dag-stale", "", false),
        ("cold-dag-missing", "", false),
        ("cold-dag-cycle", "", false),
        ("cold-dag-physical", "upload\ncache\n", true),
        ("cold-dag-physical-stale", "", false),
        ("cold-dag-physical-partial", "", false),
        ("cold-dag-physical-bad-header", "", false),
        ("cold-inherited", "upload\ncache\n", true),
        ("cold-resume", "cache\n", true),
        ("concurrent", "upload\ncache\n", true),
        ("report", "upload\ncache\n", true),
        ("created", "create\nupload\ncache\n", true),
        ("resume", "cache\n", true),
        ("left-workspace-resume", "cache\n", true),
        ("right-workspace-resume", "cache\n", true),
        ("final", "upload\ncache\n", true),
        ("starter", "delete\nupload\ncache\n", true),
        ("occupied", "", false),
        ("conflict", "", false),
        ("corrupt", "upload\n", false),
        ("bad-source", "", false),
        ("bad-tag", "", false),
        ("unprotected", "", false),
        ("missing", "", false),
        ("cache-unavailable", "upload\ncache\n", true),
    ]
    .into_iter()
    .flat_map(|row| {
        let replay = matches!(row.0, "cold" | "cold-resume" | "left-workspace-resume" | "right-workspace-resume");
        std::iter::once((row, false)).chain(replay.then_some((row, true)))
    }) {
        let dir = fixture(&format!("stage-{case}"));
        dir.file("Trureturing.lean", "");
        let report = matches!(case, "report" | "cold-report");
        let workspace = match case {
            "left-workspace-resume" => Some("left"),
            "right-workspace-resume" => Some("right"),
            _ => None,
        };
        let suffix = match workspace {
            Some("left") => "-workspace-left",
            Some("right") => "-workspace-right",
            _ if report => "-report",
            _ => "",
        };
        let resume = case == "resume" || workspace.is_some();
        let kind = if report { "report" } else { "compiler" };
        let tag = format!("lean-modules-{source}{suffix}");
        let schema = "lean-module-shards-v1";
        let fingerprint = format!(
            "{:x}",
            Sha256::digest(
                serde_json::to_vec(&json!([[schema, kind], "mathlib", [["A", "key"]]])).unwrap()
            )
        );
        let digest = "b".repeat(64);
        let owner = if case == "created" {
            format!("lean-modules-{}", "c".repeat(40))
        } else {
            tag.clone()
        };
        let mut index = json!({"schema":schema,"source":source,"kind":kind,"version":tag,"mathlib":"mathlib",
            "targets":{"A":{"key":"key","shard":"one"}},"shards":{"one":{"members":["A"],"key":"abc","version":owner,
            "asset":"a.tar.gz","bytes":31,"sha256":digest,"fingerprint":fingerprint}}});
        if report {
            index["compiler_version"] = json!(format!("lean-modules-{source}"));
        }
        let mut plan = index.clone();
        plan["inherited"] = json!({});
        let cold = case.starts_with("cold");
        if cold {
            plan["source_only"] = json!(true);
            if case == "cold-inherited" {
                plan["inherited"] = index["shards"].clone();
            }
            if matches!(case, "cold-coherent" | "cold-resume") {
                plan["compiler_dag"] = json!({"coherent":true});
                if case == "cold-resume" {
                    index["compiler_imports_verified"] = json!(1);
                }
            }
            for k in ["bytes", "sha256", "version"] {
                plan["shards"]["one"].as_object_mut().unwrap().remove(k);
            }
        }
        let split = matches!(
            case,
            "cold-split" | "cold-legacy" | "cold-changed" | "cold-repeated"
        );
        if split {
            let mut row = index["shards"]["one"].clone();
            row["asset"] = json!("mathlib-child.tar.gz");
            row["key"] = row["asset"].clone();
            row["artifact_kind"] = json!("compiler");
            index["targets"]["A"]["shard"] = json!("child");
            index["shards"] = json!({"child":row});
        }
        let physical = case.starts_with("cold-dag-physical");
        if case.starts_with("cold-dag") {
            let hash = |v: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&v).unwrap()));
            let parent = "f".repeat(64);
            let unit = "1".repeat(64);
            let parent_digest = "2".repeat(64);
            let selected = "3".repeat(64);
            let id = hash(json!([
                "lean-compiler-checkpoint-v3",
                unit,
                [[parent, parent, parent_digest]]
            ]));
            let deps = if case == "cold-dag-cycle" {
                vec![&unit]
            } else {
                vec![]
            };
            plan["compiler_dag"] = json!({"coherent":true,"units":{
                (parent.clone()):{"deps":deps,"members":["Base"]},
                (unit.clone()):{"deps":[parent],"members":["A"],"context":true}
            },"seeds":{"owners":{},"rows":{}}});
            let changed = if case == "cold-dag-stale" {
                "4".repeat(64)
            } else {
                parent_digest
            };
            let mut cache = vec![json!({"id":id,"sha256":selected,"bytes":44})];
            if case != "cold-dag-missing" {
                cache.push(json!({"id":parent,"sha256":changed,"bytes":55}));
            }
            cache.push(json!({"id":id,"sha256":"5".repeat(64),"bytes":44}));
            index["compiler_imports_verified"] = json!(1);
            let assembly = hash(json!([fingerprint, [["A", selected]]]));
            if physical {
                cache.retain(|entry| entry["id"] == parent);
                plan["mathlib_version"] = json!("v4.29.0");
                plan["shards"]["one"]["key"] = json!("v4.29.0-one.tar.gz");
                index["shards"]["one"]["key"] = plan["shards"]["one"]["key"].clone();
                if case == "cold-dag-physical-partial" {
                    plan["compiler_dag"]["units"][&unit]["members"] = json!(["A", "B"]);
                }
                let cache_id = if case == "cold-dag-physical-stale" {
                    "7".repeat(64)
                } else {
                    id
                };
                let members=json!({"A":{"compiler_assembly":{"group":"one","origins":{(unit):[cache_id,selected,44]}}}}).to_string();
                let mut builder = tar::Builder::new(flate2::write::GzEncoder::new(
                    Vec::new(),
                    flate2::Compression::default(),
                ));
                let mut header = tar::Header::new_gnu();
                header.set_size(members.len() as u64);
                header.set_mode(0o644);
                let filename = if case == "cold-dag-physical-bad-header" {
                    "other.json"
                } else {
                    "shard-members.json"
                };
                builder
                    .append_data(&mut header, filename, members.as_bytes())
                    .unwrap();
                let compressed = builder.into_inner().unwrap().finish().unwrap();
                index["shards"]["one"]["bytes"] = json!(compressed.len());
                index["shards"]["one"]["sha256"] =
                    json!(format!("{:x}", Sha256::digest(&compressed)));
                dir.file("physical", compressed);
            }
            dir.file("units", json!(cache).to_string());
            let address = hash(json!([index["shards"]["one"]["key"], assembly]));
            index["shards"]["one"]["assembly"] = json!(assembly);
            index["shards"]["one"]["asset"] = json!(format!("compiler-shard-{address}.tar.gz"));
        }
        let data = serde_json::to_vec(&index).unwrap();
        let hash = format!("{:x}", Sha256::digest(&data));
        dir.file("plan", plan.to_string());
        dir.file(
            "partials",
            if resume {
                String::from("unused")
            } else {
                index["shards"].to_string()
            },
        );
        dir.file("data", &data);
        let receipt = &index["shards"][if split { "child" } else { "one" }];
        let shard = json!({"id":7,"name":receipt["asset"],"label":fingerprint,"state":"uploaded","size":receipt["bytes"],"digest":format!("sha256:{}",receipt["sha256"].as_str().unwrap())});
        let candidate = json!({"name":"candidate-index.json","id":11,"state":"uploaded","size":data.len(),"digest":format!("sha256:{hash}")});
        let release = |tag: &str, rows: &[Value]| json!({"tag_name":tag,"id":10,"assets":rows,"draft":false,"prerelease":false});
        dir.file(
            "prior",
            release(&owner, std::slice::from_ref(&shard)).to_string(),
        );
        let mut entries = if matches!(
            case,
            "created" | "missing" | "cold-dag-stale" | "cold-dag-missing"
        ) {
            vec![]
        } else {
            vec![shard]
        };
        if matches!(case, "starter" | "occupied") {
            entries.push(json!({"name":"candidate-index.json","id":14,"state":"starter","size":u64::from(case=="occupied")}));
        }
        if split {
            let identity = if case == "cold-legacy" {
                fingerprint.clone()
            } else {
                format!(
                    "{:x}",
                    Sha256::digest(serde_json::to_vec(&json!(["one", fingerprint])).unwrap())
                )
            };
            let members = match case {
                "cold-changed" => vec!["B"],
                "cold-repeated" => vec!["A", "A"],
                _ => vec!["A"],
            };
            let body = json!({"group":"one","fingerprint":fingerprint,"layout":{"child":members}})
                .to_string();
            dir.file("split", &body);
            entries.push(json!({"name":format!("split-{identity}.json"),"id":15,"size":body.len(),"state":"uploaded","digest":format!("sha256:{:x}",Sha256::digest(body.as_bytes()))}));
        }
        if resume || matches!(case, "final" | "conflict" | "cold-resume") {
            let mut stored = candidate.clone();
            if case == "conflict" {
                plan["targets"]["A"]["key"] = json!("changed");
                dir.file("plan", plan.to_string());
            }
            if case == "final" {
                stored["name"] = json!("index.json");
            }
            entries.push(stored);
        }
        dir.file("before", release(&tag, &entries).to_string());
        dir.file("after", release(&tag, &[candidate]).to_string());
        dir.file("reference",json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":if case=="bad-tag" {"bad"} else {&source}}}).to_string());
        let output = dir.file("output", "");
        let log = dir.file("writes", "");
        let workflow = if report { "report" } else { "cache" };
        if case.starts_with("cold-dag") {
            let run = |head: &str| {
                command(&dir, "compiler-receipts")
                    .arg("plan")
                    .env("TAG", &tag)
                    .env("CASE", case)
                    .env("SOURCE", head)
                    .env("LEAN_MODULE_ACTIONS_CACHE", "1")
                    .output()
                    .unwrap()
            };
            let wrong = run("wrong");
            assert!(!wrong.status.success() && wrong.stdout.is_empty());
            let got = run(&source);
            if matches!(case, "cold-dag-cycle" | "cold-dag-physical-bad-header") {
                assert!(!got.status.success() && got.stdout.is_empty());
            } else {
                assert!(got.status.success(), "{case}: {got:?}");
                let result: Value = serde_json::from_slice(&got.stdout).unwrap();
                let unit = &result["1".repeat(64)];
                if matches!(case, "cold-dag" | "cold-dag-physical") {
                    assert_eq!(unit["sha256"], "3".repeat(64));
                    assert_eq!(unit["bytes"], 44);
                    assert_eq!(unit["members"], json!(["A"]));
                    assert_eq!(unit["version"], "actions-cache");
                    assert_eq!(unit["fingerprint"], "1".repeat(64));
                    assert_eq!(unit.get("physical").is_some(), physical);
                    if physical {
                        let owner = &unit["physical"][0];
                        assert_eq!(owner["version"], tag);
                        assert_eq!(owner["asset"], index["shards"]["one"]["asset"]);
                        assert_eq!(owner["origins"]["1".repeat(64)][0], unit["cache_id"]);
                        assert_eq!(owner["sha256"], index["shards"]["one"]["sha256"]);
                    }
                } else {
                    assert!(unit.is_null(), "{case}");
                }
            }
            assert_eq!(fs::read_to_string(&log).unwrap(), "");
        }
        let mut stage = if via_action {
            dir.file("module-plan.json", plan.to_string());
            let mut action = command(&dir, "module-stage");
            action.env("INPUT_KIND", "compiler");
            action
        } else {
            let mut stage = command(&dir, "stage-module-index");
            stage.arg("plan");
            if !cold {
                stage.arg("partials");
            }
            stage
        };
        if let Some(workspace) = workspace {
            stage.env("LEAN_COMPILER_WORKSPACE", workspace);
        }
        let result = stage
            .env("CASE", case)
            .env(
                "SOURCE",
                if case == "bad-source" {
                    "wrong"
                } else {
                    &source
                },
            )
            .env("TAG", &tag)
            .env("LEAN_MODULE_ACTIONS_CACHE", "1")
            .env("GITHUB_OUTPUT", &output)
            .env("KEY", format!("lean-module-index-{source}{suffix}"))
            .env("HASH", &hash)
            .env("GITHUB_REPOSITORY", repo)
            .env("GITHUB_EVENT_NAME", "workflow_dispatch")
            .env("GITHUB_REF", format!("refs/heads/{BRANCH}"))
            .env(
                "GITHUB_REF_PROTECTED",
                if case == "unprotected" {
                    "false"
                } else {
                    "true"
                },
            )
            .env(
                "GITHUB_WORKFLOW_REF",
                format!(
                    "{repo}/.github/workflows/{workflow}-release-publish.yml@refs/heads/{BRANCH}"
                ),
            )
            .env("STRATALINT_CACHE_WRITES", "true")
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(if ok { 0 } else { 1 }),
            "{case} {result:?}"
        );
        if report && option_env!("LEAN_CACHE_REPOSITORY").is_some() {
            // The bound compiler has no report writer. The original installation
            // still exercises both report workflows and their original receipts.
            assert_eq!(
                fs::read_to_string(log).unwrap(),
                "upload\n",
                "{case} {result:?}"
            );
            assert!(!dir.0.join("sdk-requests").exists());
        } else {
            assert_eq!(
                fs::read_to_string(log).unwrap(),
                writes,
                "{case} {result:?}"
            );
            if option_env!("LEAN_CACHE_REPOSITORY").is_some() && writes.contains("cache") {
                let requests = fs::read_to_string(dir.0.join("sdk-requests")).unwrap();
                let expected = if case == "cache-unavailable" {
                    "lookup\nput\n"
                } else {
                    "lookup\nput\nget\n"
                };
                assert!(requests.ends_with(expected), "{case} {requests}");
                assert_eq!(requests.lines().filter(|&op| op == "put").count(), 1);
                assert_eq!(
                    String::from_utf8_lossy(&result.stderr)
                        .contains("Actions cache put unavailable"),
                    case == "cache-unavailable"
                );
            }
        }
        if via_action {
            assert!(result.stdout.is_empty(), "{case} {result:?}");
            assert_eq!(
                fs::read(dir.0.join("module-index.json")).unwrap(),
                data,
                "{case}"
            );
            assert!(!dir.0.join("module-index.json.partial").exists());
        } else {
            assert_eq!(result.stdout, if ok { data } else { vec![] }, "{case}");
        }
        let expected = match case {
            "report" | "cold-report" => format!("report_sha256={hash}\n"),
            _ if resume || matches!(case, "final" | "cold-resume") => format!("candidate_sha256={hash}\n"),
            _ => String::new(),
        };
        assert_eq!(fs::read_to_string(output).unwrap(), expected, "{case}");
        if case == "initial" && option_env!("LEAN_CACHE_REPOSITORY").is_some() {
            staged_reads(
                &dir,
                &tag,
                &source,
                &hash,
                &fs::read(dir.0.join("data")).unwrap(),
            );
        }
    }
}

fn catalog_curl(args: &[&str]) {
    if env::var_os("EXACT_GET_TWO").is_some()
        && fs::read_to_string("events").unwrap().contains("get two\n")
    {
        append("events", "curl after get two");
    }
    let tag = env::var("TAG").unwrap();
    let [
        "-q",
        "--silent",
        "--globoff",
        "--proto",
        "=https",
        "--max-redirs",
        "0",
        "--suppress-connect-headers",
        "--include",
        "--max-time",
        budget,
        "--request",
        "GET",
        headers @ ..,
        "--url",
        url,
    ] = args
    else {
        panic!("unexpected curl: {args:?}")
    };
    assert!((0.0..=120.0).contains(&budget.parse::<f64>().unwrap()));
    assert!(env::var_os("GH_TOKEN").is_none() && env::var_os("GITHUB_TOKEN").is_none());
    let body = if *url == format!("https://api.github.com/repos/{REPO}/releases/tags/{tag}") {
        assert_eq!(
            headers,
            [
                "--header",
                "@-",
                "--header",
                "Accept: application/vnd.github+json",
                "--header",
                "User-Agent: trureturing-generation"
            ]
        );
        assert_eq!(
            io::read_to_string(io::stdin()).unwrap(),
            "Authorization: Bearer fixture\n"
        );
        append("read-trace", "catalog");
        fs::read("catalog").unwrap()
    } else {
        let asset = env::var("INDEX_NAME").unwrap_or_else(|_| "candidate-index.json".into());
        assert_eq!(
            *url,
            format!("https://github.com/{REPO}/releases/download/{tag}/{asset}")
        );
        assert_eq!(
            headers,
            [
                "--header",
                "User-Agent: trureturing-generation",
                "--header",
                "Accept: application/vnd.github+json"
            ]
        );
        assert_eq!(io::read_to_string(io::stdin()).unwrap(), "");
        append("read-trace", "asset");
        fs::read("asset").unwrap()
    };
    print!("HTTP/2 200\r\nContent-Length: {}\r\n\r\n", body.len());
    io::stdout().write_all(&body).unwrap();
}

// #668 check-staged-compiler uses the Release digest to address an optional
// cache read. The immutable Release is an independent source of verified bytes.
fn staged_reads(dir: &Fixture, tag: &str, source: &str, digest: &str, data: &[u8]) {
    let mut catalog: Value =
        serde_json::from_slice(&fs::read(dir.0.join("after")).unwrap()).unwrap();
    let original: Value = serde_json::from_slice(&fs::read(dir.0.join("before")).unwrap()).unwrap();
    catalog["assets"]
        .as_array_mut()
        .unwrap()
        .push(original["assets"][0].clone());
    dir.file("catalog", catalog.to_string());
    assert_eq!(fs::read(dir.0.join("entry")).unwrap(), data);
    for case in ["hit", "broken", "denied", "miss", "damaged-release"] {
        let mut damaged = data.to_owned();
        damaged[0] ^= 1;
        let ok = case != "damaged-release";
        dir.file("asset", if ok { data } else { &damaged });
        match case {
            "broken" | "damaged-release" => {
                dir.file("entry", &damaged);
            }
            "miss" => fs::remove_file(dir.0.join("entry")).unwrap(),
            _ => {
                dir.file("entry", data);
            }
        }
        let output = dir.file("observed", "");
        let trace = dir.file("read-trace", "");
        let requests = dir.file("sdk-requests", "");
        let result = command(dir, "check-staged-compiler")
            .args(["--repository", ".", "--plan", "plan"])
            .env("GH_TOKEN", "fixture")
            .env("TAG", tag)
            .env("CASE", case)
            .env("GITHUB_EVENT_NAME", "pull_request")
            .env("STRATALINT_CACHE_WRITES", "false")
            .env("LEAN_MODULE_ACTIONS_CACHE", "1")
            .env("KEY", format!("lean-module-index-{source}"))
            .env("HASH", digest)
            .env("GITHUB_OUTPUT", &output)
            .output()
            .unwrap();
        assert_eq!(result.status.success(), ok, "{case} {result:?}");
        assert!(result.stdout.is_empty(), "{case} {result:?}");
        assert_eq!(fs::read_to_string(requests).unwrap(), "get\n");
        assert_eq!(
            fs::read_to_string(trace).unwrap(),
            if case == "hit" {
                "catalog\n"
            } else {
                "catalog\nasset\n"
            },
            "{case} {result:?}"
        );
        let expected = if ok {
            format!("candidate_sha256={digest}\nstaged_complete=true\n")
        } else {
            String::new()
        };
        assert_eq!(
            fs::read_to_string(output).unwrap(),
            expected,
            "{case} {result:?}"
        );
        if !ok {
            assert!(
                String::from_utf8_lossy(&result.stderr)
                    .contains("Release asset readback differs from metadata"),
                "{result:?}"
            );
        }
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
    const INPUTS: &[&str] = &[
        "*.lean",
        "lean-toolchain",
        "*lake-manifest.json",
        "*lakefile.toml",
        "Meta/tools-release.json",
        "lean-report-inputs.json",
        "src/D5Checks/*.py",
        "src/OmegaChecks/*.py",
    ];
    if let Ok(top) = env::var("TWO_WORKSPACES") {
        let current = env::current_dir().unwrap().canonicalize().unwrap();
        let nested = Path::new(&top).join("work/check");
        match args {
            ["-C", dir, "rev-parse", "--show-toplevel"] => {
                assert_eq!(Path::new(*dir), nested);
                return println!("{top}");
            }
            [
                "-C",
                dir,
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
                "src/*.lean",
                "work/check/src/*.lean",
            ] => {
                assert_eq!(*dir, top);
                return print!(
                    "src/Core.lean\0src/Entry.lean\0src/Side.lean\0work/check/src/Entry.lean\0work/check/src/Side.lean\0"
                );
            }
            [
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
                "*.lean",
            ] => {
                assert_eq!(current, Path::new(&top));
                return print!(
                    "src/Core.lean\0src/Entry.lean\0src/Side.lean\0work/check/src/Entry.lean\0work/check/src/Side.lean\0"
                );
            }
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
                assert_eq!(current, nested);
                assert!(paths.contains(&"*.lean"));
                if paths.contains(&"../../src/*.lean") && env::var_os("DIRTY_OUTER").is_some() {
                    println!(" M src/Core.lean");
                }
                return;
            }
            _ => {}
        }
    }
    let replay = fs::read_to_string("replay-case").ok();
    let source = if env::var_os("MOVE_AFTER_MISS").is_some() && !Path::new("first-lookup").exists()
    {
        "9876543210abcdef9876543210abcdef98765432".to_owned()
    } else {
        env::var("SOURCE").unwrap_or_else(|_| SOURCE.to_owned())
    };
    match args {
        [
            "-c",
            "protocol.version=2",
            "ls-remote",
            "--tags",
            endpoint,
            "refs/tags/lean-modules-*",
        ] if env::var_os("COLD_PLAN").is_some() => {
            assert_eq!(*endpoint, format!("https://github.com/{REPO}.git"));
        }
        [
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "*.lean",
        ] if env::var_os("SAMPLE_PACKAGE").is_some() => print!("Reader.lean\0"),
        [
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            roots @ ..,
        ] if env::var_os("COLD_PLAN").is_some() => {
            if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
                assert_eq!(roots, ["*.lean"]);
            } else {
                assert_eq!(
                    roots,
                    [
                        "D5",
                        "Reg",
                        "src",
                        "Trureturing.lean",
                        "tools/lean-inspector",
                        "tools/lean-inspector-interface"
                    ]
                );
            }
            print!("Trureturing.lean\0");
        }
        [
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "*.lean",
        ] => {
            assert!(Path::new("D5/Root.lean").is_file());
            print!("D5/Root.lean\0Leaf.lean\0");
        }
        ["rev-parse", "HEAD"] => println!("{source}"),
        ["rev-parse", "--verify", "HEAD"] => {
            if replay.is_some() {
                append("calls", "checkout");
            }
            println!("{source}");
        }
        [
            "--no-optional-locks",
            "-C",
            ".",
            "rev-parse",
            "--verify",
            "HEAD",
        ] => println!(
            "{}",
            if replay.as_deref() == Some("moved") {
                "other"
            } else {
                &source
            }
        ),
        ["--no-optional-locks", "-C", ".", "ls-files", "-v", "-z", "--", paths @ ..] => {
            assert_eq!(paths, INPUTS);
            let flag = if env::var("EXACT").as_deref() == Ok("sparse-root") { 'S' } else { 'H' };
            print!("H lake-manifest.json\0{flag} Trureturing.lean\0");
        }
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
            assert_eq!(paths, INPUTS);
            if let Some(case) = replay {
                if case == "dirty" || (case == "during-download" && Path::new("calls").exists()) {
                    println!("?? Extra.lean");
                }
            } else if env::var_os("SAMPLE_PACKAGE").is_some() {
                assert!(Path::new("Reader.lean").is_file());
            } else if !fs::read("Trureturing.lean").unwrap().is_empty() {
                println!(" M Trureturing.lean");
            }
        }
        _ => panic!("unexpected git {args:?}"),
    }
}

// 0932320c tests/staged_compiler.rs:4349-4414,6398-6570,6610-6726,6734-6908,
// 6960-7166. Keep the original CLI, catalog, unit, split, overflow and resume.
// Only the subprocesses outside the publisher are Rust doubles on a private PATH.
fn sha(data: &[u8]) -> String {
    format!("{:x}", Sha256::digest(data))
}

fn checkpoint_worker() {
    let d = fixture("checkpoint-worker");
    for name in ["lake", "lean", "stager"] {
        symlink(env::current_exe().unwrap(), d.0.join(name)).unwrap();
    }
    d.file("Trureturing.lean", "");
    d.file("lean-toolchain", "leanprover/lean4:v4.35.0\n");
    d.file(
        "lake-manifest.json",
        json!({"packages":[{"name":"mathlib","rev":"a".repeat(40)}]}).to_string(),
    );
    let tag = format!("lean-modules-{SOURCE}");
    let context = "b".repeat(64);
    let key = sha(&serde_json::to_vec(&json!([
        "lean-compiler-unit-v3",
        "mathlib",
        [["B", "b"]],
        context
    ]))
    .unwrap());
    let id = sha(&serde_json::to_vec(&json!(["lean-compiler-checkpoint-v3", key, []])).unwrap());
    let mut plan = json!({"kind":"compiler","version":tag,"schema":"lean-module-shards-v1","source":SOURCE,"mathlib":"mathlib","targets":{"B":{"key":"b","shard":"part-1"}}});
    let mut modules = json!({});
    for name in ["A", "B"] {
        modules[name] = json!({"package":"sample","source":format!("{name}.lean"),"build":".","extra_builds":[],"shared_builds":[],"conditional_backends":name=="B","plugin_input":false});
    }
    let schedule = json!({"units":{(key.clone()):{"members":["B"],"deps":[],"context":context,"roots":["B"],"restore":"eAEDAAAAAAE="}},"names":["B"],"coherent":true,"seeds":{"owners":{},"rows":{}}});
    let snap = |plan: &Value| {
        let request = json!({"plan":plan,"modules":modules,"schedule":schedule});
        let out = command(&d, "snapshot-compiler-workers")
            .arg(d.file("req", request.to_string()))
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    plan["compiler_dag"] = snap(&plan);
    let catalog=json!({"format":"compiler-checkpoints-v3","mathlib":"mathlib","units":{(key.clone()):{"inputs":{"B":"b"},"context":context,"deps":[]}}}).to_string();
    d.file("catalog", &catalog);
    let event = d.file(
        "event",
        json!({"repository":{"default_branch":BRANCH}}).to_string(),
    );
    let request = |op: &str, fault: &str| {
        let mut c = command(&d, op);
        c.env("GITHUB_EVENT_PATH", &event)
            .env("FAULT", fault)
            .env("UNIT_ID", &id)
            .env("LEAN_MODULE_ACTIONS_CACHE", "1")
            .env("TRURETURING_COMPILER_SHARD_STAGER", d.0.join("stager"))
            .env("GITHUB_EVENT_NAME", "workflow_dispatch");
        if op != "publish-compiler-catalog" {
            c.env(
                "GITHUB_WORKFLOW_REF",
                format!(
                    "{REPO}/.github/workflows/ci-lean-generation-compile.yml@refs/heads/{BRANCH}"
                ),
            );
        }
        c
    };
    let trace = d.file("events", "");
    let events = |expected: &str| {
        assert_eq!(fs::read_to_string(&trace).unwrap(), expected);
        fs::write(&trace, "").unwrap();
    };
    for fault in ["denied", "interrupted", "corrupt", "changed", "ok"] {
        let out = request("publish-compiler-catalog", fault)
            .env(
                "STRATALINT_CACHE_WRITES",
                if fault == "denied" { "false" } else { "true" },
            )
            .arg(d.file("plan", plan.to_string()))
            .output()
            .unwrap();
        assert_eq!(out.status.success(), fault == "ok", "{fault}: {out:?}");
        assert!(out.stdout.is_empty());
        if fault == "changed" {
            assert!(
                String::from_utf8_lossy(&out.stderr)
                    .contains("compiler inputs differ from the checked-out commit"),
                "{out:?}"
            );
            d.file("Trureturing.lean", "");
        }
        events(match fault {
            "denied" => "",
            "interrupted" => "put catalog\n",
            _ => "put catalog\nget catalog\n",
        });
    }
    fs::create_dir_all(d.0.join(".lake/build")).unwrap();
    d.file("assignment", json!([key]).to_string());
    d.file("receipts", "{}");
    let result = d.0.join("unit-result");
    for (fault, code, log) in [
        ("fail", 1, "lookup unit\nbuild\n"),
        ("corrupt", 1, "lookup unit\nbuild\nput unit\nget unit\n"),
        ("build", 0, "lookup unit\nbuild\nput unit\nget unit\n"),
        ("hit", 0, "lookup unit\nget unit\n"),
        ("complete", 0, ""),
    ] {
        let out = request("run-compiler-units", fault)
            .env("LEAN_COMPILER_UNIT_LOOKUP", "1")
            .args([
                "plan",
                "assignment",
                if fault == "complete" {
                    "pack-rows"
                } else {
                    "receipts"
                },
                "unit-result",
            ])
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(code), "{fault}: {out:?}");
        assert_eq!(result.exists(), code == 0, "{fault}: {out:?}");
        events(log);
        if code == 0 {
            let rows: Value = serde_json::from_slice(&fs::read(&result).unwrap()).unwrap();
            let bytes = fs::read(d.0.join("stored-unit")).unwrap();
            assert_eq!(rows[&key]["version"], "actions-cache");
            assert_eq!(rows[&key]["cache_id"], id);
            assert_eq!(rows[&key]["sha256"], sha(&bytes));
            assert_eq!(rows[&key]["bytes"], bytes.len());
            if fault == "build" {
                fs::copy(&result, d.0.join("pack-rows")).unwrap();
                fs::remove_dir_all(d.0.join(".lake/build")).unwrap();
                fs::create_dir(d.0.join(".lake/build")).unwrap();
            } else {
                assert_eq!(
                    fs::read(&result).unwrap(),
                    fs::read(d.0.join("pack-rows")).unwrap()
                );
            }
            fs::remove_file(&result).unwrap();
        }
    }
    let fingerprint = |inputs: Value| {
        sha(&serde_json::to_vec(&json!([
            ["lean-module-shards-v1", "compiler"],
            "mathlib",
            inputs
        ]))
        .unwrap())
    };
    plan["mathlib_version"] = json!("v4");
    plan["capacity"] = json!(1);
    plan["shards"] = json!({"part-1":{"members":["B"],"fingerprint":fingerprint(json!([["B","b"]])),"key":"v4-part-1.tar.gz","artifact_kind":"compiler","asset":"v4-part-1.tar.gz"}});
    plan["inherited"] = json!({});
    plan["lanes"] = json!([["part-1"]]);
    let mut pair = plan.clone();
    pair["targets"]["A"] = json!({"key":"a","shard":"part-1"});
    pair["compiler_dag"] = snap(&pair);
    pair["compiler_dag"]["seeds"]["owners"]["A"] = json!(format!("{tag}/X.tar.gz"));
    pair["compiler_dag"]["seeds"]["rows"][format!("{tag}/X.tar.gz")] =
        json!({"sha256":sha(&fs::read(d.0.join("stored-unit")).unwrap())});
    pair["shards"]["part-1"]["members"] = json!(["A", "B"]);
    pair["shards"]["part-1"]["fingerprint"] = json!(fingerprint(json!([["A", "a"], ["B", "b"]])));
    pair["lanes"] = json!([[], ["part-1"]]);
    for path in [
        "lib/lean/B.trace",
        "lib/lean/B.olean",
        "lib/lean/B.ilean",
        "ir/B.c",
        "lib/lean/B.olean.hash",
        "lib/lean/B.ilean.hash",
        "ir/B.c.hash",
    ] {
        let build = d.0.join(".lake/build");
        fs::copy(build.join(path), build.join(path.replace("/B.", "/A."))).unwrap();
    }
    d.file("physical-plan", pair.to_string());
    let measure = |op: &str, to: &str| {
        let out = request(op, "measure")
            .args(["physical-plan", "pack-rows", "part-1", to])
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    let parent = measure("pack-compiler-shard", "physical.gz");
    assert_eq!(parent["split_required"], true);
    let rows = measure("measure-compiler-shards", "measured");
    assert_eq!(rows.as_object().unwrap().len(), 2);
    let split = |row: &Value, layout: Value| {
        let identity = json!(["part-1", row["fingerprint"], row["assembly"]]);
        let filename = format!("split-{}.json", sha(identity.to_string().as_bytes()));
        let payload=json!({"group":"part-1","fingerprint":row["fingerprint"],"assembly":row["assembly"],"layout":layout}).to_string();
        let entry = json!({"name":filename,"id":21,"state":"uploaded","size":payload.len(),"digest":format!("sha256:{}",sha(payload.as_bytes()))});
        (filename, payload, entry)
    };
    let (name, data, entry) = split(&parent, json!({"A":["A"],"B":["B"]}));
    let mut existing = vec![entry];
    let mut assets = String::new();
    for n in ["A", "B"] {
        let r = &rows[n];
        existing.push(json!({"name":r["asset"],"id":existing.len()+21,"state":"uploaded","size":r["bytes"],"digest":format!("sha256:{}",r["sha256"].as_str().unwrap())}));
        assets.push_str(&format!(
            "1 {} {}\n",
            r["asset"].as_str().unwrap(),
            r["sha256"].as_str().unwrap()
        ));
    }
    let uploads = d.0.join("uploads");
    for fault in [
        "denied",
        "wrong-lane",
        "missing",
        "conflict",
        "bad-digest",
        "bad-size",
        "busy",
        "ok",
        "reuse",
    ] {
        let out = request("publish-compiler-shards", fault)
            .args([
                "physical-plan",
                "pack-rows",
                "part-1",
                if fault == "wrong-lane" { "0" } else { "1" },
            ])
            .env(
                "STRATALINT_CACHE_WRITES",
                if fault == "denied" { "false" } else { "true" },
            )
            .env("SPLIT", &name)
            .env("EXISTING", json!(existing).to_string())
            .output()
            .unwrap();
        let success = matches!(fault, "busy" | "ok" | "reuse");
        assert_eq!(out.status.success(), success, "{fault}: {out:?}");
        if !success {
            assert!(out.stdout.is_empty());
            if fault.starts_with("bad-") {
                assert_eq!(fs::read_to_string(&uploads).unwrap().lines().count(), 1);
                fs::remove_file(&uploads).unwrap();
            } else {
                assert!(!uploads.exists());
            }
            continue;
        }
        let saved: Value = serde_json::from_slice(&out.stdout).unwrap();
        for n in ["A", "B"] {
            assert_eq!(saved[n]["version"], tag);
            assert_eq!(saved[n]["sha256"], rows[n]["sha256"]);
        }
        if fault == "reuse" {
            assert!(!uploads.exists());
            continue;
        }
        let part = if fault == "busy" { 3 } else { 1 };
        assert_eq!(
            fs::read_to_string(&uploads).unwrap(),
            format!("{part} {name} {}\n{assets}", sha(data.as_bytes()))
        );
        assert_eq!(fs::read(d.0.join("saved-split")).unwrap(), data.as_bytes());
        fs::remove_file(&uploads).unwrap();
    }
    d.file("physical-plan", plan.to_string());
    for fault in ["ok", "resume"] {
        fs::remove_dir_all(d.0.join(".lake/build")).unwrap();
        fs::create_dir(d.0.join(".lake/build")).unwrap();
        let mut worker = request("run-compiler-shard-lane", fault);
        if fault == "resume" {
            let (_, layout, entry) = split(&rows["B"], json!({"B":["B"]}));
            d.file("saved-split", layout);
            worker.env("EXISTING", json!([entry]).to_string());
        }
        let out = worker
            .args(["physical-plan", "0", "pack-rows"])
            .output()
            .unwrap();
        assert!(out.status.success(), "{fault}: {out:?}");
        events("get unit\n");
        assert_eq!(
            serde_json::from_slice::<Value>(&out.stdout).unwrap(),
            json!({"compiled_modules":0,"saved_shards":1})
        );
        let log = fs::read_to_string(&uploads).unwrap();
        assert_eq!(log.lines().count(), 1);
        if fault == "resume" {
            assert!(log.contains(rows["B"]["asset"].as_str().unwrap()));
        }
        fs::remove_file(&uploads).unwrap();
    }
    println!("Bound compiler catalog, unit readback, physical splits and resume passed");
}

fn lake(args: &[&str]) {
    assert_eq!(args, ["build", "@sample/+B:olean"]);
    append("events", "build");
    if env::var("FAULT").unwrap() == "fail" {
        process::exit(17);
    }
    let root = Path::new(".lake/build");
    for p in ["ir/B.c", "lib/lean/B.olean", "lib/lean/B.ilean"] {
        fs::create_dir_all(root.join(p).parent().unwrap()).unwrap();
        fs::write(root.join(p), "example").unwrap();
        fs::write(root.join(format!("{p}.hash")), "2097dbbab075d7a5").unwrap();
    }
    fs::write(root.join("lib/lean/B.trace"),br#"{"depHash":"00000000000006bb","outputs":{"o":["2097dbbab075d7a5.olean"],"i":"2097dbbab075d7a5.ilean","c":"2097dbbab075d7a5.c"}}"#).unwrap();
}

fn lean(args: &[&str]) {
    if args == ["--deps-json", "--stdin"] {
        let name = io::read_to_string(io::stdin()).unwrap();
        if let Ok(top) = env::var("TWO_WORKSPACES") {
            let prefix = if env::current_dir().unwrap().canonicalize().unwrap() == Path::new(&top) {
                ""
            } else {
                "../../"
            };
            assert_eq!(
                name,
                format!("{prefix}src/Core.lean\nsrc/Entry.lean\nsrc/Side.lean\n")
            );
            let record = |imports: Value| json!({"errors":[],"result":{"imports":imports}});
            return print!(
                "{}",
                json!({"imports":[record(json!([])),record(json!([{"module":"Core"}])),record(json!([]))]})
            );
        }
        let dep = match name.as_str() {
            "Reader.lean\n" if env::var_os("SAMPLE_PACKAGE").is_some() => "Std",
            "Trureturing.lean\n" if env::var_os("COLD_PLAN").is_some() => {
                return print!(
                    "{}",
                    json!({"imports":[{"errors":[],"result":{"imports":[]}}]})
                );
            }
            "D5/Root.lean\n" => "Leaf",
            "Leaf.lean\n" => "Mathlib.Data",
            _ => panic!("unexpected header request {name:?}"),
        };
        append("events", "header");
        return print!(
            "{}",
            json!({"imports":[{"errors":[],"result":{"imports":[{"module":dep}]}}]})
        );
    }
    let ["--run", reader] = args else {
        panic!("unexpected lean {args:?}");
    };
    assert!(Path::new(reader).ends_with("ModuleArtifactHashes.lean"));
    let req: Value = serde_json::from_reader(io::stdin()).unwrap();
    assert_eq!(req["localTraces"], json!([]));
    assert_eq!(req["traces"], json!([]));
    for p in req["files"].as_array().unwrap() {
        assert_eq!(fs::read(p.as_str().unwrap()).unwrap(), b"example");
        println!("2097dbbab075d7a5");
    }
}

fn checkpoint_payload(root: &Path, path: &str, key: &str, save: bool, lookup: bool) {
    let kind = path
        .strip_prefix("build/lean-cache/shards/compiler-checkpoints/")
        .unwrap();
    assert!(matches!(kind, "catalog" | "unit"));
    let fault = if env::var_os("COLD_PLAN").is_some() {
        assert_eq!(kind, "catalog");
        if save {
            fs::copy(path, root.join("catalog")).unwrap();
            append(root.join("writes").to_str().unwrap(), "catalog");
        }
        if env::var("INTERRUPT").as_deref() == Ok("catalog") {
            "corrupt".to_owned()
        } else {
            String::new()
        }
    } else {
        env::var("FAULT").unwrap()
    };
    let id = if kind == "catalog" {
        sha(&fs::read(root.join("catalog")).unwrap())
    } else {
        env::var("UNIT_ID").unwrap()
    };
    let prefix = format!("lean-compiler-{kind}-v1-{id}-");
    let stored = root.join(format!("stored-{kind}"));
    let log = root.join("events");
    let op = if save {
        "put"
    } else if lookup {
        "lookup"
    } else {
        "get"
    };
    append(log.to_str().unwrap(), &format!("{op} {kind}"));
    let restore = env::var("INPUT_RESTORE-KEYS").unwrap();
    let address = |bytes: &[u8]| format!("{prefix}{}-{}", sha(bytes), bytes.len());
    if save {
        assert!(!lookup);
        assert_eq!(restore, "");
        let data = fs::read(path).unwrap();
        assert_eq!(key, address(&data));
        if kind == "catalog" {
            assert_eq!(data, fs::read(root.join("catalog")).unwrap());
        }
        if fault == "interrupted" {
            process::exit(11);
        }
        fs::write(stored, data).unwrap();
        println!("::debug::FinalizeCacheEntryUploadResponse: true");
        println!("Cache saved with key: {key}");
        return;
    }
    let mut output = fs::File::create(env::var_os("GITHUB_OUTPUT").unwrap()).unwrap();
    writeln!(output, "cache-primary-key<<d\n{key}\nd").unwrap();
    if lookup {
        assert_eq!(kind, "unit");
        assert_eq!(key, prefix);
        assert_eq!(restore, prefix);
        if fault != "hit" {
            println!("Cache not found for input keys: {key}, {prefix}");
            return;
        }
    } else {
        assert_eq!(restore, format!("{key}-retry-"));
    }
    let mut bytes = fs::read(stored).unwrap();
    let matched = address(&bytes);
    if !lookup {
        assert_eq!(key, matched);
        if fault == "corrupt" {
            bytes[0] ^= 1;
        }
        fs::write(path, bytes).unwrap();
        if fault == "changed" {
            fs::write(root.join("Trureturing.lean"), "changed").unwrap();
        }
    }
    writeln!(
        output,
        "cache-matched-key<<a\n{matched}\na\ncache-hit<<x\n{}\nx",
        !lookup
    )
    .unwrap();
}

fn shard_gh(args: &[&str], fault: &str) {
    let ["api", "--allow-escape-sequences", uri, extra @ ..] = args else {
        panic!("unexpected gh {args:?}");
    };
    let path = uri.strip_prefix(&format!("repos/{REPO}/")).unwrap();
    let version = format!("lean-modules-{SOURCE}");
    if path == "releases/assets/21" {
        assert_eq!(extra, ["-H", "Accept: application/octet-stream"]);
        return send("saved-split");
    }
    assert!(extra.is_empty());
    if path == format!("git/matching-refs/tags/{version}-part-") {
        return print!("[]");
    }
    if let Some(tag) = path.strip_prefix("git/ref/tags/") {
        return print!(
            "{}",
            json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":SOURCE}})
        );
    }
    let tag = path.strip_prefix("releases/tags/").unwrap();
    let id = if tag == version {
        1
    } else {
        assert_eq!(tag, format!("{version}-part-3"));
        3
    };
    let mut assets = json!([]);
    if id == 1 {
        match fault {
            "missing" => {
                eprintln!("(HTTP 404)");
                process::exit(1);
            }
            "reuse" | "resume" => {
                assets = serde_json::from_str(&env::var("EXISTING").unwrap()).unwrap()
            }
            "busy" => assets = json!([{"name":env::var("SPLIT").unwrap(),"state":"starter"}]),
            "conflict" => {
                assets = json!([{"name":env::var("SPLIT").unwrap(),"state":"uploaded","size":2,"digest":"sha256:bad"}])
            }
            _ => {}
        }
    }
    print!(
        "{}",
        json!({"tag_name":tag,"draft":false,"prerelease":false,"id":id,"assets":assets})
    );
}

fn stager(args: &[&str]) {
    let ["stage-release-asset", repo, id, name, digest, file] = args else {
        panic!("unexpected stager {args:?}");
    };
    assert_eq!(*repo, REPO);
    let bytes = fs::read(file).unwrap();
    assert_eq!(*digest, sha(&bytes));
    append("uploads", &format!("{id} {name} {digest}"));
    if name.starts_with("split-") {
        fs::write("saved-split", &bytes).unwrap();
    }
    let fault = env::var("FAULT").unwrap();
    let size = bytes.len() + usize::from(fault == "bad-size");
    let digest = if fault == "bad-digest" {
        "bad"
    } else {
        *digest
    };
    print!(
        "{}",
        json!({"name":name,"id":21,"state":"uploaded","size":size,"digest":format!("sha256:{digest}")})
    );
}

fn checkpoint_action(program: &str) {
    let var = |name| env::var(name).unwrap();
    let root = std::path::PathBuf::from(var("HOME"));
    let expected = std::path::PathBuf::from(var("LEAN_CACHE_ACTION_PATH")).join("dist");
    let save = Path::new(program) == expected.join("save-only/index.js");
    if !save {
        assert_eq!(Path::new(program), expected.join("restore-only/index.js"));
    }
    let here = env::current_dir().unwrap();
    for name in ["RUNNER_TEMP", "TMPDIR", "GITHUB_WORKSPACE"] {
        assert_eq!(Path::new(&var(name)).canonicalize().unwrap(), here);
    }
    for name in [
        "GITHUB_OUTPUT",
        "GITHUB_STATE",
        "GITHUB_ENV",
        "GITHUB_PATH",
        "GITHUB_STEP_SUMMARY",
    ] {
        let file = std::path::PathBuf::from(var(name));
        assert_eq!(file.parent().unwrap().canonicalize().unwrap(), here);
        assert_eq!(fs::read(file).unwrap(), b"");
    }
    let key = var("INPUT_KEY");
    let path = var("INPUT_PATH");
    if env::var_os("EXACT").is_some() {
        assert!(!save);
        assert_eq!(var("INPUT_LOOKUP-ONLY"), "false");
        assert_eq!(var("INPUT_RESTORE-KEYS"), "");
        let name = if key == format!("lean-module-index-{SOURCE}") {
            "asset"
        } else {
            assert!(matches!(key.as_str(), "one" | "two"));
            key.as_str()
        };
        let bytes = fs::read(root.join(name)).unwrap();
        assert_eq!(
            path,
            format!("build/lean-cache/modules/{}/payload", sha(&bytes))
        );
        append(
            root.join("events").to_str().unwrap(),
            &format!("get {name}"),
        );
        let deadline_case = env::var("EXACT_GET_TWO").ok();
        if name == "two" && deadline_case.as_deref() == Some("slow") {
            // Only this physical GET outlives the four-second operation budget.
            std::thread::sleep(std::time::Duration::from_secs(6));
            append(root.join("events").to_str().unwrap(), "get two finished late");
        }
        fs::write(var("GITHUB_OUTPUT"),format!("cache-primary-key<<d\n{key}\nd\ncache-matched-key<<a\n{key}\na\ncache-hit<<x\ntrue\nx\n")).unwrap();
        fs::write(
            path,
            if deadline_case.is_some() || var("EXACT") == "warm" {
                &bytes[..]
            } else {
                b"corrupt"
            },
        )
        .unwrap();
        return;
    }
    if env::var_os("UNIT_ID").is_some() || env::var_os("COLD_PLAN").is_some() {
        return checkpoint_payload(&root, &path, &key, save, var("INPUT_LOOKUP-ONLY") == "true");
    }
    let hash = var("HASH");
    assert_eq!(key, var("KEY"));
    assert_eq!(var("INPUT_RESTORE-KEYS"), "");
    assert_eq!(var("INPUT_ENABLECROSSOSARCHIVE"), "false");
    assert_eq!(var("INPUT_FAIL-ON-CACHE-MISS"), "false");
    let module = key.starts_with("lean-module-index-");
    let lookup = var("INPUT_LOOKUP-ONLY") == "true";
    if module {
        assert_eq!(path, format!("build/lean-cache/modules/{hash}/payload"));
        if lookup {
            assert!(!root.join("entry").exists());
        }
    } else {
        assert!(!lookup);
        assert_eq!(key, format!("lean-generation-v1-{hash}"));
        assert_eq!(path, "build/lean-cache/generation/index.json");
    }
    if var("CASE") == "no-v2" {
        assert!(!save && env::var_os("ACTIONS_CACHE_SERVICE_V2").is_none());
    } else {
        assert_eq!(var("ACTIONS_CACHE_SERVICE_V2"), "true");
    }
    assert!(io::read_to_string(io::stdin()).unwrap().is_empty());
    let case = var("CASE");
    let mut trace = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(root.join("sdk-requests"))
        .unwrap();
    writeln!(
        trace,
        "{}",
        if save {
            "put"
        } else if lookup {
            "lookup"
        } else {
            "get"
        }
    )
    .unwrap();
    let entry = root.join("entry");
    if save {
        assert!(!lookup);
        assert_eq!(
            fs::read(&path).unwrap(),
            fs::read(root.join("data")).unwrap()
        );
        if module {
            append(root.join("writes").to_str().unwrap(), "cache");
        }
        if case == "cache-unavailable" {
            process::exit(1);
        }
        fs::copy(path, entry).unwrap();
        if module && case == "cold" {
            // test-generation.mjs:294-306, another writer supplied these bytes.
            println!("::warning::Cache write denied: your cache is now read-only");
            return;
        }
        println!("::debug::FinalizeCacheEntryUploadResponse: true");
        println!("Cache saved with key: {key}");
        return;
    }
    let mut fields = fs::File::create(var("GITHUB_OUTPUT")).unwrap();
    if case == "no-receipt" {
        return;
    }
    writeln!(fields, "cache-primary-key<<d\n{key}\nd").unwrap();
    if case == "denied" {
        eprintln!("::warning::Failed to restore: HTTP 403 Forbidden");
    }
    if !entry.exists() {
        println!("Cache not found for input keys: {key}");
        return;
    }
    writeln!(
        fields,
        "cache-matched-key<<a\n{key}\na\ncache-hit<<x\ntrue\nx"
    )
    .unwrap();
    if !lookup {
        fs::copy(entry, path).unwrap();
    }
}

fn checkpoint_receipts() {
    let dir = fixture("checkpoint-receipts");
    let data = b"{\"unit\":\"a\"}";
    dir.file("data", data);
    let digest = format!("{:x}", Sha256::digest(data));
    let key = format!("lean-generation-v1-{digest}");
    let trace = dir.file("sdk-requests", "");
    let output = dir.file("outside", "untouched");
    let invoke = |op: &str, case: &str, code: i32, requests: &str| {
        fs::write(&trace, "").unwrap();
        let mut cmd = command(&dir, op);
        cmd.args([
            digest.as_str(),
            if op == "generation-get" {
                "received"
            } else {
                "data"
            },
        ])
        .env("CASE", case)
        .env("KEY", &key)
        .env("HASH", &digest)
        .env("GITHUB_OUTPUT", &output)
        .env("GITHUB_STATE", &output);
        match case {
            "write-only" => {
                cmd.env("ACTIONS_CACHE_MODE", "write-only");
            }
            "read-only" => {
                cmd.env("ACTIONS_CACHE_MODE", "read");
            }
            "no-v2" => {
                cmd.env_remove("ACTIONS_CACHE_SERVICE_V2");
            }
            "wrong-repo" => {
                cmd.env("GITHUB_REPOSITORY", "example/other");
            }
            "wrong-action" => {
                cmd.env("LEAN_CACHE_ACTION_PATH", &dir.0);
            }
            "child" => {
                cmd.env("GITHUB_EVENT_NAME","workflow_dispatch")
                .env("GITHUB_WORKFLOW_REF",format!("{REPO}/.github/workflows/ci-lean-generation-compile.yml@refs/heads/{BRANCH}"));
            }
            _ => {}
        }
        let result = cmd.output().unwrap();
        assert_eq!(result.status.code(), Some(code), "{case} {result:?}");
        if code == 4 || code == 5 {
            let reason = if code == 4 { "missing" } else { "corrupt" };
            assert_eq!(
                String::from_utf8_lossy(&result.stderr),
                format!("{reason} Actions generation index {digest}\n")
            );
        }
        assert!(result.stdout.is_empty(), "{case} {result:?}");
        assert_eq!(
            fs::read_to_string(&trace).unwrap(),
            requests,
            "{case} {result:?}"
        );
        assert_eq!(fs::read_to_string(&output).unwrap(), "untouched");
        assert_eq!(
            dir.0.join("received").exists(),
            code == 0 && op == "generation-get"
        );
        assert!(!dir.0.join("build").exists());
    };
    for case in ["wrong-repo", "wrong-action", "write-only", "child"] {
        invoke("compiler-receipts-put", case, 1, "");
    }
    for case in ["read-only", "no-v2"] {
        invoke("compiler-receipts-put", case, 1, "get\n");
    }
    for case in ["denied", "no-receipt"] {
        invoke("generation-get", case, 1, "get\n");
    }
    invoke("generation-get", "child", 4, "get\n");
    invoke("compiler-receipts-put", "new", 0, "get\nput\nget\n");
    invoke("compiler-receipts-put", "reuse", 0, "get\n");
    dir.file("entry", "broken");
    invoke("generation-get", "broken", 5, "get\n");
    dir.file("entry", data);
    invoke("generation-get", "hit", 0, "get\n");
    assert_eq!(fs::read(dir.0.join("received")).unwrap(), data);
}

fn node(args: &[&str]) {
    match args {
        [program] => checkpoint_action(program),
        [
            ".github/actions/lean-cache-shards/run.mjs",
            "compiler-cache-put",
            "catalog",
            id,
            sha,
            len,
            path,
        ] => {
            let bytes = fs::read(path).unwrap();
            assert!(env::var_os("COLD_PLAN").is_some());
            assert_eq!(id, sha);
            assert_eq!(*sha, self::sha(&bytes));
            assert_eq!(*len, bytes.len().to_string());
            if env::var("INTERRUPT").as_deref() == Ok("catalog") {
                process::exit(9)
            }
            fs::write("catalog", bytes).unwrap();
            append("writes", "catalog");
        }

        [
            ".github/actions/lean-cache-shards/run.mjs",
            "compiler-cache-list",
            "unit",
            path,
        ] => {
            if Path::new("units").exists() {
                fs::copy("units", path).unwrap();
            } else if Path::new("receipt-units").exists() {
                fs::copy("receipt-units", path).unwrap();
            } else {
                fs::write(path, "[]").unwrap();
            }
        }
        [
            ".github/actions/lean-cache-shards/run.mjs",
            "module-put",
            key,
            digest,
            path,
        ] => {
            assert_eq!(*key, env::var("KEY").unwrap());
            assert_eq!(*digest, env::var("HASH").unwrap());
            assert_eq!(fs::read(path).unwrap(), fs::read("data").unwrap());
            append("writes", "cache");
            if env::var("CASE").as_deref() == Ok("cache-unavailable") {
                process::exit(1);
            }
        }
        _ => panic!("unexpected node {args:?}"),
    }
}

// Command responses used by #631 stage_candidate_before_final_publication.
// The files under this fixture replace all network and cache services.
fn stage_gh(args: &[&str], case: &str) {
    let tag = env::var("TAG").unwrap();
    match args {
        ["release", "upload", target, "-R", REPO, path] => {
            let name = Path::new(path).file_name().unwrap().to_str().unwrap();
            assert_eq!(*target, tag);
            assert_eq!(name, "candidate-index.json");
            assert_eq!(fs::read(path).unwrap(), fs::read("data").unwrap());
            append("writes", "upload");
            if case == "concurrent" {
                process::exit(1);
            }
        }
        ["api", "--allow-escape-sequences", uri, tail @ ..] => {
            let path = uri.strip_prefix(&format!("repos/{REPO}/")).unwrap();
            match (path, tail) {
                (_, []) if path == format!("git/matching-refs/tags/{tag}-part-") => {
                    assert!(!matches!(case, "cold-inherited" | "cold-resume"));
                    print!("[]");
                }
                ("releases/assets/15", ["-H", "Accept: application/octet-stream"]) => send("split"),
                ("releases/assets/7", ["-H", "Accept: application/octet-stream", "-H", range]) => {
                    let end = fs::metadata("physical").unwrap().len() - 1;
                    assert_eq!(*range, format!("Range: bytes=0-{end}"));
                    send("physical");
                }
                (_, []) if path == format!("git/ref/tags/{tag}") => send("reference"),
                (_, []) if path == format!("releases/tags/lean-modules-{}", "c".repeat(40)) => {
                    send("prior")
                }
                (_, []) if path == format!("releases/tags/{tag}") => {
                    let writes = fs::read_to_string("writes").unwrap();
                    if writes.contains("upload") {
                        send("after");
                    } else if case == "created" && !writes.contains("create") {
                        eprintln!("(HTTP 404)");
                        process::exit(1);
                    } else {
                        send("before");
                    }
                }
                (
                    "releases",
                    [
                        "-X",
                        "POST",
                        "-f",
                        name,
                        "-f",
                        target,
                        "-f",
                        title,
                        "-f",
                        body,
                        "-f",
                        "make_latest=false",
                    ],
                ) => {
                    assert_eq!(*name, format!("tag_name={tag}"));
                    assert_eq!(
                        *target,
                        format!("target_commitish={}", env::var("SOURCE").unwrap())
                    );
                    assert!(title.starts_with("name=") && body.starts_with("body="));
                    append("writes", "create");
                    send("before");
                }
                ("releases/assets/14", ["-X", "DELETE"]) => append("writes", "delete"),
                ("releases/assets/11", ["-H", "Accept: application/octet-stream"]) => {
                    if case == "corrupt" {
                        println!("different");
                    } else {
                        send("data");
                    }
                }
                _ => panic!("unexpected API call {args:?}"),
            }
        }
        _ => panic!("unexpected gh {args:?}"),
    }
}

// test-generation.mjs:513–635. Exercise the original list operation via
// compiler-receipts, including pagination before filtering and an unavailable page.
fn inventory(endpoint: &str) {
    let prefix = "lean-compiler-unit-v1-";
    let base = format!(
        "repos/{REPO}/actions/caches?sort=created_at&direction=asc&ref=refs%2Fheads%2F{}&per_page=100&key={prefix}&page=",
        BRANCH.replace('/', "%2F")
    );
    let page = endpoint.strip_prefix(&base).unwrap();
    append("list-calls", page);
    if Path::new("limited").exists() {
        fs::remove_file("limited").unwrap();
        print!("HTTP/2.0 403 Forbidden\r\nRetry-After: 0\r\n\r\n{{}}");
        eprintln!("gh: API rate limit exceeded (HTTP 403)");
        process::exit(1);
    }
    if Path::new("denied").exists() {
        eprintln!("gh: Forbidden (HTTP 403)");
        process::exit(1);
    }
    let raw = if Path::new("units").exists() {
        fs::read("units").unwrap()
    } else if Path::new("receipt-units").exists() {
        fs::read("receipt-units").unwrap()
    } else {
        b"[]".to_vec()
    };
    print!("HTTP/2.0 200 OK\r\n\r\n");
    let Ok(units) = serde_json::from_slice::<Vec<Value>>(&raw) else {
        print!("invalid");
        return;
    };
    let reference = format!("refs/heads/{BRANCH}");
    let version = if Path::new("gzip").exists() {
        "d6abaff4ffe87209ef558eb8178930275705eb0e0e2d257e45238b4a6c84b8f4"
    } else {
        "2bff694f94e00efede1e8ef17bcacd9609433a36c11ffc4428ae221ba7377120"
    };
    let mut rows = Vec::new();
    if Path::new("second-page").exists() && page == "1" {
        rows.resize(100, json!({"ref":"refs/heads/pr"}));
    } else {
        for unit in units {
            let id = unit["id"].as_str().unwrap();
            let sha = unit["sha256"].as_str().unwrap();
            let bytes = unit["bytes"].as_u64().unwrap();
            let key = format!("{prefix}{id}-{sha}-{bytes}");
            let wrong = key.replace(sha, &"0".repeat(64));
            rows.extend([
                json!({"key":wrong,"ref":"refs/heads/pr","version":version}),
                json!({"key":wrong,"ref":reference,"version":"different"}),
                json!({"key":format!("{wrong}x"),"ref":reference,"version":version}),
                json!({"key":key.replace(sha,"bad"),"ref":reference,"version":version}),
                json!({"key":format!("{key}-retry-0001020304050607"),"ref":reference,"version":version}),
            ]);
        }
    }
    print!("{}", json!({"actions_caches":rows}));
}

fn cold_gh(args: &[&str]) {
    let tag = if Path::new("src/Entry.lean").is_file() {
        format!("lean-modules-{SOURCE}-workspace-comparison")
    } else {
        format!("lean-modules-{SOURCE}")
    };
    match args {
        ["release", "upload", target, "-R", REPO, path] => {
            let name = Path::new(path).file_name().unwrap().to_str().unwrap();
            assert_eq!(*target, tag);
            assert!(matches!(name, LAYOUT | PLAN));
            if env::var("INTERRUPT").as_deref() == Ok(name) {
                process::exit(9);
            }
            fs::copy(path, name).unwrap();
            append("writes", name);
        }
        ["api", "--include", endpoint] => inventory(endpoint),
        ["api", "graphql", "-f", query, "-f", owner, "-f", name]
            if query.contains("lean-modules-") =>
        {
            let (org, repo) = REPO.split_once('/').unwrap();
            assert_eq!(*owner, format!("owner={org}"));
            assert_eq!(*name, format!("name={repo}"));
            print!(
                "{}",
                json!({"data":{"repository":{"refs":{"nodes":[],"pageInfo":{"endCursor":"more","hasNextPage":false}}}}})
            );
        }
        ["api", "--allow-escape-sequences", uri, tail @ ..] => {
            let path = uri.strip_prefix(&format!("repos/{REPO}/")).unwrap();
            if path.starts_with("releases/assets/") {
                assert_eq!(tail, ["-H", "Accept: application/octet-stream"]);
            } else {
                assert!(tail.is_empty());
            }
            match path {
                "releases/assets/1" if env::var_os("CORRUPT_LAYOUT_READBACK").is_some() => {
                    let mut payload = fs::read(LAYOUT).unwrap();
                    payload[0] ^= 1;
                    io::stdout().write_all(&payload).unwrap();
                }
                "releases/assets/1" => send(LAYOUT),
                "releases/assets/2" => send(PLAN),
                _ if path == format!("git/matching-refs/tags/{tag}-part-") => print!("[]"),
                _ if path == format!("git/ref/tags/{tag}") => print!(
                    "{}",
                    json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":SOURCE}})
                ),
                _ if path == format!("releases/tags/{tag}") => {
                    let mut assets = vec![];
                    if let Ok(first) = fs::read_to_string("first-lookup") {
                        fs::remove_file("first-lookup").unwrap();
                        match first.as_str() {
                            "absent" => {
                                eprintln!("(HTTP 404)");
                                process::exit(1);
                            }
                            "no-asset" => {}
                            "starter" => {
                                assets.push(json!({"id":2,"name":PLAN,"state":"starter","size":0}))
                            }
                            _ => panic!("unexpected first lookup {first}"),
                        }
                    }
                    for (id, name) in [(1, LAYOUT), (2, PLAN), (3, "candidate-index.json")] {
                        if let Ok(bytes) = fs::read(name) {
                            assets.push(json!({"name":name,"id":id,"size":bytes.len(),"state":"uploaded","digest":format!("sha256:{}",sha(&bytes))}));
                        }
                    }
                    print!(
                        "{}",
                        json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":assets})
                    );
                }
                _ => panic!("unexpected API call {path}"),
            }
        }
        _ => panic!("unexpected gh {args:?}"),
    }
}

fn gh(args: &[&str]) {
    assert_eq!(env::var("GH_HOST").unwrap(), "github.com");
    assert_eq!(env::var("GH_PROMPT_DISABLED").unwrap(), "1");
    if env::var_os("COLD_PLAN").is_some() {
        return cold_gh(args);
    }
    if Path::new("replay-case").exists() {
        let ["api", "--allow-escape-sequences", uri, extra @ ..] = args else {
            panic!("unexpected gh {args:?}");
        };
        let tag = format!("lean-modules-{SOURCE}");
        let path = uri.strip_prefix(&format!("repos/{REPO}/")).unwrap();
        if path == "releases/assets/17" {
            assert_eq!(extra, ["-H", "Accept: application/octet-stream"]);
        } else {
            assert!(extra.is_empty());
        }
        let case = fs::read_to_string("replay-case").unwrap();
        append("calls", path);
        if path == format!("releases/tags/{tag}") {
            match case.as_str() {
                "absent" | "denied" | "failed" => {
                    let status = match case.as_str() {
                        "absent" => 404,
                        "denied" => 403,
                        _ => 503,
                    };
                    eprintln!("(HTTP {status})");
                    process::exit(1);
                }
                _ => send("release"),
            }
        } else if path == format!("git/ref/tags/{tag}") {
            send("reference");
        } else {
            assert_eq!(path, "releases/assets/17");
            let mut payload = fs::read("saved").unwrap();
            match case.as_str() {
                "corrupt" => payload[0] ^= 1,
                "truncated" => {
                    payload.pop();
                }
                "asset-error" => {
                    eprintln!("(HTTP 404)");
                    process::exit(1);
                }
                _ => {}
            }
            io::stdout().write_all(&payload).unwrap();
        }
        return;
    }
    if env::var_os("EXACT").is_some() {
        if env::var_os("EXACT_GET_TWO").is_some()
            && fs::read_to_string("events").unwrap().contains("get two\n")
        {
            append("events", "gh after get two");
        }
        let ["api", "--allow-escape-sequences", uri, extra @ ..] = args else {
            panic!("unexpected gh {args:?}");
        };
        let tag = env::var("TAG").unwrap();
        let path = uri.strip_prefix(&format!("repos/{REPO}/")).unwrap();
        if let Some(id) = path.strip_prefix("releases/assets/") {
            assert_eq!(extra, ["-H", "Accept: application/octet-stream"]);
            let file = match id {
                "13" => "plan",
                "14" => "one",
                "15" => "two",
                _ => panic!("unexpected asset {id}"),
            };
            append("events", &format!("release {file}"));
            return send(file);
        }
        assert!(extra.is_empty());
        if path == format!("git/ref/tags/{tag}") {
            return print!(
                "{}",
                json!({"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":SOURCE}})
            );
        }
        if path == format!("releases/tags/{tag}-part-2") {
            return send("part");
        }
        assert_eq!(path, format!("releases/tags/{tag}"));
        if env::var("EXACT").as_deref() == Ok("unavailable") {
            append("read-trace", "catalog");
        }
        return send("catalog");
    }
    if let Ok(fault) = env::var("FAULT") {
        return shard_gh(args, &fault);
    }
    if let ["api", "--include", endpoint] = args {
        return inventory(endpoint);
    }
    if let Ok(case) = env::var("CASE") {
        return stage_gh(args, &case);
    }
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

// #641 activation.rs: module_shard_dispatch skips empty files, but an
// addressed publication miss must survive the dispatcher's exit mapping.
fn exact_restore() {
    let d = fixture("exact-compiler");
    let tag = format!("lean-modules-{SOURCE}");
    let run = |stage: &str, version: &str, names: &str, observe: &str| {
        let mut restore = command(&d, "module-shard-recovery");
        if stage == "false" {
            restore.env("EXACT", "unavailable");
        }
        restore
            .args(["restore", "compiler", stage, version, "targets-file"])
            .arg(d.file("roots", names))
            .env("GH_TOKEN", "fixture")
            .env("TAG", &tag)
            .env("LEAN_CACHE_OBSERVE", observe)
            .env("STRATALINT_CACHE_WRITES", "false")
            .output()
            .unwrap()
    };
    let skip = run("true", &tag, " \n", "1");
    assert!(skip.status.success() && skip.stdout.is_empty() && skip.stderr.is_empty(), "{skip:?}");
    assert!(!run("true", "", " ", "1").status.success());
    assert!(!run("1", &tag, " ", "1").status.success());
    assert!(!d.0.join("read-trace").exists());
    d.file(
        "catalog",
        json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[]}).to_string(),
    );
    let initial = run("true", &tag, "D5.Root", "0");
    assert_eq!(initial.status.code(), Some(3), "{initial:?}");
    assert_eq!(fs::read_to_string(d.0.join("read-trace")).unwrap(), "catalog\n");
    for stage in ["true", "false"] {
        for observe in ["0", "1"] {
            d.file("read-trace", "");
            let miss = run(stage, &tag, "Zed\nAlpha\nZed\n", observe);
            assert_eq!(miss.status.code(), Some(3), "{stage} {observe}: {miss:?}");
            assert!(miss.stdout.is_empty());
            let expected = if observe == "1" {
                concat!(
                    "LEAN_CACHE_OBSERVATION {\"kind\": \"compiler\", \"module\": \"Alpha\", \"reason\": \"publication-unavailable\"}\n",
                    "LEAN_CACHE_OBSERVATION {\"kind\": \"compiler\", \"module\": \"Zed\", \"reason\": \"publication-unavailable\"}\n"
                )
            } else {
                ""
            };
            assert_eq!(miss.stderr, expected.as_bytes());
            assert_eq!(fs::read_to_string(d.0.join("read-trace")).unwrap(), "catalog\n");
        }
    }

    d.file("catalog", "{");
    let failed = run("true", &tag, "Alpha\n", "1");
    let quiet = run("true", &tag, "Alpha\n", "0");
    assert_eq!(failed.status.code(), Some(1));
    assert!(failed.stdout.is_empty() && !failed.stderr.is_empty());
    assert_eq!(failed.status, quiet.status);
    assert_eq!(failed.stdout, quiet.stdout);
    assert_eq!(failed.stderr, quiet.stderr);
    assert!(!String::from_utf8_lossy(&quiet.stderr).contains("publication-unavailable"));
}

// #631 staged_compiler.rs:5703, original archive bytes for the restore cases.
fn compiler_test_archive(manifest: &Value, trace: &[u8], fault: &str) -> Vec<u8> {
    let mut tar = tar::Builder::new(flate2::write::GzEncoder::new(
        Vec::new(),
        flate2::Compression::fast(),
    ));
    let mut add = |name: &str, data: &[u8]| {
        let mut h = tar::Header::new_gnu();
        h.set_mode(0o644);
        if fault == "mode" && name == "ir/B.c" {
            h.as_gnu_mut().unwrap().mode[0] = b'x';
        }
        h.set_size(data.len() as u64);
        tar.append_data(&mut h, name, data).unwrap();
    };
    add("shard-members.json", manifest.to_string().as_bytes());
    for member in manifest.as_object().unwrap().values() {
        for path in member["paths"].as_array().unwrap() {
            let path = path.as_str().unwrap();
            let body: &[u8] = match path {
                "lib/lean/A.trace" => br#"{"outputs":{"o":["a"],"i":"i","c":"c"}}"#,
                "lib/lean/B.trace" | "native/lib/lean/B.trace" => trace,
                "lib/lean/Leaf.trace"
                | "lib/lean/D5/Root.trace"
                | "lib/lean/D5/S0/Foo/Other.trace" => trace,
                "ir/B.c.o.export.trace" => {
                    br#"{"depHash":"00000000000006bb","outputs":"2097dbbab075d7a5.o"}"#
                }
                "native/ir/B.c.hash" if fault == "sidecar" => b"0000000000000000",
                "native/ir/B.c" if fault == "content" => b"modified",
                _ if path.ends_with(".hash") => b"2097dbbab075d7a5",
                _ => b"example",
            };
            add(path, body);
        }
    }
    tar.into_inner().unwrap().finish().unwrap()
}

// #641 test_lean_module_cache.py, cold and warm scoped restore from a
// frozen plan. #631 restore_published_compiler supplies the physical manifest.
// Only the Release, Git and SDK commands are doubled. No Lake or compiler
// executable exists in this fixture, including for key misses.
fn restore_compiler_files() {
    let cases = [
        "cold",
        "sparse-root",
        "warm",
        "damaged-cache",
        "legacy-plan",
        "interrupted",
        "promoted",
        "named-staged",
        "named-published",
        "wrong-workspace",
        "wrong-workspace-index",
        "wrong-plan",
        "wrong-index",
        "corrupt-index",
        "missing-dep",
        "unknown-root",
        "mixed-unknown-root",
        "unknown-legacy-root",
        "unknown-final-root",
        "unknown-root-missing-dep",
        "key-miss",
        "missing-published-member",
        "bad-shard",
        "bad-owner",
        "conflict",
        "different-env",
        "previous-source",
        "verified-no-v2",
        "bad-file",
    ];
    let cases = cases.into_iter().map(|case| (case, false, None)).chain([
        ("cold", true, None),
        ("promoted", true, None),
        ("named-published", true, None),
        ("unknown-final-root", true, None),
        ("promoted", true, Some("fast")),
        ("promoted", true, Some("slow")),
    ]);
    for (case, trace_read, deadline_case) in cases {
        let d = fixture("restore-exact");
        d.file("Trureturing.lean", "");
        d.file("lean-toolchain", "leanprover/lean4:v4.35.0\n");
        d.file(
            "lake-manifest.json",
            json!({"packages":[{"name":"mathlib","rev":"a".repeat(40)}]}).to_string(),
        );
        let scoped = matches!(case, "named-staged" | "named-published"
            | "wrong-workspace" | "wrong-workspace-index");
        let tag = if scoped {
            format!("lean-modules-{SOURCE}-workspace-comparison")
        } else {
            format!("lean-modules-{SOURCE}")
        };
        let other = format!("{tag}-part-2");
        let mut index = json!({"schema":"lean-module-shards-v1","kind":"compiler",
            "version":tag,"source":SOURCE,"mathlib":"a".repeat(40),"targets":{},"shards":{}});
        let mut modules = json!({});
        let asset = |id: u32, name: &str, data: &[u8]| {
            json!({"id":id,"name":name,"state":"uploaded",
            "size":data.len(),"digest":format!("sha256:{}",sha(data))})
        };
        let mut release = json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[]});
        let mut split = json!({"tag_name":other,"draft":false,"prerelease":false,"assets":[]});
        for (id, group, owner, names) in [
            (14, "one", &tag, &["D5.Root", "D5.S0.Foo.Other"][..]),
            (15, "two", &other, &["Leaf"][..]),
        ] {
            let mut manifest = json!({});
            for &name in names {
                let stem = name.replace('.', "/");
                let mut paths = vec![format!("lib/lean/{stem}.trace")];
                for file in [
                    format!("lib/lean/{stem}.olean"),
                    format!("lib/lean/{stem}.ilean"),
                    format!("ir/{stem}.c"),
                ] {
                    paths.push(format!("{file}.hash"));
                    paths.push(file);
                }
                manifest[name] = json!({"build":".","paths":paths});
                modules[name] = json!({"package":"sample","source":format!("{stem}.lean"),"build":".",
                    "extra_builds":[],"shared_builds":[],"conditional_backends":false,"plugin_input":false});
                let deps = if name == "D5.Root" {
                    json!(["Leaf"])
                } else {
                    json!([])
                };
                index["targets"][name] =
                    json!({"shard":group,"key":sha(name.as_bytes()),"deps":deps});
            }
            let data =
                compiler_test_archive(&manifest, br#"{"outputs":{"o":["a"],"i":"i","c":"c"}}"#, "");
            let file = format!("{group}.tar.gz");
            let meta = asset(id, &file, &data);
            let catalog = if id == 14 { &mut release } else { &mut split };
            catalog["assets"].as_array_mut().unwrap().push(meta);
            index["shards"][group] = json!({"version":owner,"key":group,"asset":file,"artifact_kind":"compiler",
                "sha256":sha(&data),"bytes":data.len(),"members":names});
            d.file(group, data);
        }
        let input = json!({"plan":index,"modules":modules,"schedule":{"units":{},"coherent":true}});
        let snap = command(&d, "snapshot-compiler-workers")
            .arg(d.file("snapshot", input.to_string()))
            .output()
            .unwrap();
        assert!(snap.status.success(), "{snap:?}");
        let mut plan = index.clone();
        plan["compiler_dag"] = serde_json::from_slice(&snap.stdout).unwrap();
        let fallback = matches!(case, "different-env" | "previous-source" | "verified-no-v2");
        if fallback {
            symlink(env::current_exe().unwrap(), d.0.join("lean")).unwrap();
            fs::create_dir(d.0.join("D5")).unwrap();
            d.file(
                "lakefile.toml",
                "name='sample'\ndefaultTargets=['D5.Root']\n[[lean_lib]]\nname='D5.Root'",
            );
            d.file("D5/Root.lean", "import Leaf\n");
            d.file("Leaf.lean", "import Mathlib.Data\n");
            let keys = command(&d, "compiler-source-keys")
                .arg("D5.Root")
                .output()
                .unwrap();
            assert!(keys.status.success(), "{keys:?}");
            let keys: Value = serde_json::from_slice(&keys.stdout).unwrap();
            for name in ["D5.Root", "Leaf"] {
                index["targets"][name]["key"] = keys["targets"][name]["key"].clone();
            }
        }
        match case {
            "bad-file" => plan["compiler_dag"]["files"]["lean-toolchain"] = json!("f".repeat(64)),
            "different-env" => plan["compiler_dag"]["environment"][0] = json!("other"),
            "verified-no-v2" => index["compiler_imports_verified"] = json!(1),
            "wrong-plan" => plan["mathlib"] = json!("b".repeat(40)),
            "wrong-index" => index["source"] = json!("b".repeat(40)),
            "wrong-workspace-index" => index["version"] = json!(format!("lean-modules-{SOURCE}-workspace-portable")),
            "missing-dep" | "unknown-root-missing-dep" => {
                plan["targets"]["D5.Root"]["deps"] = json!(["Unknown"]);
            }
            "key-miss" => index["targets"]["Leaf"]["key"] = json!("c".repeat(64)),
            "missing-published-member" => {
                index["targets"].as_object_mut().unwrap().remove("Leaf").unwrap();
                index["shards"].as_object_mut().unwrap().remove("two").unwrap();
            }
            "bad-owner" => index["shards"]["one"]["members"] = json!(["D5.Root", "Leaf"]),
            "bad-shard" => {
                d.file("two", b"broken");
            }
            "conflict" => {
                fs::create_dir_all(d.0.join(".lake/build/lib/lean")).unwrap();
                d.file(".lake/build/lib/lean/Leaf.olean", b"existing");
            }
            _ => {}
        }
        let mut plan_name = "compiler-plan-v2.json";
        let name = if matches!(case, "interrupted" | "promoted" | "named-published" | "unknown-final-root") {
            "index.json"
        } else {
            "candidate-index.json"
        };
        let assets = release["assets"].as_array_mut().unwrap();
        if matches!(
            case,
            "legacy-plan" | "unknown-legacy-root" | "verified-no-v2"
        ) {
            assets.push(json!({"name":plan_name,"state":"starter","size":0}));
            plan_name = "compiler-plan-v1.json";
        }
        let plan = plan.to_string().into_bytes();
        assets.push(asset(13, plan_name, &plan));
        d.file("plan", plan);
        let data = index.to_string().into_bytes();
        let digest = sha(&data);
        let mut meta = asset(12, name, &data);
        if matches!(case, "promoted" | "named-published" | "unknown-final-root") {
            meta["label"] = json!("verified-compiler-index");
        }
        assets.push(meta);
        if matches!(case, "cold" | "corrupt-index") {
            assets.push(asset(16, "index.json", &data));
        }
        d.file("catalog", release.to_string());
        d.file("part", split.to_string());
        d.file(
            "asset",
            if case == "corrupt-index" {
                &b"broken"[..]
            } else {
                &data
            },
        );
        let output = d.file("observed", "");
        let events = d.file("events", "");
        let staged = !matches!(case, "promoted" | "named-published" | "unknown-final-root");
        let (roots, missing) = match case {
            "unknown-root" => ("Missing\n", Some("Missing")),
            "mixed-unknown-root" => ("D5.Root\nZed\nAlpha\n", Some("Alpha")),
            "unknown-legacy-root" => ("D5.Root\nInit\n", Some("Init")),
            "unknown-final-root" => ("D5.Root\nMissing\n", Some("Missing")),
            "unknown-root-missing-dep" => ("D5.Root\nMissing\n", None),
            _ => ("D5.Root\nD5.Root\n", None),
        };
        let cache = deadline_case.is_some() || matches!(case, "warm" | "damaged-cache");
        let mut restore = command(&d, "module-shard-recovery");
        if let Some(delay) = deadline_case {
            restore
                .env("EXACT_GET_TWO", delay)
                .env("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS", "4");
        }
        if trace_read {
            restore.env("LEAN_MODULE_READ_TRACE", "1");
        }
        if scoped {
            restore.env("LEAN_COMPILER_WORKSPACE", if case == "wrong-workspace" { "portable" } else { "comparison" });
        }
        let result = restore
            .args([
                "restore",
                "compiler",
                if staged { "true" } else { "false" },
                &tag,
                "targets-file",
            ])
            .arg(d.file("roots", roots))
            .env("GH_TOKEN", "fixture")
            .env("TAG", &tag)
            .env("EXACT", case)
            .env(
                "SOURCE",
                if case == "previous-source" {
                    "d".repeat(40)
                } else {
                    SOURCE.to_owned()
                },
            )
            .env("GITHUB_EVENT_NAME", "pull_request")
            .env("STRATALINT_CACHE_WRITES", "false")
            .env("LEAN_MODULE_ACTIONS_CACHE", if cache { "1" } else { "0" })
            .env(
                "LEAN_CACHE_OBSERVE",
                if deadline_case.is_some() || matches!(case, "key-miss" | "missing-published-member") {
                    "1"
                } else {
                    "0"
                },
            )
            .env("INDEX_NAME", name)
            .env("GITHUB_OUTPUT", &output)
            .output()
            .unwrap();
        let timed_out = deadline_case == Some("slow");
        if timed_out {
            assert_eq!(
                fs::read_to_string(&events).unwrap(),
                "get asset\nrelease plan\nget one\nget two\n",
                "{case}/{deadline_case:?}: {result:?}"
            );
        }
        let valid = !timed_out
            && (fallback
                || matches!(
                    case,
                    "cold" | "warm" | "damaged-cache" | "legacy-plan" | "interrupted" | "promoted"
                        | "named-staged" | "named-published"
                ));
        assert_eq!(
            result.status.code(),
            Some(i32::from(!valid)),
            "{case}/{deadline_case:?}: {result:?}"
        );
        let received = if staged && !matches!(case, "wrong-index" | "corrupt-index" | "wrong-workspace" | "wrong-workspace-index") {
            format!("candidate_sha256={digest}\n")
        } else if trace_read && !staged && valid {
            format!("published_sha256={digest}\n")
        } else {
            String::new()
        };
        assert_eq!(
            fs::read_to_string(output).unwrap(),
            received,
            "{case}: {result:?}"
        );
        assert!(!d.0.join(".lake/build/lean-inspector").exists());
        if timed_out {
            assert!(result.stdout.is_empty(), "{result:?}");
            let stderr = std::str::from_utf8(&result.stderr).unwrap();
            assert_eq!(
                stderr.lines().last(),
                Some("module-shard-recovery restore: Release operation deadline exhausted"),
                "{stderr}"
            );
            let transfers: Vec<Value> = stderr.lines()
                .filter_map(|line| line.strip_prefix("LEAN_CACHE_TRANSFER "))
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(transfers.len(), 2, "{stderr}");
            assert_eq!(transfers[0]["status"], "completed");
            assert_eq!(transfers[1]["status"], "failed");
            for field in ["transport", "archive_bytes", "restore_ns"] {
                assert_eq!(transfers[1].get(field), Some(&Value::Null));
            }
            assert!(
                stderr.contains("\"module\": \"Leaf\", \"reason\": \"download-failed\""),
                "{stderr}"
            );
            assert_eq!(
                fs::read(d.0.join(".lake/build/lib/lean/D5/Root.olean")).unwrap(),
                b"example"
            );
            assert!(!d.0.join(".lake/build/lib/lean/Leaf.olean").exists());
        }
        assert!(
            !d.0.join(".lake/build/lib/lean/D5/S0/Foo/Other.olean")
                .exists()
        );
        if missing.is_some() || matches!(case, "unknown-root-missing-dep" | "sparse-root") {
            let detail = match (case, missing) {
                ("sparse-root", _) => "incomplete Git package checkout".to_owned(),
                (_, Some(root)) => format!("unknown Lean module: {root}"),
                (_, None) => "missing dependency: Unknown".to_owned(),
            };
            let diagnostic = format!("module-shard-recovery restore: {detail}\n");
            assert_eq!(result.stderr, diagnostic.as_bytes(), "{case}");
            assert!(result.stdout.is_empty(), "{case}: {result:?}");
            assert_eq!(fs::read_to_string(&events).unwrap(), "release plan\n", "{case}");
            assert!(!d.0.join(".lake/build").exists(), "{case}");
        }
        if matches!(case, "key-miss" | "missing-published-member") {
            let reason = if case == "key-miss" {
                "compiler-key-mismatch"
            } else {
                "published-target-unavailable"
            };
            let stderr = std::str::from_utf8(&result.stderr).unwrap();
            let expected = format!(
                "LEAN_CACHE_OBSERVATION {{\"kind\": \"compiler\", \"module\": \"Leaf\", \"reason\": \"{reason}\"}}\n",
            );
            assert!(stderr.starts_with(&expected), "{case}: {stderr}");
            assert_eq!(stderr.matches(&expected).count(), 1);
            assert_eq!(fs::read_to_string(&events).unwrap(), "release plan\nrelease one\n");
        }
        if valid || matches!(case, "key-miss" | "missing-published-member" | "conflict") {
            let n = if valid { 2 } else { 1 };
            assert_eq!(
                serde_json::from_slice::<Value>(&result.stdout).unwrap(),
                json!({"requested":2,"restored":n,"compiler_restored":n,"source":SOURCE}),
                "{case}"
            );
            assert_eq!(
                fs::read(d.0.join(".lake/build/lib/lean/D5/Root.olean")).unwrap(),
                b"example"
            );
            let leaf = d.0.join(".lake/build/lib/lean/Leaf.olean");
            if valid {
                assert_eq!(fs::read(leaf).unwrap(), b"example");
                let trace = fs::read_to_string(&events).unwrap();
                assert_eq!(
                    trace,
                    match case {
                        "promoted" if deadline_case.is_some() =>
                            "get asset\nrelease plan\nget one\nget two\n",
                        "warm" => "get asset\nrelease plan\nget one\nget two\n",
                        "previous-source" | "verified-no-v2" =>
                            "header\nheader\nrelease one\nrelease two\n",
                        "different-env" =>
                            "release plan\nheader\nheader\nrelease one\nrelease two\n",
                        "damaged-cache" =>
                            "get asset\nrelease plan\nget one\nrelease one\nget two\nrelease two\n",
                        _ => "release plan\nrelease one\nrelease two\n",
                    },
                    "{case} {result:?}"
                );
            } else if case == "conflict" {
                assert_eq!(fs::read(leaf).unwrap(), b"existing");
            } else {
                assert!(!leaf.exists());
            }
        } else {
            assert!(!result.stderr.is_empty(), "{case}");
        }
        if matches!(case, "wrong-workspace" | "wrong-workspace-index") {
            assert!(!d.0.join(".lake/build").exists(), "{case}");
            assert!(fs::read_to_string(events).unwrap().is_empty(), "{case}");
        }
    }
}

fn main() {
    let argv: Vec<_> = env::args().collect();
    let args: Vec<_> = argv[1..].iter().map(String::as_str).collect();
    if env::var_os("PROMOTION_FIXTURE").is_some() {
        return match Path::new(&argv[0]).file_name().unwrap().to_str().unwrap() {
            "git" => promotion::git(&args),
            "gh" => promotion::gh(&args),
            name => panic!("unexpected promotion command {name}"),
        };
    }
    if let Some(root) = env::var_os("STAGED_FIXTURE") {
        return match Path::new(&argv[0]).file_name().unwrap().to_str().unwrap() {
            "curl" => staged::curl(&args),
            "node" => staged::node(&args),
            "python3" | "python" => {
                fs::write(Path::new(&root).join("called-python"), b"").unwrap();
                process::exit(85);
            }
            name => panic!("unexpected staged command {name}"),
        };
    }
    match Path::new(&argv[0]).file_name().unwrap().to_str().unwrap() {
        "git" => git(&args),
        "lean" => lean(&args),
        "lake" => lake(&args),
        "stager" => stager(&args),
        "node" => node(&args),
        "gh" => gh(&args),
        "curl" => catalog_curl(&args),
        "python3" => historical_worker(&args),
        "zstd" => {
            assert_eq!(args, ["--quiet", "--version"]);
            if !Path::new("gzip").exists() {
                eprintln!("zstd version 1.5.7");
            }
        }
        name if name.starts_with("compiler_checkout-") => {
            standalone_compiler();
            nested_compiler_sources();
            cold_plan_action(PUBLISHER);
            let replayed = replay_saved_compiler_plan(PUBLISHER, "replay-compiler-plan");
            let actions = replay_saved_compiler_plan(PUBLISHER, PLAN_ACTION);
            println!("{replayed} compiler replay and {actions} module plan action cases passed");
            exact_restore();
            if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
                restore_compiler_files();
                checkpoint_receipts();
                checkpoint_worker();
            }
            compiler_unit_receipts();
            pending_compiler_lanes();
            stage_candidate_before_final_publication();
            staged::protected_check_runs_through_publication_cli();
            promotion::promote_verified_indexes_without_live_writes();
            println!("Staged compiler verification passed");
            println!("Compiler unit receipts, pending compiler lanes and candidate staging passed");
        }
        name => panic!("unexpected command {name}"),
    }
}
