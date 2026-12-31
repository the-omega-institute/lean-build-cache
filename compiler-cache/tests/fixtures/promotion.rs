//! #631 tests/staged_compiler.rs:8441–8736. Copyright 2026 The Omega Institute.
//! Apache-2.0. Preserve the original transfer cases, using Rust process
//! doubles instead of the shell fixtures. Also run each compiler case through
//! the original module-promote action and check its summary.
use super::{BRANCH, REPO, append, fixture, send};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path, process::Command};

pub fn git(args: &[&str]) {
    let previous = env::var("OLD").unwrap();
    let tip = env::var("SOURCE").unwrap();
    let url = format!("https://github.com/{REPO}.git");
    match args {
        [
            "-c",
            "protocol.version=2",
            "ls-remote",
            "--tags",
            endpoint,
            "refs/tags/lean-modules-*-report*",
        ] if *endpoint == url => println!("{previous}\trefs/tags/lean-modules-{previous}-report"),
        ["rev-list", "--first-parent", sha] if *sha == tip => println!("{previous}"),
        ["init", "--bare", "--quiet"] => (),
        [
            "fetch",
            "--quiet",
            "--no-tags",
            "--filter=tree:0",
            "--depth=128",
            endpoint,
            sha,
        ] if *endpoint == url && *sha == tip => (),
        _ => panic!("unexpected git arguments {args:?}"),
    }
}

pub fn gh(args: &[&str]) {
    let case = env::var("CASE").unwrap();
    let tag = env::var("TAG").unwrap();
    let previous = env::var("OLD").unwrap();
    let source = env::var("SOURCE").unwrap();
    if let ["release", "upload", version, "-R", repo, file] = args {
        assert_eq!((*version, *repo), (tag.as_str(), REPO));
        assert_eq!(Path::new(file).file_name().unwrap(), "index.json");
        assert_eq!(fs::read(file).unwrap(), fs::read("data").unwrap());
        append("writes", "upload");
        if matches!(case.as_str(), "lost-upload" | "missing-after-error") {
            eprintln!("interrupted upload");
            std::process::exit(1);
        }
        return;
    }
    let ["api", "--allow-escape-sequences", url, flags @ ..] = args else {
        panic!("unexpected gh arguments {args:?}")
    };
    let endpoint = url.strip_prefix(&format!("repos/{REPO}/")).unwrap();
    match (endpoint, flags) {
        (s, []) if s == format!("git/ref/tags/{tag}") => send("reference"),
        (s, []) if s == format!("releases/tags/lean-modules-{previous}-report") => send("old"),
        (s, []) if s == format!("releases/tags/{tag}") => {
            let uploaded = fs::read_to_string("writes")
                .unwrap()
                .lines()
                .any(|line| line == "upload");
            send(if uploaded { "after" } else { "before" });
        }
        ("releases/assets/11", ["-H", "Accept: application/octet-stream"]) => send("data"),
        ("releases/10", ["-X", "PATCH", "-f", name, "-f", body]) => {
            assert_eq!(
                *name,
                format!("name={}", fs::read_to_string("title").unwrap())
            );
            assert_eq!(
                *body,
                format!("body={}", fs::read_to_string("body").unwrap())
            );
            append("writes", "page");
            send(if case == "lost-page" {
                "before"
            } else {
                "page"
            });
        }
        ("releases/assets/13", []) => send("shard"),
        ("releases/assets/13", ["-X", "PATCH", "-f", "label="]) => {
            append("writes", "clear");
            send(if case == "lost-clear" {
                "ready"
            } else {
                "cleared"
            });
        }
        ("releases/assets/14", []) => send("layout"),
        ("releases/assets/14", ["-X", "PATCH", "-f", "label="]) => {
            append("writes", "split");
            send("split-clear");
        }
        ("releases/assets/14", ["-H", "Accept: application/octet-stream"]) => send("split"),
        ("releases/assets/12", ["-X", "DELETE"]) => {
            append("writes", "delete");
            if case == "delete-failure" {
                std::process::exit(1);
            }
        }
        ("releases/assets/12", ["-X", "PATCH", "-f", label]) => {
            assert_eq!(*label, format!("label={}", env::var("LABEL").unwrap()));
            append("writes", "label");
            if case == "lost-response" {
                std::process::exit(1);
            }
            send("ready");
        }
        ("releases/assets/12", ["-H", "Accept: application/octet-stream"]) => {
            if case == "corrupt" {
                println!("bad")
            } else if case == "corrupt-same-size" {
                let mut bytes = fs::read("data").unwrap();
                bytes[0] ^= 1;
                std::io::Write::write_all(&mut std::io::stdout(), &bytes).unwrap();
            } else {
                send("data")
            }
        }
        (s, []) if s == format!("branches/{BRANCH}") => {
            print!("{}", json!({"protected":true,"commit":{"sha":source}}))
        }
        (s, []) if s == format!("compare/{previous}...{source}?per_page=1") => print!(
            "{}",
            json!({"merge_base_commit":{"sha":env::var("BASE").unwrap()}})
        ),
        _ => panic!("unexpected gh arguments {args:?}"),
    }
}

pub fn promote_verified_indexes_without_live_writes() {
    let source = "a".repeat(40);
    let previous = "b".repeat(40);
    let tag = format!("lean-modules-{source}");
    for ((case, kind, writes, success), action) in [
        (
            "initial",
            "compiler",
            "page\nclear\nsplit\nupload\nlabel\n",
            true,
        ),
        (
            "bad-layout",
            "compiler",
            "page\nclear\nupload\nlabel\n",
            true,
        ),
        (
            "wrong-key",
            "compiler",
            "page\nclear\nupload\nlabel\n",
            true,
        ),
        (
            "wrong-label",
            "compiler",
            "page\nsplit\nupload\nlabel\n",
            true,
        ),
        ("lost-page", "compiler", "page\n", false),
        ("lost-clear", "compiler", "page\nclear\n", false),
        ("retry", "compiler", "", true),
        ("repair", "compiler", "label\n", true),
        ("recover", "compiler", "delete\nupload\nlabel\n", true),
        ("left-workspace", "compiler", "upload\nlabel\n", true),
        ("right-workspace", "compiler", "upload\nlabel\n", true),
        ("wrong-workspace", "compiler", "", false),
        // Existing finalizer cases from #18, now running through the original
        // Release transport and action, with no network access.
        ("lost-upload", "compiler", "upload\nlabel\n", true),
        ("missing-after-error", "compiler", "upload\n", false),
        ("missing-after-success", "compiler", "upload\n", false),
        ("changed-after-upload", "compiler", "upload\n", false),
        ("draft-after-upload", "compiler", "upload\n", false),
        ("no-prerelease-flag", "compiler", "upload\n", false),
        ("second-starter", "compiler", "delete\nupload\n", false),
        ("delete-failure", "compiler", "delete\n", false),
        ("nonempty-starter", "compiler", "", false),
        ("invalid-starter", "compiler", "", false),
        ("conflict", "compiler", "", false),
        ("missing", "compiler", "", false),
        ("bad-shard", "compiler", "", false),
        ("digest", "compiler", "", false),
        ("fork", "compiler", "", false),
        ("unprotected", "compiler", "", false),
        ("wrong-ref", "compiler", "", false),
        ("corrupt", "compiler", "upload\n", false),
        ("corrupt-same-size", "compiler", "upload\n", false),
        ("lost-label", "compiler", "upload\nlabel\n", false),
        ("lost-response", "compiler", "upload\nlabel\n", false),
        ("patch-id", "compiler", "upload\nlabel\n", false),
        ("patch-name", "compiler", "upload\nlabel\n", false),
        ("patch-state", "compiler", "upload\nlabel\n", false),
        ("patch-digest", "compiler", "upload\nlabel\n", false),
        ("patch-length", "compiler", "upload\nlabel\n", false),
        ("published", "compiler", "", true),
        ("published-unmarked", "compiler", "", false),
        ("published-report-label", "compiler", "", false),
        ("published-missing", "compiler", "", false),
        ("report-pair", "report", "", false),
        ("unrelated", "report", "", false),
        ("report", "report", "page\nupload\nlabel\n", true),
        ("audit", "report", "", true),
    ]
    .into_iter()
    .flat_map(|row| {
        let through_action = row.1 == "compiler" && !row.0.starts_with("published");
        std::iter::once((row, false)).chain(through_action.then_some((row, true)))
    }) {
        let dir = fixture(case);
        let report = kind == "report";
        let audit = case == "audit" || case.starts_with("published");
        let workspace = match case {
            "left-workspace" | "wrong-workspace" => Some("left"),
            "right-workspace" => Some("right"),
            _ => None,
        };
        let version = if let Some(workspace) = workspace {
            format!("{tag}-workspace-{workspace}")
        } else if report {
            format!("{tag}-report")
        } else {
            tag.clone()
        };
        let label = format!("verified-{kind}-index");
        let hash = "1".repeat(64);
        let mathlib = "c".repeat(40);
        let address = format!(
            "{:x}",
            Sha256::digest(
                serde_json::to_vec(&json!([
                    "lean-module-shards-v1",
                    mathlib,
                    [["Module", "key"]]
                ]))
                .unwrap()
            )
        );
        let index = json!({"source":source,"version":version,"schema":"lean-module-shards-v1","kind":kind,"mathlib":mathlib,
            "compiler_version":if case=="report-pair" {"bad"} else {&tag},
            "targets":{"Module":{"shard":"M","key":if case=="wrong-key"{"other"}else{"key"}}},
            "shards":{"M":{"version":version,"asset":"M.tar.gz","bytes":31,"sha256":hash,"fingerprint":address,"members":["Module"]}}});
        let bytes = serde_json::to_vec(&index).unwrap();
        let digest = format!("{:x}", Sha256::digest(&bytes));
        let prepared = json!({"id":11,"name":"candidate-index.json","state":"uploaded","size":bytes.len(),"digest":format!("sha256:{digest}")});
        let mut final_item = prepared.clone();
        final_item["name"] = json!("index.json");
        final_item["id"] = json!(12);
        let mut rows = vec![prepared];
        let pending = matches!(
            case,
            "initial"
                | "bad-layout"
                | "wrong-key"
                | "wrong-label"
                | "lost-clear"
                | "audit"
                | "conflict"
        );
        let mut shard = json!({"id":13,"name":"M.tar.gz","state":"uploaded","size":if case=="bad-shard"{11}else{31},"digest":format!("sha256:{hash}")});
        shard["label"] = Value::Null;
        dir.file("cleared", shard.to_string());
        if pending {
            shard["label"] = json!(if case == "wrong-label" {
                &hash
            } else {
                &address
            });
            let split = json!({"layout":{"M":[if case=="bad-layout"{"Other"}else{"Module"}]},"fingerprint":address}).to_string();
            dir.file("split", &split);
            let mut layout = json!({"id":14,"name":format!("split-{address}.json"),"state":"uploaded","size":split.len(),"digest":format!("sha256:{:x}",Sha256::digest(split.as_bytes()))});
            layout["label"] = Value::Null;
            dir.file("split-clear", layout.to_string());
            layout["label"] = json!(address);
            dir.file("layout", layout.to_string());
            dir.file("shard", shard.to_string());
            rows.push(layout);
        }
        if case != "missing" {
            rows.push(shard);
        }
        let repo = format!("https://github.com/{REPO}");
        let title = format!(
            "{} · aaaaaaaa",
            if report {
                "Lean module report"
            } else {
                "Lean compilation cache"
            }
        );
        let body = format!(
            "[Download the latest Truth snapshot and DAG]({repo}/releases/latest) · [Download the full index (index.json)]({repo}/releases/download/{version}/index.json) · [View source (aaaaaaaa)]({repo}/tree/{source})\n\n**1** modules across **1** shards. This release publishes **1** and reuses **0** from earlier releases.\n\n### Downloads for this release\n\n| File | Modules | Compressed size |\n| --- | ---: | ---: |\n| [M.tar.gz]({repo}/releases/download/{version}/M.tar.gz) | 1 | 0.00 MiB |\n\nTo download a module, find `targets[module].shard` in the index. Use `shards[shard].version` and `.asset` to locate its file."
        );
        let body = if !report && option_env!("LEAN_CACHE_REPOSITORY").is_some() {
            body.split_once(" · ").unwrap().1.to_string()
        } else {
            body
        };
        dir.file("title", &title);
        dir.file("body", &body);
        dir.file(
            "page",
            json!({"id":10,"tag_name":version,"name":title,"body":body}).to_string(),
        );
        let stale = pending || matches!(case, "report" | "lost-page");
        let catalog = |rows: &[Value]| json!({"id":10,"tag_name":version,"draft":false,"prerelease":false,"assets":rows,"name":title,"body":if stale{""}else{&body}});
        let mut complete = rows.clone();
        let starter = json!({"name":"index.json","id":12,"state":"starter","size":0});
        complete.push(if case == "second-starter" {
            starter.clone()
        } else {
            final_item.clone()
        });
        let mut after = catalog(&complete);
        match case {
            "changed-after-upload" => after["tag_name"] = json!("another"),
            "draft-after-upload" => after["draft"] = json!(true),
            "no-prerelease-flag" => after["prerelease"] = Value::Null,
            "missing-after-error" | "missing-after-success" => after = catalog(&rows),
            _ => {}
        }
        dir.file("after", after.to_string());
        if matches!(case, "repair" | "published-unmarked") {
            rows.push(final_item.clone());
        }
        final_item["label"] = json!(label);
        if matches!(case, "retry" | "audit" | "published") {
            rows.push(final_item.clone());
        }
        if case == "published-report-label" {
            final_item["label"] = json!("verified-report-index");
            rows.push(final_item.clone());
        }
        if matches!(case, "recover" | "second-starter" | "delete-failure") {
            rows.push(starter);
        } else if case == "nonempty-starter" {
            rows.push(json!({"name":"index.json","id":12,"state":"starter","size":1}));
        } else if case == "invalid-starter" {
            rows.push(json!({"name":"index.json","id":0,"state":"starter","size":0}));
        }
        if case == "conflict" {
            rows.push(json!({"name":"index.json","id":12,"state":"uploaded","size":1}));
        }
        match case {
            "lost-label" => final_item["label"] = json!(""),
            "patch-id" => final_item["id"] = json!(43),
            "patch-name" => final_item["name"] = json!("candidate-index.json"),
            "patch-state" => final_item["state"] = json!("starter"),
            "patch-digest" => final_item["digest"] = json!(format!("sha256:{hash}")),
            "patch-length" => final_item["size"] = json!(bytes.len() + 1),
            _ => {}
        }
        dir.file("ready", final_item.to_string());
        dir.file("before", catalog(&rows).to_string());
        dir.file("data", &bytes);
        dir.file("reference",json!({"ref":format!("refs/tags/{version}"),"object":{"type":"commit","sha":if case=="wrong-ref"{&previous}else{&source}}}).to_string());
        dir.file("old",json!({"tag_name":format!("lean-modules-{previous}-report"),"draft":false,"prerelease":false,"assets":[final_item]}).to_string());
        let log = dir.file("writes", "");
        let repo = if case == "fork" {
            "other/project"
        } else {
            REPO
        };
        let workflow = if report { "report" } else { "cache" };
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
        let summary = dir.0.join("summary");
        cmd.env_clear();
        if let Some(workspace) = workspace {
            cmd.env("LEAN_COMPILER_WORKSPACE", if case == "wrong-workspace" { "right" } else { workspace });
        }
        if action {
            cmd.arg("module-promote")
                .env("INPUT_KIND", kind)
                .env("INPUT_VERSION", &version)
                .env("GITHUB_STEP_SUMMARY", &summary);
        } else {
            cmd.arg("promote-module-index");
            if audit {
                cmd.arg("--check-published");
            }
            cmd.args([kind, &version]);
        }
        let result = cmd
            .current_dir(&dir.0)
            .env("PATH", &dir.0)
            .env("TMPDIR", &dir.0)
            .env("PROMOTION_FIXTURE", &dir.0)
            .env("CASE", case)
            .env("LABEL", label)
            .env("TAG", &version)
            .env("SOURCE", &source)
            .env("OLD", &previous)
            .env(
                "BASE",
                if case == "unrelated" {
                    &source[..5]
                } else {
                    &previous
                },
            )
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
            .env(
                "STRATALINT_CACHE_WRITES",
                if audit { "false" } else { "true" },
            )
            .env(
                format!("LEAN_{}_VERIFIED_INDEX_SHA256", kind.to_uppercase()),
                if case == "digest" { &hash } else { &digest },
            )
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(if success { 0 } else { 1 }),
            "{case}: {result:?}"
        );
        assert_eq!(
            fs::read_to_string(&log).unwrap(),
            writes,
            "{case}: {result:?}"
        );
        if success {
            let status = if audit { "verified" } else { "published" };
            let record = json!({"version":version,"status":status});
            if action {
                let line = "Compiler cache release published and verified (100%).\n";
                assert_eq!(fs::read_to_string(&summary).unwrap(), line);
                assert_eq!(result.stdout, format!("{record}\n{line}").as_bytes());
            } else {
                assert_eq!(
                    serde_json::from_slice::<Value>(&result.stdout).unwrap(),
                    record
                );
            }
        } else {
            assert!(!summary.exists());
            let reason = match case {
                "missing-after-error" => "interrupted upload",
                "missing-after-success" => "missing uploaded index",
                "changed-after-upload" | "draft-after-upload" | "no-prerelease-flag" => {
                    "module release changed during upload"
                }
                "corrupt-same-size" => "Release asset readback differs from metadata",
                "lost-label" | "patch-id" | "patch-name" | "patch-state" | "patch-digest"
                | "patch-length" => "acceptance label update did not persist",
                "published-unmarked" => "invalid label",
                "published-report-label" => {
                    "published index does not match verified bytes and label"
                }
                "published-missing" => "missing final index",
                _ => "",
            };
            assert!(
                String::from_utf8_lossy(&result.stderr).contains(reason),
                "{case}: {result:?}"
            );
            assert!(
                result.stdout.is_empty() && !result.stderr.is_empty(),
                "{case}: {result:?}"
            );
        }
    }
}
