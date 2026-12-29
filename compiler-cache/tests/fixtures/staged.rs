//! The #668 protected_check_runs_through_publication_cli cases, including the
//! missing and interrupted responses from 1dd1368b. Apache-2.0, The Omega Institute.
//! The child commands are Rust doubles for fixtures/staged_curl.sh and module-get.
use super::*;

pub fn curl(args: &[&str]) {
    let ["-q", options @ .., "--url", url] = args else {
        panic!("unexpected curl arguments {args:?}");
    };
    assert!(options.contains(&"--include"));
    assert!(options.windows(2).any(|pair| pair == ["--request", "GET"]));
    assert!(!options.iter().any(|arg| arg.starts_with("--data")
        || arg.starts_with("--form")
        || matches!(*arg, "--upload-file" | "-d" | "-T" | "-F" | "--url")));
    let auth = *url != env::var("STAGED_ASSET_URL").unwrap();
    assert_eq!(options.contains(&"@-"), auth);
    assert_eq!(
        io::read_to_string(io::stdin()).unwrap(),
        if auth {
            "Authorization: Bearer fixture\n"
        } else {
            ""
        }
    );
    append(
        &env::var("STAGED_HTTP_TRACE").unwrap(),
        &format!("GET {url}"),
    );
    let file = if *url == env::var("STAGED_CATALOG_URL").unwrap() {
        if Path::new("catalog-next.http").exists() && Path::new("catalog-seen").exists() {
            "catalog-next.http"
        } else {
            fs::write("catalog-seen", "").unwrap();
            "catalog.http"
        }
    } else if auth {
        assert_eq!(*url, env::var("STAGED_API_URL").unwrap());
        "api.http"
    } else {
        "asset.http"
    };
    match fs::read(file) {
        Ok(data) => io::stdout().write_all(&data).unwrap(),
        Err(_) => process::exit(1),
    }
}

pub fn node(args: &[&str]) {
    let key = env::var("KEY").unwrap();
    let digest = env::var("HASH").unwrap();
    append(
        &env::var("STAGED_HTTP_TRACE").unwrap(),
        &format!("module-get {key} {digest}"),
    );
    if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
        let [program] = args else {
            panic!("unexpected SDK command {args:?}");
        };
        assert_eq!(env::var("INPUT_LOOKUP-ONLY").unwrap(), "false");
        checkpoint_action(program);
    } else {
        let [
            ".github/actions/lean-cache-shards/run.mjs",
            "module-get",
            address,
            hash,
            file,
        ] = args
        else {
            panic!("unexpected module command {args:?}");
        };
        assert_eq!(*address, key);
        assert_eq!(*hash, digest);
        if !Path::new("entry").exists() {
            process::exit(4);
        }
        fs::copy("entry", file).unwrap();
    }
}

fn response(status: u16, body: &[u8]) -> Value {
    json!([status, std::str::from_utf8(body).unwrap()])
}
pub fn protected_check_runs_through_publication_cli() {
    fn http(fixture: &Fixture, name: &str, reply: Value) {
        let body = reply[1].as_str().unwrap();
        fixture.file(
            name,
            format!(
                "HTTP/1.1 {} Fixture\r\nContent-Length: {}\r\n\r\n{body}",
                reply[0],
                body.len()
            ),
        );
    }

    let source = "a".repeat(40);
    let version = format!("lean-modules-{source}");
    let schema = "lean-module-shards-v1";
    let shard_sha = "b".repeat(64);
    let fingerprint = format!(
        "{:x}",
        Sha256::digest(
            br#"[["lean-module-shards-v1","compiler"],"mathlib",[["D5.Probe","input"]]]"#
        )
    );
    let plan = json!({
        "schema": schema, "source": source, "version": version, "kind": "compiler", "mathlib": "mathlib",
        "targets": {"D5.Probe": {"key": "input", "deps": [], "shard": "D5"}},
        "lanes": [["D5"]], "compiler_dag": {"coherent": true},
    });
    let catalog_url = format!("https://api.github.com/repos/{REPO}/releases/tags/{version}");
    let asset_url =
        format!("https://github.com/{REPO}/releases/download/{version}/candidate-index.json");
    let api_url = format!("https://api.github.com/repos/{REPO}/releases/assets/3");

    for (case, published_shard, status) in [
        ("absent", None, Some(false)),
        ("complete", Some("uploaded"), Some(true)),
        ("shard-absent", None, Some(false)),
        ("shard-conflict", Some("starter"), None),
        ("mismatch", None, None),
        ("corrupt-index", Some("uploaded"), None),
        ("malformed-index", Some("uploaded"), None),
        ("duplicate-field", Some("uploaded"), None),
        ("wrong-source", Some("uploaded"), None),
        ("forbidden", None, None),
        ("public-forbidden", Some("uploaded"), Some(true)),
        ("rate-limit", None, None),
        ("cache-hit", Some("uploaded"), Some(true)),
        ("cache-miss", Some("uploaded"), Some(true)),
        ("cache-invalid", Some("uploaded"), Some(true)),
        ("prerelease-stable", Some("uploaded"), Some(true)),
        ("prerelease-id", Some("uploaded"), None),
        ("prerelease-digest", Some("uploaded"), None),
        ("prerelease-size", Some("uploaded"), None),
        ("prerelease-state", Some("uploaded"), None),
        ("prerelease-removed", Some("uploaded"), None),
    ] {
        let prerelease = case.starts_with("prerelease-");
        let fixture = fixture(&format!("staged-{case}"));
        let plan_path = fixture.file("plan.json", serde_json::to_vec(&plan).unwrap());
        let trace = fixture.0.join("http.log");
        let outputs = fixture.file("github-output", "");
        let mut index = plan.clone();
        index["targets"]["D5.Probe"]["shard"] = json!("split");
        index["shards"] = json!({
            "split": {"members": ["D5.Probe"], "fingerprint": fingerprint, "version": version,
                      "asset": "shard.tar.gz", "bytes": 123, "sha256": shard_sha}
        });
        index["compiler_imports_verified"] = json!(1);
        if case == "mismatch" {
            index["targets"]["D5.Probe"]["deps"] = json!(["D5.Other"]);
        }
        if case == "wrong-source" {
            index["source"] = json!("c".repeat(40));
        }
        let mut index = serde_json::to_vec(&index).unwrap();
        if case == "malformed-index" {
            index.truncate(1);
        }
        if case == "duplicate-field" {
            // Both first-wins and last-wins decoders would accept this index.
            index.splice(1..1, br#""kind":"compiler","#.iter().copied());
        }
        let index_digest = format!("{:x}", Sha256::digest(&index));
        let mut assets = vec![
            json!({"name": "candidate-index.json", "id": 3, "state": "uploaded",
                                     "size": index.len(), "digest": format!("sha256:{index_digest}")}),
        ];
        if let Some(state) = published_shard {
            assets.push(json!({"name": "shard.tar.gz", "id": 4, "state": state,
                               "size": 123, "digest": format!("sha256:{shard_sha}")}));
        }
        let mut release = json!({"id": 1, "tag_name": version, "draft": false, "assets": assets});
        if prerelease {
            release["prerelease"] = json!(true);
            let mut next = release.clone();
            // Keep the second digest and size valid for the actual index bytes.
            match case {
                "prerelease-id" => release["assets"][0]["id"] = json!(5),
                "prerelease-digest" => {
                    release["assets"][0]["digest"] = json!(format!("sha256:{}", "c".repeat(64)));
                }
                "prerelease-size" => release["assets"][0]["size"] = json!(index.len() + 1),
                "prerelease-state" => next["assets"][0]["state"] = json!("starter"),
                "prerelease-removed" => {
                    next["assets"].as_array_mut().unwrap().remove(0);
                }
                "prerelease-stable" => {}
                _ => unreachable!(),
            }
            http(
                &fixture,
                "catalog-next.http",
                response(200, &serde_json::to_vec(&next).unwrap()),
            );
        }
        let catalog = match case {
            "absent" => response(404, br#"{"status":"404"}"#),
            "forbidden" => response(403, br#"{"message":"denied"}"#),
            "rate-limit" => response(403, br#"{"message":"rate limit exceeded"}"#),
            _ => response(200, &serde_json::to_vec(&release).unwrap()),
        };
        let mut damaged = index.clone();
        damaged[0] = b' ';
        let asset = match case {
            "public-forbidden" => response(403, b"denied"),
            "corrupt-index" => response(200, &damaged),
            _ => response(200, &index),
        };
        let api = response(200, &index);
        let mut command = command(&fixture, "check-staged-compiler");
        command
            .arg("--repository")
            .arg(&fixture.0)
            .arg("--plan")
            .arg(plan_path)
            .env("STAGED_FIXTURE", &fixture.0)
            .env("STAGED_HTTP_TRACE", &trace)
            .env("GITHUB_OUTPUT", &outputs)
            .env("STRATALINT_CACHE_REPO", REPO)
            .env("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS", "15")
            .env("GH_TOKEN", "fixture");
        let python = fixture.0.join("called-python");
        command
            .env("PATH", &fixture.0)
            .env("STAGED_CATALOG_URL", &catalog_url)
            .env("STAGED_ASSET_URL", &asset_url)
            .env("STAGED_API_URL", &api_url);
        symlink(env::current_exe().unwrap(), fixture.0.join("python")).unwrap();
        if option_env!("LEAN_CACHE_REPOSITORY").is_some() && case == "absent" {
            let rejected = command
                .env("STRATALINT_CACHE_REPO", "example/other")
                .output()
                .unwrap();
            assert_eq!(rejected.status.code(), Some(1));
            assert_eq!(rejected.stderr, b"unexpected compiler repository\n");
            assert!(!trace.exists());
            assert!(fs::read(&outputs).unwrap().is_empty());
            command.env("STRATALINT_CACHE_REPO", REPO);
        }
        for (name, reply) in [
            ("catalog.http", catalog),
            ("asset.http", asset),
            ("api.http", api),
        ] {
            http(&fixture, name, reply);
        }
        let cached = case.starts_with("cache-");
        if cached {
            command.env("LEAN_MODULE_ACTIONS_CACHE", "1");
            if case != "cache-miss" {
                fixture.file(
                    "entry",
                    if case == "cache-invalid" {
                        &damaged
                    } else {
                        &index
                    },
                );
            }
            command
                .env("HASH", &index_digest)
                .env("KEY", format!("lean-module-index-{source}"))
                .env("CASE", case);
        }
        // A failed transport or an incomplete HTTP head must never count as a 404.
        if case == "absent" {
            let path = fixture.0.join("catalog.http");
            let complete = fs::read(&path).unwrap();
            fs::remove_file(&path).unwrap();
            for (fault, partial) in [
                ("missing reply", None),
                (
                    "truncated header",
                    Some(b"HTTP/1.1 404 Fixture\r\nContent-Length:"),
                ),
            ] {
                if let Some(bytes) = partial {
                    fs::write(&path, bytes).unwrap();
                }
                let failed = command.output().unwrap();
                assert_eq!(failed.status.code(), Some(1), "{fault}: {failed:?}");
                assert!(failed.stdout.is_empty());
                assert_eq!(failed.stderr, b"GitHub connection interrupted\n");
                assert!(fs::read(&outputs).unwrap().is_empty());
                assert_eq!(
                    fs::read_to_string(&trace).unwrap(),
                    format!("GET {catalog_url}\n")
                );
                fs::remove_file(&trace).unwrap();
            }
            fs::write(path, complete).unwrap();
        }
        let output = command.output().unwrap();
        assert!(!python.exists(), "{case}: unexpected Python observer");
        assert_eq!(
            output.status.code(),
            Some(i32::from(status.is_none())),
            "{case}: {output:?}, request trace: {:?}",
            fs::read_to_string(&trace)
        );
        assert!(output.stdout.is_empty(), "{case}");
        let mut lines = String::new();
        if status == Some(true) || matches!(case, "shard-absent" | "shard-conflict" | "mismatch") {
            lines.push_str(&format!("candidate_sha256={index_digest}\n"));
        }
        if let Some(complete) = status {
            lines.push_str(&format!("staged_complete={complete}\n"));
        }
        assert_eq!(fs::read_to_string(outputs).unwrap(), lines, "{case}");
        let stderr = String::from_utf8(output.stderr).unwrap();
        if prerelease {
            let mut requests = format!("GET {catalog_url}\nGET {catalog_url}\n");
            if status == Some(true) {
                // Confirming the shard reads this same prerelease catalog again.
                requests.push_str(&format!("GET {asset_url}\nGET {catalog_url}\n"));
                assert!(stderr.is_empty(), "{case}: {stderr}");
            } else {
                assert_eq!(
                    stderr, "staged index asset changed during lookup\n",
                    "{case}"
                );
            }
            assert_eq!(fs::read_to_string(trace).unwrap(), requests, "{case}");
            continue;
        }
        let error = match case {
            "mismatch" => "staged module inputs differ from publication plan: D5.Probe\n",
            "shard-conflict" => "compiler shard conflicts with the staged index: shard.tar.gz\n",
            "corrupt-index" => "Release asset readback differs from metadata\n",
            "wrong-source" => "module index identity differs from its version\n",
            "forbidden" => "HTTP 403: {\"message\":\"denied\"}\n",
            "rate-limit" => "GitHub rate limit requires 60s beyond the remaining Release budget\n",
            "malformed-index" => "EOF while parsing an object at line 1 column 1\n",
            "duplicate-field" => "kind: duplicate JSON field",
            _ => "",
        };
        if case == "duplicate-field" {
            assert!(stderr.starts_with(error), "{case}: {stderr}");
        } else {
            assert_eq!(stderr, error, "{case}");
        }
        let mut requests = format!("GET {catalog_url}\n");
        if cached {
            requests.push_str(&format!(
                "module-get lean-module-index-{source} {index_digest}\n"
            ));
        }
        if !matches!(case, "absent" | "forbidden" | "rate-limit" | "cache-hit") {
            requests.push_str(&format!("GET {asset_url}\n"));
        }
        if case == "public-forbidden" {
            requests.push_str(&format!("GET {api_url}\n"));
        }
        assert_eq!(fs::read_to_string(trace).unwrap(), requests, "{case}");
    }
}
