// Copyright 2026 The Omega Institute. Apache-2.0.
// Adapted from compiler-cache/src/module_promotion.rs at da8716313f1d27c0ddf4d7dee3299e275fb01a2f
// and lean-cache-shards/test-generation.mjs at 22368a348c494f2659568ee1ad264788e1609cbf.
// The original command is supplied by a Rust test double.
use lean_build_cache::transport::{cache_get_seconds, retry_cache_timeout};

#[test]
fn cache_get_budget_and_retry() {
    assert_eq!(cache_get_seconds(0), 120);
    assert_eq!(cache_get_seconds(524287), 120);
    assert_eq!(cache_get_seconds(524288), 121);
    assert_eq!(cache_get_seconds(1679 * 524288), 1799);
    assert_eq!(cache_get_seconds(1680 * 524288), 1800);
    assert_eq!(cache_get_seconds(u64::MAX), 1800);

    for attempt in 0..=u8::MAX {
        assert_eq!(retry_cache_timeout(attempt, true), attempt == 0);
        assert!(!retry_cache_timeout(attempt, false));
    }
}

use lean_build_cache::Observation;
use lean_build_cache::transport::{WaitGet, get_with_retry};

struct Command {
    replies: std::collections::VecDeque<Observation>,
    attempts: Vec<(u8, u64)>,
    time_left: bool,
    regular: bool,
    staged: Option<Vec<u8>>,
    output: Option<Vec<u8>>,
    fail_rename: bool,
}

impl Command {
    fn with(replies: impl IntoIterator<Item = Observation>) -> Self {
        Self {
            replies: replies.into_iter().collect(),
            attempts: vec![],
            time_left: true,
            regular: true,
            staged: None,
            output: None,
            fail_rename: false,
        }
    }
}

impl WaitGet for Command {
    fn wait_get(&mut self, attempt: u8, per_attempt: u64) -> Observation {
        self.attempts.push((attempt, per_attempt));
        let result = self.replies.pop_front().expect("unexpected GET");
        self.staged = Some(if matches!(result, Observation::Timeout) {
            b"partial".to_vec()
        } else {
            b"good".to_vec()
        });
        result
    }

    fn time_left(&self) -> bool {
        self.time_left
    }

    fn is_file(&self) -> Result<bool, Vec<u8>> {
        Ok(self.regular)
    }

    fn rename(&mut self) -> Result<(), Vec<u8>> {
        assert!(self.output.is_none());
        if self.fail_rename {
            return Err(b"rename failed".to_vec());
        }
        self.output = self.staged.take();
        Ok(())
    }
}

fn exited(code: i64) -> Observation {
    Observation::Exited(Some(code), vec![], vec![])
}

#[test]
fn only_timeout_with_budget_left_retries_once() {
    for recover in [true, false] {
        let second = if recover {
            exited(0)
        } else {
            Observation::Timeout
        };
        let mut command = Command::with([Observation::Timeout, second]);
        let result = get_with_retry(&mut command, 524288);
        assert_eq!(command.attempts, [(0, 121), (1, 121)]);
        if recover {
            assert_eq!(result, Ok(true));
            assert_eq!(command.output.as_deref(), Some(&b"good"[..]));
        } else {
            assert_eq!(result, Err(Observation::Timeout));
            assert!(command.output.is_none());
        }
    }

    let mut command = Command::with([Observation::Timeout]);
    command.time_left = false;
    assert_eq!(get_with_retry(&mut command, 1), Err(Observation::Timeout));
    assert_eq!(command.attempts, [(0, 120)]);
    assert!(command.output.is_none());
}

#[test]
fn miss_and_failures_do_not_publish_or_consume_the_retry() {
    for (reply, expected) in [
        (exited(4), Ok(false)),
        (exited(5), Err(exited(5))),
        (exited(1), Err(exited(1))),
        (
            Observation::Exited(None, vec![], vec![21]),
            Err(Observation::Exited(None, vec![], vec![21])),
        ),
        (Observation::Io(vec![13]), Err(Observation::Io(vec![13]))),
    ] {
        let mut command = Command::with([reply]);
        assert_eq!(get_with_retry(&mut command, u64::MAX), expected);
        assert_eq!(command.attempts, [(0, 1800)]);
        assert!(command.output.is_none());
    }
    for regular in [true, false] {
        let mut command = Command::with([exited(0)]);
        command.regular = regular;
        command.fail_rename = true;
        let message = if regular {
            "rename failed"
        } else {
            "invalid compiler cache payload"
        };
        assert_eq!(
            get_with_retry(&mut command, 7),
            Err(Observation::Io(message.as_bytes().to_vec()))
        );
        assert!(command.output.is_none());
    }
}

// lean-cache-shards/test-generation.mjs:513–635, compiler checkpoints.
use lean_build_cache::admission::{PublisherEnv, PublisherRefs};
use lean_build_cache::transport::{checkpoint_bytes, compiler_checkpoint, compiler_lookup_in_dev};

#[test]
fn compiler_checkpoints_preserve_paths_and_publisher_scope() {
    let refs = PublisherRefs {
        branch: "refs/heads/dev",
        publisher: "cache-release-publish.yml",
        child: "ci-lean-generation-compile.yml",
    };
    let publisher = PublisherEnv {
        repository: "owner/repo",
        event: "push",
        git_ref: refs.branch,
        workflow_ref: "owner/repo/.github/workflows/cache-release-publish.yml@refs/heads/dev",
        ref_protected: "true",
        cache_writes: "true",
    };
    let worker = PublisherEnv {
        event: "workflow_dispatch",
        workflow_ref: "owner/repo/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev",
        ..publisher
    };
    for kind in ["unit", "catalog"] {
        let (prefix, path) = compiler_checkpoint(&refs, &publisher, kind).unwrap();
        assert_eq!(prefix, format!("lean-compiler-{kind}-v1-"));
        assert_eq!(
            path,
            format!("build/lean-cache/shards/compiler-checkpoints/{kind}")
        );
        assert_eq!(
            compiler_checkpoint(&refs, &worker, kind).is_ok(),
            kind == "unit"
        );
        let pr = PublisherEnv {
            event: "pull_request",
            ..publisher
        };
        assert!(compiler_checkpoint(&refs, &pr, kind).is_err());
        let unprotected = PublisherEnv {
            ref_protected: "false",
            ..worker
        };
        assert!(compiler_checkpoint(&refs, &unprotected, kind).is_err());
    }
    assert_eq!(
        compiler_checkpoint(&refs, &publisher, "other"),
        Err("invalid compiler checkpoint kind")
    );
    assert!(!compiler_lookup_in_dev(&refs, None));
    assert!(!compiler_lookup_in_dev(&refs, Some("main")));
    assert!(compiler_lookup_in_dev(&refs, Some("dev")));
    let main = PublisherRefs {
        branch: "refs/heads/main",
        ..refs
    };
    assert!(compiler_lookup_in_dev(&main, Some("main")));
    assert!(!compiler_lookup_in_dev(&main, Some("dev")));
}

#[test]
fn checkpoint_sizes_are_canonical_positive_js_safe_integers() {
    for n in [1u64, 10, 524288, 9_007_199_254_740_991] {
        assert_eq!(checkpoint_bytes(n.to_string().as_bytes()), Some(n));
    }
    for raw in [
        "",
        "0",
        "+1",
        "01",
        "-1",
        "12\n",
        "1.0",
        "1e2",
        "9007199254740992",
        "184467440737095516160",
    ] {
        assert_eq!(checkpoint_bytes(raw.as_bytes()), None, "{raw}");
    }
}

use lean_build_cache::transport::{compiler_entry, compiler_lookup, matches_key};

#[test]
fn only_compiler_recovery_accepts_a_single_exact_retry_suffix() {
    let key = "lean-compiler-unit-v1-opaque";
    assert!(matches_key(key.as_bytes(), key.as_bytes(), false));
    assert!(matches_key(key.as_bytes(), key.as_bytes(), true));
    for suffix in ["-retry-0123456789abcdef", "-retry-0000000000000000"] {
        let candidate = format!("{key}{suffix}");
        assert!(matches_key(key.as_bytes(), candidate.as_bytes(), true));
        assert!(!matches_key(key.as_bytes(), candidate.as_bytes(), false));
    }
    for suffix in [
        "-retry-0123456789abcde",
        "-retry-0123456789abcdef0",
        "-retry-0123456789abcdeF",
        "-retry-0123456789abcdeg",
        "-retry-0123456789abcdef-retry-0123456789abcdef",
        "-retry-0123456789abcdef\n",
        "-retry-",
        "x",
    ] {
        let candidate = format!("{key}{suffix}");
        assert!(
            !matches_key(key.as_bytes(), candidate.as_bytes(), true),
            "{suffix}"
        );
    }
    assert!(!matches_key(
        key.as_bytes(),
        b"other-retry-0123456789abcdef",
        true
    ));
}

#[test]
fn inventory_filters_the_ref_version_and_address_before_returning_receipts() {
    let refs = PublisherRefs {
        branch: "refs/heads/dev",
        publisher: "cache-release-publish.yml",
        child: "ci-lean-generation-compile.yml",
    };
    let sha = "a".repeat(64);
    let unit = "b".repeat(64);
    let size = 615511;
    for (kind, id) in [("unit", &unit), ("catalog", &sha)] {
        let key = format!("lean-compiler-{kind}-v1-{id}-{sha}-{size}");
        let entry = |reference: &str, version: &str, k: &str| {
            compiler_entry(&refs, kind, "sdk-version", reference, version, k.as_bytes())
                .map(|(id, sha, n)| (id.to_vec(), sha.to_vec(), n))
        };
        for suffix in ["", "-retry-74ad64cc87654321"] {
            let candidate = format!("{key}{suffix}");
            assert_eq!(
                entry(refs.branch, "sdk-version", &candidate),
                Some((id.as_bytes().to_vec(), sha.as_bytes().to_vec(), size))
            );
            if kind == "unit" {
                assert_eq!(
                    compiler_lookup(id.as_bytes(), candidate.as_bytes()),
                    Some((sha.as_bytes(), size))
                );
                assert_eq!(compiler_lookup(sha.as_bytes(), candidate.as_bytes()), None);
            }
        }
        assert_eq!(entry("refs/heads/pr", "sdk-version", &key), None);
        assert_eq!(entry(refs.branch, "different", &key), None);
        for bad in [
            format!("{key}x"),
            key.replace(&sha, "bad"),
            key.replace("-v1-", "-v2-"),
            key.replace("-615511", "-0615511"),
            key.replace("-615511", "-9007199254740992"),
            format!("{key}-retry-74ad64cc8765432X"),
        ] {
            assert_eq!(entry(refs.branch, "sdk-version", &bad), None);
            assert_eq!(compiler_lookup(id.as_bytes(), bad.as_bytes()), None);
        }
    }
    let bad = format!("lean-compiler-catalog-v1-{unit}-{sha}-{size}");
    assert_eq!(
        compiler_entry(&refs, "catalog", "ver", refs.branch, "ver", bad.as_bytes()),
        None
    );
}

// test-generation.mjs:14–172, 365–410 and 513–635.
// The mock stores the original bytes at the same key and SDK input path.
use lean_build_cache::transport::{
    Cache, CacheError, compiler_transfer, generation_index, module_cache_entry,
};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn publisher() -> (PublisherRefs<'static>, PublisherEnv<'static>) {
    let refs = PublisherRefs {
        branch: "refs/heads/dev",
        publisher: "cache-release-publish.yml",
        child: "ci-lean-generation-compile.yml",
    };
    let env = PublisherEnv {
        repository: "owner/repo",
        event: "workflow_dispatch",
        git_ref: refs.branch,
        workflow_ref: "owner/repo/.github/workflows/cache-release-publish.yml@refs/heads/dev",
        ref_protected: "true",
        cache_writes: "true",
    };
    (refs, env)
}

#[derive(Default)]
struct Sdk {
    files: BTreeMap<String, Vec<u8>>,
    storage: BTreeMap<(String, String), Vec<u8>>,
    requests: Vec<String>,
    delays: Vec<u64>,
    invisible: usize,
    reservation: bool,
    receipt: Option<i64>,
    diagnostic: Option<CacheError>,
    unexpected: Option<String>,
    temporary: bool,
}

impl Cache for Sdk {
    fn prepare(&mut self, path: &str, temporary: bool) -> Result<(), CacheError> {
        assert_eq!(temporary, path.contains("/compiler-checkpoints/"));
        assert!(!self.temporary);
        self.temporary = temporary;
        Ok(())
    }

    fn cleanup(&mut self, path: &str) -> Result<(), CacheError> {
        assert!(self.temporary);
        self.temporary = false;
        self.remove(path)
    }

    fn same_file(&self, a: &str, b: &str) -> bool {
        a == b || a.strip_prefix("./") == Some(b)
    }

    fn remove(&mut self, path: &str) -> Result<(), CacheError> {
        self.files.remove(path);
        Ok(())
    }

    fn copy(&mut self, from: &str, to: &str) -> Result<(), CacheError> {
        if to == "missing-directory/restored" {
            return Err(CacheError::Io);
        }
        let bytes = self.files.get(from).ok_or(CacheError::Io)?.clone();
        self.files.insert(to.into(), bytes);
        Ok(())
    }

    fn digest(&self, file: &str) -> Result<Vec<u8>, CacheError> {
        Ok(sha(self.files.get(file).ok_or(CacheError::Io)?).into_bytes())
    }

    fn size(&self, file: &str) -> Result<u64, CacheError> {
        Ok(self.files.get(file).ok_or(CacheError::Io)?.len() as u64)
    }

    fn delay(&mut self, ms: u64) {
        self.delays.push(ms);
    }

    fn random_hex(&mut self) -> Result<String, CacheError> {
        Ok("74ad64cc87654321".into())
    }

    fn restore(
        &mut self,
        path: &str,
        key: &str,
        prefix: Option<&str>,
        lookup_only: bool,
        catalog_restore: Option<&str>,
    ) -> Result<Option<String>, CacheError> {
        assert_eq!(self.temporary, key.starts_with("lean-compiler-"));
        assert_eq!(
            catalog_restore.is_some(),
            key.starts_with("lean-compiler-catalog-")
        );
        if catalog_restore.is_some() {
            assert!(!self.files.contains_key(path));
        }
        if self.temporary && !key.contains("-retry-") {
            assert_eq!(prefix, Some(format!("{key}-retry-").as_str()));
        } else {
            assert!(prefix.is_none());
        }
        self.requests.push(format!(
            "{} {key}",
            if lookup_only { "lookup" } else { "get" }
        ));
        if let Some(error) = self.diagnostic.take() {
            return Err(error);
        }
        if let Some(key) = self.unexpected.take() {
            return Ok(Some(key));
        }
        if !lookup_only && self.invisible != 0 {
            self.invisible -= 1;
            return Ok(None);
        }
        let address = (key.to_owned(), path.to_owned());
        let hit = self.storage.get_key_value(&address).or_else(|| {
            self.storage
                .iter()
                .find(|((k, p), _)| p == path && prefix.is_some_and(|prefix| k.starts_with(prefix)))
        });
        let Some(((matched, _), bytes)) = hit else {
            return Ok(None);
        };
        if !lookup_only {
            self.files.insert(path.into(), bytes.clone());
        }
        Ok(Some(matched.clone()))
    }

    fn save(
        &mut self,
        path: &str,
        key: &str,
        verify_reservation: bool,
        preserve_failed_receipt: bool,
    ) -> Result<i64, CacheError> {
        assert_eq!(
            preserve_failed_receipt,
            path.starts_with("build/lean-cache/modules/")
        );
        assert_eq!(verify_reservation, !preserve_failed_receipt);
        self.requests.push(format!("put {key}"));
        let address = (key.into(), path.into());
        if self.storage.contains_key(&address) || self.reservation && !key.contains("-retry-") {
            return Ok(-1);
        }
        self.storage.insert(address, self.files[path].clone());
        Ok(self.receipt.unwrap_or(1))
    }
}

#[test]
fn generation_readback_and_compiler_receipts_keep_different_success_conditions() {
    let (refs, env) = publisher();
    let bytes = br#"{"target":"A","complete":true}"#;
    let digest = sha(bytes);
    let key = format!("lean-generation-v1-{digest}");
    let path = "build/lean-cache/generation/index.json";
    let push = PublisherEnv {
        event: "push",
        ..env
    };
    let mut sdk = Sdk::default();
    sdk.files.insert("input.json".into(), bytes.to_vec());
    let run = |sdk: &mut Sdk, e: &PublisherEnv, op, file| {
        generation_index(sdk, &refs, e, op, &digest, file)
    };
    assert_eq!(
        run(&mut sdk, &push, "generation-put", "input.json"),
        Err(CacheError::Publisher)
    );
    assert!(sdk.requests.is_empty());
    assert_eq!(
        run(&mut sdk, &push, "generation-get", "output.json"),
        Err(CacheError::Miss)
    );
    sdk.requests.clear();
    run(&mut sdk, &env, "generation-put", "input.json").unwrap();
    assert_eq!(
        sdk.requests,
        [
            format!("get {key}"),
            format!("put {key}"),
            format!("get {key}")
        ]
    );
    assert_eq!(&sdk.storage[&(key.clone(), path.into())], bytes);
    run(&mut sdk, &env, "generation-put", path).unwrap();
    run(&mut sdk, &push, "generation-get", "output.json").unwrap();
    assert_eq!(sdk.files["output.json"], bytes);
    assert_eq!(
        sdk.requests
            .iter()
            .filter(|req| req.starts_with("put "))
            .count(),
        1
    );
    sdk.storage
        .insert((key.clone(), path.into()), b"different".to_vec());
    assert_eq!(
        run(&mut sdk, &push, "generation-get", "out"),
        Err(CacheError::Corrupt)
    );
    assert!(!sdk.files.contains_key("out"));
    assert_eq!(
        run(&mut sdk, &env, "generation-put", "input.json"),
        Err(CacheError::Checksum)
    );
    for id in [1, 9_007_199_254_740_991, 9_007_199_254_740_992, 0, -1] {
        sdk.storage.clear();
        sdk.requests.clear();
        sdk.receipt = Some(id);
        run(&mut sdk, &push, "compiler-receipts-put", "input.json").unwrap();
        let finalized = (1..=9_007_199_254_740_991).contains(&id);
        assert_eq!(sdk.requests.len(), if finalized { 2 } else { 3 });
    }
    let child = PublisherEnv {
        workflow_ref: "owner/repo/.github/workflows/ci-lean-generation-compile.yml@refs/heads/dev",
        ..env
    };
    assert_eq!(
        run(&mut sdk, &push, "compiler-assigned", "receipts"),
        Err(CacheError::Publisher)
    );
    sdk.invisible = 6;
    assert_eq!(
        run(&mut sdk, &child, "generation-get", "receipts"),
        Err(CacheError::Miss)
    );
    assert!(sdk.delays.is_empty());
    run(&mut sdk, &child, "compiler-assigned", "receipts").unwrap();
    assert_eq!(sdk.delays, [1000, 2000, 4000, 8000, 16000]);
    assert_eq!(sdk.files["receipts"], bytes);
    sdk.files.insert("input.json".into(), b"changed".to_vec());
    assert_eq!(
        run(&mut sdk, &push, "compiler-receipts-put", "input.json"),
        Err(CacheError::Checksum)
    );
}

#[test]
fn module_key_retrieves_two_versions_and_never_delivers_damaged_bytes() {
    let (refs, env) = publisher();
    let reader = PublisherEnv {
        event: "pull_request",
        ..env
    };
    let mut sdk = Sdk::default();
    let key = "v4.35.0-D5.S0.tar.gz";
    let entry = |sdk: &mut Sdk, e: &PublisherEnv, op, hash: &str, file| {
        module_cache_entry(sdk, &refs, e, op, key, hash, file)
    };
    for bytes in ["first archive", "updated archive"] {
        let hash = sha(bytes.as_bytes());
        sdk.files
            .insert("shard.tar.gz".into(), bytes.as_bytes().to_vec());
        sdk.receipt = Some(-1);
        sdk.invisible = 1;
        for _ in 0..2 {
            entry(&mut sdk, &env, "module-put", &hash, "shard.tar.gz").unwrap();
        }
        let path = format!("build/lean-cache/modules/{hash}/payload");
        assert_eq!(sdk.storage[&(key.into(), path.clone())], bytes.as_bytes());
        assert!(!sdk.files.contains_key(&path));
    }
    for bytes in ["first archive", "updated archive"] {
        let hash = sha(bytes.as_bytes());
        entry(&mut sdk, &reader, "module-get", &hash, "restored").unwrap();
        assert_eq!(sdk.files["restored"], bytes.as_bytes());
        assert_eq!(
            entry(&mut sdk, &reader, "module-put", &hash, "restored"),
            Err(CacheError::Publisher)
        );
    }
    assert_eq!(
        sdk.requests
            .iter()
            .filter(|req| req.starts_with("put "))
            .count(),
        2
    );
    assert_eq!(
        entry(&mut sdk, &reader, "module-get", &"0".repeat(64), "out"),
        Err(CacheError::Miss)
    );
    let hash = sha(b"first archive");
    for error in [CacheError::NoServiceUrl, CacheError::Io] {
        sdk.diagnostic = Some(error);
        assert_eq!(
            entry(&mut sdk, &reader, "module-get", &hash, "out"),
            Err(error)
        );
    }
    assert_eq!(
        entry(
            &mut sdk,
            &reader,
            "module-get",
            &hash,
            "missing-directory/restored"
        ),
        Err(CacheError::Copy)
    );
    let path = format!("build/lean-cache/modules/{hash}/payload");
    sdk.storage
        .insert((key.into(), path.clone()), b"damaged".to_vec());
    assert_eq!(
        entry(&mut sdk, &reader, "module-get", &hash, "out"),
        Err(CacheError::Corrupt)
    );
    assert!(!sdk.files.contains_key(&path) && !sdk.files.contains_key("out"));
    sdk.unexpected = Some(format!("{key}-retry-0123456789abcdef"));
    assert_eq!(
        entry(&mut sdk, &reader, "module-get", &hash, "out"),
        Err(CacheError::UnexpectedKey)
    );
}

#[test]
fn module_address_rejects_separators_and_counts_js_utf16_units() {
    let (refs, env) = publisher();
    let hash = "0".repeat(64);
    let mut sdk = Sdk::default();
    for key in [
        "",
        "a,b",
        "a\rb",
        "a\nb",
        &"a".repeat(513),
        &"𐐀".repeat(257),
    ] {
        assert_eq!(
            module_cache_entry(&mut sdk, &refs, &env, "module-get", key, &hash, "out"),
            Err(CacheError::Address)
        );
    }
    assert!(sdk.requests.is_empty());
    for key in ["a".repeat(512), "𐐀".repeat(256)] {
        assert_eq!(
            module_cache_entry(&mut sdk, &refs, &env, "module-get", &key, &hash, "out"),
            Err(CacheError::Miss)
        );
    }
    assert_eq!(
        module_cache_entry(
            &mut sdk,
            &refs,
            &env,
            "module-put",
            "shard-report",
            &hash,
            "out"
        ),
        Err(CacheError::Publisher)
    );
}

#[test]
fn compiler_orphan_upload_is_recovered_once_and_every_read_is_verified() {
    let (refs, env) = publisher();
    let bytes = b"payload";
    let hash = sha(bytes);
    for kind in ["unit", "catalog"] {
        let id = if kind == "unit" {
            "a".repeat(64)
        } else {
            hash.clone()
        };
        let key = format!("lean-compiler-{kind}-v1-{id}-{hash}-7");
        let path = format!("build/lean-cache/shards/compiler-checkpoints/{kind}");
        let mut sdk = Sdk {
            reservation: true,
            ..Sdk::default()
        };
        sdk.files.insert("/input".into(), bytes.to_vec());
        let run = |sdk: &mut Sdk, put| {
            compiler_transfer(
                sdk,
                &refs,
                &env,
                put,
                kind,
                &id,
                &hash,
                "7",
                if put { "/input" } else { "/output" },
            )
        };
        assert_eq!(run(&mut sdk, false), Err(CacheError::Miss));
        let mut no_id = Sdk {
            receipt: Some(0),
            ..Sdk::default()
        };
        no_id.files.insert("/input".into(), bytes.to_vec());
        run(&mut no_id, true).unwrap();
        assert_eq!(no_id.requests, [format!("put {key}"), format!("get {key}")]);
        no_id.storage.clear();
        no_id.requests.clear();
        no_id.invisible = 6;
        assert_eq!(run(&mut no_id, true), Err(CacheError::Unpublished));
        assert_eq!(no_id.requests.len(), 7);
        assert_eq!(no_id.storage.len(), 1);
        assert!(
            no_id.requests[1..]
                .iter()
                .all(|req| req == &format!("get {key}"))
        );
        run(&mut sdk, true).unwrap();
        assert_eq!(sdk.delays, [1000, 2000, 4000, 8000, 16000]);
        let retry = format!("{key}-retry-74ad64cc87654321");
        assert_eq!(sdk.storage[&(retry.clone(), path.clone())], bytes);
        run(&mut sdk, true).unwrap();
        assert_eq!(sdk.storage.len(), 1);
        run(&mut sdk, false).unwrap();
        assert_eq!(sdk.files.remove("/output").unwrap(), bytes);
        for damaged in [b"x".to_vec(), b"xxxxxxx".to_vec()] {
            sdk.storage.insert((retry.clone(), path.clone()), damaged);
            assert_eq!(run(&mut sdk, false), Err(CacheError::Checksum));
            assert_eq!(run(&mut sdk, true), Err(CacheError::Checksum));
            assert!(!sdk.files.contains_key("/output") && !sdk.temporary);
        }
        assert_eq!(
            compiler_transfer(&mut sdk, &refs, &env, false, kind, &id, &hash, "7", "rel"),
            Err(CacheError::Address)
        );
        assert_eq!(
            compiler_transfer(
                &mut sdk, &refs, &env, true, kind, &id, &hash, "07", "/input"
            ),
            Err(CacheError::Address)
        );
        assert!(!sdk.files.contains_key(&path));
    }
}
