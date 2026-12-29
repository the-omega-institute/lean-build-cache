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
