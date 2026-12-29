// Copyright 2026 The Omega Institute. Apache-2.0.
// From compiler-cache/tests/{publication,staged_compiler}.rs at
// 59438b06dd7779568a9fbdfe5bb41d8554d8fa51. Feed decoded mock observations
// to the deployed decisions without spawning Git, gh or the old CLI.
use lean_build_cache::{
    module_promotion::{
        Transfer, accepted, all_confirmed, cleared, confirmation, split_matches, temporary_label,
        transfer, verified_digest, writer,
    },
    module_publication::{Promotion, promotion, publisher},
    publication_policy::{Release, release_matches, verified_index},
};
use sha2::{Digest, Sha256};

#[test]
fn module_writes_require_the_matching_publisher() {
    let repo = b"example/project";
    let push = publisher(true, true, true, true, false, false, true);
    assert!(writer(repo, repo, push));
    assert!(!writer(b"other/project", repo, push));
    assert!(!writer(b"", b"", push));
    // The original module-request cases remove one variable at a time.
    for (branch, protected, enabled, matching, event) in [
        (false, true, true, true, true),
        (true, false, true, true, true),
        (true, true, false, true, true),
        (true, true, true, false, true),
        (true, true, true, true, false),
    ] {
        let allowed = publisher(branch, protected, enabled, matching, false, false, event);
        assert!(!writer(repo, repo, allowed));
    }
    for (event, expected) in [
        ("schedule", true),
        ("workflow_dispatch", true),
        ("workflow_run", false),
        ("pull_request", false),
    ] {
        let allowed = publisher(
            true,
            true,
            true,
            true,
            event == "schedule",
            event == "workflow_dispatch",
            event == "push",
        );
        assert_eq!(writer(repo, repo, allowed), expected);
    }
}

#[test]
fn module_promotion_requires_a_matching_final_record_for_the_summary() {
    for (version, status, expected) in [
        ("v", "published", "published and verified"),
        ("v", "superseded", "A newer compiler"),
        ("stale", "published", ""),
        ("v", "failed", ""),
    ] {
        let result = promotion(
            version == "v",
            status == "published",
            status == "superseded",
        );
        match result {
            Promotion::Published => assert_eq!(expected, "published and verified"),
            Promotion::Superseded => assert_eq!(expected, "A newer compiler"),
            Promotion::Unknown => assert!(expected.is_empty()),
        }
    }
}

#[test]
fn promotes_only_the_regular_release_at_the_addressed_commit() {
    let source = "a".repeat(40);
    let previous = "b".repeat(40);
    let tag = format!("lean-modules-{source}");
    let reference = format!("refs/tags/{tag}");
    let mut release = Release {
        tag: tag.as_bytes(),
        draft: false,
        prerelease: false,
        reference: reference.as_bytes(),
        object_type: b"commit",
        object_sha: source.as_bytes(),
    };
    let valid = |row: &Release| release_matches(tag.as_bytes(), source.as_bytes(), row);
    assert!(valid(&release));
    assert!(!valid(&Release {
        tag: b"different-tag",
        ..release
    }));
    assert!(!valid(&Release {
        draft: true,
        ..release
    }));
    assert!(!valid(&Release {
        prerelease: true,
        ..release
    }));
    assert!(!valid(&Release {
        reference: b"refs/tags/different-tag",
        ..release
    }));
    assert!(!valid(&Release {
        object_type: b"tag",
        ..release
    }));
    release.object_sha = previous.as_bytes();
    assert!(!valid(&release));
}

#[test]
fn initial_retry_repair_recover_and_conflict() {
    use Transfer::*;
    // Absence, existing uploaded bytes, empty starter and conflicting index.json.
    assert!(matches!(
        transfer(false, false, false, false, false, false, false),
        Upload
    ));
    assert!(matches!(
        transfer(true, true, false, false, false, true, true),
        ReadBack
    ));
    assert!(matches!(
        transfer(true, true, true, true, false, false, false),
        Recover
    ));
    assert!(matches!(
        transfer(true, true, true, true, true, false, false),
        Conflict
    ));
    assert!(matches!(
        transfer(true, true, true, false, false, false, false),
        Conflict
    ));
    assert!(matches!(
        transfer(true, true, false, false, false, true, false),
        Conflict
    ));
}

#[test]
fn missing_and_mismatched_shards_block_publication() {
    let ok = confirmation(true, true, true, true);
    assert_eq!(ok, 1);
    assert!(all_confirmed(&[ok, ok]));
    for (observed, expected) in [
        (confirmation(false, false, false, false), 0),
        (confirmation(true, false, true, true), 2),
        (confirmation(true, true, false, true), 2),
        (confirmation(true, true, true, false), 2),
    ] {
        assert_eq!(observed, expected);
        assert!(!all_confirmed(&[ok, observed]));
    }
}

#[test]
fn split_labels_require_the_original_layout_and_member_keys() {
    let address = "a".repeat(64);
    let hash = "1".repeat(64);
    let fp = address.as_bytes();
    assert!(temporary_label(fp, fp, true, true));
    assert!(!temporary_label(hash.as_bytes(), fp, true, true));
    assert!(split_matches(true, true, fp, fp, fp));
    assert!(!split_matches(true, false, fp, fp, fp));
    assert!(!split_matches(true, true, fp, hash.as_bytes(), fp));
    assert!(!split_matches(true, true, fp, fp, hash.as_bytes()));
    assert!(!cleared(true, true, false));
    assert!(cleared(true, true, true));
}

#[test]
fn digest_corrupt_readback_and_lost_label_are_distinct() {
    let bytes = br#"{"kind":"compiler","targets":{}}"#;
    let hash = format!("{:x}", Sha256::digest(bytes));
    let digest = hash.as_bytes();
    let other = "0".repeat(64);
    assert!(verified_digest(digest, digest, digest));
    assert!(!verified_digest(other.as_bytes(), digest, digest));
    assert!(!verified_digest(digest, digest, other.as_bytes()));
    assert!(!verified_digest(b"short", b"short", b"short"));
    let label = verified_index(b"index.json", b"verified-compiler-index");
    assert!(accepted(bytes, bytes, true, label));
    assert!(!accepted(b"bad", bytes, true, label));
    assert!(!accepted(bytes, bytes, false, label));
    assert!(!accepted(
        bytes,
        bytes,
        true,
        verified_index(b"index.json", b"")
    ));
    assert!(!accepted(
        bytes,
        bytes,
        true,
        verified_index(b"index.json", b"verified-report-index")
    ));
}
