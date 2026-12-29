// Apache-2.0. Adapted from compiler-cache at the revisions in SOURCES.md.
// The original admission.py inputs are literals here. No external processes.
use lean_build_cache::{compiler_pin::*, policy, publication_policy::*};

const TIP: &str = "1111111111111111111111111111111111111111";
const OLD: &str = "2222222222222222222222222222222222222222";
#[test]
fn history_precedes_supersession_and_publication() {
    let tip = TIP.as_bytes();
    let old = OLD.as_bytes();
    assert!(matches!(decide(old, tip, tip, old, b""), Decision::Reject));
    assert!(matches!(
        decide(old, old, tip, tip, b"diverged"),
        Decision::Reject
    ));
    assert!(matches!(
        decide(old, old, tip, old, b""),
        Decision::Published
    ));
    assert!(matches!(
        decide(old, old, old, tip, b"behind"),
        Decision::Older
    ));
    assert!(matches!(
        decide(tip, tip, tip, old, b"ahead"),
        Decision::Publish
    ));
}
#[test]
fn rejects_changed_archive_readings_from_command_suite() {
    use sha2::{Digest, Sha256};
    let [original, modified, empty] =
        ["original archive", "modified archive", ""].map(String::from);

    let identity = policy::Identity {
        module: b"D5.Example".to_vec(),
        environment: b"lean".to_vec(),
        input: b"compiler input".to_vec(),
    };
    let members = [identity.module.clone()];
    let required_sha = format!("{:x}", Sha256::digest(&original));
    for (archive, accepted) in [(original.clone(), true), (modified, false), (empty, false)] {
        let sha = format!("{:x}", Sha256::digest(&archive));
        assert_eq!(
            policy::allow_restore(
                &identity,
                &identity,
                &members,
                required_sha.as_bytes(),
                sha.as_bytes(),
                original.len() as u64,
                archive.len() as u64,
            ),
            accepted
        );
    }
}

// compiler_pin.rs, successful_pin_requires_a_unique_live_artifact_across_pages
// and skipped_workflow_and_stale_retry_are_distinct, after decoding the pages.
#[test]
fn retry_only_restores_one_live_pin() {
    let tip = TIP.as_bytes();
    let old = OLD.as_bytes();
    assert!(protected_tip(true, tip));
    assert!(!protected_tip(false, tip));
    assert!(!protected_tip(true, b"invalid"));
    let prior = pin_expected(b"publish / pin", true, false);
    assert!(prior);
    for (count, expired) in [(0, false), (2, false), (1, true)] {
        assert!(matches!(
            start(count, expired, prior, old, tip),
            Start::Reject
        ));
    }
    let plan = start(1, false, prior, old, tip);
    assert!(bind(&plan, TIP, None).is_none());
    let restored = bind(&plan, TIP, Some(OLD)).unwrap();
    assert_eq!(restored.source, OLD);
    assert!(!restored.upload);
    assert!(matches!(
        decide(old, old, tip, b"", b""),
        Decision::Superseded
    ));
    let skipped = pin_expected(b"pin", true, true);
    assert!(!skipped);
    assert!(matches!(start(0, false, skipped, old, tip), Start::Skip));
    let first = start(0, false, false, tip, tip);
    assert!(bind(&first, TIP, Some(OLD)).is_none());
    let fresh = bind(&first, TIP, None).unwrap();
    assert_eq!(fresh.source, TIP);
    assert!(fresh.upload);
    assert!(fits_file_limit(9, 1, Some(10)));
    assert!(!fits_file_limit(u64::MAX, 1, Some(u64::MAX)));
}

#[test]
fn compiler_tag_and_direct_release_must_match() {
    let tag = format!("lean-modules-{TIP}");
    let reference = format!("refs/tags/{tag}");
    let source = TIP.as_bytes();
    let version = tag.as_bytes();
    let mut release = Release {
        tag: version,
        draft: false,
        prerelease: false,
        reference: reference.as_bytes(),
        object_type: b"commit",
        object_sha: source,
    };
    assert!(addressed_tag(version, source, false));
    assert!(!addressed_tag(version, source, true));
    let other = format!("{tag}-report");
    assert!(!addressed_tag(other.as_bytes(), source, false));
    assert!(!addressed_tag(other.as_bytes(), source, true));
    assert!(!addressed_tag(version, OLD.as_bytes(), false));
    assert!(!addressed_tag(b"lean-modules-", b"", false));
    let invalid = "A".repeat(40);
    assert!(!addressed_tag(
        format!("lean-modules-{invalid}").as_bytes(),
        invalid.as_bytes(),
        false
    ));
    assert!(release_matches(version, source, &release));
    release.object_sha = OLD.as_bytes();
    assert!(!release_matches(version, source, &release));
    release.object_sha = source;
    release.draft = true;
    assert!(!release_matches(version, source, &release));
    assert!(verified_index(b"index.json", b"verified-compiler-index"));
    assert!(!verified_index(b"index.json", b"verified-report-index"));
    assert!(!verified_index(b"other.json", b"verified-compiler-index"));
    assert!(clean_checkout(source, source, b""));
    assert!(!clean_checkout(source, source, b" M lakefile.toml"));
}

#[test]
fn admission_rejects_changed_inputs_and_ambiguous_members() {
    use policy::{Identity, allow_restore};
    let module = b"D5.Example".to_vec();
    let other = b"D5.Other".to_vec();
    let environment = br#"["leanprover/lean4:v4.35.0",["mathlib/linux-arm64"],""]"#.to_vec();
    let key = b"12".repeat(32);
    let changed = b"34".repeat(32);
    let published = Identity {
        module: module.clone(),
        environment: environment.clone(),
        input: key.clone(),
    };
    let members = [other.clone(), module.clone()];
    let digest = [b'a'; 64];
    let accepts = |req: &Identity, rows: &[Vec<u8>]| {
        allow_restore(req, &published, rows, &digest, &digest, 16, 16)
    };
    assert!(accepts(&published, &members));
    for request in [
        Identity {
            module: other.clone(),
            environment: environment.clone(),
            input: key.clone(),
        },
        Identity {
            module: module.clone(),
            environment: environment.clone(),
            input: changed.clone(),
        },
        Identity {
            module: module.clone(),
            environment: br#"["another Lean",["mathlib/linux-arm64"],""]"#.to_vec(),
            input: key.clone(),
        },
    ] {
        assert!(!accepts(&request, &members));
    }
    assert!(!accepts(&published, &[module.clone(), module.clone()]));
    assert!(!accepts(&published, &[other]));
    assert!(compiler_inputs(
        &module,
        &module,
        &key,
        &key,
        &key,
        &environment,
        &environment
    ));
    assert!(!compiler_inputs(
        &module,
        &module,
        &key,
        &changed,
        &key,
        &environment,
        &environment
    ));
    assert!(physical_owner(
        b"part",
        b"part",
        OLD.as_bytes(),
        OLD.as_bytes(),
        b"file",
        b"file"
    ));
    assert!(!physical_owner(
        b"part",
        b"part",
        OLD.as_bytes(),
        TIP.as_bytes(),
        b"file",
        b"file"
    ));
}

mod selection {
    use lean_build_cache::pin_selection::*;

    const TIP: &str = "dddddddddddddddddddddddddddddddddddddddd";
    const NEW: &str = "cccccccccccccccccccccccccccccccccccccccc";
    const OLD: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
    const BASE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

    fn plan(sha: &str) -> Document {
        Document {
            kind: Some(b"compiler".to_vec()),
            version: format!("lean-modules-{sha}").into_bytes(),
            source: sha.as_bytes().to_vec(),
            schema: b"lean-module-shards-v1".to_vec(),
        }
    }

    #[test]
    fn a_valid_plan_cannot_mask_a_conflicting_layout() {
        for source in [NEW, OLD] {
            let result = choose(
                TIP,
                None,
                &[],
                || Ok(vec![]),
                |_| Ok(vec![TIP.into(), OLD.into()]),
                |query| {
                    assert_eq!(query.source, OLD);
                    Ok(first_pending(Pending {
                        candidate: None,
                        layout: Some(plan(source)),
                        plan: Some(plan(OLD)),
                        index: None,
                    }))
                },
                |_, role| {
                    assert!(matches!(role, Role::Layout));
                    "publication-layout.json"
                },
                || "invalid preference",
            );
            if source == NEW {
                assert_eq!(result.unwrap_err(), "publication-layout.json");
            } else {
                assert_eq!(result.unwrap(), (None, OLD.into()));
            }
        }
    }

    #[test]
    fn older_receipt_supplies_the_boundary_for_a_fresh_resume_walk() {
        let result = choose(
            TIP,
            Some(""),
            &[NEW.into(), OLD.into()],
            || Ok(vec![OLD.into(), BASE.into()]),
            |marker| {
                assert_eq!(marker.as_deref(), Some(BASE));
                Ok(vec![TIP.into(), NEW.into(), OLD.into()])
            },
            |query| {
                if query.publishing {
                    if query.source != BASE {
                        return Ok(None);
                    }
                    let mut combined = plan(BASE);
                    combined.kind = None;
                    return Ok(Some((Role::Published, combined)));
                }
                assert_eq!(query.source, OLD);
                let mut layout = plan(OLD);
                layout.source.clear();
                layout.schema.clear();
                Ok(Some((Role::Layout, layout)))
            },
            |_, _| "invalid document",
            || "invalid preference",
        );
        assert_eq!(result.unwrap(), (Some(BASE.into()), OLD.into()));
    }

    #[test]
    fn only_an_eligible_preference_precedes_the_oldest_pending_plan() {
        for preferred in [NEW, BASE, TIP] {
            let result = choose(
                TIP,
                Some(preferred),
                &[],
                || Ok(vec![]),
                |_| Ok(vec![TIP.into(), NEW.into(), OLD.into()]),
                |query| match query.source.as_str() {
                    TIP => Ok(None),
                    NEW => Ok(Some((Role::PendingIndex, plan(NEW)))),
                    OLD => Ok(Some((Role::Plan, plan(OLD)))),
                    _ => panic!(),
                },
                |_, _| "invalid document",
                || "invalid preference",
            );
            let source = if preferred == NEW { NEW } else { OLD };
            assert_eq!(result.unwrap(), (None, source.into()));
        }
    }

    #[test]
    fn rechecks_preferred_release_and_resumes_oldest_after_promotion() {
        let result = choose(
            TIP,
            Some(NEW),
            &[NEW.into()],
            || Ok(vec![]),
            |_| Ok(vec![TIP.into(), NEW.into(), OLD.into()]),
            |query| match (query.source.as_str(), query.publishing) {
                (NEW, true) => Ok(None),
                (NEW, false) => Ok(Some((Role::Published, plan(NEW)))),
                (OLD, false) => Ok(Some((Role::Candidate, plan(OLD)))),
                _ => panic!(),
            },
            |_, _| "invalid document",
            || "invalid preference",
        );
        assert_eq!(result.unwrap(), (None, OLD.into()));
    }

    #[test]
    fn marker_does_not_bypass_preference_validation_or_mask_read_error() {
        for preferred in [None, Some("INVALID")] {
            let result = choose(
                TIP,
                preferred,
                &[TIP.into()],
                || panic!(),
                |_| panic!(),
                |_| Ok(Some((Role::Published, plan(TIP)))),
                |_, _| "invalid document",
                || "COMPILER_RESUME_SOURCE",
            );
            if preferred.is_none() {
                assert_eq!(result.unwrap(), (Some(TIP.into()), TIP.into()));
            } else {
                assert_eq!(result.unwrap_err(), "COMPILER_RESUME_SOURCE");
            }
        }
        let failed = choose(
            TIP,
            None,
            &[TIP.into()],
            || panic!(),
            |_| panic!(),
            |_| Err("read failed"),
            |_, _| "invalid document",
            || "invalid preference",
        );
        assert_eq!(failed.unwrap_err(), "read failed");
    }

    #[test]
    fn only_completed_assets_and_verified_receipts_count() {
        use Admission::*;
        let digest = format!("sha256:{}", "ab".repeat(32));
        assert!(matches!(asset_metadata(b"starter", Some(0), b""), Skip));
        assert!(matches!(
            asset_metadata(b"uploaded", Some(1), digest.as_bytes()),
            Accept
        ));
        assert!(matches!(asset_metadata(b"uploaded", Some(1), b""), Reject));
        assert!(matches!(
            asset_metadata(b"uploaded", Some(134217729), digest.as_bytes()),
            Reject
        ));
        assert!(!matches_bytes(16, 16, b"a", b"b"));
        assert!(!direct_tag(b"tag", TIP.as_bytes(), TIP.as_bytes()));
        assert!(matches!(
            release_state(b"t", b"t", Some(true), Some(false)),
            Skip
        ));
        assert!(matches!(
            release_state(b"t", b"t", Some(false), Some(true)),
            Skip
        ));
        assert!(matches!(
            release_state(b"x", b"t", Some(false), Some(false)),
            Reject
        ));
        let required = needs_receipt(None, TIP.as_bytes(), b"");
        assert!(required);
        assert!(needs_receipt(
            None,
            TIP.as_bytes(),
            b"verified-report-index"
        ));
        assert!(needs_receipt(Some(OLD.as_bytes()), TIP.as_bytes(), b""));
        assert!(matches!(receipt_status(required, None), Skip));
        assert!(matches!(receipt_status(required, Some(false)), Reject));
        assert!(matches!(receipt_status(required, Some(true)), Accept));
        assert!(!needs_receipt(
            None,
            TIP.as_bytes(),
            b"verified-compiler-index"
        ));
        assert!(!needs_receipt(Some(TIP.as_bytes()), TIP.as_bytes(), b""));
    }
}
