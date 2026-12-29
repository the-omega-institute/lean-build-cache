//! Decision inputs from compiler-cache/tests/staged_compiler.rs at
//! 0932320c4d359c3a8f4b163cf10eb75c6f08add1 (Apache-2.0).
//! Adapted to call the Rust predicates directly, without invoking external tools.

use lean_build_cache::{
    compiler_archive as archive, compiler_checkout as checkout, compiler_imports as imports,
    compiler_layout as layout, compiler_legacy as legacy, compiler_pending as pending,
    compiler_receipts as receipts, compiler_recovery as recovery, compiler_schedule as schedule,
    compiler_selection as selection, compiler_workers as workers, compiler_writer as writer,
    legacy_discovery as discovery, legacy_keys, legacy_receipt, shard_plan as shards,
    source_graph as graph,
};

#[test]
fn compiler_source_graph() {
    // L1688–1737. One wave of 513 roots followed by the discovered leaf.
    assert!(graph::default_root(true, false));
    assert!(graph::default_root(false, true));
    assert!(!graph::default_root(false, false));
    assert!(graph::discover(true, false));
    assert!(!graph::discover(true, true));
    assert!(!graph::discover(false, false));
    assert_eq!(graph::batch_size(513), 512);
    assert_eq!(graph::batch_size(1), 1);
    assert!(graph::complete(512, 512));
    assert!(graph::complete(1, 1));
    assert!(!graph::complete(512, 511));
    assert!(!graph::complete(513, 513));
    assert!(!graph::complete(0, 0));
}

#[test]
fn read_compiler_archive() {
    // L4889–4981. A single artifact, a missing sidecar and invalid trace bytes.
    assert!(archive::selected_entry(true, false));
    assert!(!archive::selected_entry(true, true));
    assert!(!archive::selected_entry(false, false));
    assert!(archive::verified_module(true, 1, 1));
    assert!(!archive::verified_module(true, 1, 0));
    assert!(!archive::verified_module(false, 1, 1));
    assert!(!archive::verified_module(true, 0, 0));
}

#[test]
fn classify_compiler_imports() {
    // L4984–5035. Public vs all exports, D's stale trace and H's stale artifact.
    let nil = 0x06bb;
    let public = 0xd636_c7f9_afd7_b5da;
    let all = 0x762e_33ec_d399_e114;
    assert!(!imports::conflicts(public, public, true, nil, nil));
    assert!(!imports::conflicts(all, all, true, nil, nil));
    assert!(imports::conflicts(all, all, true, public, nil));
    assert!(imports::conflicts(public, all, false, nil, 0));
    assert!(!imports::conflicts(public, public, false, nil, 0));
    assert!(!imports::needs_lake(true, true, true, false));
    assert!(!imports::needs_lake(false, false, true, false));
    assert!(imports::needs_lake(false, true, true, false));
    assert!(imports::needs_lake(false, false, false, false));
    assert!(imports::needs_lake(false, false, true, true));
}

#[test]
fn recover_compiler_groups() {
    // L5092–5158. A completed, resumed or confirmed layout keeps its allocation.
    assert_eq!(layout::cold_limit(), 250);
    for (count, split) in [(0, false), (250, false), (251, true), (501, true)] {
        assert_eq!(layout::split_cold(false, false, false, count), split);
    }
    assert!(!layout::split_cold(true, false, false, 251));
    assert!(!layout::split_cold(false, true, false, 251));
    assert!(!layout::split_cold(false, false, true, 251));
    assert!(!layout::measured(false, false));
    assert!(layout::measured(true, false));
    assert!(layout::measured(false, true));
}

#[test]
fn select_compiler_inputs() {
    // L4829–4884. A changed key invalidates B and C. D has a plugin input.
    let a = selection::propagate(true, false);
    let b = selection::propagate(false, a);
    let c = selection::propagate(false, b);
    assert_eq!([a, b, c], [true; 3]);
    assert!(!selection::propagate(false, false));
    assert!(selection::fallback(false, false, false, false));
    assert!(!selection::fallback(false, false, false, true));
    assert!(!selection::fallback(true, false, false, false));
    assert!(!selection::fallback(false, true, false, false));
    assert!(!selection::fallback(false, false, true, false));
    assert!(selection::accepted(false, true));
    assert!(!selection::accepted(false, false));
    assert!(!selection::accepted(c, true));
}

#[test]
fn schedule_compiler_units() {
    // L4718–4797. A is already reached via B. Grouping A with B removes their edge.
    assert!(!schedule::direct_edge(false, true));
    assert!(!schedule::direct_edge(true, false));
    assert!(schedule::direct_edge(false, false));
    assert_eq!(schedule::slots(2, false), 2);
    assert_eq!(schedule::slots(2, true), 1);
    assert_eq!(schedule::slots(1, true), 1);
    // The 66-member chain flushes twice, leaving two members in the tail.
    assert!(!schedule::full(31));
    assert!(schedule::full(32));
    assert!(!schedule::full(2));
}

#[test]
fn plan_shards_and_assign_workers() {
    // L5484–5537. Z is a single oversized member. A and A.C total 11.
    assert!(!shards::split_required(1, 12, 10));
    assert!(shards::split_required(2, 11, 10));
    assert!(!shards::split_required(2, 11, 11));
    assert!(shards::valid_group("v1-A.B.tar.gz".len(), false, false));
    assert!(!shards::valid_group("v1-A.B.tar.gz".len(), true, false));
    assert!(!shards::valid_group("v1-A.B.tar.gz".len(), false, true));
    assert!(!shards::valid_group(513, false, false));

    // Missing sizes Z=12, A.B=8, A.C=8, A=3. Ties go to the first lane.
    let mut loads = [0, 0];
    for (size, expected) in [(12, 0), (8, 1), (8, 1), (3, 0)] {
        let lane = shards::lightest(&loads);
        assert_eq!(lane, expected);
        loads[lane] += size;
    }
    assert_eq!(loads, [15, 16]);
}

#[test]
fn measured_header_forces_progress() {
    // src/shard_plan.rs L319–326. Sizes 0, 0 and 2 with capacity 1024.
    assert_eq!(shards::measured_limit(1024, 2), 1);
    assert_eq!(shards::measured_limit(1, 2), 1);
    assert_eq!(shards::measured_limit(1024, 0), 0);
    assert!(shards::smaller_group(2, 3));
    assert!(shards::smaller_group(1, 3));
    assert!(!shards::smaller_group(0, 3));
    assert!(!shards::smaller_group(3, 3));
}

#[test]
fn pending_compiler_lanes() {
    // L7921–7941. B has been recovered in full. Coherent plans retain it.
    assert!(!pending::omit_unit(false, false, 1, 1));
    assert!(pending::omit_unit(true, false, 1, 1));
    assert!(!pending::omit_unit(true, true, 1, 1));
    assert!(!pending::omit_unit(true, false, 2, 1));
    assert!(!pending::omit_unit(true, false, 0, 0));
    assert!(pending::pending_lane(1));
    assert!(!pending::pending_lane(0));
}

#[test]
fn plan_compiler_checkout() {
    // L3682–3885. No targets or an existing baseline skips history lookup.
    let source = &[b'a'; 40];
    assert!(checkout::needs_history(false, 1));
    assert!(!checkout::needs_history(true, 1));
    assert!(!checkout::needs_history(false, 0));
    assert!(checkout::current(source, source, true, false));
    assert!(!checkout::current(source, &[b'b'; 40], true, false));
    assert!(!checkout::current(source, source, false, false));
    assert!(!checkout::current(source, source, true, true));
    assert!(checkout::valid_lanes(1, 2, 1));
    assert!(checkout::valid_lanes(0, 1, 0));
    assert!(!checkout::valid_lanes(0, 0, 0));
    assert!(!checkout::valid_lanes(2, 2, 1));
    assert!(!checkout::valid_lanes(2, 1, 2));
}

#[test]
fn publish_compiler_catalog() {
    // L4291–4466. Only a fresh plan writes the layout.
    let source = "a".repeat(40);
    let tag = format!("lean-modules-{source}");
    let tag = tag.as_bytes();
    let source = source.as_bytes();
    assert!(writer::allowed(true, true, true, tag, source));
    assert!(!writer::allowed(false, true, true, tag, source));
    assert!(!writer::allowed(true, false, true, tag, source));
    assert!(!writer::allowed(true, true, false, tag, source));
    assert!(!writer::allowed(true, true, true, tag, &[b'b'; 40]));
    assert!(writer::write_layout(false, false));
    assert!(!writer::write_layout(false, true));
    assert!(!writer::write_layout(true, false));
    assert!(!writer::metadata_size(0));
    assert!(writer::metadata_size(134_217_728));
    assert!(!writer::metadata_size(134_217_729));
}

#[test]
fn compiler_worker_snapshot() {
    // L4471–4545. Check the captured pin, unchanged environment and changed input.
    let toolchain = b"leanprover/lean4:v4.35.0";
    assert!(!workers::bind_source(false, true, false));
    assert!(workers::bind_source(true, true, false));
    assert!(workers::bind_source(true, false, true));
    assert!(!workers::bind_source(true, false, false));
    assert!(workers::environment_matches(
        toolchain, toolchain, b"", b"", true
    ));
    assert!(!workers::environment_matches(
        toolchain, b"other", b"", b"", true
    ));
    assert!(!workers::environment_matches(
        toolchain, toolchain, b"", b"-Dbar", true
    ));
    assert!(!workers::environment_matches(
        toolchain, toolchain, b"", b"", false
    ));
    use sha2::{Digest, Sha256};
    let digest = |data: &[u8]| format!("{:x}", Sha256::digest(data));
    let pin = digest(b"tools");
    assert!(workers::file_matches(
        pin.as_bytes(),
        digest(b"tools").as_bytes()
    ));
    assert!(!workers::file_matches(
        pin.as_bytes(),
        digest(b"wrong").as_bytes()
    ));
    let source = digest(b"example");
    assert!(!workers::file_matches(
        source.as_bytes(),
        digest(b"changed").as_bytes()
    ));
    assert!(!workers::file_matches(b"broken", b"broken"));
}

#[test]
fn recover_compiler_candidates() {
    // L4585–4682. B already has a seed. Only an eligible coherent row can replace it.
    let id = &[b'a'; 64];
    assert!(recovery::catalog_address(id, id, 10));
    assert!(!recovery::catalog_address(id, &[b'b'; 64], 10));
    assert!(!recovery::catalog_address(id, id, 0));
    assert!(!recovery::catalog_address(id, id, 134_217_729));
    assert!(!recovery::catalog_address(&[b'A'; 64], &[b'A'; 64], 10));
    let accepted = recovery::eligible(b"b", b"b", false, true, true);
    assert!(accepted);
    assert!(recovery::fallback(accepted, true, true));
    assert!(!recovery::fallback(false, true, true));
    assert!(!recovery::fallback(true, false, true));
    assert!(!recovery::eligible(b"b", b"b", false, true, false));
    assert!(!recovery::eligible(b"b", b"b", true, true, true));
    assert!(!recovery::eligible(b"new", b"a", false, false, true));
    assert!(recovery::eligible(b"a", b"a", false, false, false));
}

#[test]
fn partial_compiler_receipts() {
    // L559–609. One joined unit, a 14-byte result and an actions-cache version.
    let key = &[b'a'; 64];
    let digest = &[b'c'; 64];
    let version = "actions-cache".len();
    let addressed = receipts::address(key, digest, 14);
    assert!(addressed);
    assert!(!receipts::address(key, digest, 0));
    assert!(!receipts::address(key, &[b'C'; 64], 14));
    assert!(receipts::valid_result(true, addressed, version));
    assert!(!receipts::valid_result(false, addressed, version));
    assert!(!receipts::valid_result(true, false, version));
    assert!(!receipts::valid_result(true, addressed, 0));
    assert!(receipts::usable_origin(key, key, true, 2));
    assert!(!receipts::usable_origin(key, key, false, 2));
    assert!(!receipts::usable_origin(key, digest, true, 2));
    assert!(!receipts::usable_origin(key, key, true, 0));
    assert!(receipts::manifest_allowed(true, true, 14));
    assert!(!receipts::manifest_allowed(true, false, 14));
    assert!(!receipts::manifest_allowed(false, true, 14));
    assert!(!receipts::manifest_allowed(true, true, 134_217_729));
    assert!(receipts::contributes(2, 1));
    assert!(!receipts::contributes(1, 1));
}

#[test]
fn pending_compiler_schedule() {
    // L172–246. B needs A. Two of the three physical lanes are pending.
    let b = &[b'b'; 64];
    assert!(pending::pending_key(b, true, true));
    assert!(!pending::pending_key(b, true, false));
    assert!(!pending::pending_key(&[b'd'; 64], false, true));
    assert!(!pending::pending_key(b"X", true, true));
    assert!(pending::physical_lane(2, 3, true, true));
    assert!(!pending::physical_lane(2, 2, true, true));
    assert!(!pending::physical_lane(2, 3, false, true));
    assert!(!pending::physical_lane(0, 3, true, false));
    assert!(pending::covered_dependency(true, false, true));
    assert!(pending::covered_dependency(true, true, false));
    assert!(!pending::covered_dependency(true, false, false));
    assert!(!pending::covered_dependency(false, true, true));
    assert!(receipts::ready(true, false, 1, 1));
    assert!(!receipts::ready(true, false, 0, 1));
    assert!(!receipts::ready(true, true, 1, 1));
    assert!(!receipts::ready(false, false, 1, 1));
}

#[test]
fn legacy_checkpoint_keys() {
    // L2518–2594. A registered package and one local prerequisite.
    assert!(legacy_keys::package(b"reg", b"reg", false));
    assert!(!legacy_keys::package(b"reg", b"other", false));
    assert!(!legacy_keys::package(b"reg", b"reg", true));
    assert!(legacy_keys::complete(1, 1, true));
    assert!(!legacy_keys::complete(1, 0, true));
    assert!(!legacy_keys::complete(2, 2, false));
}

#[test]
fn discover_legacy_inputs() {
    // L4144–4166. The reserved slot redirects to asset 6. A 7-byte result is short.
    assert!(discovery::descend(true, true, 2));
    assert!(!discovery::descend(false, true, 1));
    assert!(discovery::descend(false, false, 980));
    assert!(!discovery::descend(false, false, 979));
    assert!(discovery::index_length(134_217_728));
    assert!(!discovery::index_length(0));
    assert!(!discovery::index_length(134_217_729));
    assert!(discovery::immutable(true, true, 6, 8, 8));
    assert!(!discovery::immutable(true, true, 6, 7, 8));
    assert!(!discovery::immutable(true, false, 6, 8, 8));
}

#[test]
fn legacy_checkpoint_receipts() {
    // L4174–4222. A and B occupy adjacent four-byte extents in an eight-byte volume.
    let end_a = legacy_receipt::extent(0, 4, 8).unwrap();
    assert_eq!(end_a, 4);
    assert_eq!(legacy_receipt::extent(4, 4, 8), Some(8));
    assert_eq!(legacy_receipt::extent(4, u64::MAX, 8), None);
    assert_eq!(legacy_receipt::extent(4, 0, 8), None);
    assert!(legacy_receipt::disjoint(end_a, 4));
    assert!(!legacy_receipt::disjoint(end_a, 3));
    let source = &[b'b'; 40];
    assert!(legacy_receipt::trusted(
        true, true, true, false, true, source, source
    ));
    assert!(!legacy_receipt::trusted(
        true, false, true, false, true, source, source
    ));
    assert!(!legacy_receipt::trusted(
        true,
        true,
        true,
        false,
        true,
        source,
        &[b'a'; 40]
    ));
}

#[test]
fn legacy_compiler_inputs() {
    // L4227–4286. A missing volume excludes A and its dependent B.
    let a = &[b'a'; 64];
    let b = &[b'b'; 64];
    assert!(legacy::matches(a, a, true));
    assert!(!legacy::matches(a, b, true));
    assert!(!legacy::matches(a, a, false));
    assert!(legacy::consistent(a, a, true));
    assert!(!legacy::consistent(a, b, true));
    assert!(!legacy::consistent(a, a, false));
    assert!(legacy::usable(true, 0, 0));
    assert!(!legacy::usable(false, 0, 0));
    assert!(!legacy::usable(true, 1, 0));
    assert!(legacy::usable(true, 1, 1));
    assert!(legacy::compatible(false, 0));
    assert!(!legacy::compatible(true, 0));
    assert!(!legacy::compatible(false, 1));
}
