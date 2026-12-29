// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_workers.rs. Retain the compiler predicates and expose them for direct tests.
//! Freeze worker module metadata and check its inputs before materializing it.
use super::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(bind => ensures
    bind == (pinned && (producer || interface))
))]
pub fn bind_source(pinned: bool, producer: bool, interface: bool) -> bool {
    pinned && (producer || interface)
}

#[cfg_attr(verus_keep_ghost,verus_spec(accept => ensures
    accept ==> expected@==actual@ && expected@.len()==64
))]
pub fn file_matches(expected: &[u8], actual: &[u8]) -> bool {
    lowercase_hex(expected, 64) && equal_bytes(expected, actual)
}

#[cfg_attr(verus_keep_ghost,verus_spec(accept => ensures
    accept == (toolchain@ == local@ && elan@==active@ && same_partitions)
))]
pub fn environment_matches(
    toolchain: &[u8],
    local: &[u8],
    elan: &[u8],
    active: &[u8],
    same_partitions: bool,
) -> bool {
    same_partitions && equal_bytes(toolchain, local) && equal_bytes(elan, active)
}
