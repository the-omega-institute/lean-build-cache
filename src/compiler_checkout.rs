// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_checkout.rs. Retain the compiler predicates and expose them for direct tests.
//! Cold compiler planning from a protected, checked-out publication source.
use super::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (source@==selected@ && same_environment && !historical)
))]
pub fn current(source: &[u8], selected: &[u8], same_environment: bool, historical: bool) -> bool {
    same_environment && !historical && equal_bytes(source, selected)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (workers>0 && lanes<=workers && lanes<=shards)
))]
pub fn valid_lanes(lanes: usize, workers: usize, shards: usize) -> bool {
    workers > 0 && lanes <= workers && lanes <= shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!baseline && count>0)
))]
pub fn needs_history(baseline: bool, count: usize) -> bool {
    !baseline && count > 0
}
