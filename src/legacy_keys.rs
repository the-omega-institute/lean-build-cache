// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/legacy_keys.rs. Retain the compiler predicates and expose them for direct tests.
//! Historical generation keys use the entire lock set and retain Lake requirements.
use super::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (owner@ == registered@ && !duplicate)
))]
pub fn package(owner: &[u8], registered: &[u8], duplicate: bool) -> bool {
    !duplicate && equal_bytes(owner, registered)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected == derived && distinct)
))]
pub fn complete(expected: usize, derived: usize, distinct: bool) -> bool {
    expected == derived && distinct
}
