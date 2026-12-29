// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_recovery.rs. Retain the compiler predicates and expose them for direct tests.
//! Reuse interrupted compiler outputs after unit identities have been fixed.
use super::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok ==> id@ == sha@ && id@.len()==64 && 0<size<=134217728
))]
pub fn catalog_address(id: &[u8], sha: &[u8], size: u64) -> bool {
    size > 0 && size <= 134217728 && lowercase_hex(id, 64) && equal_bytes(id, sha)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!taken && wanted@ == input@ && (!previous || coherent))
))]
pub fn eligible(wanted: &[u8], input: &[u8], taken: bool, previous: bool, coherent: bool) -> bool {
    !taken && (!previous || coherent) && equal_bytes(wanted, input)
}

#[cfg_attr(verus_keep_ghost,verus_spec(save => ensures
    save == (accepted && previous && coherent)
))]
pub fn fallback(accepted: bool, previous: bool, coherent: bool) -> bool {
    accepted && previous && coherent
}
