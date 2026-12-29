// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_pending.rs. Retain the compiler predicates and expose them for direct tests.
//! Reconstruct the compiler coordinator's pending lanes for one source.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> planned && fresh && id@.len() == 64,
    ok ==> forall|i:int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] id@[i]) <= ('9' as u8) || ('a' as u8) <= id@[i] <= ('f' as u8))
))]
pub fn pending_key(id: &[u8], planned: bool, fresh: bool) -> bool {
    planned && fresh && super::publication_policy::lowercase_hex(id, 64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (index < count && fresh && mapped)
))]
pub fn physical_lane(index: u64, count: u64, fresh: bool, mapped: bool) -> bool {
    index < count && fresh && mapped
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (fresh && (scheduled || received))
))]
pub fn covered_dependency(fresh: bool, scheduled: bool, received: bool) -> bool {
    fresh && (scheduled || received)
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (resume && !coherent && members > 0 && recovered == members)
))]
pub fn omit_unit(resume: bool, coherent: bool, members: usize, recovered: usize) -> bool {
    resume && !coherent && members > 0 && recovered == members
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (missing > 0)
))]
pub fn pending_lane(missing: usize) -> bool {
    missing > 0
}
