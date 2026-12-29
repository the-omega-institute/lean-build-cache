// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/legacy_discovery.rs. Retain the compiler predicates and expose them for direct tests.
//! Read-only legacy generation checkpoint discovery for the compiler planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(next => ensures
    next == (reserved || (!found && count >= 980))
))]
pub fn descend(reserved: bool, found: bool, count: usize) -> bool {
    reserved || (!found && count >= 980)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (size>0 && size<=134217728)
))]
pub fn index_length(size: u64) -> bool {
    size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (uploaded && digest && id>0 && size==expected)
))]
pub fn immutable(uploaded: bool, digest: bool, id: u64, size: u64, expected: u64) -> bool {
    uploaded && digest && id > 0 && size == expected
}
