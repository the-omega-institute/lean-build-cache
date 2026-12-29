// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_layout.rs. Retain the compiler predicates and expose them for direct tests.
//! Compiler ownership and live receipts before dependency scheduling.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures limit == 250))]
pub fn cold_limit() -> u64 {
    250
}

#[cfg_attr(verus_keep_ghost, verus_spec(split => ensures
    split == (!finished && !resumed && !confirmed && count > 250)
))]
pub fn split_cold(finished: bool, resumed: bool, confirmed: bool, count: usize) -> bool {
    !finished && !resumed && !confirmed && count > cold_limit() as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(query => ensures
    query == (resumed || unmatched)
))]
pub fn measured(resumed: bool, unmatched: bool) -> bool {
    resumed || unmatched
}
