// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_archive.rs. Retain the compiler predicates and expose them for direct tests.
//! Read import evidence without extracting archive paths into the checkout.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && !seen)
))]
pub fn selected_entry(regular: bool, seen: bool) -> bool {
    regular && !seen
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (valid_trace && claimed > 0 && claimed == verified)
))]
pub fn verified_module(valid_trace: bool, claimed: usize, verified: usize) -> bool {
    valid_trace && claimed > 0 && claimed == verified
}
