// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_legacy.rs. Retain the compiler predicates and expose them for direct tests.
//! Select rows from previously validated generation checkpoint indexes.
use super::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (key@==expected@ && same_deps)
))]
pub fn matches(key: &[u8], expected: &[u8], same_deps: bool) -> bool {
    same_deps && equal_bytes(key, expected)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (digest@==prior@ && same_paths)
))]
pub fn consistent(digest: &[u8], prior: &[u8], same_paths: bool) -> bool {
    same_paths && equal_bytes(digest, prior)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (available && prerequisites==selected)
))]
pub fn usable(available: bool, prerequisites: usize, selected: usize) -> bool {
    available && prerequisites == selected
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!plugin && extra==0)
))]
pub fn compatible(plugin: bool, extra: usize) -> bool {
    !plugin && extra == 0
}
