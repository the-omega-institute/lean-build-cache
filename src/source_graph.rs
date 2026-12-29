// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/source_graph.rs. Retain the compiler predicates and expose them for direct tests.
//! Source inventory and scoped import readings for the publication planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(size => ensures
    size == if remaining <= 512 { remaining } else { 512 },
    remaining > 0 ==> 0 < size && size <= 512
))]
pub fn batch_size(remaining: usize) -> usize {
    if remaining > 512 { 512 } else { remaining }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (expected > 0 && expected <= 512 && expected == received)
))]
pub fn complete(expected: usize, received: usize) -> bool {
    expected > 0 && expected <= 512 && expected == received
}

#[cfg_attr(verus_keep_ghost, verus_spec(add => ensures
    add == (in_workspace && !seen)
))]
pub fn discover(in_workspace: bool, seen: bool) -> bool {
    in_workspace && !seen
}

#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (project || registry)
))]
pub fn default_root(project: bool, registry: bool) -> bool {
    project || registry
}
