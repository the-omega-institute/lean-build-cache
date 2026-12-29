// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_imports.rs. Retain the compiler predicates and expose them for direct tests.
//! Compare archived compiler import traces against the current project graph.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(conflict => ensures
    conflict == (observed != exported || (known && recorded != expected))
))]
pub fn conflicts(observed: u64, exported: u64, known: bool, recorded: u64, expected: u64) -> bool {
    observed != exported || (known && recorded != expected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(review => ensures
    review == (!mismatch && (native || !same_edges || incomplete))
))]
pub fn needs_lake(mismatch: bool, native: bool, same_edges: bool, incomplete: bool) -> bool {
    !mismatch && (native || !same_edges || incomplete)
}
