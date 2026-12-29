// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_selection.rs. Retain the compiler predicates and expose them for direct tests.
//! Compiler archive candidates and import invalidation before DAG scheduling.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept == (!unusable && !extra && !shared && !plugin)
))]
pub fn fallback(unusable: bool, extra: bool, shared: bool, plugin: bool) -> bool {
    !unusable && !extra && !shared && !plugin
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (!cold && same_archive)
))]
pub fn accepted(cold: bool, same_archive: bool) -> bool {
    !cold && same_archive
}

#[cfg_attr(verus_keep_ghost, verus_spec(cold => ensures
    cold == (direct || dependency)
))]
pub fn propagate(direct: bool, dependency: bool) -> bool {
    direct || dependency
}
