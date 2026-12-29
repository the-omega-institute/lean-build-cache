// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_schedule.rs. Retain the compiler predicates and expose them for direct tests.
//! Build compiler units and immutable checkpoint addresses before worker recovery.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(available => ensures
    available >= 1,
    workers > 1 && reserved ==> available == workers - 1,
    workers > 0 && !reserved ==> available == workers,
    workers <= 1 ==> available == 1
))]
pub fn slots(workers: usize, reserved: bool) -> usize {
    if workers <= 1 {
        1
    } else if reserved {
        workers - 1
    } else {
        workers
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(keep => ensures
    keep == (!same && !indirect)
))]
pub fn direct_edge(same: bool, indirect: bool) -> bool {
    !same && !indirect
}

#[cfg_attr(verus_keep_ghost,verus_spec(flush => ensures flush == (count >= 32)))]
pub fn full(count: usize) -> bool {
    count >= 32
}
