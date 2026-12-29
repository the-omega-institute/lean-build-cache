// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/shard_plan.rs. Retain the compiler predicates and expose them for direct tests.
//! Compiler group sizing and assignment to worker lanes.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(split => ensures
    split == (count > 1 && size > capacity)
))]
pub fn split_required(count: usize, size: u64, capacity: u64) -> bool {
    count > 1 && size > capacity
}

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    limit <= capacity,
    total > 0 ==> limit < total,
    total > capacity ==> limit == capacity,
    total > 0 && total <= capacity ==> limit == total - 1
))]
pub fn measured_limit(capacity: u64, total: u64) -> u64 {
    if total == 0 {
        0
    } else if total <= capacity {
        total - 1
    } else {
        capacity
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (child > 0 && child < parent)
))]
pub fn smaller_group(child: usize, parent: usize) -> bool {
    child > 0 && child < parent
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (length <= 512 && !duplicate && !empty)
))]
pub fn valid_group(length: usize, duplicate: bool, empty: bool) -> bool {
    length <= 512 && !duplicate && !empty
}

/// Select the first least-loaded worker. The caller must supply at least one load.
#[cfg_attr(verus_keep_ghost, verus_spec(best => requires loads@.len() > 0,
    ensures best < loads@.len(),
        forall|i: int| 0 <= i < loads@.len() ==> loads@[best as int] <= #[trigger] loads@[i],
        forall|i: int| 0 <= i < best ==> loads@[best as int] < #[trigger] loads@[i]
))]
pub fn lightest(loads: &[u64]) -> usize {
    let mut best = 0;
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant best < i, i <= loads@.len(),
            forall|j:int| 0 <= j < i ==> loads@[best as int] <= #[trigger] loads@[j],
            forall|j:int| 0 <= j < best ==> loads@[best as int] < #[trigger] loads@[j],
        decreases loads@.len() - i
    ))]
    while i < loads.len() {
        if loads[i] < loads[best] {
            best = i;
        }
        i += 1;
    }
    best
}
