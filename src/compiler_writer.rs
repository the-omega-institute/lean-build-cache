// SPDX-License-Identifier: Apache-2.0
// Adapted from the-omega-institute/trureturing-harness-lean@0932320c4d359c3a8f4b163cf10eb75c6f08add1
// compiler-cache/src/compiler_writer.rs. Retain the compiler predicates and expose them for direct tests.
//! Persist a compiler plan only for the protected publisher and its clean checkout.
use super::publication_policy::addressed_tag;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok ==> protected && compiler && coherent && tag@.len()==53 && source@.len()==40
))]
pub fn allowed(protected: bool, compiler: bool, coherent: bool, tag: &[u8], source: &[u8]) -> bool {
    protected
        && compiler
        && coherent
        && tag.len() == 53
        && source.len() == 40
        && addressed_tag(tag, source, false)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (0 < size <= 134217728)
))]
pub fn metadata_size(size: usize) -> bool {
    size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(write => ensures
    write == (!finished && !resumed)
))]
pub fn write_layout(finished: bool, resumed: bool) -> bool {
    !finished && !resumed
}
