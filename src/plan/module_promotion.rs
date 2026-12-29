//! Compiler replay predicates extracted from compiler-cache/src/module_promotion.rs
//! at 0932320c4d359c3a8f4b163cf10eb75c6f08add1, lines 231–243.
//! Apache-2.0. Export the original checks against authenticated, decoded observations.
use super::super::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(miss => ensures
    miss == (!present || (starter && size == 0))
))]
pub fn missing_plan(present: bool, starter: bool, size: u64) -> bool {
    !present || (starter && size == 0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (compiler && schema && version && checkout@ == source@ && source@.len() == 40)
))]
pub fn saved_plan(compiler: bool, schema: bool, version: bool, checkout: &[u8], source: &[u8]) -> bool {
    compiler && schema && version && source.len() == 40 && equal_bytes(checkout, source)
}
