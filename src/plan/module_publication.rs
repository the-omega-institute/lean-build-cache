//! Compiler branch of module-request module-plan, with decoded action inputs.
//! Apache-2.0. Adapted from compiler-cache/src/module_publication.rs at
//! 0932320c4d359c3a8f4b163cf10eb75c6f08add1, lines 33–55, 145–179,
//! 297–331 and 419–432. Use the host's protected publisher and workflow names.
use super::super::admission::{PublisherEnv, PublisherRefs, require_publisher};
#[cfg(verus_keep_ghost)]
use super::super::admission::permitted;
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(bytes => ensures
    (bytes is Some) == (1 <= mib < 2048),
    bytes is Some ==> bytes->Some_0 == mib * 1048576 && bytes->Some_0 < 2147483648
))]
pub fn capacity(mib: u64) -> Option<u64> {
    if mib == 0 || mib >= 2048 {
        None
    } else {
        Some(mib * 1048576)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (1 <= n <= 9007199254740991)))]
pub fn valid_workers(n: u64) -> bool {
    n > 0 && n <= 9007199254740991
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (compiler && plan && current && !overlay)
))]
pub fn checkout_capable(compiler: bool, plan: bool, current: bool, overlay: bool) -> bool {
    compiler && plan && current && !overlay
}

verus! {

/// Missing numbers use the action defaults. The decoder maps a present
/// malformed or nonintegral number to zero, as in the original number().
/// The response carries capacity in bytes, worker count and the checkout flag.
pub fn request(
    refs: &PublisherRefs, env: &PublisherEnv, kind: &str, shard_mib: Option<u64>,
    workers: Option<u64>, current: bool, overlay: bool,
) -> (result: Result<(u64, u64, bool), i32>)
    ensures ({
        let mib = match shard_mib { Some(n) => n, None => 256u64 };
        let count = match workers { Some(n) => n, None => 500u64 };
        let admitted = env.repository@.len() > 0 && permitted(refs, env, Some("compiler"), false)
            && (kind@ == "compiler"@ || kind@ == ""@)
            && 1 <= mib < 2048 && 1 <= count <= 9007199254740991;
        result.is_ok() == admitted && (result.is_ok() ==> (
            result.unwrap().0 == mib * 1048576 && result.unwrap().1 == count
            && result.unwrap().2 == (kind@ == "compiler"@ && current && !overlay)))
    }),
{
    if (kind != "" && kind != "compiler") || env.repository == ""
        || require_publisher(refs, env, Some("compiler"), false).is_err() {
        return Err(1);
    }
    let mib = match shard_mib { Some(n) => n, None => 256 };
    let bytes = match capacity(mib) { Some(n) => n, None => return Err(1) };
    let count = match workers { Some(n) => n, None => 500 };
    if !valid_workers(count) {
        return Err(1);
    }
    Ok((bytes, count, checkout_capable(kind == "compiler", true, current, overlay)))
}

}
