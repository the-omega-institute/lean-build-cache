// Apache-2.0. Adapted from compiler-cache/src/compiler_pin.rs at c37db21571d9cdfb19f13b6555ed7540a2c382b0.
// Module paths and visibility adjusted for the shared crate. See SOURCES.md.
//! Bind a compiler writer and its retries to one source on protected dev.
use super::publication_policy::{commit_id, equal_bytes};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures accept == (
    protected && tip@.len() == 40 && forall|i: int| 0 <= i < tip@.len() ==>
        (('0' as u8) <= (#[trigger] tip@[i]) <= ('9' as u8) || ('a' as u8) <= tip@[i] <= ('f' as u8))
)))]
pub fn protected_tip(protected: bool, tip: &[u8]) -> bool {
    protected && commit_id(tip)
}

#[cfg_attr(verus_keep_ghost, verus_spec(fits => ensures
    fits == (limit is None || prior as int + length as int <= limit->Some_0 as int)
))]
pub fn fits_file_limit(prior: u64, length: usize, limit: Option<u64>) -> bool {
    match limit {
        None => true,
        Some(max) => prior <= max && (length as u64) <= max - prior,
    }
}

pub enum Start {
    Choose,
    Skip,
    Restore,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
    (plan is Restore) == (matching == 1 && !expired),
    (plan is Reject) == (matching > 1 || expired || (matching == 0 && prior_work)),
    (plan is Choose) == (matching == 0 && !expired && !prior_work && workflow@ == tip@),
    (plan is Skip) == (matching == 0 && !expired && !prior_work && workflow@ != tip@)
))]
pub fn start(
    matching: usize,
    expired: bool,
    prior_work: bool,
    workflow: &[u8],
    tip: &[u8],
) -> Start {
    if expired || matching > 1 {
        Start::Reject
    } else if matching == 1 {
        Start::Restore
    } else if prior_work {
        Start::Reject
    } else if equal_bytes(workflow, tip) {
        Start::Choose
    } else {
        Start::Skip
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == ((name@ == "pin".spec_bytes() || name@ == "publish / pin".spec_bytes())
        && success && !skipped_without_pin)
))]
pub fn pin_expected(name: &[u8], success: bool, skipped_without_pin: bool) -> bool {
    success
        && !skipped_without_pin
        && (equal_bytes(name, "pin".as_bytes()) || equal_bytes(name, "publish / pin".as_bytes()))
}

pub struct Pin<'a> {
    pub source: &'a str,
    pub upload: bool,
}

// Only a fresh choice can create an artifact. A saved pin remains authoritative
// even when selection has moved forward since the first attempt.
#[cfg_attr(verus_keep_ghost, verus_spec(pin => ensures
    (pin is Some) == ((plan is Choose && restored is None) || (plan is Restore && restored is Some)),
    pin is Some ==> (
        (pin->Some_0.upload == (plan is Choose))
        && (plan is Choose ==> pin->Some_0.source@ == selected@)
        && (plan is Restore ==> pin->Some_0.source@ == restored->Some_0@)
    )
))]
pub fn bind<'a>(plan: &Start, selected: &'a str, restored: Option<&'a str>) -> Option<Pin<'a>> {
    match (plan, restored) {
        (Start::Choose, None) => Some(Pin {
            source: selected,
            upload: true,
        }),
        (Start::Restore, Some(source)) => Some(Pin {
            source,
            upload: false,
        }),
        _ => None,
    }
}

pub enum Decision {
    Publish,
    Published,
    Older,
    Superseded,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Reject) == (source@ != merge_base@ || (marker@.len() > 0 && source@ != marker@
        && status@ != "ahead".spec_bytes() && status@ != "behind".spec_bytes())),
    !(result is Reject) ==> (
        ((result is Superseded) == (source@ != selected@ && source@ != marker@))
        && ((result is Published) == (source@ == marker@))
        && ((result is Older) == (source@ == selected@ && marker@.len() > 0 && source@ != marker@
            && status@ == "behind".spec_bytes()))
        && ((result is Publish) == (source@ == selected@ && source@ != marker@
            && (marker@.len() == 0 || status@ == "ahead".spec_bytes())))
    )
))]
pub fn decide(
    source: &[u8],
    merge_base: &[u8],
    selected: &[u8],
    marker: &[u8],
    status: &[u8],
) -> Decision {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("ahead");
        reveal_strlit("behind");
        assert("ahead".is_ascii());
        assert("behind".is_ascii());
        vstd::string::is_ascii_spec_bytes("ahead");
        vstd::string::is_ascii_spec_bytes("behind");
        assert("ahead".spec_bytes().len() != "behind".spec_bytes().len());
    }
    if !equal_bytes(source, merge_base) {
        return Decision::Reject;
    }
    if equal_bytes(source, marker) {
        return Decision::Published;
    }
    let behind = !marker.is_empty() && equal_bytes(status, "behind".as_bytes());
    if !marker.is_empty() && !behind && !equal_bytes(status, "ahead".as_bytes()) {
        return Decision::Reject;
    }
    if !equal_bytes(source, selected) {
        Decision::Superseded
    } else if behind {
        Decision::Older
    } else {
        Decision::Publish
    }
}
