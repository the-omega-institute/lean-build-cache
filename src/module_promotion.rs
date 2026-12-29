// Copyright 2026 The Omega Institute. Apache-2.0.
// Ported from compiler-cache at 59438b06dd7779568a9fbdfe5bb41d8554d8fa51.
// src/module_promotion.rs:1–23,37–131 and src/staged_compiler.rs:84–102.
// Expose the original decisions, with the expected repository supplied by the host.
//! Final transfer of a protected, verified module index.
use super::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (expected@.len() > 0 && repository@ == expected@ && workflow)
))]
pub fn writer(repository: &[u8], expected: &[u8], workflow: bool) -> bool {
    workflow && !expected.is_empty() && equal_bytes(repository, expected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> expected@ == calculated@ && expected@ == advertised@ && expected@.len() == 64,
    ok ==> forall|i: int| 0 <= i < 64 ==>
       (('0' as u8) <= (#[trigger] expected@[i]) <= ('9' as u8) || ('a' as u8) <= expected@[i] <= ('f' as u8))
))]
pub fn verified_digest(expected: &[u8], calculated: &[u8], advertised: &[u8]) -> bool {
    lowercase_hex(expected, 64)
        && equal_bytes(expected, calculated)
        && equal_bytes(expected, advertised)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|i:int| 0 <= i < statuses@.len() ==> (#[trigger] statuses@[i]) == 1)
))]
pub fn all_confirmed(statuses: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= statuses.len(),
            forall|j:int| 0 <= j < i ==> (#[trigger] statuses@[j]) == 1,
        decreases statuses.len() - i
    ))]
    while i < statuses.len() {
        if statuses[i] != 1 {
            return false;
        }
        i += 1;
    }
    true
}

pub enum Transfer {
    Upload,
    Recover,
    ReadBack,
    Conflict,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Upload) == !present,
    (action is Recover) == (present && named && starter && empty && !retried),
    (action is ReadBack) == (present && named && !starter && uploaded && identical),
    (action is Conflict) == (present && (!named || if starter { !empty || retried } else { !uploaded || !identical }))
))]
pub fn transfer(
    present: bool,
    named: bool,
    starter: bool,
    empty: bool,
    retried: bool,
    uploaded: bool,
    identical: bool,
) -> Transfer {
    if !present {
        Transfer::Upload
    } else if !named {
        Transfer::Conflict
    } else if starter && empty && !retried {
        Transfer::Recover
    } else if !starter && uploaded && identical {
        Transfer::ReadBack
    } else {
        Transfer::Conflict
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (read_back@ == verified@ && read_back@.len() > 0 && metadata_matches && verified_label)
))]
pub fn accepted(
    read_back: &[u8],
    verified: &[u8],
    metadata_matches: bool,
    verified_label: bool,
) -> bool {
    !read_back.is_empty() && equal_bytes(read_back, verified) && metadata_matches && verified_label
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (uploaded && exact_metadata && fingerprint@.len() == 64 && label@ == fingerprint@
        && forall|i:int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] fingerprint@[i]) <= ('9' as u8)
         || ('a' as u8) <= fingerprint@[i] <= ('f' as u8)))
))]
pub fn temporary_label(label: &[u8], fingerprint: &[u8], uploaded: bool, exact_metadata: bool) -> bool {
    uploaded && exact_metadata && lowercase_hex(fingerprint, 64) && equal_bytes(label, fingerprint)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (local && layout && stored@ == calculated@ && stored@ == label@)
))]
pub fn split_matches(
    local: bool,
    layout: bool,
    stored: &[u8],
    calculated: &[u8],
    label: &[u8],
) -> bool {
    local && layout && equal_bytes(stored, calculated) && equal_bytes(stored, label)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_identity && same_content && no_label)
))]
pub fn cleared(same_identity: bool, same_content: bool, no_label: bool) -> bool {
    same_identity && same_content && no_label
}

#[cfg_attr(verus_keep_ghost, verus_spec(status => ensures
    (status == 0) == !present,
    (status == 1) == (present && uploaded && same_size && same_digest),
    (status == 2) == (present && !(uploaded && same_size && same_digest))
))]
pub fn confirmation(
    present: bool,
    uploaded: bool,
    same_size: bool,
    same_digest: bool,
) -> u8 {
    if !present {
        0
    } else if uploaded && same_size && same_digest {
        1
    } else {
        2
    }
}
