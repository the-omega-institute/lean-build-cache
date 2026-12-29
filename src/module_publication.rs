// Copyright 2026 The Omega Institute. Apache-2.0.
// Ported from compiler-cache at 59438b06dd7779568a9fbdfe5bb41d8554d8fa51.
// src/module_publication.rs:1–24,81–100. Expose the original publisher and result decisions.
//! Actions request and result policy for Lean module publications.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    dev && protected && enabled && matching_publisher
    && (scheduled || manual || (report && completed) || (!report && push))
)))]
pub fn publisher(
    report: bool,
    dev: bool,
    protected: bool,
    enabled: bool,
    matching_publisher: bool,
    scheduled: bool,
    manual: bool,
    completed: bool,
    push: bool,
) -> bool {
    dev && protected
        && enabled
        && matching_publisher
        && (scheduled || manual || if report { completed } else { push })
}

pub enum Promotion {
    Published,
    Superseded,
    Unknown,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Published) == (same && published && !superseded),
    (result is Superseded) == (same && !published && superseded),
    (result is Unknown) == (!same || published == superseded)
))]
pub fn promotion(same: bool, published: bool, superseded: bool) -> Promotion {
    if same && published && !superseded {
        Promotion::Published
    } else if same && !published && superseded {
        Promotion::Superseded
    } else {
        Promotion::Unknown
    }
}
