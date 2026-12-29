// Apache-2.0. Adapted from compiler-cache/src/pin_selection.rs at c37db21571d9cdfb19f13b6555ed7540a2c382b0.
// Module paths and visibility adjusted for the shared crate. See SOURCES.md.
//! Select a compiler publication on the first-parent chain of a fixed dev tip.
use super::publication_policy::{equal_bytes, lowercase_hex, verified_index};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// History is newest first. Move the requested candidate to the front of the
// oldest-first walk without swapping it with (or repeating) the oldest entry.
#[cfg_attr(verus_keep_ghost, verus_spec(index =>
    requires step < count,
    ensures
        index < count,
        if preferred is Some && preferred->Some_0 < count {
            let first = preferred->Some_0;
            (index == first) == (step == 0)
            && (step > 0 ==> index == if count - step > first { count - step } else { count - step - 1 })
        } else { index == count - 1 - step },
))]
fn resume_index(count: usize, preferred: Option<usize>, step: usize) -> usize {
    let first = match preferred {
        Some(index) if index < count => index,
        _ => return count - 1 - step,
    };
    if step == 0 {
        first
    } else if count - step > first {
        count - step
    } else {
        count - step - 1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (kind@ == "commit".spec_bytes() && sha@ == source@)
))]
pub fn direct_tag(kind: &[u8], sha: &[u8], source: &[u8]) -> bool {
    equal_bytes(kind, "commit".as_bytes()) && equal_bytes(sha, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(needed => ensures
    needed == (!(marker is Some && marker->Some_0@ == source@)
        && label@ != (if report { "verified-report-index".spec_bytes() } else { "verified-compiler-index".spec_bytes() }))
))]
pub fn needs_receipt(marker: Option<&[u8]>, source: &[u8], label: &[u8], report: bool) -> bool {
    let marked = match marker {
        Some(sha) => equal_bytes(sha, source),
        None => false,
    };
    !marked && !verified_index("index.json".as_bytes(), label, report)
}

// Report consumers must also authenticate a receipt supplied alongside a
// verified index. A labeled compiler index is already authoritative.
#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures read == (report || required)))]
pub fn check_receipt(report: bool, required: bool) -> bool {
    report || required
}

pub enum Admission {
    Accept,
    Skip,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Accept) == (valid == Some(true) || (valid is None && !required)),
    (action is Skip) == (valid is None && required),
    (action is Reject) == (valid == Some(false)),
))]
pub fn receipt_status(required: bool, valid: Option<bool>) -> Admission {
    match valid {
        Some(false) => Admission::Reject,
        None if required => Admission::Skip,
        _ => Admission::Accept,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Accept) == (tag@ == expected@ && draft == Some(false) && prerelease == Some(false)),
    (action is Skip) == (tag@ == expected@ && (draft == Some(true)
        || (draft == Some(false) && prerelease == Some(true)))),
))]
pub fn release_state(
    tag: &[u8],
    expected: &[u8],
    draft: Option<bool>,
    prerelease: Option<bool>,
) -> Admission {
    if !equal_bytes(tag, expected) {
        return Admission::Reject;
    }
    match (draft, prerelease) {
        (Some(true), _) | (Some(false), Some(true)) => Admission::Skip,
        (Some(false), Some(false)) => Admission::Accept,
        _ => Admission::Reject,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Skip) == (state@ == "starter".spec_bytes() && size == Some(0u64)),
    (action is Accept) == (
        state@ == "uploaded".spec_bytes() && size is Some && 0 < size->Some_0 <= 134217728
        && digest@.len() == 71 && digest@.subrange(0, 7) == "sha256:".spec_bytes()
        && { let hex = digest@.subrange(7, 71);
             forall|i: int| 0 <= i < 64 ==>
                (('0' as u8) <= (#[trigger] hex[i]) <= ('9' as u8)
                 || ('a' as u8) <= hex[i] <= ('f' as u8)) }
    ),
))]
pub fn asset_metadata(state: &[u8], size: Option<u64>, digest: &[u8]) -> Admission {
    let Some(size) = size else {
        return Admission::Reject;
    };
    if size == 0 && equal_bytes(state, "starter".as_bytes()) {
        return Admission::Skip;
    }
    if equal_bytes(state, "uploaded".as_bytes())
        && size > 0
        && size <= 128 * 1024 * 1024
        && digest.len() == 71
        && equal_bytes(&digest[0..7], "sha256:".as_bytes())
        && lowercase_hex(&digest[7..71], 64)
    {
        Admission::Accept
    } else {
        Admission::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (size == actual && expected@ == digest@)
))]
pub fn matches_bytes(size: u64, actual: u64, expected: &[u8], digest: &[u8]) -> bool {
    size == actual && equal_bytes(expected, digest)
}

// The I/O adapter authenticates the original bytes and decodes these fields.
// A missing kind is distinct from an invalid or null kind.
pub struct Document {
    pub kind: Option<Vec<u8>>,
    pub version: Vec<u8>,
    pub source: Vec<u8>,
    pub schema: Vec<u8>,
}

pub enum Role {
    Published,
    Candidate,
    PendingIndex,
    Layout,
    Plan,
}

// An invalid row occupies its slot. Only a missing or unstarted upload can
// yield to a lower priority asset in the same release.
pub struct Pending<T> {
    pub candidate: Option<T>,
    pub layout: Option<T>,
    pub plan: Option<T>,
    pub index: Option<T>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    if rows.candidate is Some {
        selected == Some((Role::Candidate, rows.candidate->Some_0))
    } else if rows.layout is Some {
        selected == Some((Role::Layout, rows.layout->Some_0))
    } else if rows.plan is Some {
        selected == Some((Role::Plan, rows.plan->Some_0))
    } else if rows.index is Some {
        selected == Some((Role::PendingIndex, rows.index->Some_0))
    } else {
        selected is None
    }
))]
pub fn first_pending<T>(rows: Pending<T>) -> Option<(Role, T)> {
    match (rows.candidate, rows.layout, rows.plan, rows.index) {
        (Some(row), _, _, _) => Some((Role::Candidate, row)),
        (_, Some(row), _, _) => Some((Role::Layout, row)),
        (_, _, Some(row), _) => Some((Role::Plan, row)),
        (_, _, _, Some(row)) => Some((Role::PendingIndex, row)),
        _ => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn wire(s: String) -> Seq<u8> {
        vstd::utf8::encode_utf8(s@)
    }

    pub open spec fn accepts(doc: Document, role: Role, source: String) -> bool {
        let n = "lean-modules-".spec_bytes().len() as int;
        &&& n <= doc.version@.len()
        &&& doc.version@.subrange(0, n) == "lean-modules-".spec_bytes()
        &&& doc.version@.subrange(n, doc.version@.len() as int) == wire(source)
        &&& (if doc.kind is Some { doc.kind->Some_0@ == "compiler".spec_bytes() }
             else { role is Published })
        &&& (role is Layout || (doc.source@ == wire(source)
            && doc.schema@ == "lean-module-shards-v1".spec_bytes()))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Skip) == (role is PendingIndex && doc.kind is None),
    (action is Accept) == accepts(*doc, *role, *source),
))]
fn bound_document(doc: &Document, role: &Role, source: &String) -> Admission {
    let compiler = match &doc.kind {
        Some(kind) => equal_bytes(kind.as_slice(), "compiler".as_bytes()),
        None if matches!(role, Role::PendingIndex) => return Admission::Skip,
        None => matches!(role, Role::Published),
    };
    let tag = doc.version.as_slice();
    let prefix = "lean-modules-".as_bytes();
    let sha = source.as_str().as_bytes();
    if compiler
        && tag.len() >= prefix.len()
        && equal_bytes(&tag[0..prefix.len()], prefix)
        && equal_bytes(&tag[prefix.len()..tag.len()], sha)
        && (matches!(role, Role::Layout)
            || equal_bytes(doc.source.as_slice(), sha)
                && equal_bytes(doc.schema.as_slice(), "lean-module-shards-v1".as_bytes()))
    {
        Admission::Accept
    } else {
        Admission::Reject
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn located(rows: Seq<String>, requested: Option<&str>, first: Option<usize>) -> bool {
        match first {
            Some(i) => requested is Some && i < rows.len()
                && wire(rows[i as int]) == requested->Some_0.spec_bytes()
                && forall|j: int| 0 <= j < i ==>
                    wire(#[trigger] rows[j]) != requested->Some_0.spec_bytes(),
            None => requested is None || forall|j: int| 0 <= j < rows.len() ==>
                wire(#[trigger] rows[j]) != requested->Some_0.spec_bytes(),
        }
    }

    pub open spec fn position(count: int, first: Option<usize>, step: int, publishing: bool) -> int {
        if publishing { step }
        else if first is None { count - step - 1 }
        else if step == 0 { first->Some_0 as int }
        else if count - step > first->Some_0 { count - step }
        else { count - step - 1 }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(first => ensures located(rows@, requested, first)))]
fn locate(rows: &[String], requested: Option<&str>) -> Option<usize> {
    let Some(sha) = requested else { return None };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(), requested == Some(sha),
            forall|j: int| 0 <= j < i ==> wire(#[trigger] rows@[j]) != sha.spec_bytes(),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        if equal_bytes(rows[i].as_str().as_bytes(), sha.as_bytes()) {
            return Some(i);
        }
        i += 1;
    }
    None
}

// Each query consumes a single tag from the current listing. The snapshot
// contains the first applicable authenticated document or the read error.
pub struct Query<'a> {
    pub source: &'a String,
    pub publishing: bool,
}

pub type Snapshot = Option<(Role, Document)>;

enum Decision {
    Take,
    Skip,
    Invalid(Role),
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn decides(snapshot: Snapshot, source: String, publishing: bool, take: bool) -> bool {
        match snapshot {
            None => !take,
            Some((role, doc)) => if role is PendingIndex && doc.kind is None { !take }
                else { accepts(doc, role, source) && take == (publishing == (role is Published)) },
        }
    }
}

// Consume the actual observation, including failures. There is no callback
// here that could replace it with another observation of the same source.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match snapshot {
        Err(e) => result == Err::<Decision, E>(e),
        Ok(fact) => result is Ok
            && ((result->Ok_0 is Take) == decides(fact, *source, publishing, true))
            && ((result->Ok_0 is Skip) == decides(fact, *source, publishing, false)),
    }
))]
fn eligible<E>(
    source: &String,
    publishing: bool,
    snapshot: Result<Snapshot, E>,
) -> Result<Decision, E> {
    let Some((role, doc)) = snapshot? else {
        return Ok(Decision::Skip);
    };
    let published = matches!(role, Role::Published);
    match bound_document(&doc, &role, source) {
        Admission::Reject => Ok(Decision::Invalid(role)),
        Admission::Skip => Ok(Decision::Skip),
        Admission::Accept if published == publishing => Ok(Decision::Take),
        Admission::Accept => Ok(Decision::Skip),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::prophetic]
    pub open spec fn observed<E, F: Fn(Query) -> Result<Snapshot, E>>(
        read: F, source: String, publishing: bool, take: bool,
    ) -> bool {
        exists|r| #[trigger] read.ensures((Query { source: &source, publishing },), r)
            && r is Ok && decides(r->Ok_0, source, publishing, take)
    }

    #[verifier::prophetic]
    pub open spec fn skipped<E, F: Fn(Query) -> Result<Snapshot, E>>(
        rows: Seq<String>, publishing: bool, first: Option<usize>, read: F, n: int,
    ) -> bool {
        forall|j: int| 0 <= j < n ==> {
            let i = #[trigger] position(rows.len() as int, first, j, publishing);
            0 <= i < rows.len() && observed(read, rows[i], publishing, false)
        }
    }

    #[verifier::prophetic]
    pub open spec fn walked<E, F: Fn(Query) -> Result<Snapshot, E>>(
        rows: Seq<String>, publishing: bool, request: Option<&str>, read: F, out: Option<String>,
    ) -> bool {
        exists|first| #[trigger] located(rows, request, first) && match out {
            None => skipped(rows, publishing, first, read, rows.len() as int),
            Some(source) => exists|step: int| 0 <= step < rows.len()
                && #[trigger] skipped(rows, publishing, first, read, step)
                && {
                    let i = position(rows.len() as int, first, step, publishing);
                    0 <= i < rows.len() && source == rows[i]
                        && observed(read, source, publishing, true)
                },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        forall|q: Query| #[trigger] read.requires((q,)),
        forall|s: &String, k: &Role| #[trigger] reject.requires((s, k)),
    ensures result is Ok ==> walked(rows@, publishing, request, *read, result->Ok_0),
))]
fn walk<E, F, R>(
    rows: &[String],
    publishing: bool,
    request: Option<&str>,
    read: &F,
    reject: &R,
) -> Result<Option<String>, E>
where
    F: Fn(Query) -> Result<Snapshot, E>,
    R: Fn(&String, &Role) -> E,
{
    let first = locate(rows, request);
    let mut step = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            step <= rows.len(), located(rows@, request, first),
            skipped(rows@, publishing, first, *read, step as int),
            forall|q: Query| #[trigger] read.requires((q,)),
            forall|s: &String, k: &Role| #[trigger] reject.requires((s, k)),
        decreases rows.len() - step,
    ))]
    while step < rows.len() {
        let index = if publishing {
            step
        } else {
            resume_index(rows.len(), first, step)
        };
        let source = &rows[index];
        let query = Query { source, publishing };
        let snapshot = read(query);
        let decision = eligible(source, publishing, snapshot)?;
        // Both exits must agree with this read, even if another read of the
        // same source could return a different fact or an error.
        match decision {
            Decision::Take => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(snapshot is Ok && decides(snapshot->Ok_0, *source, publishing, true)); }
                return Ok(Some(source.clone()));
            }
            Decision::Skip => {}
            Decision::Invalid(role) => return Err(reject(source, &role)),
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(snapshot is Ok && decides(snapshot->Ok_0, *source, publishing, false)); }
        step += 1;
    }
    Ok(None)
}

// The adapter supplies first-parent history, tag membership, authenticated
// bytes decoded into fields, and errors. No callback selects a winner.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        older.requires(()),
        bad_request.requires(()),
        forall|m: &Option<String>| #[trigger] refresh.requires((m,)),
        forall|q: Query| #[trigger] read.requires((q,)),
        forall|s: &String, k: &Role| #[trigger] reject.requires((s, k)),
    ensures result is Ok ==> {
        preferred is Some && preferred->Some_0.spec_bytes().len() > 0 ==> {
            let sha = preferred->Some_0.spec_bytes();
            sha.len() == 40 && forall|i: int| 0 <= i < 40 ==>
                (('0' as u8) <= (#[trigger] sha[i]) <= ('9' as u8)
                    || ('a' as u8) <= sha[i] <= ('f' as u8))
        }
    },
    result is Ok ==> {
        let marker = result->Ok_0.0;
        (marker is Some && walked(recent@, true, None, read, marker))
            || (walked(recent@, true, None, read, None)
                && exists|prev| #[trigger] older.ensures((), prev) && prev is Ok
                    && walked(prev->Ok_0@, true, None, read, marker))
    },
    result is Ok ==> {
        let (marker, selected) = result->Ok_0;
        let hint = if preferred is Some && preferred->Some_0.spec_bytes().len() > 0 { preferred } else { None };
        if marker is Some && wire(marker->Some_0) == tip.spec_bytes() {
            selected@ == tip@
        } else {
            exists|next| #[trigger] refresh.ensures((&marker,), next) && next is Ok
                && (walked(next->Ok_0@, false, hint, read, Some(selected))
                    || (walked(next->Ok_0@, false, hint, read, None) && selected@ == tip@))
        }
    },
))]
pub fn choose<E, F, R, H, T, B>(
    tip: &str,
    preferred: Option<&str>,
    recent: &[String],
    older: H,
    refresh: T,
    read: F,
    reject: R,
    bad_request: B,
) -> Result<(Option<String>, String), E>
where
    F: Fn(Query) -> Result<Snapshot, E>,
    R: Fn(&String, &Role) -> E,
    H: FnOnce() -> Result<Vec<String>, E>,
    T: FnOnce(&Option<String>) -> Result<Vec<String>, E>,
    B: FnOnce() -> E,
{
    let mut marker = walk(recent, true, None, &read, &reject)?;
    if marker.is_none() {
        let before = older()?;
        marker = walk(before.as_slice(), true, None, &read, &reject)?;
    }
    let request = match preferred {
        Some(sha) if !sha.as_bytes().is_empty() => {
            if !super::publication_policy::commit_id(sha.as_bytes()) {
                return Err(bad_request());
            }
            Some(sha)
        }
        _ => None,
    };
    if let Some(sha) = &marker {
        if equal_bytes(sha.as_str().as_bytes(), tip.as_bytes()) {
            return Ok((marker, tip.to_owned()));
        }
    }
    let rows = refresh(&marker)?;
    let selected = match walk(rows.as_slice(), false, request, &read, &reject)? {
        Some(source) => source,
        None => tip.to_owned(),
    };
    Ok((marker, selected))
}
