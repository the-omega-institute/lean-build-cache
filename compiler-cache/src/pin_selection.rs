//! Select a compiler publication on the first-parent chain of a fixed protected branch tip.
use crate::publication_policy::{equal_bytes, lowercase_hex, release_metadata_size, verified_index};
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
fn direct_tag(kind: &[u8], sha: &[u8], source: &[u8]) -> bool {
    equal_bytes(kind, "commit".as_bytes()) && equal_bytes(sha, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(needed => ensures
    needed == (!(marker is Some && marker->Some_0@ == source@)
        && label@ != (if report { "verified-report-index".spec_bytes() } else { "verified-compiler-index".spec_bytes() }))
))]
fn needs_receipt(marker: Option<&[u8]>, source: &[u8], label: &[u8], report: bool) -> bool {
    let marked = match marker {
        Some(sha) => equal_bytes(sha, source),
        None => false,
    };
    !marked && !verified_index("index.json".as_bytes(), label, report)
}

// Report consumers must also authenticate a receipt supplied alongside a
// verified index. A labeled compiler index is already authoritative.
#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures read == (report || required)))]
fn check_receipt(report: bool, required: bool) -> bool {
    report || required
}

enum Admission {
    Accept,
    Skip,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Accept) == (valid == Some(true) || (valid is None && !required)),
    (action is Skip) == (valid is None && required),
    (action is Reject) == (valid == Some(false)),
))]
fn receipt_status(required: bool, valid: Option<bool>) -> Admission {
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
fn release_state(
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

// A malformed upload must occupy its slot in the pending selection. Only an
// absent row or an empty starter permits inspection of a lower priority row.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires invalid.requires(()),
    ensures
    (out == Ok(None)) == (row is None || (state@ == "starter".spec_bytes() && size == Some(0u64))),
    (out is Ok && out->Ok_0 is Some) == (row is Some &&
        state@ == "uploaded".spec_bytes() && size is Some
        && crate::publication_policy::metadata_fits(name, size->Some_0)
        && digest@.len() == 71 && digest@.subrange(0, 7) == "sha256:".spec_bytes()
        && { let hex = digest@.subrange(7, 71);
             forall|i: int| 0 <= i < 64 ==>
                (('0' as u8) <= (#[trigger] hex[i]) <= ('9' as u8)
                 || ('a' as u8) <= hex[i] <= ('f' as u8)) }
    ),
    out is Ok && out->Ok_0 is Some ==> out->Ok_0 == row,
    out matches Err(e) ==> invalid.ensures((), e),
))]
fn asset_metadata<T, E, F: FnOnce() -> E>(
    name: &str,
    row: Option<T>,
    state: &[u8],
    size: Option<u64>,
    digest: &[u8],
    invalid: F,
) -> Result<Option<T>, E> {
    if row.is_none() {
        return Ok(None);
    }
    let Some(size) = size else {
        return Err(invalid());
    };
    if size == 0 && equal_bytes(state, "starter".as_bytes()) {
        return Ok(None);
    }
    if equal_bytes(state, "uploaded".as_bytes())
        && release_metadata_size(name, size)
        && digest.len() == 71
        && equal_bytes(&digest[0..7], "sha256:".as_bytes())
        && lowercase_hex(&digest[7..71], 64)
    {
        Ok(row)
    } else {
        Err(invalid())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (size == actual && expected@ == digest@)
))]
fn matches_bytes(size: u64, actual: u64, expected: &[u8], digest: &[u8]) -> bool {
    size == actual && equal_bytes(expected, digest)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        forall|n:u64| #[trigger] fetch.requires((n,)),
        forall|data:&Vec<u8>| #[trigger] hash.requires((data,)),
        forall|data:&Vec<u8>| #[trigger] decode.requires((data,)),
        forall|error:AssetError| #[trigger] invalid.requires((error,)),
    ensures
        id == 0 ==> out is Err && invalid.ensures((AssetError::Id,), out->Err_0),
        out matches Ok(value) ==> id > 0 && exists|data:Vec<u8>, actual:String|
            #[trigger] fetch.ensures((id,), Ok(data))
            && #[trigger] hash.ensures((&data,), Ok(actual))
            && data.len() == size && wire(actual) == expected@
            && decode.ensures((&data,), Ok((value,true))),
))]
fn read_asset<T, E, R, H, D, F>(
    id: u64,
    size: u64,
    expected: &[u8],
    fetch: R,
    hash: H,
    decode: D,
    invalid: F,
) -> Result<T, E>
where
    R: FnOnce(u64) -> Result<Vec<u8>, E>,
    H: FnOnce(&Vec<u8>) -> Result<String, E>,
    D: FnOnce(&Vec<u8>) -> Result<(T, bool), E>,
    F: FnOnce(AssetError) -> E,
{
    if id == 0 {
        return Err(invalid(AssetError::Id));
    }
    let data = fetch(id)?;
    let actual = hash(&data)?;
    if !matches_bytes(size, data.len() as u64, expected, actual.as_str().as_bytes()) {
        return Err(invalid(AssetError::Identity));
    }
    let (value, object) = decode(&data)?;
    if !object {
        return Err(invalid(AssetError::NotObject));
    }
    Ok(value)
}

enum AssetError {
    Id,
    Identity,
    NotObject,
}

// The I/O adapter authenticates the original bytes and decodes these fields.
// A missing kind is distinct from an invalid or null kind.
struct Document {
    kind: Option<Vec<u8>>,
    version: Vec<u8>,
    source: Vec<u8>,
    schema: Vec<u8>,
}

enum Role {
    Published,
    Candidate,
    PendingIndex,
    Layout,
    Plan,
}

// An invalid row occupies its slot. Only a missing or unstarted upload can
// yield to a lower priority asset in the same release.
struct Pending<T> {
    candidate: Option<T>,
    layout: Option<T>,
    plan: Option<T>,
    index: Option<T>,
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
fn first_pending<T>(rows: Pending<T>) -> Option<(Role, T)> {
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
    spec fn wire(s: String) -> Seq<u8> {
        vstd::utf8::encode_utf8(s@)
    }

    spec fn accepts(doc: Document, role: Role, source: String, workspace: Option<&str>) -> bool {
        &&& doc.version@ == vstd::utf8::encode_utf8(crate::publication_policy::workspace_version(source@,label(workspace)))
        &&& (if doc.kind is Some { doc.kind->Some_0@ == "compiler".spec_bytes() }
             else { role is Published })
        &&& (role is Layout || (doc.source@ == wire(source)
            && doc.schema@ == "lean-module-shards-v1".spec_bytes()))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Skip) == (role is PendingIndex && doc.kind is None),
    (action is Accept) == accepts(*doc, *role, *source, workspace),
))]
fn bound_document(doc: &Document, role: &Role, source: &String, workspace: Option<&str>) -> Admission {
    let compiler = match &doc.kind {
        Some(kind) => equal_bytes(kind.as_slice(), "compiler".as_bytes()),
        None if matches!(role, Role::PendingIndex) => return Admission::Skip,
        None => matches!(role, Role::Published),
    };
    let expected = crate::publication_policy::compiler_version(source.as_str(), workspace);
    let sha = source.as_str().as_bytes();
    if compiler
        && equal_bytes(doc.version.as_slice(), expected.as_str().as_bytes())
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
    spec fn located(rows: Seq<String>, requested: Option<&str>, first: Option<usize>) -> bool {
        match first {
            Some(i) => requested is Some && i < rows.len()
                && wire(rows[i as int]) == requested->Some_0.spec_bytes()
                && forall|j: int| 0 <= j < i ==>
                    wire(#[trigger] rows[j]) != requested->Some_0.spec_bytes(),
            None => requested is None || forall|j: int| 0 <= j < rows.len() ==>
                wire(#[trigger] rows[j]) != requested->Some_0.spec_bytes(),
        }
    }

    spec fn position(count: int, first: Option<usize>, step: int, publishing: bool) -> int {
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
struct Query<'a> {
    source: &'a String,
    publishing: bool,
}

type Snapshot = Option<(Role, Document)>;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|row:T| #[trigger] read.requires((row,)),
    ensures match selected {
        None => out == Ok(None),
        Some((_,Err(e))) => out == Err(e),
        Some((role,Ok(row))) => match out {
            Err(e) => read.ensures((row,), Err(e)),
            Ok(Some((kind,doc))) => kind == role && read.ensures((row,), Ok(doc)),
            Ok(None) => false,
        },
    },
))]
fn read_pending<T, E, F: FnOnce(T) -> Result<Document, E>>(
    selected: Option<(Role, Result<T, E>)>,
    read: F,
) -> Result<Snapshot, E> {
    let Some((role, row)) = selected else {
        return Ok(None);
    };
    Ok(Some((role, read(row?)?)))
}

enum Decision {
    Take,
    Skip,
    Invalid(Role),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn decides(snapshot: Snapshot, source: String, publishing: bool, take: bool, workspace: Option<&str>) -> bool {
        match snapshot {
            None => !take,
            Some((role, doc)) => if role is PendingIndex && doc.kind is None { !take }
                else { accepts(doc, role, source, workspace) && take == (publishing == (role is Published)) },
        }
    }
}

// Consume the actual observation, including failures. There is no callback
// here that could replace it with another observation of the same source.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match snapshot {
        Err(e) => result == Err::<Decision, E>(e),
        Ok(fact) => result is Ok
            && ((result->Ok_0 is Take) == decides(fact, *source, publishing, true, workspace))
            && ((result->Ok_0 is Skip) == decides(fact, *source, publishing, false, workspace)),
    }
))]
fn eligible<E>(
    source: &String,
    publishing: bool,
    snapshot: Result<Snapshot, E>,
    workspace: Option<&str>,
) -> Result<Decision, E> {
    let Some((role, doc)) = snapshot? else {
        return Ok(Decision::Skip);
    };
    let published = matches!(role, Role::Published);
    match bound_document(&doc, &role, source, workspace) {
        Admission::Reject => Ok(Decision::Invalid(role)),
        Admission::Skip => Ok(Decision::Skip),
        Admission::Accept if published == publishing => Ok(Decision::Take),
        Admission::Accept => Ok(Decision::Skip),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::prophetic]
    spec fn observed<E, F: Fn(Query) -> Result<Snapshot, E>>(
        read: F, source: String, publishing: bool, take: bool, workspace: Option<&str>,
    ) -> bool {
        exists|r| #[trigger] read.ensures((Query { source: &source, publishing },), r)
            && r is Ok && decides(r->Ok_0, source, publishing, take, workspace)
    }

    #[verifier::prophetic]
    spec fn skipped<E, F: Fn(Query) -> Result<Snapshot, E>>(
        rows: Seq<String>, publishing: bool, first: Option<usize>, read: F, n: int, workspace: Option<&str>,
    ) -> bool {
        forall|j: int| 0 <= j < n ==> {
            let i = #[trigger] position(rows.len() as int, first, j, publishing);
            0 <= i < rows.len() && observed(read, rows[i], publishing, false, workspace)
        }
    }

    #[verifier::prophetic]
    spec fn walked<E, F: Fn(Query) -> Result<Snapshot, E>>(
        rows: Seq<String>, publishing: bool, request: Option<&str>, read: F, out: Option<String>, workspace: Option<&str>,
    ) -> bool {
        exists|first| #[trigger] located(rows, request, first) && match out {
            None => skipped(rows, publishing, first, read, rows.len() as int, workspace),
            Some(source) => exists|step: int| 0 <= step < rows.len()
                && #[trigger] skipped(rows, publishing, first, read, step, workspace)
                && {
                    let i = position(rows.len() as int, first, step, publishing);
                    0 <= i < rows.len() && source == rows[i]
                        && observed(read, source, publishing, true, workspace)
                },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        forall|q: Query| #[trigger] read.requires((q,)),
        forall|s: &String, k: &Role| #[trigger] reject.requires((s, k)),
    ensures result is Ok ==> walked(rows@, publishing, request, *read, result->Ok_0, workspace),
))]
fn walk<E, F, R>(
    rows: &[String],
    publishing: bool,
    request: Option<&str>,
    read: &F,
    reject: &R,
    workspace: Option<&str>,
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
            skipped(rows@, publishing, first, *read, step as int, workspace),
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
        let decision = eligible(source, publishing, snapshot, workspace)?;
        // Both exits must agree with this read, even if another read of the
        // same source could return a different fact or an error.
        match decision {
            Decision::Take => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(snapshot is Ok && decides(snapshot->Ok_0, *source, publishing, true, workspace)); }
                return Ok(Some(source.clone()));
            }
            Decision::Skip => {}
            Decision::Invalid(role) => return Err(reject(source, &role)),
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(snapshot is Ok && decides(snapshot->Ok_0, *source, publishing, false, workspace)); }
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
        (marker is Some && walked(recent@, true, None, read, marker, workspace))
            || (walked(recent@, true, None, read, None, workspace)
                && exists|prev| #[trigger] older.ensures((), prev) && prev is Ok
                    && walked(prev->Ok_0@, true, None, read, marker, workspace))
    },
    result is Ok ==> {
        let (marker, selected) = result->Ok_0;
        let hint = if preferred is Some && preferred->Some_0.spec_bytes().len() > 0 { preferred } else { None };
        if marker is Some && wire(marker->Some_0) == tip.spec_bytes() {
            selected@ == tip@
        } else {
            exists|next| #[trigger] refresh.ensures((&marker,), next) && next is Ok
                && (walked(next->Ok_0@, false, hint, read, Some(selected), workspace)
                    || (walked(next->Ok_0@, false, hint, read, None, workspace) && selected@ == tip@))
        }
    },
))]
fn choose<E, F, R, H, T, B>(
    tip: &str,
    preferred: Option<&str>,
    recent: &[String],
    older: H,
    refresh: T,
    read: F,
    reject: R,
    bad_request: B,
    workspace: Option<&str>,
) -> Result<(Option<String>, String), E>
where
    F: Fn(Query) -> Result<Snapshot, E>,
    R: Fn(&String, &Role) -> E,
    H: FnOnce() -> Result<Vec<String>, E>,
    T: FnOnce(&Option<String>) -> Result<Vec<String>, E>,
    B: FnOnce() -> E,
{
    let mut marker = walk(recent, true, None, &read, &reject, workspace)?;
    if marker.is_none() {
        let before = older()?;
        marker = walk(before.as_slice(), true, None, &read, &reject, workspace)?;
    }
    let request = match preferred {
        Some(sha) if !sha.as_bytes().is_empty() => {
            if !crate::publication_policy::commit_id(sha.as_bytes()) {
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
    let selected = match walk(rows.as_slice(), false, request, &read, &reject, workspace)? {
        Some(source) => source,
        None => tip.to_owned(),
    };
    Ok((marker, selected))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Reference: Sized {
type Error;
fn rows(&self)->(r:Option<&[Self]>) ensures Self::array(*self)==match r{Some(v)=>Some(v@),None=>None};
fn text(&self,key:&str)->(r:Result<&str,Self::Error>) ensures r==Self::string(self,key@);
fn target(&self)->(r:Result<&str,Self::Error>) ensures r==Self::sha(self);
fn failure(reason:&'static str)->(r:Self::Error) ensures r==Self::problem(reason@);
spec fn array(row:Self)->Option<Seq<Self>>;
spec fn string(row:&Self,key:Seq<char>)->Result<&str,Self::Error>;
spec fn sha(row:&Self)->Result<&str,Self::Error>;
spec fn problem(reason:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Reference: Sized {
    type Error;
    fn rows(&self) -> Option<&[Self]>;
    fn text(&self, key: &str) -> Result<&str, Self::Error>;
    fn target(&self) -> Result<&str, Self::Error>;
    fn failure(reason: &'static str) -> Self::Error;
}

const MARKER_API: &str = "git/matching-refs/heads/lean-modules-published";
const REPORT_API: &str = "git/matching-refs/heads/lean-modules-published-report";
const MARKER_REF: &str = "refs/heads/lean-modules-published";
const REPORT_REF: &str = "refs/heads/lean-modules-published-report";
const INVALID_MARKERS: &str = "invalid publication marker refs";
const INVALID_MARKER: &str = "expected one lowercase 40-hex publication marker";

#[cfg(verus_keep_ghost)]
verus! {
spec fn full_id(b:Seq<u8>)->bool{
    b.len()==40 && forall|i:int|0<=i<40 ==> (48<=#[trigger] b[i]<=57 || 97<=b[i]<=102)
}
spec fn mark(m:Option<String>)->Option<Seq<char>> {
    match m {None=>None,Some(s)=>Some(s@)}
}
spec fn mark_result<E>(r:Result<Option<String>,E>)->Result<Option<Seq<char>>,E>{
    match r{Ok(m)=>Ok(mark(m)),Err(e)=>Err(e)}
}
spec fn markers<T:Reference>(rows:Seq<T>,expected:Seq<char>,seen:Option<Seq<char>>)->Result<Option<Seq<char>>,T::Error>
    decreases rows.len()
{
    if rows.len()==0 {Ok(seen)}
    else {match T::string(&rows[0],"ref"@){
        Err(e)=>Err(e),
        Ok(name)=>if name@!=expected {markers(rows.drop_first(),expected,seen)}
            else {match T::sha(&rows[0]){
                Err(e)=>Err(e),
                Ok(sha)=>if seen is Some || !full_id(sha.spec_bytes()){Err(T::problem(INVALID_MARKER@))}
                    else {markers(rows.drop_first(),expected,Some(sha@))}
            }}
    }}
}
spec fn marker_api(report:bool)->&'static str{if report{REPORT_API}else{MARKER_API}}
spec fn marker_reply<T:Reference>(reply:Result<T,T::Error>,report:bool)->Result<Option<Seq<char>>,T::Error>{
    match reply{
        Err(e)=>Err(e),
        Ok(v)=>match T::array(v){
            None=>Err(T::problem(INVALID_MARKERS@)),
            Some(rows)=>markers(rows,if report{REPORT_REF@}else{MARKER_REF@},None),
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    ensures mark_result(r)==markers(rows@,expected@,None)
))]
fn marker_rows<T: Reference>(rows: &[T], expected: &str) -> Result<Option<String>, T::Error> {
    let mut marker = None;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(rows@.skip(0),rows@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),markers(rows@.skip(i as int),expected@,mark(marker))==markers(rows@,expected@,None),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            vstd::assert_seqs_equal!(rows@.skip(i as int).drop_first(),rows@.skip(i+1));
        }
        let row = &rows[i];
        if row.text("ref")? == expected {
            let sha = row.target()?;
            if marker.is_some() || !crate::publication_policy::commit_id(sha.as_bytes()) {
                return Err(T::failure(INVALID_MARKER));
            }
            marker = Some(sha.to_owned());
        }
        i += 1;
    }
    Ok(marker)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires fetch.requires((marker_api(report),)),
    ensures exists|reply| #[trigger] fetch.ensures((marker_api(report),),reply)
        && mark_result(r)==marker_reply(reply,report),
))]
fn marker_source<T: Reference, F: FnOnce(&str) -> Result<T, T::Error>>(
    report: bool,
    fetch: F,
) -> Result<Option<String>, T::Error> {
    let endpoint = if report { REPORT_API } else { MARKER_API };
    let refs = fetch(endpoint)?;
    let expected = if report { REPORT_REF } else { MARKER_REF };
    let Some(rows) = refs.rows() else {
        return Err(T::failure(INVALID_MARKERS));
    };
    marker_rows(rows, expected)
}

type Catalog<T> = std::collections::BTreeMap<String, T>;
type Tags<T> = Catalog<Option<T>>;
const TAGS_API: &str = "git/matching-refs/tags/lean-modules-?per_page=100";
const TAG_PREFIX: &str = "refs/tags/lean-modules-";
const INVALID_REFS: &str = "invalid publication refs";
const MISSING_OBJECT: &str = "missing tag object";

#[cfg(verus_keep_ghost)]
verus! {
trait Tag:Reference {
fn strip<'a>(name:&'a str,prefix:&str)->(r:Option<&'a str>) ensures match r{None=> !prefixed(name@,prefix@),Some(s)=>prefixed(name@,prefix@)&&s@==name@.skip(prefix@.len() as int)};
fn before_suffix<'a>(name:&'a str,suffix:&str)->(r:Option<&'a str>) ensures
    match r{
        None=>!suffixed(name@,suffix@),
        Some(s)=>suffixed(name@,suffix@)&&s@==name@.take((name@.len()-suffix@.len()) as int),
    };
fn object(&self)->(r:Option<Self>) ensures r==self.tag_object();
fn take(row:&mut Self)->(r:Self) ensures r==*old(row);
fn empty<V>()->(r:Catalog<V>) ensures Self::entries(&r)==Map::empty();
fn insert<V>(rows:&mut Catalog<V>,name:String,value:V)->(r:Option<V>) ensures r==lookup(Self::entries(old(rows)),name@),Self::entries(final(rows))==Self::entries(old(rows)).insert(name@,value);
spec fn tag_object(&self)->Option<Self>;
spec fn entries<V>(rows:&Catalog<V>)->Map<Seq<char>,V>;
}
}
#[cfg(not(verus_keep_ghost))]
trait Tag: Reference {
    fn strip<'a>(name: &'a str, prefix: &str) -> Option<&'a str>;
    fn before_suffix<'a>(name: &'a str, suffix: &str) -> Option<&'a str>;
    fn object(&self) -> Option<Self>;
    fn take(row: &mut Self) -> Self;
    fn empty<V>() -> Catalog<V>;
    fn insert<V>(rows: &mut Catalog<V>, name: String, value: V) -> Option<V>;
}

#[cfg(verus_keep_ghost)]
verus! {
type Names<T>=Map<Seq<char>,Option<T>>;
spec fn prefixed(s:Seq<char>,p:Seq<char>)->bool{
    p.len()<=s.len() && s.take(p.len() as int)==p
}
spec fn lookup<V>(m:Map<Seq<char>,V>,k:Seq<char>)->Option<V>{
    if m.contains_key(k){Some(m[k])}else{None}
}
spec fn suffixed(s:Seq<char>,end:Seq<char>)->bool{
    end.len()<=s.len() && s.skip((s.len()-end.len()) as int)==end
}
spec fn tag_key(name:Seq<char>,suffix:Seq<char>)->Option<Seq<char>>{
    if !prefixed(name,TAG_PREFIX@){None}
    else{
        let rest=name.skip(TAG_PREFIX@.len() as int);
        if !suffixed(rest,suffix){None}
        else{
            let key=rest.take((rest.len()-suffix.len()) as int);
            if full_id(vstd::utf8::encode_utf8(key)){Some(key)}else{None}
        }
    }
}
spec fn tag_rows<T:Tag>(xs:Seq<T>,seen:Names<T>,suffix:Seq<char>)->Result<Names<T>,T::Error>
    decreases xs.len()
{
    if xs.len()==0{Ok(seen)}else{
        match T::string(&xs[0],"ref"@){
            Err(e)=>Err(e),
            Ok(name)=>{
                if let Some(key)=tag_key(name@,suffix){
                    match xs[0].tag_object(){
                        None=>Err(T::problem(MISSING_OBJECT@)),
                        Some(obj)=>tag_rows(xs.drop_first(),seen.insert(key,Some(obj)),suffix),
                    }
                }else{tag_rows(xs.drop_first(),seen,suffix)}
            }
        }
    }
}
spec fn tag_pages<T:Tag>(pages:Seq<T>,seen:Names<T>,suffix:Seq<char>)->Result<Names<T>,T::Error>
    decreases pages.len()
{
    if pages.len()==0{Ok(seen)}else{match T::array(pages[0]){
        None=>Err(T::problem(INVALID_REFS@)),
        Some(page)=>match tag_rows(page,seen,suffix){
            Err(e)=>Err(e),
            Ok(next)=>tag_pages(pages.drop_first(),next,suffix),
        }
    }}
}
spec fn tagged<T:Tag>(out:Result<Tags<T>,T::Error>)->Result<Names<T>,T::Error>{
    match out{Ok(v)=>Ok(T::entries(&v)),Err(e)=>Err(e)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    tagged(r)==tag_rows(rows@,T::entries(&seen),suffix@),
))]
fn collect_tags<T: Tag>(rows: &[T], seen: Tags<T>, suffix: &str) -> Result<Tags<T>, T::Error> {
    let mut tags = seen;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(rows@.skip(0)==rows@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),
            tag_rows(rows@.skip(i as int),T::entries(&tags),suffix@)==tag_rows(rows@,T::entries(&seen),suffix@),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            assert(rows@.skip(i as int).drop_first()==rows@.skip(i+1));
        }
        let row = &rows[i];
        let name = row.text("ref")?;
        let source = match T::strip(name, TAG_PREFIX) {
            Some(rest) => T::before_suffix(rest, suffix),
            None => None,
        };
        if let Some(source) = source {
            if crate::publication_policy::commit_id(source.as_bytes()) {
                let Some(object) = row.object() else {
                    return Err(T::failure(MISSING_OBJECT));
                };
                T::insert(&mut tags, source.to_owned(), Some(object));
            }
        }
        i += 1;
    }
    Ok(tags)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires fetch.requires((TAGS_API,)),
    ensures exists|reply| #[trigger] fetch.ensures((TAGS_API,),reply) &&
        tagged(r)==match reply{Err(e)=>Err(e),Ok(v)=>tag_pages(v@,Map::empty(),suffix@)},
))]
fn publication_refs<T: Tag, F: FnOnce(&str) -> Result<Vec<T>, T::Error>>(
    fetch: F,
    suffix: &str,
) -> Result<Tags<T>, T::Error> {
    let mut tags = T::empty();
    let fetched = fetch(TAGS_API)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(fetched@.skip(0)==fetched@);}
    let mut pages = fetched;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=pages.len(),fetch.ensures((TAGS_API,),Ok(fetched)),
            tag_pages(pages@.skip(i as int),T::entries(&tags),suffix@)==tag_pages(fetched@,Map::empty(),suffix@),
        decreases pages.len()-i,
    ))]
    while i < pages.len() {
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<T>> = verus_exec_expr!(Ghost(pages@.skip(i as int)));
        let page = T::take(&mut pages[i]);
        #[cfg(verus_keep_ghost)]
        proof! {assert(prior@.drop_first()==pages@.skip(i+1));}
        let Some(rows) = page.rows() else {
            return Err(T::failure(INVALID_REFS));
        };
        tags = collect_tags(rows, tags, suffix)?;
        i += 1;
    }
    Ok(tags)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Release:Tag {
fn raw(&self,key:&str)->(r:&[u8]) ensures r@==self.data(key@);
fn flag(&self,key:&str)->(r:Option<bool>) ensures r==self.boolean(key@);
fn assets(self)->(r:Option<Vec<Self>>) ensures self.listing()==match r{None=>None,Some(v)=>Some(v@)};
fn path(tag:&str)->(r:String) ensures r@=="releases/tags/"@+tag@;
fn wrong(tag:&str)->(r:Self::Error) ensures r==Self::mismatch(tag@);
fn unexpected(tag:&str)->(r:Self::Error) ensures r==Self::invalid(tag@);
fn duplicate(tag:&str)->(r:Self::Error) ensures r==Self::repeated(tag@);
spec fn data(&self,key:Seq<char>)->Seq<u8>;
spec fn boolean(&self,key:Seq<char>)->Option<bool>;
spec fn listing(&self)->Option<Seq<Self>>;
spec fn mismatch(tag:Seq<char>)->Self::Error;
spec fn invalid(tag:Seq<char>)->Self::Error;
spec fn repeated(tag:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Release: Tag {
    fn raw(&self, key: &str) -> &[u8];
    fn flag(&self, key: &str) -> Option<bool>;
    fn assets(self) -> Option<Vec<Self>>;
    fn path(tag: &str) -> String;
    fn wrong(tag: &str) -> Self::Error;
    fn unexpected(tag: &str) -> Self::Error;
    fn duplicate(tag: &str) -> Self::Error;
}

const BAD_ASSETS: &str = "invalid Release assets";
#[cfg(verus_keep_ghost)]
verus! {
type Assets<T>=Map<Seq<char>,T>;
spec fn listed<T:Release>(rows:Seq<T>,table:Assets<T>,tag:Seq<char>)->Result<Assets<T>,T::Error>
    decreases rows.len()
{
    if rows.len()==0{Ok(table)}else{
        match T::string(&rows[0],"name"@){
            Err(e)=>Err(e),
            Ok(k)=>if table.contains_key(k@){Err(T::repeated(tag))}
                else{listed(rows.drop_first(),table.insert(k@,rows[0]),tag)}
        }
    }
}
spec fn contents<T:Release>(r:Result<Catalog<T>,T::Error>)->Result<Assets<T>,T::Error>{
    match r{Ok(table)=>Ok(T::entries(&table)),Err(e)=>Err(e)}
}
spec fn release_reply<T:Release>(r:Result<Option<T>,T::Error>,tag:&str)->Result<Assets<T>,T::Error>{
    match r{
        Err(e)=>Err(e),Ok(None)=>Ok(Map::empty()),Ok(Some(v))=>{
            let draft=v.boolean("draft"@);
            let pre=v.boolean("prerelease"@);
            if v.data("tag_name"@)!=tag.spec_bytes(){Err(T::invalid(tag@))}
            else if draft==Some(true) || (draft==Some(false) && pre==Some(true)){Ok(Map::empty())}
            else if draft!=Some(false) || pre!=Some(false){Err(T::invalid(tag@))}
            else{match v.listing(){
                None=>Err(T::problem(BAD_ASSETS@)),Some(xs)=>listed(xs,Map::empty(),tag@)
            }}
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    contents(r)==listed(rows@,Map::empty(),tag@),
))]
fn index_release<T: Release>(rows: Vec<T>, tag: &str) -> Result<Catalog<T>, T::Error> {
    #[cfg(verus_keep_ghost)]
    proof! {assert(rows@.skip(0)==rows@);}
    let mut items = rows;
    let mut assets = T::empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),
            listed(items@.skip(i as int),T::entries(&assets),tag@)==listed(rows@,Map::empty(),tag@),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        let name = items[i].text("name")?.to_owned();
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<T>> = verus_exec_expr!(Ghost(items@.skip(i as int)));
        let item = T::take(&mut items[i]);
        #[cfg(verus_keep_ghost)]
        proof! {assert(prior@.drop_first()==items@.skip(i+1));}
        if T::insert(&mut assets, name, item).is_some() {
            return Err(T::duplicate(tag));
        }
        i += 1;
    }
    Ok(assets)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires forall|path:&str| #[trigger] fetch.requires((path,)),
    ensures if object.data("type"@)!="commit".spec_bytes() || object.data("sha"@)!=source.spec_bytes(){
        r==Err(T::mismatch(tag@))
    }else{exists|path:&str,reply| #[trigger] fetch.ensures((path,),reply)
        && path@=="releases/tags/"@+tag@ && contents(r)==release_reply(reply,tag)},
))]
fn exact_release<T: Release, F: FnOnce(&str) -> Result<Option<T>, T::Error>>(
    tag: &str,
    source: &str,
    object: &T,
    fetch: F,
) -> Result<Catalog<T>, T::Error> {
    if !direct_tag(object.raw("type"), object.raw("sha"), source.as_bytes()) {
        return Err(T::wrong(tag));
    }
    let Some(release) = fetch(T::path(tag).as_str())? else {
        return Ok(T::empty());
    };
    match release_state(
        release.raw("tag_name"),
        tag.as_bytes(),
        release.flag("draft"),
        release.flag("prerelease"),
    ) {
        Admission::Reject => return Err(T::unexpected(tag)),
        Admission::Skip => return Ok(T::empty()),
        Admission::Accept => {}
    }
    let Some(rows) = release.assets() else {
        return Err(T::failure(BAD_ASSETS));
    };
    index_release(rows, tag)
}

const CANDIDATE: &str = "candidate-index.json";
const RECEIPT: &str = "published.json";
#[cfg(verus_keep_ghost)]
verus! {
trait Promotion:Release {
fn upload<'a>(m:&'a Catalog<Self>,name:&str)->(r:Result<Option<&'a Self>,Self::Error>) ensures r==Self::metadata(m,name@);
fn evidence(&self,tag:&str)->(r:Result<Vec<u8>,Self::Error>) ensures r==self.serialized(tag@);
fn matches(&self,data:&[u8])->(r:bool) ensures r==self.verified(data@);
fn different(tag:&str)->(r:Self::Error) ensures r==Self::unbound(tag@);
spec fn metadata(m:&Catalog<Self>,name:Seq<char>)->Result<Option<&Self>,Self::Error>;
spec fn serialized(&self,tag:Seq<char>)->Result<Vec<u8>,Self::Error>;
spec fn verified(&self,data:Seq<u8>)->bool;
spec fn unbound(tag:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Promotion: Release {
    fn upload<'a>(m: &'a Catalog<Self>, name: &str) -> Result<Option<&'a Self>, Self::Error>;
    fn evidence(&self, tag: &str) -> Result<Vec<u8>, Self::Error>;
    fn matches(&self, data: &[u8]) -> bool;
    fn different(tag: &str) -> Self::Error;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn promotion<'a,T:Promotion>(tag:Seq<char>,source:&str,assets:&'a Catalog<T>,marker:Option<&str>,report:bool,name:Seq<char>)->Result<Option<&'a T>,T::Error>{
    match T::metadata(assets,name){
        Err(e)=>Err(e),
        Ok(None)=>match T::metadata(assets,CANDIDATE@){Err(e)=>Err(e),_=>Ok(None)},
        Ok(Some(index))=>{
            let label=if report{"verified-report-index".spec_bytes()}else{"verified-compiler-index".spec_bytes()};
            let required=!(marker matches Some(id) && id.spec_bytes()==source.spec_bytes()) && index.data("label"@)!=label;
            if !required && !report{Ok(Some(index))}
            else{match T::metadata(assets,RECEIPT@){
                Err(e)=>Err(e),
                Ok(None)=>if required{Ok(None)}else{Ok(Some(index))},
                Ok(Some(receipt))=>match index.serialized(tag){
                    Err(e)=>Err(e),
                    Ok(b)=>if receipt.verified(b@){Ok(Some(index))}else{Err(T::unbound(tag))},
                },
            }}
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    r==promotion(tag@,source,assets,marker,report,name@),
))]
fn admitted_index<'a, T: Promotion>(
    tag: &str,
    source: &str,
    assets: &'a Catalog<T>,
    marker: Option<&str>,
    report: bool,
    name: &str,
) -> Result<Option<&'a T>, T::Error> {
    let Some(index) = T::upload(assets, name)? else {
        T::upload(assets, CANDIDATE)?;
        return Ok(None);
    };
    let mark = match marker {
        Some(s) => Some(s.as_bytes()),
        None => None,
    };
    let required = needs_receipt(mark, source.as_bytes(), index.raw("label"), report);
    // A supplied report receipt is binding even for a labeled index.
    if check_receipt(report, required) {
        let valid = if let Some(receipt) = T::upload(assets, RECEIPT)? {
            let evidence = index.evidence(tag)?;
            Some(receipt.matches(evidence.as_slice()))
        } else {
            None
        };
        match receipt_status(required, valid) {
            Admission::Reject => return Err(T::different(tag)),
            Admission::Skip => return Ok(None),
            Admission::Accept => (),
        }
    }
    Ok(Some(index))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires forall|row:&T| #[trigger] read.requires((row,)),
    ensures match promotion(tag@,source,assets,marker,report,name@){
        Err(e)=>r==Err(e),
        Ok(None)=>r==Ok(None),
        Ok(Some(index))=>match r{
            Err(e)=>read.ensures((index,),Err(e)),
            Ok(Some(v))=>read.ensures((index,),Ok(v)),
            Ok(None)=>false,
        },
    }
))]
fn promoted_index<T: Promotion, F: FnOnce(&T) -> Result<T, T::Error>>(
    tag: &str,
    source: &str,
    assets: &Catalog<T>,
    marker: Option<&str>,
    report: bool,
    name: &str,
    read: F,
) -> Result<Option<T>, T::Error> {
    let Some(index) = admitted_index(tag, source, assets, marker, report, name)? else {
        return Ok(None);
    };
    Ok(Some(read(index)?))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Slot:Tag {
fn count(tags:&Tags<Self>)->(r:usize) ensures r==Self::entries(tags).dom().len();
fn consume(tags:&mut Tags<Self>,source:&String)->(r:Option<Option<Self>>) ensures r==lookup(Self::entries(old(tags)),source@),Self::entries(final(tags))==consumed(Self::entries(old(tags)),source@);

}
}
#[cfg(not(verus_keep_ghost))]
trait Slot: Tag {
    fn count(tags: &Tags<Self>) -> usize;
    fn consume(tags: &mut Tags<Self>, source: &String) -> Option<Option<Self>>;
}

const CONSUMED: &str = "compiler tag already read in this listing";

// Reading a tag consumes its slot even if the subsequent Release read fails.
// A listing is replaced as a whole when the resume walk starts.
struct Listing<T> {
    tags: Tags<T>,
    remaining: usize,
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn consumed<T>(m:Names<T>,k:Seq<char>)->Names<T>{
    if m.contains_key(k){m.insert(k,None)}else{m}
}
spec fn unread<T>(m:Names<T>)->Set<Seq<char>>{m.dom().filter(|k| m[k] is Some)}
spec fn counted<T:Slot>(b:Listing<T>)->bool{
    let m=T::entries(&b.tags);
    unread(m).len()<=b.remaining<=m.dom().len()
}
spec fn claimed<T:Slot>(m:Names<T>,k:Seq<char>)->Result<Option<T>,T::Error>{
    match lookup(m,k){
        None=>Ok(None),Some(None)=>Err(T::problem(CONSUMED@)),Some(Some(v))=>Ok(Some(v)),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
        r.tags==tags,r.remaining==T::entries(&tags).dom().len(),counted(r),
    ))]
fn listing<T: Slot>(tags: Tags<T>) -> Listing<T> {
    let remaining = T::count(&tags);
    #[cfg(verus_keep_ghost)]
    proof! {
        let m=T::entries(&tags);
        assert(unread(m).subset_of(m.dom()));
        vstd::set_lib::lemma_len_subset(unread(m),m.dom());
    }
    Listing { tags, remaining }
}
impl<T: Slot> Listing<T> {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>
        requires counted(*old(self)),
        ensures counted(*final(self)),{
            let m=T::entries(&old(self).tags);
            &&& r==claimed(m,source@)
            &&& T::entries(&final(self).tags)==consumed(m,source@)
            &&& final(self).remaining as int==old(self).remaining as int-if unread(m).contains(source@){1int}else{0int}
        },
    ))]
    fn claim(&mut self, source: &String) -> Result<Option<T>, T::Error> {
        let slot = T::consume(&mut self.tags, source);
        #[cfg(verus_keep_ghost)]
        proof! {
            let m=T::entries(&old(self).tags);
            let changed=T::entries(&self.tags);
            vstd::assert_sets_equal!(changed.dom(),m.dom());
            vstd::assert_sets_equal!(unread(changed),unread(m).remove(source@));
            if !unread(m).contains(source@){
                vstd::assert_sets_equal!(unread(m),unread(m).remove(source@));
            }
        }
        let Some(item) = slot else {
            return Ok(None);
        };
        let Some(object) = item else {
            return Err(T::failure(CONSUMED));
        };
        self.remaining -= 1;
        Ok(Some(object))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Scan:Sized {
type Error;
type Row:Slot<Error=Self::Error>;
fn marker(&mut self,report:bool)->(r:Result<Option<String>,Self::Error>) ensures (*final(self),r)==old(self).boundary(report);
fn tags(&mut self)->(r:Result<Tags<Self::Row>,Self::Error>) ensures (*final(self),r)==old(self).refs();
fn history(&mut self,tip:&str,marker:Option<&str>)->(r:Result<Vec<String>,Self::Error>) ensures (*final(self),r)==old(self).first_parents(tip@,label(marker));
fn skip(rows:Vec<String>,n:usize)->(r:Vec<String>) ensures r@==if n>=rows.len(){Seq::empty()}else{rows@.skip(n as int)};
fn retain(rows:&mut Vec<String>,tags:&Tags<Self::Row>) ensures final(rows)@==old(rows)@.filter(|s:String|Self::Row::entries(tags).contains_key(s@));
spec fn boundary(self,report:bool)->(Self,Result<Option<String>,Self::Error>);
spec fn refs(self)->(Self,Result<Tags<Self::Row>,Self::Error>);
spec fn first_parents(self,tip:Seq<char>,marker:Option<Seq<char>>)->(Self,Result<Vec<String>,Self::Error>);
}
}
#[cfg(not(verus_keep_ghost))]
trait Scan: Sized {
    type Error;
    type Row: Slot<Error = Self::Error>;
    fn marker(&mut self, report: bool) -> Result<Option<String>, Self::Error>;
    fn tags(&mut self) -> Result<Tags<Self::Row>, Self::Error>;
    fn history(&mut self, tip: &str, marker: Option<&str>) -> Result<Vec<String>, Self::Error>;
    fn skip(rows: Vec<String>, n: usize) -> Vec<String>;
    fn retain(rows: &mut Vec<String>, tags: &Tags<Self::Row>);
}

const BAD_TIP: &str = "invalid protected {branch} tip";
struct Opening<T> {
    marker: Option<String>,
    current: Listing<T>,
    recent: Vec<String>,
}
#[cfg(verus_keep_ghost)]
verus! {
type HistoryResult<S>=Result<Seq<String>,<S as Scan>::Error>;
type Initial<S>=Result<(Option<String>,Tags<<S as Scan>::Row>,Seq<String>),<S as Scan>::Error>;
spec fn label(m:Option<&str>)->Option<Seq<char>>{match m{None=>None,Some(id)=>Some(id@)}}
spec fn history_result<E>(r:Result<Vec<String>,E>)->Result<Seq<String>,E>{
    match r{Err(e)=>Err(e),Ok(rows)=>Ok(rows@)}
}
spec fn first_scan<S:Scan>(s:S,tip:&str)->(S,Initial<S>){
    if !full_id(tip.spec_bytes()){(s,Err(S::Row::problem(BAD_TIP@)))}
    else{
        let (s,m)=s.boundary(false);
        match m{Err(e)=>(s,Err(e)),Ok(marker)=>{
            let (s,t)=s.refs();
            match t{Err(e)=>(s,Err(e)),Ok(tags)=>{
                if S::Row::entries(&tags).dom().len()==0{(s,Ok((marker,tags,Seq::empty())))}
                else{
                    let (s,h)=s.first_parents(tip@,mark(marker));
                    (s,match h{Err(e)=>Err(e),
                        Ok(rows)=>Ok((marker,tags,match marker{Some(id)=>rows@.push(id),None=>rows@}))})
                }
            }}
        }}
    }
}
spec fn before_marker<S:Scan>(s:S,marker:Option<&str>,left:usize)->(S,HistoryResult<S>){
    match marker{
        Some(id) if left>0=>{
            let (s,h)=s.first_parents(id@,None);
            (s,match h{Err(e)=>Err(e),Ok(v)=>Ok(if v.len()<=1{Seq::empty()}else{v@.skip(1)})})
        },
        _=>(s,Ok(Seq::empty()))
    }
}
spec fn refreshed<S:Scan>(s:S,current:Listing<S::Row>,tip:Seq<char>,published:Option<Seq<char>>)
    ->(S,Listing<S::Row>,HistoryResult<S>){
    let (s,t)=s.refs();
    match t{Err(e)=>(s,current,Err(e)),Ok(tags)=>{
        let m=S::Row::entries(&tags);
        if m.dom().len()==0{(s,current,Ok(Seq::empty()))}else{
            let (s,h)=s.first_parents(tip,published);
            match h{Err(e)=>(s,current,Err(e)),Ok(v)=>(
                s,Listing{tags,remaining:m.dom().len() as usize},
                Ok(v@.filter(|id:String|m.contains_key(id@)))
            )}
        }
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    label(r)==mark(*m),
))]
fn borrowed(m: &Option<String>) -> Option<&str> {
    match m {
        None => None,
        Some(id) => Some(id.as_str()),
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    first_scan(*old(s),tip)==(*final(s),match r{Err(e)=>Err(e),Ok(x)=>Ok((x.marker,x.current.tags,x.recent@))}),
    r matches Ok(x) ==> counted(x.current) && x.current.remaining==S::Row::entries(&x.current.tags).dom().len(),
))]
fn opening<S: Scan>(s: &mut S, tip: &str) -> Result<Opening<S::Row>, S::Error> {
    if !crate::publication_policy::commit_id(tip.as_bytes()) {
        return Err(S::Row::failure(BAD_TIP));
    }
    let marker = s.marker(false)?;
    let current = listing(s.tags()?);
    let mut recent = Vec::new();
    if current.remaining != 0 {
        recent = s.history(tip, borrowed(&marker))?;
        if let Some(id) = &marker {
            recent.push(id.clone());
        }
    }
    Ok(Opening {
        marker,
        current,
        recent,
    })
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    before_marker(*old(s),marker,left)==(*final(s),history_result(r)),
))]
fn older<S: Scan>(s: &mut S, marker: Option<&str>, left: usize) -> Result<Vec<String>, S::Error> {
    if let Some(boundary) = marker {
        if left != 0 {
            return Ok(S::skip(s.history(boundary, None)?, 1));
        }
    }
    Ok(Vec::new())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires counted(*old(current)),
    ensures counted(*final(current)),
        refreshed(*old(s),*old(current),tip@,mark(*published))==(*final(s),*final(current),history_result(r)),
))]
fn refresh<S: Scan>(
    s: &mut S,
    current: &mut Listing<S::Row>,
    tip: &str,
    published: &Option<String>,
) -> Result<Vec<String>, S::Error> {
    let tags = s.tags()?;
    if S::Row::count(&tags) == 0 {
        return Ok(Vec::new());
    }
    let mut rows = s.history(tip, borrowed(published))?;
    S::retain(&mut rows, &tags);
    *current = listing(tags);
    Ok(rows)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Inspect:Scan {
fn workspace(&self)->(name:Option<&str>) ensures label(name)==self.scope();
spec fn scope(&self)->Option<Seq<char>>;
fn release(&mut self,tag:&str,source:&str,object:&Self::Row)->(r:Result<Catalog<Self::Row>,Self::Error>) ensures (*final(self),r)==old(self).exact(tag@,source@,*object);
fn promoted(&mut self,tag:&str,source:&str,assets:&Catalog<Self::Row>,marker:Option<&str>,report:bool)->(r:Result<Option<Self::Row>,Self::Error>) ensures (*final(self),r)==old(self).index(tag@,source@,*assets,label(marker),report);
fn decode(row:Self::Row)->(r:Document) ensures r==Self::decoded(row);
fn pending(&mut self,assets:&Catalog<Self::Row>)->(r:Result<Snapshot,Self::Error>) ensures (*final(self),r)==old(self).plan(*assets);
spec fn exact(self,tag:Seq<char>,source:Seq<char>,object:Self::Row)->(Self,Result<Catalog<Self::Row>,Self::Error>);
spec fn index(self,tag:Seq<char>,source:Seq<char>,assets:Catalog<Self::Row>,marker:Option<Seq<char>>,report:bool)->(Self,Result<Option<Self::Row>,Self::Error>);
spec fn decoded(row:Self::Row)->Document;
spec fn plan(self,assets:Catalog<Self::Row>)->(Self,Result<Snapshot,Self::Error>);
}
}
#[cfg(not(verus_keep_ghost))]
trait Inspect: Scan {
    fn workspace(&self) -> Option<&str>;
    fn release(
        &mut self,
        tag: &str,
        source: &str,
        object: &Self::Row,
    ) -> Result<Catalog<Self::Row>, Self::Error>;
    fn promoted(
        &mut self,
        tag: &str,
        source: &str,
        assets: &Catalog<Self::Row>,
        marker: Option<&str>,
        report: bool,
    ) -> Result<Option<Self::Row>, Self::Error>;
    fn decode(row: Self::Row) -> Document;
    fn pending(&mut self, assets: &Catalog<Self::Row>) -> Result<Snapshot, Self::Error>;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn inspected<S:Inspect>(s:S,source:Seq<char>,publishing:bool,m:Option<Seq<char>>,object:S::Row)
    ->(S,Result<Snapshot,S::Error>){
    let tag=crate::publication_policy::workspace_version(source,s.scope());
    let (s,r)=s.exact(tag,source,object);
    match r{
        Err(e)=>(s,Err(e)),
        Ok(assets)=>{
            let (s,r)=s.index(tag,source,assets,if publishing{m}else{None},false);
            match r{
                Err(e)=>(s,Err(e)),
                Ok(Some(v))=>(s,Ok(Some((Role::Published,S::decoded(v))))),
                Ok(None)=>if publishing{(s,Ok(None))}else{s.plan(assets)}
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires counted(*old(current)),
    ensures counted(*final(current)),{
        let m=S::Row::entries(&old(current).tags);
        let k=q.source@;
        &&& S::Row::entries(&final(current).tags)==consumed(m,k)
        &&& final(current).remaining as int==old(current).remaining as int-if unread(m).contains(k){1int}else{0int}
        &&& (*final(s),r)==match claimed(m,k){
            Err(e)=>(*old(s),Err(e)),
            Ok(None)=>(*old(s),Ok(None)),
            Ok(Some(v))=>inspected(*old(s),k,q.publishing,label(marker),v),
        }
    },
))]
fn observe<S: Inspect>(
    s: &mut S,
    current: &mut Listing<S::Row>,
    marker: Option<&str>,
    q: Query,
) -> Result<Snapshot, S::Error> {
    let Query { source, publishing } = q;
    let Some(object) = current.claim(source)? else {
        return Ok(None);
    };
    let tag = crate::publication_policy::compiler_version(source.as_str(), s.workspace());
    let assets = s.release(tag.as_str(), source.as_str(), &object)?;
    let mark = if publishing { marker } else { None };
    if let Some(doc) = s.promoted(tag.as_str(), source.as_str(), &assets, mark, false)? {
        Ok(Some((Role::Published, S::decode(doc))))
    } else if publishing {
        Ok(None)
    } else {
        s.pending(&assets)
    }
}

const LAYOUT: &str = "publication-layout.json";
const BAD_PREFERENCE: &str = "COMPILER_RESUME_SOURCE must be a lowercase full commit SHA";
#[cfg(verus_keep_ghost)]
verus! {
trait Picker:Inspect {
type Cursor;
fn hold(table:Listing<Self::Row>)->(r:Self::Cursor) ensures r==Self::held(table);
fn earlier(&self,c:&Self::Cursor,m:Option<&str>)->(r:Result<Vec<String>,Self::Error>) ensures self.older_result(*c,label(m),r);
fn renew(&self,c:&Self::Cursor,tip:&str,boundary:&Option<String>)->(r:Result<Vec<String>,Self::Error>) ensures self.refresh_result(*c,tip@,*boundary,r);
fn sample(&self,c:&Self::Cursor,m:Option<&str>,q:Query)->(r:Result<Snapshot,Self::Error>) ensures self.observation(*c,label(m),q,r);
fn index_error(tag:&str)->(r:Self::Error) ensures r==Self::bad_index(tag@);
fn plan_error(tag:&str,name:&str)->(r:Self::Error) ensures r==Self::bad_plan(tag@,name@);
spec fn held(table:Listing<Self::Row>)->Self::Cursor;
spec fn older_result(&self,c:Self::Cursor,m:Option<Seq<char>>,r:Result<Vec<String>,Self::Error>)->bool;
spec fn refresh_result(&self,c:Self::Cursor,tip:Seq<char>,boundary:Option<String>,r:Result<Vec<String>,Self::Error>)->bool;
spec fn observation(&self,c:Self::Cursor,m:Option<Seq<char>>,q:Query,r:Result<Snapshot,Self::Error>)->bool;
spec fn bad_index(tag:Seq<char>)->Self::Error;
spec fn bad_plan(tag:Seq<char>,name:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Picker: Inspect {
    type Cursor;
    fn hold(table: Listing<Self::Row>) -> Self::Cursor;
    fn earlier(&self, c: &Self::Cursor, m: Option<&str>) -> Result<Vec<String>, Self::Error>;
    fn renew(
        &self,
        c: &Self::Cursor,
        tip: &str,
        boundary: &Option<String>,
    ) -> Result<Vec<String>, Self::Error>;
    fn sample(&self, c: &Self::Cursor, m: Option<&str>, q: Query) -> Result<Snapshot, Self::Error>;
    fn index_error(tag: &str) -> Self::Error;
    fn plan_error(tag: &str, name: &str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures {
    let tag=crate::publication_policy::workspace_version(source@,s.scope());
    r==match role{
        Role::Published=>S::bad_index(tag),
        Role::Candidate=>S::bad_plan(tag,CANDIDATE@),
        Role::Layout=>S::bad_plan(tag,LAYOUT@),
        Role::Plan=>S::bad_plan(tag,crate::publication_policy::PLAN_ASSET@),
        Role::PendingIndex=>S::bad_plan(tag,index@),
    }
},))]
fn mismatch<S: Picker>(s: &S, source: &String, role: &Role, index: &str) -> S::Error {
    let tag = crate::publication_policy::compiler_version(source.as_str(), s.workspace());
    let name = match role {
        Role::Published => return S::index_error(tag.as_str()),
        Role::Candidate => CANDIDATE,
        Role::Layout => LAYOUT,
        Role::Plan => crate::publication_policy::PLAN_ASSET,
        Role::PendingIndex => index,
    };
    S::plan_error(tag.as_str(), name)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    first_scan(*old(s),tip).0==*final(s),
    first_scan(*old(s),tip).1 matches Err(e) ==> r==Err(e),
    r is Ok ==> full_id(tip.spec_bytes()) && (preferred matches Some(id) ==> id.spec_bytes().len()>0 ==> full_id(id.spec_bytes())),
    r matches Ok((Some(marker),selected)) ==> wire(marker)==tip.spec_bytes() ==> selected@==tip@,
))]
fn select<S: Picker>(
    s: &mut S,
    tip: &str,
    preferred: Option<&str>,
    index: &str,
) -> Result<(Option<String>, String), S::Error> {
    let Opening {
        marker,
        current,
        recent,
    } = opening(s, tip)?;
    // All callbacks share the same listing until a successful refresh.
    let refs = S::hold(current);
    let reader = &*s;
    choose(
        tip,
        preferred,
        &recent,
        || reader.earlier(&refs, borrowed(&marker)),
        |published| reader.renew(&refs, tip, published),
        |q| reader.sample(&refs, borrowed(&marker), q),
        |source, role| mismatch(reader, source, role, index),
        || S::Row::failure(BAD_PREFERENCE),
        reader.workspace(),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_pin::runtime::{PinResult, Reads};
    use crate::module_promotion::runtime::field;
    use crate::sparse_manifest::runtime::decode;
    use crate::{INDEX_ASSET, PLAN_ASSET};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;

    type Rows = BTreeMap<String, Value>;

    impl super::Reference for Value {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 8b9989854d8a714b35811872a933c9078198b4629c07208e38aef329e4b28873 Borrow the JSON array as a slice, retaining a non-array as None.
        fn rows(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary 501ed2e15ac548c01284734decdcc723aced19472bb62f6c49c2705040666b72 Forward the existing required JSON string lookup and its diagnostic.
        fn text(&self, key: &str) -> Result<&str, Self::Error> {
            field(self, key)
        }
        // verus-boundary 7d357cda702282956ede5db9af0acd7a0b9bec2a7b4d4ee58e8801f179dfc10b Project the required object.sha string with the original field error.
        fn target(&self) -> Result<&str, Self::Error> {
            field(&self["object"], "sha")
        }
        // verus-boundary 093d73f51ff01e6f0893ce4d747af45cf2b6f336b6aa78776deb39812a800202 Render the static diagnostic with the branch fixed by the build.
        fn failure(reason: &'static str) -> Self::Error {
            reason.replace("{branch}", crate::publication_policy::BRANCH).into()
        }
    }

    // verus-boundary 9daf1e915c751dd7569fb91c72fd24960826e3b134e21bb1c12db2d35974cfc2 Bind the marker read to the original GitHub API with its endpoint supplied by marker_source.
    pub(crate) fn marker_source(reads: &impl Reads, report: bool) -> PinResult<Option<String>> {
        super::marker_source(report, |path| reads.api(path))
    }

    use super::Catalog;
    impl super::Tag for Value {
        // verus-boundary ce2e80669cc75e4b22d79e2d1abed31a588e048a63fc8cf6d61e8fc1ee556968 Borrow the native str::strip_prefix result with the supplied prefix.
        fn strip<'a>(name: &'a str, prefix: &str) -> Option<&'a str> {
            name.strip_prefix(prefix)
        }
        // verus-boundary bf79eb1fa303dacad6ff258e58f4d7caff8e88b95570ed485938658923dfb3b7 Borrow native UTF-8 text before the supplied suffix when it is present.
        fn before_suffix<'a>(name: &'a str, suffix: &str) -> Option<&'a str> {
            name.strip_suffix(suffix)
        }
        // verus-boundary 7875834eab3169273d001b52bbc09272aa1749bb3261d0e7751a2868e7409074 Clone the object field when present, including explicit JSON null.
        fn object(&self) -> Option<Self> {
            self.get("object").cloned()
        }
        // verus-boundary 4929d631e359bad9307ca2f114e7cac30c098b85009a75e2f803eb826bb4fe80 Move the JSON value out of the consumed vector slot.
        fn take(row: &mut Self) -> Self {
            row.take()
        }
        // verus-boundary 48bfd5e676b68dffc0b39f1fb8da82debab7646adc7193c29e8de78546b6fa29 Construct an empty native map.
        fn empty<V>() -> Catalog<V> {
            BTreeMap::new()
        }
        // verus-boundary f15b5bd3d747d34491721bfec16c0fe624d806e43f0662e44ca7ec3c75501881 Insert the owned value into the native map and return the previous entry.
        fn insert<V>(rows: &mut Catalog<V>, name: String, value: V) -> Option<V> {
            rows.insert(name, value)
        }
    }
    // verus-boundary 497a30c609485442e4659972a3cfc1e25172d3a11165373138cc3bd0702ca6b9 Bind publication_refs to GitHub's paginated reader with the configured exact workspace suffix.
    pub(crate) fn publication_refs(
        reads: &impl Reads,
        workspace: Option<&str>,
    ) -> PinResult<BTreeMap<String, Option<Value>>> {
        let scope = workspace.map_or_else(String::new, |name| format!("-workspace-{name}"));
        super::publication_refs(|path| reads.pages(path), &scope)
    }

    // verus-boundary 6f9c13294269659ea059c7c9238c6cd9ea4b58f979a04286b7ea8a47d36c6e0c Project a serde_json string as UTF-8 bytes and supply an empty slice for non-string values.
    fn bytes(value: &Value) -> &[u8] {
        value.as_str().unwrap_or_default().as_bytes()
    }

    impl super::Release for Value {
        // verus-boundary f98691e38f2bd1b03bb2e9869e56a8e46276eba0e5baba9cf86254ad75027a81 Read the original byte projection of a JSON field.
        fn raw(&self, key: &str) -> &[u8] {
            bytes(&self[key])
        }
        // verus-boundary 05c89fb9ccc549299e8d0eaac4dc52a5313ad1252511038b86dcb0b275a6a9cf Observe a JSON boolean without coercion.
        fn flag(&self, key: &str) -> Option<bool> {
            self[key].as_bool()
        }
        // verus-boundary 71b4794f2b0fa876a41be0b55c5f453e18c0b29824fe2eddd70bf63bf0f77d9d Take the array out of the decoded assets field, preserving non-array absence.
        fn assets(mut self) -> Option<Vec<Self>> {
            match self["assets"].take() {
                Value::Array(rows) => Some(rows),
                _ => None,
            }
        }
        // verus-boundary 9350c195b0a5e97e386f305f093c1422213807971f0a27a83d550c80c1d707f1 Format the GitHub release endpoint from the exact tag.
        fn path(tag: &str) -> String {
            format!("releases/tags/{tag}")
        }
        // verus-boundary 1ffbdc5f8dd1823e48502c965ac75e46e7ebd2932483cf5386ceb242cec0c3ba Format the tag source mismatch.
        fn wrong(tag: &str) -> Self::Error {
            format!("Release tag {tag} differs from its protected source").into()
        }
        // verus-boundary ee232deb22e03795b8337e309f26a7f301e068eb2751437ec66489d77fb041ac Format the malformed release diagnostic.
        fn unexpected(tag: &str) -> Self::Error {
            format!("unexpected Release for {tag}").into()
        }
        // verus-boundary 7b010b14f96061e4554436de7bdbef123a7db6e982628e2bf9d39a60a8e0dfa5 Format the duplicate asset diagnostic.
        fn duplicate(tag: &str) -> Self::Error {
            format!("duplicate Release asset name for {tag}").into()
        }
    }
    // verus-boundary 12fe27703b876446f4cfb4a66662798d6c7a995343f8cb4e927ca4bd95d1734a Bind exact_release to the original optional Release request.
    pub(crate) fn exact_release(
        reads: &impl Reads,
        tag: &str,
        source: &str,
        object: &Value,
    ) -> PinResult<Rows> {
        super::exact_release(tag, source, object, |path| reads.optional(path))
    }

    // verus-boundary 24c4314eeedffdf91ed8cc926347d08ded8ff3c35b30dee63db4b35d14045ca8 Look up the exact key in the Release map and project serde fields for asset_metadata, retaining absence in the row argument.
    pub(crate) fn uploaded<'a>(assets: &'a Rows, name: &str) -> PinResult<Option<&'a Value>> {
        let row = assets.get(name);
        let fields = row.unwrap_or(&Value::Null);
        asset_metadata(
            name,
            row,
            bytes(&fields["state"]),
            fields["size"].as_u64(),
            bytes(&fields["digest"]),
            || format!("invalid Release metadata for {name}").into(),
        )
    }

    // verus-boundary 88c9632d5645b2bcb2827803372d6f244b9bbb3a1cf020625dbebb0298d1bf7e Format the sha2 digest and supply the JSON length and digest along with actual observations to matches_bytes.
    fn authentic(row: &Value, data: &[u8]) -> bool {
        let digest = format!("sha256:{:x}", Sha256::digest(data));
        matches_bytes(
            row["size"].as_u64().unwrap_or_default(),
            data.len() as u64,
            bytes(&row["digest"]),
            digest.as_bytes(),
        )
    }

    // verus-boundary 5b7c076ddbae658417be0c43f821937c35f1f55c2cc0bcad8a61f926c8de09b2 Supply GitHub transport, SHA-256, strict JSON decoding and formatted diagnostics to the verified read_asset.
    pub(crate) fn read_asset(reads: &impl Reads, row: &Value) -> PinResult<Value> {
        super::read_asset(
            row["id"].as_u64().unwrap_or_default(),
            row["size"].as_u64().unwrap_or_default(),
            bytes(&row["digest"]),
            |id| reads.asset(id),
            |data| {
                field(row, "name")?;
                Ok(format!("sha256:{:x}", Sha256::digest(data)))
            },
            |data| {
                let value = decode(data)?;
                let object = value.is_object();
                Ok((value, object))
            },
            |error| {
                let name = row["name"].as_str().unwrap_or_default();
                match error {
                    AssetError::Id => "expected a positive GitHub ID".into(),
                    AssetError::Identity => {
                        format!("Release asset {name} differs from its digest or size").into()
                    }
                    AssetError::NotObject => format!("expected an object in Release asset {name}").into(),
                }
            },
        )
    }

    // verus-boundary 7111e9da0df740d01928dbe05fa6d46ca76f99c7076d5fbeda4891f0ba20d150 Decode the four publication fields from serde_json, keeping an absent kind distinct from an invalid value.
    fn document(mut value: Value) -> Document {
        // verus-boundary ba26037c5baaa1acd4d70bce6c4ff8959828e2df1de6e091b08494186a7cc918 Take ownership of a JSON string as UTF-8 bytes and encode other value types as empty.
        fn take(field: &mut Value) -> Vec<u8> {
            match field.take() {
                Value::String(s) => s.into_bytes(),
                _ => Vec::new(),
            }
        }
        Document {
            kind: value.get_mut("kind").map(take),
            version: take(&mut value["version"]),
            source: take(&mut value["source"]),
            schema: take(&mut value["schema"]),
        }
    }

    impl super::Promotion for Value {
        // verus-boundary c86729744eb326be717571ee389e67183126ed5c73efe8e147860710773ac6e5 Forward exact-key lookup and the existing upload metadata validation.
        fn upload<'a>(m: &'a Catalog<Self>, name: &str) -> Result<Option<&'a Self>, Self::Error> {
            uploaded(m, name)
        }
        // verus-boundary e7b75932774f8f39fe4f9e6c36c3bb448c4db31d7ff2479e6cf04b4a283a68a2 Encode the original digest and version fields with serde_json, preserving encoding errors.
        fn evidence(&self, tag: &str) -> Result<Vec<u8>, Self::Error> {
            Ok(serde_json::to_vec(
                &json!({"index_digest": self["digest"], "version": tag}),
            )?)
        }
        // verus-boundary 895c920b8c8d48bf17ab718155fc4d9ef05152f508260927c8baaf6198810b06 Use the existing length and SHA-256 check on the receipt evidence bytes.
        fn matches(&self, data: &[u8]) -> bool {
            authentic(self, data)
        }
        // verus-boundary 08c08e42f0badcc23cfd3900ae6165671229c51cf496f21910ae6cd7c1982ae2 Format the original promotion mismatch diagnostic.
        fn different(tag: &str) -> Self::Error {
            format!("promotion differs from its index for {tag}").into()
        }
    }
    // verus-boundary ee964ce909eabba2845745f5f808848cdaf44c221e9b5cca652b09ffa636b6bf Supply INDEX_ASSET and bind the selected row to read_asset with the original reader.
    pub(crate) fn promoted_index(
        reads: &impl Reads,
        tag: &str,
        source: &str,
        assets: &Rows,
        marker: Option<&str>,
        report: bool,
    ) -> PinResult<Option<Value>> {
        super::promoted_index(tag, source, assets, marker, report, INDEX_ASSET, |index| {
            read_asset(reads, index)
        })
    }

    // verus-boundary ab901e660c7865018bf5e5f45a43fe3ab0cff3724dc21dbfe47aeb01ef516abb Project the four catalog slots and bind the single selected document download to read_pending.
    fn pending_plan(reads: &impl Reads, assets: &Rows) -> PinResult<Option<(Role, Document)>> {
        // Only inspect the in-memory listing here. Fetch one body after selection.
        let rows = Pending {
            candidate: uploaded(assets, CANDIDATE).transpose(),
            layout: uploaded(assets, LAYOUT).transpose(),
            plan: uploaded(assets, PLAN_ASSET).transpose(),
            index: uploaded(assets, INDEX_ASSET).transpose(),
        };
        read_pending(first_pending(rows), |row| Ok(document(read_asset(reads, row)?)))
    }

    impl super::Slot for Value {
        // verus-boundary 7664dc048af0873c12bedccdaf78808e76cb7600321c1f8386aa290e26e8c76a Read the native map length.
        fn count(tags: &super::Tags<Self>) -> usize {
            tags.len()
        }
        // verus-boundary 40905f1cc68ab54d253812183e8a04551c70b2ec2987da318a31fcabde519c40 Take the value from an existing slot without deleting the key.
        fn consume(tags: &mut super::Tags<Self>, source: &String) -> Option<Option<Self>> {
            tags.get_mut(source).map(Option::take)
        }
    }

    struct Reader<'a, R>(&'a R, Option<&'a str>);
    impl<R: Reads> super::Scan for Reader<'_, R> {
        type Error = Box<dyn std::error::Error>;
        type Row = Value;
        // verus-boundary 5a0a5995b9c2d4e6e19d8245c173364263518bc56e50be91cd9cdcc6398316b5 Read legacy markers only for their original root and report lanes.
        fn marker(&mut self, report: bool) -> Result<Option<String>, Self::Error> {
            if !report && self.1.is_some() {
                return Ok(None);
            }
            marker_source(self.0, report)
        }
        // verus-boundary 49f0c2975405ea1160f3e8d4cdef4d57c978737988c424f299d6b88e57c39306 Forward the original transport and selected workspace to the paginated tag reader.
        fn tags(&mut self) -> Result<super::Tags<Self::Row>, Self::Error> {
            publication_refs(self.0, self.1)
        }
        // verus-boundary 784dd3055d5e951cfbedccd4226d5284ac1e0458ce1cd6b208256aa52849116d Read the original first-parent history at the supplied bounds.
        fn history(&mut self, tip: &str, marker: Option<&str>) -> Result<Vec<String>, Self::Error> {
            self.0.history(tip, marker)
        }
        // verus-boundary bf76f32365f396d015a471d086b0c1c0f6ce384796e474d7891828e3a1045619 Consume the native iterator after skipping the specified prefix.
        fn skip(rows: Vec<String>, n: usize) -> Vec<String> {
            rows.into_iter().skip(n).collect()
        }
        // verus-boundary c195f462f6819f5e1665e2b5227bc15765cf65d11d63113d7c3309f3e865292c Use native in-place retention for exact map key membership, preserving history order.
        fn retain(rows: &mut Vec<String>, tags: &super::Tags<Self::Row>) {
            rows.retain(|s| tags.contains_key(s));
        }
    }

    impl<R: Reads> super::Inspect for Reader<'_, R> {
        // verus-boundary 43eba8c59c57286884bfde859c2ee9fbfe9224d9c296e1726f26dea3c603038d Project the borrowed workspace scope from the publication reader.
        fn workspace(&self) -> Option<&str> {
            self.1
        }
        // verus-boundary 3108be08bc17300fbcda50487afeeef206873de9c0acefd5dd8c4b1a97f48628 Forward the object and source to the verified exact release reader.
        fn release(
            &mut self,
            tag: &str,
            source: &str,
            object: &Self::Row,
        ) -> Result<Catalog<Self::Row>, Self::Error> {
            exact_release(self.0, tag, source, object)
        }
        // verus-boundary 8c4601bf7279e2e795213feb89e8900eba743e96290041a3bceade46a684cebf Bind the supplied marker and mode to promoted_index.
        fn promoted(
            &mut self,
            tag: &str,
            source: &str,
            assets: &Catalog<Self::Row>,
            marker: Option<&str>,
            report: bool,
        ) -> Result<Option<Self::Row>, Self::Error> {
            promoted_index(self.0, tag, source, assets, marker, report)
        }
        // verus-boundary 2ac32a8f2c6c750f471f3357a8227c844c41c1f54d26f301a26d7f0e0cc7322e Project the chosen JSON fields with the original document adapter.
        fn decode(row: Self::Row) -> Document {
            document(row)
        }
        // verus-boundary fd785dafebd6a94bcec0cc656d40e58ecb339eb625fcc195c1140b180c3cb9ca Supply this Release inventory to the original pending document reader.
        fn pending(&mut self, assets: &Catalog<Self::Row>) -> Result<Snapshot, Self::Error> {
            pending_plan(self.0, assets)
        }
    }

    impl<R: Reads> super::Picker for Reader<'_, R> {
        type Cursor = std::cell::RefCell<Listing<Value>>;
        // verus-boundary 767b92bc9d4a727b74409354cc34d622d11a4007e2469d08dde8b979759bf267 Bind a single shared RefCell to the active tag listing.
        fn hold(table: Listing<Self::Row>) -> Self::Cursor {
            std::cell::RefCell::new(table)
        }
        // verus-boundary 19d297c34a1653c4fcffb2ddacb1c8147cf5ebcf979d96fee87dfa5e8d6212d4 Supply the current remaining count to older without consuming a tag.
        fn earlier(&self, c: &Self::Cursor, m: Option<&str>) -> Result<Vec<String>, Self::Error> {
            older(&mut Reader(self.0, self.1), m, c.borrow().remaining)
        }
        // verus-boundary 0845f9ab483e291e326b06974048ac60a2961b548133209e76445af0b292dbe8 Lend the same listing to refresh for the selected publication boundary.
        fn renew(
            &self,
            c: &Self::Cursor,
            tip: &str,
            boundary: &Option<String>,
        ) -> Result<Vec<String>, Self::Error> {
            refresh(&mut Reader(self.0, self.1), &mut *c.borrow_mut(), tip, boundary)
        }
        // verus-boundary f800727665e6419803f29c2755f7a50dcbbd788d4164a3f8648ade2aed4b307b Lend the current tag listing to observe for one query.
        fn sample(
            &self,
            c: &Self::Cursor,
            m: Option<&str>,
            q: Query,
        ) -> Result<Snapshot, Self::Error> {
            observe(&mut Reader(self.0, self.1), &mut *c.borrow_mut(), m, q)
        }
        // verus-boundary ab74d7e60d2584120251688314078f17c62f706b185fab3963abeed68ce2d0db Render the index binding failure for the exact compiler tag.
        fn index_error(tag: &str) -> Self::Error {
            format!("compiler index differs from its source for {tag}").into()
        }
        // verus-boundary 3f68d3b261af04cd506158fdd389cbf518a0f228ef2e14dc65e7ede8651befe4 Render the selected document binding failure including its asset name.
        fn plan_error(tag: &str, name: &str) -> Self::Error {
            format!("compiler plan {tag}/{name} differs from its source").into()
        }
    }
    // verus-boundary 5ea7d013a93ab428517498f3929e6c5ceab8ddc22998f3c9578d636b5e7155fd Bind the original Reads implementation and index asset name to verified select.
    pub(crate) fn select(
        reads: &impl Reads,
        tip: &str,
        preferred: Option<&str>,
        workspace: Option<&str>,
    ) -> PinResult<(Option<String>, String)> {
        super::select(&mut Reader(reads, workspace), tip, preferred, INDEX_ASSET)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::{cell::RefCell, collections::VecDeque, path::Path};

        const TIP: &str = "dddddddddddddddddddddddddddddddddddddddd";
        const NEW: &str = "cccccccccccccccccccccccccccccccccccccccc";
        const OLD: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        const BASE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

        enum Read {
            Marker(Value),
            Tags(Vec<Value>),
            History(&'static str, Option<&'static str>, Vec<&'static str>),
            Release(&'static str, Option<Value>),
            Asset(u64, Vec<u8>),
        }
        use Read::*;

        struct Mock(RefCell<VecDeque<Read>>);

        impl Mock {
            fn next(&self) -> Read {
                self.0.borrow_mut().pop_front().expect("unexpected read")
            }
        }

        impl Reads for Mock {
            fn api(&self, endpoint: &str) -> PinResult<Value> {
                assert_eq!(endpoint, "git/matching-refs/heads/lean-modules-published");
                let Marker(rows) = self.next() else {
                    panic!("unexpected marker lookup")
                };
                Ok(rows)
            }

            fn optional(&self, endpoint: &str) -> PinResult<Option<Value>> {
                let Release(sha, value) = self.next() else {
                    panic!("unexpected {endpoint}")
                };
                assert_eq!(endpoint, format!("releases/tags/lean-modules-{sha}"));
                Ok(value)
            }

            fn pages(&self, endpoint: &str) -> PinResult<Vec<Value>> {
                assert_eq!(
                    endpoint,
                    "git/matching-refs/tags/lean-modules-?per_page=100"
                );
                let Tags(pages) = self.next() else {
                    panic!("unexpected tag lookup")
                };
                Ok(pages)
            }

            fn history(&self, tip: &str, marker: Option<&str>) -> PinResult<Vec<String>> {
                let History(head, end, rows) = self.next() else {
                    panic!("unexpected history")
                };
                assert_eq!((tip, marker), (head, end));
                Ok(rows.into_iter().map(str::to_owned).collect())
            }

            fn asset(&self, id: u64) -> PinResult<Vec<u8>> {
                let Asset(expected, data) = self.next() else {
                    panic!("unexpected asset {id}")
                };
                assert_eq!(id, expected);
                Ok(data)
            }

            fn download(&self, _: &str, _: &str, _: &Path) -> PinResult<()> {
                panic!("selection must not download a run artifact")
            }
        }

        fn run(calls: Vec<Read>, preferred: Option<&str>) -> PinResult<(Option<String>, String)> {
            let mock = Mock(RefCell::new(calls.into()));
            let result = select(&mock, TIP, preferred, None);
            assert!(mock.0.borrow().is_empty(), "missing reads: {result:?}");
            result
        }

        fn marker(sha: &str) -> Read {
            Marker(json!([{"ref":"refs/heads/lean-modules-published","object":{"sha":sha}}]))
        }

        fn tag(sha: &str) -> Value {
            json!({"ref":format!("refs/tags/lean-modules-{sha}"), "object":{"type":"commit","sha":sha}})
        }

        fn release(sha: &'static str, assets: Value) -> Read {
            Release(
                sha,
                Some(json!({"tag_name":format!("lean-modules-{sha}"),
                "draft":false, "prerelease":false, "assets":assets})),
            )
        }

        fn row(name: &str, id: u64, data: &[u8]) -> Value {
            json!({"name":name,"id":id,"state":"uploaded","size":data.len(),
                "digest":format!("sha256:{:x}", Sha256::digest(data))})
        }

        fn plan(sha: &str) -> Value {
            json!({"version":format!("lean-modules-{sha}"), "source":sha,
                "kind":"compiler","schema":"lean-module-shards-v1"})
        }

        #[test]
        fn only_v2_plan_accepts_large_release_metadata() {
            let old = 134_217_728u64;
            let max = 1_073_741_824u64;
            for name in [
                PLAN_ASSET,
                "compiler-plan-v1.json",
                INDEX_ASSET,
                CANDIDATE,
                LAYOUT,
                RECEIPT,
                "compiler-plan-v2.json.bak",
                "compiler-units-abc.json",
            ] {
                for size in [0, 1, old, old + 1, max, max + 1, u64::MAX] {
                    let mut asset = row(name, 7, b"{}");
                    asset["size"] = json!(size);
                    let rows = Rows::from([(name.to_owned(), asset)]);
                    assert_eq!(
                        matches!(uploaded(&rows, name), Ok(Some(_))),
                        size > 0 && (size <= old || (name == "compiler-plan-v2.json" && size <= max)),
                        "{name} at {size}"
                    );
                }
            }
            let mut large = row(PLAN_ASSET, 7, b"{}");
            large["size"] = json!(max);
            let rows = Rows::from([(PLAN_ASSET.to_owned(), large.clone())]);
            let reads = Mock(RefCell::new([Asset(7, b"{}".to_vec())].into()));
            let Err(err) = pending_plan(&reads, &rows) else {
                panic!("accepted truncated plan")
            };
            assert!(err.to_string().contains("digest or size"));
            assert!(reads.0.borrow().is_empty());
            large["digest"] = json!("sha256:bad");
            let rows = Rows::from([(PLAN_ASSET.to_owned(), large)]);
            assert!(uploaded(&rows, PLAN_ASSET).is_err());
            let mut oversized = row(PLAN_ASSET, 7, b"{}");
            oversized["size"] = json!(max + 1);
            let rows = Rows::from([(PLAN_ASSET.to_owned(), oversized)]);
            let Err(err) = pending_plan(&reads, &rows) else {
                panic!("oversized plan must not be treated as missing")
            };
            assert!(err.to_string().contains("invalid Release metadata"));
        }

        #[test]
        fn invalid_selected_plan_does_not_fall_through_to_an_index() {
            let data = plan(OLD).to_string().into_bytes();
            let index = row(INDEX_ASSET, 8, &data);
            let mut invalid = row(PLAN_ASSET, 7, &data);
            invalid["size"] = json!(1_073_741_825u64);
            let reads = Mock(RefCell::new([Asset(8, data)].into()));
            let mut rows = Rows::from([
                (PLAN_ASSET.to_owned(), invalid),
                (INDEX_ASSET.to_owned(), index),
            ]);
            let Err(error) = pending_plan(&reads, &rows) else {
                panic!("selected plan rejected without trying the pending index")
            };
            assert_eq!(error.to_string(), "invalid Release metadata for compiler-plan-v2.json");
            assert_eq!(reads.0.borrow().len(), 1);
            rows.insert(PLAN_ASSET.to_owned(), json!({"state":"starter","size":0}));
            assert!(matches!(pending_plan(&reads, &rows), Ok(Some((Role::PendingIndex, _)))));
            assert!(reads.0.borrow().is_empty());

            let zero = row(PLAN_ASSET, 0, b"{}");
            assert_eq!(read_asset(&reads, &zero).unwrap_err().to_string(), "expected a positive GitHub ID");
            let reads = Mock(RefCell::new([Asset(7, b"[]".to_vec())].into()));
            let array = row(PLAN_ASSET, 7, b"[]");
            assert_eq!(
                read_asset(&reads, &array).unwrap_err().to_string(),
                "expected an object in Release asset compiler-plan-v2.json"
            );
            assert!(reads.0.borrow().is_empty());
        }

        #[test]
        fn a_valid_plan_cannot_mask_a_conflicting_layout() {
            let valid_plan = plan(OLD).to_string();
            for source in [NEW, OLD] {
                let layout = plan(source).to_string().into_bytes();
                let calls = vec![
                    Marker(json!([])),
                    Tags(vec![json!([])]),
                    Tags(vec![json!([tag(OLD)])]),
                    History(TIP, None, vec![TIP, OLD]),
                    release(
                        OLD,
                        json!([
                            row("compiler-plan-v2.json", 1, valid_plan.as_bytes()),
                            row("publication-layout.json", 2, &layout),
                        ]),
                    ),
                    Asset(2, layout),
                ];
                let result = run(calls, None);
                if source == NEW {
                    assert!(
                        result
                            .unwrap_err()
                            .to_string()
                            .contains("publication-layout.json")
                    );
                } else {
                    assert_eq!(result.unwrap(), (None, OLD.into()));
                }
            }
        }

        #[test]
        fn older_receipt_supplies_the_boundary_for_a_fresh_resume_walk() {
            let mut combined = plan(BASE);
            combined.as_object_mut().unwrap().remove("kind");
            let data = combined.to_string().into_bytes();
            let index = row("index.json", 1, &data);
            let evidence = format!(
                "{{\"index_digest\":{},\"version\":\"lean-modules-{BASE}\"}}",
                index["digest"]
            );
            let receipt = row("published.json", 2, evidence.as_bytes());
            let layout = format!("{{\"version\":\"lean-modules-{OLD}\",\"kind\":\"compiler\"}}");
            let calls = vec![
                marker(OLD),
                Tags(vec![json!([tag(NEW)]), json!([tag(OLD), tag(BASE)])]),
                History(TIP, Some(OLD), vec![TIP, NEW]),
                Release(NEW, None),
                release(
                    OLD,
                    json!([{"name":"index.json","state":"starter","size":0}]),
                ),
                History(OLD, None, vec![OLD, BASE]),
                release(BASE, json!([index, receipt])),
                Asset(1, data),
                Tags(vec![json!([tag(NEW), tag(OLD), tag(BASE)])]),
                History(TIP, Some(BASE), vec![TIP, NEW, OLD]),
                release(
                    OLD,
                    json!([row("publication-layout.json", 3, layout.as_bytes())]),
                ),
                Asset(3, layout.into_bytes()),
            ];
            assert_eq!(
                run(calls, Some("")).unwrap(),
                (Some(BASE.into()), OLD.into())
            );
        }

        #[test]
        fn rechecks_preferred_release_and_resumes_oldest_after_promotion() {
            let data = plan(NEW).to_string().into_bytes();
            let mut index = row("index.json", 1, &data);
            let old = plan(OLD).to_string().into_bytes();
            let mut calls = vec![
                Marker(json!([{"ref":"refs/heads/lean-modules-published-report"}])),
                Tags(vec![json!([tag(NEW)])]),
                History(TIP, None, vec![TIP, NEW, OLD]),
                release(NEW, json!([index])),
                Tags(vec![json!([tag(TIP), tag(NEW), tag(OLD)])]),
                History(TIP, None, vec![TIP, NEW, OLD]),
            ];
            index["label"] = json!("verified-compiler-index");
            calls.extend([
                release(NEW, json!([index,{"name":"published.json"}])),
                Asset(1, data),
                release(
                    OLD,
                    json!([row("candidate-index.json",2,&old),{"name":"publication-layout.json"}]),
                ),
                Asset(2, old),
            ]);
            assert_eq!(run(calls, Some(NEW)).unwrap(), (None, OLD.into()));
        }

        #[test]
        fn marker_requires_an_authentic_index_and_does_not_bypass_preference_validation() {
            for preferred in [None, Some("INVALID")] {
                let data = plan(TIP).to_string().into_bytes();
                let calls = vec![
                    marker(TIP),
                    Tags(vec![json!([tag(TIP), tag(OLD)])]),
                    History(TIP, Some(TIP), vec![]),
                    release(TIP, json!([row("index.json", 1, &data)])),
                    Asset(1, data),
                ];
                let result = run(calls, preferred);
                if preferred.is_none() {
                    assert_eq!(result.unwrap(), (Some(TIP.into()), TIP.into()));
                } else {
                    assert!(
                        result
                            .unwrap_err()
                            .to_string()
                            .contains("COMPILER_RESUME_SOURCE")
                    );
                }
            }
        }

        #[test]
        fn only_an_eligible_preference_precedes_the_oldest_pending_plan() {
            for preferred in [NEW, BASE, TIP] {
                let mut calls = vec![
                    Marker(json!([])),
                    Tags(vec![
                        json!([{"ref":format!("refs/tags/lean-modules-{TIP}-report")}]),
                    ]),
                    Tags(vec![json!([tag(OLD), tag(NEW), tag(BASE)])]),
                    History(TIP, None, vec![TIP, NEW, OLD]),
                ];
                let source = if preferred == NEW { NEW } else { OLD };
                let name = if source == NEW {
                    "index.json"
                } else {
                    "compiler-plan-v2.json"
                };
                let data = plan(source).to_string().into_bytes();
                calls.extend([
                    release(source, json!([row(name, 1, &data)])),
                    Asset(1, data),
                ]);
                assert_eq!(run(calls, Some(preferred)).unwrap(), (None, source.into()));
            }
        }

        #[test]
        fn ignores_incomplete_legacy_index_and_previews_then_falls_back_to_tip() {
            let calls = vec![
                Marker(json!([])),
                Tags(vec![json!([])]),
                Tags(vec![json!([tag(TIP), tag(NEW), tag(OLD), tag(BASE)])]),
                History(TIP, None, vec![TIP, NEW, OLD, BASE]),
                release(BASE, json!([row("index.json", 1, b"{}")])),
                Asset(1, b"{}".to_vec()),
                Release(
                    OLD,
                    Some(json!({"tag_name":format!("lean-modules-{OLD}"),
                    "draft":true, "prerelease":false})),
                ),
                Release(
                    NEW,
                    Some(json!({"tag_name":format!("lean-modules-{NEW}"),
                    "draft":false, "prerelease":true})),
                ),
                Release(TIP, None),
            ];
            assert_eq!(run(calls, None).unwrap(), (None, TIP.into()));
        }

        #[test]
        fn refuses_wrong_tag_duplicate_assets_and_unbound_receipts_before_download() {
            let mut wrong = tag(OLD);
            wrong["object"]["sha"] = json!(NEW);
            let calls = vec![
                Marker(json!([])),
                Tags(vec![json!([wrong])]),
                History(TIP, None, vec![TIP, OLD]),
            ];
            assert!(
                run(calls, None)
                    .unwrap_err()
                    .to_string()
                    .contains("protected source")
            );
            let index = row("index.json", 1, b"{}");
            let expected = format!(
                "{{\"index_digest\":{},\"version\":\"lean-modules-{TIP}\"}}",
                index["digest"]
            );
            let mut wrong_size = row("published.json", 2, expected.as_bytes());
            let mut wrong_digest = wrong_size.clone();
            wrong_size["size"] = json!(expected.len() + 1);
            wrong_digest["digest"] = json!(format!("sha256:{}", "a".repeat(64)));
            for (assets, error) in [
                (json!([index, index]), "duplicate"),
                (json!([index, wrong_digest]), "promotion"),
                (json!([index, wrong_size]), "promotion"),
                (
                    json!([{"name":"candidate-index.json","state":"starter","size":1}]),
                    "metadata",
                ),
            ] {
                let calls = vec![
                    Marker(json!([])),
                    Tags(vec![json!([tag(TIP)])]),
                    History(TIP, None, vec![TIP]),
                    release(TIP, assets),
                ];
                assert!(run(calls, None).unwrap_err().to_string().contains(error));
            }
        }

        #[test]
        fn verifies_original_bytes_and_source_before_resuming() {
            let mut null_kind = plan(OLD);
            null_kind["kind"] = Value::Null;
            let mut wrong_source = plan(OLD);
            wrong_source["source"] = json!(NEW);
            for (body, error) in [
                (wrong_source.to_string(), "source"),
                (null_kind.to_string(), "source"),
                (r#"{"unused":{"x":1,"x":1}}"#.to_owned(), "duplicate"),
                (plan(OLD).to_string(), "digest"),
            ] {
                let mut data = body.into_bytes();
                let asset = row("index.json", 1, &data);
                if error == "digest" {
                    data[0] ^= 1;
                }
                let calls = vec![
                    Marker(json!([])),
                    Tags(vec![json!([])]),
                    Tags(vec![json!([tag(OLD)])]),
                    History(TIP, None, vec![TIP, OLD]),
                    release(OLD, json!([asset])),
                    Asset(1, data),
                ];
                assert!(run(calls, None).unwrap_err().to_string().contains(error));
            }
        }

        #[test]
        fn requires_one_exact_marker_and_reads_sha_before_duplicate_check() {
            let name = "refs/heads/lean-modules-published";
            let valid = json!({"ref":name,"object":{"sha":TIP}});
            for (input, message) in [
                (json!({}), "invalid publication marker refs"),
                (json!([valid, {}]), "invalid ref"),
                (json!([valid,{"ref":name}]), "invalid sha"),
                (
                    json!([valid, valid]),
                    "expected one lowercase 40-hex publication marker",
                ),
                (
                    json!([{"ref":name,"object":{"sha":TIP.to_uppercase()}}]),
                    "expected one lowercase 40-hex publication marker",
                ),
                (
                    json!([{"ref":name,"object":{"sha":"a"}},{}]),
                    "expected one lowercase 40-hex publication marker",
                ),
            ] {
                let mock = Mock(RefCell::new([Marker(input)].into()));
                assert_eq!(
                    marker_source(&mock, false).unwrap_err().to_string(),
                    message
                );
                assert!(mock.0.borrow().is_empty());
            }
        }

        #[test]
        fn report_marker_uses_its_own_exact_ref_and_forwards_api_errors() {
            let input = json!([{"ref":"refs/heads/lean-modules-published"},{"ref":"refs/heads/lean-modules-published-report-copy"},{"ref":"refs/heads/lean-modules-published-report","object":{"sha":BASE}}]);
            let chosen = crate::pin_selection::marker_source(true, |path| {
                assert_eq!(
                    path,
                    "git/matching-refs/heads/lean-modules-published-report"
                );
                Ok(input.clone())
            })
            .unwrap();
            assert_eq!(chosen.as_deref(), Some(BASE));
            let failure = crate::pin_selection::marker_source::<Value, _>(false, |_| {
                Err("marker unavailable".into())
            });
            assert_eq!(failure.unwrap_err().to_string(), "marker unavailable");
            let mock = Mock(RefCell::new(
                [Marker(
                    json!([{"ref":"refs/heads/lean-modules-published-report"}]),
                )]
                .into(),
            ));
            assert_eq!(marker_source(&mock, false).unwrap(), None);
        }

        #[test]
        fn tags_filter_full_lowercase_ids_and_replace_objects_across_pages() {
            let mut overwrite = tag(TIP);
            overwrite["object"] = Value::Null;
            let pages = vec![
                json!([
                    {"ref":"refs/tags/lean-modules-"},
                    {"ref":format!("refs/heads/lean-modules-{TIP}")},
                    {"ref":format!("refs/tags/lean-modules-{}",TIP.to_uppercase())},
                    {"ref":format!("refs/tags/lean-modules-{TIP}0")},
                    tag(NEW),tag(TIP)
                ]),
                json!([]),
                json!([overwrite]),
            ];
            let mock = Mock(RefCell::new([Tags(pages)].into()));
            let got = publication_refs(&mock, None).unwrap();
            assert_eq!(
                got,
                BTreeMap::from([
                    (NEW.to_owned(), Some(tag(NEW)["object"].clone())),
                    (TIP.to_owned(), Some(Value::Null))
                ])
            );
            assert!(mock.0.borrow().is_empty());
        }
        #[test]
        fn tag_listing_stops_at_the_first_bad_page_ref_or_matching_object() {
            for (pages, message) in [
                (
                    vec![json!([tag(TIP)]), json!({}), json!([{}])],
                    "invalid publication refs",
                ),
                (
                    vec![json!([tag(TIP),{"ref":null}]), Value::Null],
                    "invalid ref",
                ),
                (
                    vec![
                        json!([tag(TIP)]),
                        json!([{"ref":format!("refs/tags/lean-modules-{TIP}")},{}]),
                    ],
                    "missing tag object",
                ),
            ] {
                let mock = Mock(RefCell::new([Tags(pages)].into()));
                assert_eq!(publication_refs(&mock, None).unwrap_err().to_string(), message);
                assert!(mock.0.borrow().is_empty());
            }
            let error = crate::pin_selection::publication_refs::<Value, _>(|_| {
                Err("page read failed".into())
            }, "")
            .unwrap_err();
            assert_eq!(error.to_string(), "page read failed");
        }

        #[test]
        fn release_checks_direct_tag_before_fetch_and_flags_before_assets() {
            let name = format!("lean-modules-{TIP}");
            let none = Mock(RefCell::new(VecDeque::new()));
            for object in [
                json!({"type":"tag","sha":TIP}),
                json!({"type":"commit","sha":OLD}),
                Value::Null,
            ] {
                assert_eq!(
                    exact_release(&none, &name, TIP, &object)
                        .unwrap_err()
                        .to_string(),
                    format!("Release tag {name} differs from its protected source")
                );
            }
            let object = &tag(TIP)["object"];
            for (value, expected) in [
                (None, None),
                (Some(json!({"tag_name":name,"draft":true})), None),
                (
                    Some(json!({"tag_name":name,"draft":false,"prerelease":true,"assets":null})),
                    None,
                ),
                (
                    Some(json!({"tag_name":"wrong","draft":true})),
                    Some(format!("unexpected Release for {name}")),
                ),
                (
                    Some(json!({"tag_name":name,"prerelease":true})),
                    Some(format!("unexpected Release for {name}")),
                ),
                (
                    Some(json!({"tag_name":name,"draft":false,"prerelease":"false"})),
                    Some(format!("unexpected Release for {name}")),
                ),
                (
                    Some(json!({"tag_name":name,"draft":false,"prerelease":false,"assets":{}})),
                    Some("invalid Release assets".to_owned()),
                ),
            ] {
                let reads = Mock(RefCell::new([Release(TIP, value)].into()));
                let got = exact_release(&reads, &name, TIP, object);
                match expected {
                    Some(message) => assert_eq!(got.unwrap_err().to_string(), message),
                    None => assert!(got.unwrap().is_empty()),
                }
                assert!(reads.0.borrow().is_empty());
            }
            assert_eq!(
                crate::pin_selection::exact_release(&name, TIP, object, |_| Err(
                    "reading release".into()
                ))
                .unwrap_err()
                .to_string(),
                "reading release"
            );
        }
        #[test]
        fn release_keeps_exact_rows_and_stops_at_first_name_collision_or_field_error() {
            let name = format!("lean-modules-{TIP}");
            let object = &tag(TIP)["object"];
            let first = json!({"name":"Asset","opaque":[5]});
            let second = json!({"name":"asset","id":7});
            let cases = [
                release(TIP, json!([first, second])),
                release(TIP, json!([first, {}, first])),
                release(TIP, json!([first, first, {}])),
            ];
            let mock = Mock(RefCell::new(cases.into()));
            assert_eq!(
                exact_release(&mock, &name, TIP, object).unwrap(),
                Rows::from([("Asset".into(), first), ("asset".into(), second)])
            );
            assert_eq!(
                exact_release(&mock, &name, TIP, object)
                    .unwrap_err()
                    .to_string(),
                "invalid name"
            );
            assert_eq!(
                exact_release(&mock, &name, TIP, object)
                    .unwrap_err()
                    .to_string(),
                format!("duplicate Release asset name for {name}")
            );
            assert!(mock.0.borrow().is_empty());
        }

        #[test]
        fn report_receipts_bind_marked_and_labeled_indexes_before_reading_bytes() {
            let name = format!("lean-modules-{OLD}");
            let mut index = row(INDEX_ASSET, 42, b"{}");
            let bad = row(RECEIPT, 3, b"wrong");
            let none = Mock(RefCell::new(VecDeque::new()));
            for marker in [None, Some(OLD)] {
                index["label"] = if marker.is_some() {
                    Value::Null
                } else {
                    json!("verified-report-index")
                };
                let mut assets = Rows::from([
                    (INDEX_ASSET.to_owned(), index.clone()),
                    (RECEIPT.to_owned(), bad.clone()),
                ]);
                assert_eq!(
                    promoted_index(&none, &name, OLD, &assets, marker, true)
                        .unwrap_err()
                        .to_string(),
                    format!("promotion differs from its index for {name}")
                );
                assets.remove(RECEIPT);
                let mock = Mock(RefCell::new([Asset(42, b"{}".to_vec())].into()));
                assert_eq!(
                    promoted_index(&mock, &name, OLD, &assets, marker, true).unwrap(),
                    Some(json!({}))
                );
                assert!(mock.0.borrow().is_empty());
            }
            index["label"] = json!("verified-compiler-index");
            let mut assets = Rows::from([
                (INDEX_ASSET.to_owned(), index),
                (RECEIPT.to_owned(), json!({})),
            ]);
            let mock = Mock(RefCell::new([Asset(42, b"{}".to_vec())].into()));
            assert_eq!(
                promoted_index(&mock, &name, OLD, &assets, None, false).unwrap(),
                Some(json!({}))
            );
            assert!(mock.0.borrow().is_empty());
            assets.insert(INDEX_ASSET.to_owned(), row(INDEX_ASSET, 42, b"{}"));
            assert_eq!(
                promoted_index(&none, &name, OLD, &assets, Some(OLD), true)
                    .unwrap_err()
                    .to_string(),
                "invalid Release metadata for published.json"
            );
        }

        #[test]
        fn missing_index_checks_candidate_and_unmarked_release_waits_for_bound_receipt() {
            let name = format!("lean-modules-{TIP}");
            let none = Mock(RefCell::new(VecDeque::new()));
            let mut assets = Rows::from([
                (CANDIDATE.to_owned(), json!({})),
                (INDEX_ASSET.to_owned(), json!({})),
            ]);
            assert_eq!(
                promoted_index(&none, &name, TIP, &assets, None, false)
                    .unwrap_err()
                    .to_string(),
                "invalid Release metadata for index.json"
            );
            assets.remove(INDEX_ASSET);
            assert_eq!(
                promoted_index(&none, &name, TIP, &assets, None, false)
                    .unwrap_err()
                    .to_string(),
                "invalid Release metadata for candidate-index.json"
            );
            let index = row(INDEX_ASSET, 4, b"{}");
            let evidence = format!(
                "{{\"index_digest\":{},\"version\":\"lean-modules-{TIP}\"}}",
                index["digest"]
            );
            assets.insert(INDEX_ASSET.into(), index);
            assert_eq!(
                promoted_index(&none, &name, TIP, &assets, Some(OLD), false).unwrap(),
                None
            );
            assets.insert(RECEIPT.into(), row(RECEIPT, 7, evidence.as_bytes()));
            let mock = Mock(RefCell::new(
                [Asset(4, b"{}".to_vec()), Asset(4, b"[]".to_vec())].into(),
            ));
            assert_eq!(
                promoted_index(&mock, &name, TIP, &assets, Some(OLD), false).unwrap(),
                Some(json!({}))
            );
            assert_eq!(
                promoted_index(&mock, &name, TIP, &assets, None, true)
                    .unwrap_err()
                    .to_string(),
                "Release asset index.json differs from its digest or size"
            );
            assert!(mock.0.borrow().is_empty());
        }

        #[test]
        fn claim_counts_null_once_and_distinguishes_absent_and_already_read_tags() {
            let mut listing = listing(BTreeMap::from([
                (OLD.to_owned(), Some(Value::Null)),
                (TIP.to_owned(), Some(json!(3))),
            ]));
            assert_eq!(listing.remaining, 2);
            assert_eq!(listing.claim(&BASE.to_owned()).unwrap(), None);
            assert_eq!(listing.remaining, 2);
            assert_eq!(listing.claim(&OLD.to_owned()).unwrap(), Some(Value::Null));
            assert_eq!(listing.remaining, 1);
            assert_eq!(
                listing.claim(&OLD.to_owned()).unwrap_err().to_string(),
                "compiler tag already read in this listing"
            );
            assert_eq!(listing.remaining, 1);
            assert_eq!(listing.claim(&TIP.to_owned()).unwrap(), Some(json!(3)));
            assert_eq!(listing.remaining, 0);
            assert_eq!(listing.tags.len(), 2);
        }

        #[test]
        fn repeated_history_entry_does_not_reopen_a_consumed_release() {
            let calls = vec![
                Marker(json!([])),
                Tags(vec![json!([tag(OLD)])]),
                History(TIP, None, vec![TIP, OLD, OLD]),
                Release(OLD, None),
            ];
            assert_eq!(
                run(calls, None).unwrap_err().to_string(),
                "compiler tag already read in this listing"
            );
        }

        #[test]
        fn older_history_drops_boundary_only_when_an_unread_tag_remains() {
            let calls = vec![
                marker(OLD),
                Tags(vec![json!([tag(OLD), tag(BASE)])]),
                History(TIP, Some(OLD), vec![TIP]),
                Release(OLD, None),
                History(OLD, None, vec![OLD, BASE]),
                Release(BASE, None),
                Tags(vec![]),
            ];
            assert_eq!(run(calls, None).unwrap(), (None, TIP.to_owned()));
            let calls = vec![
                marker(OLD),
                Tags(vec![json!([tag(OLD)])]),
                History(TIP, Some(OLD), vec![TIP]),
                Release(OLD, None),
                Tags(vec![]),
            ];
            assert_eq!(run(calls, None).unwrap(), (None, TIP.to_owned()));
            let mock = Mock(RefCell::new([History(OLD, None, vec![])].into()));
            assert!(older(&mut Reader(&mock, None), Some(OLD), 1).unwrap().is_empty());
            assert!(mock.0.borrow().is_empty());
        }

        #[test]
        fn refresh_preserves_first_parent_order_and_replaces_only_after_success() {
            let mock = Mock(RefCell::new(
                [
                    Tags(vec![json!([])]),
                    Tags(vec![Value::Null]),
                    Tags(vec![json!([tag(OLD), tag(NEW)])]),
                    History(TIP, Some(BASE), vec![TIP, NEW, OLD, NEW]),
                ]
                .into(),
            ));
            let mut current = listing(BTreeMap::from([(TIP.to_owned(), Some(Value::Null))]));
            let mut source = Reader(&mock, None);
            assert!(
                refresh(&mut source, &mut current, TIP, &None)
                    .unwrap()
                    .is_empty()
            );
            assert_eq!(current.remaining, 1);
            assert_eq!(
                refresh(&mut source, &mut current, TIP, &None)
                    .unwrap_err()
                    .to_string(),
                "invalid publication refs"
            );
            assert!(current.tags.contains_key(TIP));
            let rows = refresh(&mut source, &mut current, TIP, &Some(BASE.to_owned())).unwrap();
            assert_eq!(rows, [NEW, OLD, NEW]);
            assert_eq!(current.remaining, 2);
            assert!(!current.tags.contains_key(TIP));
            assert!(mock.0.borrow().is_empty());
        }

        #[test]
        fn only_publication_observation_may_use_the_marker() {
            let data = plan(OLD).to_string().into_bytes();
            let index = row(INDEX_ASSET, 1, &data);
            let calls = [
                release(OLD, json!([index])),
                Asset(1, data.clone()),
                release(OLD, json!([index])),
                Asset(1, data),
            ];
            let mock = Mock(RefCell::new(calls.into()));
            let source = OLD.to_owned();
            for publishing in [true, false] {
                let mut current = listing(BTreeMap::from([(
                    source.clone(),
                    Some(tag(OLD)["object"].clone()),
                )]));
                let got = observe(
                    &mut Reader(&mock, None),
                    &mut current,
                    Some(OLD),
                    Query {
                        source: &source,
                        publishing,
                    },
                )
                .unwrap();
                assert!(matches!(
                    (publishing, got),
                    (true, Some((Role::Published, _))) | (false, Some((Role::PendingIndex, _)))
                ));
                assert_eq!(current.remaining, 0);
            }
            assert!(mock.0.borrow().is_empty());
        }
        #[test]
        fn failed_release_lookup_still_consumes_the_tag_before_the_error() {
            let source = OLD.to_owned();
            let mut current = listing(BTreeMap::from([(
                source.clone(),
                Some(tag(NEW)["object"].clone()),
            )]));
            let none = Mock(RefCell::new(VecDeque::new()));
            for msg in [
                format!("Release tag lean-modules-{OLD} differs from its protected source"),
                "compiler tag already read in this listing".into(),
            ] {
                let result = observe(
                    &mut Reader(&none, None),
                    &mut current,
                    None,
                    Query {
                        source: &source,
                        publishing: true,
                    },
                );
                assert_eq!(result.err().unwrap().to_string(), msg);
                assert_eq!(current.remaining, 0);
            }
        }

        #[test]
        fn selection_rejects_bad_tip_before_api_and_marker_fault_before_resume_hint() {
            let none = Mock(RefCell::new(VecDeque::new()));
            assert_eq!(
                select(&none, "bad", Some("bad"), None).unwrap_err().to_string(),
                format!("invalid protected {} tip", option_env!("LEAN_CACHE_BRANCH").unwrap_or("dev"))
            );
            assert_eq!(
                run(vec![Marker(json!({}))], Some("bad"))
                    .unwrap_err()
                    .to_string(),
                "invalid publication marker refs"
            );
            assert_eq!(
                run(vec![Marker(json!([])), Tags(vec![])], Some("bad"))
                    .unwrap_err()
                    .to_string(),
                "COMPILER_RESUME_SOURCE must be a lowercase full commit SHA"
            );
        }
        #[test]
        fn selection_reports_the_exact_rejected_document_for_each_role() {
            let bytes = plan(NEW).to_string().into_bytes();
            for name in [
                "candidate-index.json",
                "publication-layout.json",
                "compiler-plan-v2.json",
                "index.json",
            ] {
                let calls = vec![
                    Marker(json!([])),
                    Tags(vec![]),
                    Tags(vec![json!([tag(OLD)])]),
                    History(TIP, None, vec![OLD]),
                    release(OLD, json!([row(name, 2, &bytes)])),
                    Asset(2, bytes.clone()),
                ];
                assert_eq!(
                    run(calls, None).unwrap_err().to_string(),
                    format!("compiler plan lean-modules-{OLD}/{name} differs from its source")
                );
            }
            let calls = vec![
                marker(OLD),
                Tags(vec![json!([tag(OLD)])]),
                History(TIP, Some(OLD), vec![TIP]),
                release(OLD, json!([row("index.json", 2, &bytes)])),
                Asset(2, bytes),
            ];
            assert_eq!(
                run(calls, None).unwrap_err().to_string(),
                format!("compiler index differs from its source for lean-modules-{OLD}")
            );
        }
    }
}
