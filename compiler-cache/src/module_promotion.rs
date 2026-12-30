//! Protected transfer and promotion of a module index.
#[path = "checkpoint_sdk.rs"]
pub(crate) mod checkpoint_sdk;
#[path = "compiler_checkpoint.rs"]
pub(crate) mod compiler_checkpoint;
use crate::publication_policy::{PLAN_ASSET, equal_bytes, lowercase_hex, release_metadata_size};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (repository@ == expected@ && workflow)
))]
fn writer(repository: &[u8], expected: &[u8], workflow: bool) -> bool {
    workflow && equal_bytes(repository, expected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (schema && version && source && kind)
))]
fn baseline_identity(schema: bool, version: bool, source: bool, kind: bool) -> bool {
    schema && version && source && kind
}

enum IndexChoice {
    Candidate,
    Final,
    Base,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Candidate) == (!same && candidate),
    (choice is Final) == (!same && !candidate && promoted),
    (choice is Base) == (same || (!candidate && !promoted))
))]
fn choose_index(same: bool, candidate: bool, promoted: bool) -> IndexChoice {
    if same {
        IndexChoice::Base
    } else if candidate {
        IndexChoice::Candidate
    } else if promoted {
        IndexChoice::Final
    } else {
        IndexChoice::Base
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (kind && version && mathlib && capacity > 0 && expected@ == actual@)
))]
fn layout_matches(
    kind: bool,
    version: bool,
    mathlib: bool,
    capacity: u64,
    expected: &[u8],
    actual: &[u8],
) -> bool {
    kind && version && mathlib && capacity > 0 && equal_bytes(expected, actual)
}

// Sorted target positions must form exactly 0..count, including multiplicity.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (positions@.len() == count && forall|i:int| 0 <= i < positions@.len() ==> #[trigger] positions@[i] == i)
))]
fn exact_membership(positions: &[usize], count: usize) -> bool {
    if positions.len() != count {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= positions@.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] positions@[j] == j,
        decreases positions.len() - i
    ))]
    while i < positions.len() {
        if positions[i] != i {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (compiler && verified)
))]
fn compiler_label(compiler: bool, verified: bool) -> bool {
    compiler && verified
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> expected@ == calculated@ && expected@ == advertised@ && expected@.len() == 64,
    ok ==> forall|i: int| 0 <= i < 64 ==>
       (('0' as u8) <= (#[trigger] expected@[i]) <= ('9' as u8) || ('a' as u8) <= expected@[i] <= ('f' as u8))
))]
fn verified_digest(expected: &[u8], calculated: &[u8], advertised: &[u8]) -> bool {
    lowercase_hex(expected, 64)
        && equal_bytes(expected, calculated)
        && equal_bytes(expected, advertised)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!report || (compiler_matches && (!has_previous || old_is_base || new_is_base)))
))]
fn history(
    report: bool,
    compiler_matches: bool,
    has_previous: bool,
    old_is_base: bool,
    new_is_base: bool,
) -> bool {
    !report || (compiler_matches && (!has_previous || old_is_base || new_is_base))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|i:int| 0 <= i < statuses@.len() ==> (#[trigger] statuses@[i]) == 1)
))]
fn all_confirmed(statuses: &[u8]) -> bool {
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

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> uploaded && size > 0 && digest@.len() == 64,
    ok == (uploaded && size > 0 && digest@.len() == 64 &&
        forall|j: int| 0 <= j < 64 ==>
            (48 <= (#[trigger] digest@[j]) <= 57 || 97 <= digest@[j] <= 102)),
    ok ==> forall|i: int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] digest@[i]) <= ('9' as u8)
         || ('a' as u8) <= digest@[i] <= ('f' as u8))
))]
pub(crate) fn receipt_metadata(uploaded: bool, size: u64, digest: &[u8]) -> bool {
    uploaded && size > 0 && lowercase_hex(digest, 64)
}

enum SplitChoice {
    Use,
    SkipLegacy,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Use) == (members && identity && owner),
    (choice is SkipLegacy) == (members && identity && !owner && !addressed && historical),
    (choice is Reject) == (!members || !identity || (!owner && (addressed || !historical)))
))]
fn split_choice(
    members: bool,
    identity: bool,
    owner: bool,
    addressed: bool,
    historical: bool,
) -> SplitChoice {
    if !members || !identity {
        SplitChoice::Reject
    } else if owner {
        SplitChoice::Use
    } else if !addressed && historical {
        SplitChoice::SkipLegacy
    } else {
        SplitChoice::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (nonempty && !duplicate && !collision && length <= 512)
))]
fn child_allowed(nonempty: bool, duplicate: bool, collision: bool, length: usize) -> bool {
    nonempty && !duplicate && !collision && length <= 512
}

enum Resolution {
    Keep,
    CheckOwner,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Keep) == (!different && !owner_conflict),
    (result is CheckOwner) == (different && report && owned && !owner_conflict),
    (result is Reject) == (owner_conflict || (different && (!report || !owned)))
))]
fn resolve_receipt(report: bool, different: bool, owned: bool, owner_conflict: bool) -> Resolution {
    if owner_conflict || (different && (!report || !owned)) {
        Resolution::Reject
    } else if different {
        Resolution::CheckOwner
    } else {
        Resolution::Keep
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (commit && target@ == source@ && source@.len() == 40)
))]
fn receipt_source(commit: bool, target: &[u8], source: &[u8]) -> bool {
    commit && source.len() == 40 && equal_bytes(target, source)
}

enum Transfer {
    Upload,
    Recover,
    ReadBack,
    Conflict,
}

// The original #347/#631 store_index loop operates on a single immutable
// asset name. The JSON adapter projects only fields from that asset.
struct IndexAsset<T> {
    item: T,
    named: bool,
    starter: bool,
    empty: bool,
    uploaded: bool,
    same_size: bool,
    same_digest: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (named && uploaded && same_size && same_digest)
))]
fn same_asset(named: bool, uploaded: bool, same_size: bool, same_digest: bool) -> bool {
    named && uploaded && same_size && same_digest
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (same_tag && draft == Some(false) && prerelease == Some(false))
))]
fn regular_release(same_tag: bool, draft: Option<bool>, prerelease: Option<bool>) -> bool {
    same_tag && draft == Some(false) && prerelease == Some(false)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == if id == 0 { None } else { Some(id) }
))]
fn github_id(id: u64) -> Option<u64> {
    if id == 0 { None } else { Some(id) }
}

// An upload can lose its response or race another publisher. The refreshed
// catalog is authoritative. Only an absent asset exposes the upload error.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires lookup.requires(()), status.requires(()),
        forall|message: &str| #[trigger] error.requires((message,)),
    ensures
        !regular ==> out is Err,
        out matches Ok(item) ==> regular && lookup.ensures((), Ok(Some(item))),
        out matches Err(e) ==> if regular {
            lookup.ensures((), Err(e)) ||
            (lookup.ensures((), Ok(None)) && (status.ensures((), Err(e)) ||
                (status.ensures((), Ok(())) && error.ensures(("missing uploaded index",), e))))
        } else { error.ensures(("module release changed during upload",), e) },
))]
fn uploaded_index<T, E, L, S, F>(regular: bool, lookup: L, status: S, error: F) -> Result<T, E>
where
    L: FnOnce() -> Result<Option<T>, E>,
    S: FnOnce() -> Result<(), E>,
    F: FnOnce(&'static str) -> E,
{
    if !regular {
        return Err(error("module release changed during upload"));
    }
    if let Some(item) = lookup()? {
        return Ok(item);
    }
    status()?;
    Err(error("missing uploaded index"))
}

#[cfg(verus_keep_ghost)]
verus! {
trait IndexStore {
    type Asset;
    type Error;
    spec fn uploads(&self) -> nat;
    spec fn deleted(&self) -> Seq<IndexAsset<Self::Asset>>;
    fn upload(&mut self) -> (r: Result<IndexAsset<Self::Asset>, Self::Error>)
        ensures final(self).uploads() == old(self).uploads() + 1,
            final(self).deleted() == old(self).deleted();
    fn delete(&mut self, item: &IndexAsset<Self::Asset>) -> (r: Result<(), Self::Error>)
        requires item.named && item.starter && item.empty,
        ensures final(self).uploads() == old(self).uploads(),
            final(self).deleted() == old(self).deleted().push(*item);
    fn conflict(&self) -> Self::Error;
}
}

#[cfg(not(verus_keep_ghost))]
trait IndexStore {
    type Asset;
    type Error;
    fn upload(&mut self) -> Result<IndexAsset<Self::Asset>, Self::Error>;
    fn delete(&mut self, item: &IndexAsset<Self::Asset>) -> Result<(), Self::Error>;
    fn conflict(&self) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    old(io).deleted().len() <= final(io).deleted().len() <= old(io).deleted().len() + 1,
    final(io).deleted().len() > old(io).deleted().len() ==> {
        let item = final(io).deleted().last();
        item.named && item.starter && item.empty
    },
    final(io).uploads() <= old(io).uploads() + 1
        + final(io).deleted().len() - old(io).deleted().len(),
    out is Ok ==> {
        let item = out->Ok_0;
        item.named && !item.starter && item.uploaded && item.same_size && item.same_digest
    },
))]
fn store_index<I: IndexStore>(
    io: &mut I,
    mut stored: Option<IndexAsset<I::Asset>>,
) -> Result<IndexAsset<I::Asset>, I::Error> {
    let mut recovered = false;
    let mut uploaded = false;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            io.deleted().len() == old(io).deleted().len() + if recovered { 1int } else { 0int },
            recovered ==> io.deleted().last().named && io.deleted().last().starter && io.deleted().last().empty,
            io.uploads() <= old(io).uploads() + (if recovered { 1int } else { 0int })
                + if uploaded { 1int } else { 0int },
        decreases (if recovered { 0int } else { 2int }) + (if uploaded { 0int } else { 1int }),
    ))]
    loop {
        let action = match &stored {
            None => Transfer::Upload,
            Some(item) => transfer(
                true,
                item.named,
                item.starter,
                item.empty,
                recovered,
                item.uploaded,
                same_asset(item.named, item.uploaded, item.same_size, item.same_digest),
            ),
        };
        match action {
            Transfer::Upload if !uploaded => {
                stored = Some(io.upload()?);
                uploaded = true;
            }
            Transfer::Recover => {
                io.delete(&stored.unwrap())?;
                recovered = true;
                uploaded = false;
                stored = None;
            }
            Transfer::ReadBack => return Ok(stored.unwrap()),
            _ => return Err(io.conflict()),
        }
    }
}

// A resumed plan must reuse its original Release and coordinates. Only a
// newly composed layout can supply coordinates for a missing Release.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires create.requires(()), missing.requires(()),
    ensures match observed {
        Err(e) => out == Err(e),
        Ok(Some(release)) => out == Ok(release),
        Ok(None) => if fresh { create.ensures((), out) }
            else { out is Err && missing.ensures((), out->Err_0) },
    },
))]
fn compiler_release<T, E>(
    observed: Result<Option<T>, E>,
    fresh: bool,
    create: impl FnOnce() -> Result<T, E>,
    missing: impl FnOnce() -> E,
) -> Result<T, E> {
    match observed? {
        Some(release) => Ok(release),
        None if fresh => create(),
        None => Err(missing()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        forall|item:T| #[trigger] check_index.requires((item,)),
        forall|item:T| #[trigger] check_layout.requires((item,)),
        forall|msg:&str| #[trigger] error.requires((msg,)),
    ensures
        fresh ==> out == Ok(()),
        !fresh && index is Some ==> check_index.ensures((index->Some_0,), out),
        !fresh && index is None && out is Ok ==> layout is Some &&
            check_layout.ensures((layout->Some_0,), Ok((true, true))),
        !fresh && index is None && layout is None ==> out is Err &&
            error.ensures(("missing prior compiler coordinates",), out->Err_0),
))]
fn prior_coordinates<T, E, I, L, F>(
    fresh: bool,
    index: Option<T>,
    layout: Option<T>,
    check_index: I,
    check_layout: L,
    error: F,
) -> Result<(), E>
where
    I: FnOnce(T) -> Result<(), E>,
    L: FnOnce(T) -> Result<(bool, bool), E>,
    F: FnOnce(&'static str) -> E,
{
    if fresh {
        return Ok(());
    }
    if let Some(item) = index {
        return check_index(item);
    }
    let Some(item) = layout else {
        return Err(error("missing prior compiler coordinates"));
    };
    let (capacity, base) = check_layout(item)?;
    if !capacity || !base {
        return Err(error("compiler checkpoint coordinates changed"));
    }
    Ok(())
}

// The observed readback belongs to the asset returned by store_index.
// No later write may run before the byte comparison and tag recheck.
#[cfg(verus_keep_ghost)]
verus! {
enum MetadataCall<E> {
    Checkout(Result<(), E>),
    Store(Seq<char>, Seq<u8>, Result<Vec<u8>, E>),
    Tag(Result<(), E>),
}
trait MetadataStore {
    type Error;
    spec fn calls(&self) -> Seq<MetadataCall<Self::Error>>;
    fn checkout(&mut self) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(MetadataCall::Checkout(r));
    fn store(&mut self, name: &str, bytes: &[u8]) -> (r: Result<Vec<u8>, Self::Error>)
        ensures final(self).calls() == old(self).calls().push(MetadataCall::Store(name@, bytes@, r));
    fn tag(&mut self) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(MetadataCall::Tag(r));
    fn mismatch(&self) -> Self::Error;
}
spec fn metadata_step<E>(
    log: Seq<MetadataCall<E>>, i: int, name: &str, data: &[u8], out: Result<(), E>,
) -> bool {
    0 <= i < log.len() && match log[i] {
        MetadataCall::Checkout(Err(e)) => log.len() == i+1 && out == Err(e),
        MetadataCall::Checkout(Ok(())) => i+1 < log.len() && match log[i+1] {
            MetadataCall::Store(asset, payload, reply) => asset == name@ && payload == data@ &&
                match reply {
                    Err(e) => log.len() == i+2 && out == Err(e),
                    Ok(read) => if read@ != data@ { log.len() == i+2 && out is Err }
                        else { log.len() == i+3 && log[i+2] == MetadataCall::Tag(out) },
                },
            _ => false,
        },
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait MetadataStore {
    type Error;
    fn checkout(&mut self) -> Result<(), Self::Error>;
    fn store(&mut self, name: &str, bytes: &[u8]) -> Result<Vec<u8>, Self::Error>;
    fn tag(&mut self) -> Result<(), Self::Error>;
    fn mismatch(&self) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    metadata_step(final(io).calls(), old(io).calls().len() as int, name, bytes, out),
    final(io).calls().take(old(io).calls().len() as int) == old(io).calls(),
    out is Ok ==> final(io).calls().len() == old(io).calls().len() + 3,
))]
fn store_metadata_asset<I: MetadataStore>(
    io: &mut I,
    name: &str,
    bytes: &[u8],
) -> Result<(), I::Error> {
    io.checkout()?;
    if !equal_bytes(&io.store(name, bytes)?, bytes) {
        return Err(io.mismatch());
    }
    io.tag()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures ({
    let log = final(io).calls();
    let start = old(io).calls().len() as int;
    let plan = if layout is Some { start+3 } else { start };
    (layout is Some && out is Err &&
        metadata_step(log, start, "publication-layout.json", layout->Some_0, out))
    || ((layout is None || metadata_step(log.take(plan), start,
            "publication-layout.json", layout->Some_0, Ok(()))) &&
        ((out is Err && metadata_step(log, plan, PLAN_ASSET, data, out))
        || (log.len() == plan+4 && metadata_step(log.drop_last(), plan, PLAN_ASSET, data, Ok(()))
            && log.last() == MetadataCall::Checkout(out))))
})))]
fn store_metadata<I: MetadataStore>(
    io: &mut I,
    layout: Option<&[u8]>,
    data: &[u8],
) -> Result<(), I::Error> {
    if let Some(bytes) = layout {
        store_metadata_asset(io, "publication-layout.json", bytes)?;
    }
    store_metadata_asset(io, PLAN_ASSET, data)?;
    io.checkout()
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (protected && addressed && checkout@ == source@ && source@.len() == 40)
))]
fn stage_allowed(protected: bool, addressed: bool, checkout: &[u8], source: &[u8]) -> bool {
    protected && addressed && source.len() == 40 && equal_bytes(checkout, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (authorized && report && source_only && compiler_matches && layout_matches_plan)
))]
fn report_plan_allowed(
    authorized: bool,
    report: bool,
    source_only: bool,
    compiler_matches: bool,
    layout_matches_plan: bool,
) -> bool {
    authorized && report && source_only && compiler_matches && layout_matches_plan
}

#[cfg_attr(verus_keep_ghost, verus_spec(miss => ensures
    miss == (!present || (starter && size == 0))
))]
pub(crate) fn missing_plan(present: bool, starter: bool, size: u64) -> bool {
    !present || (starter && size == 0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (compiler && schema && version && checkout@ == source@ && source@.len() == 40)
))]
fn saved_plan(compiler: bool, schema: bool, version: bool, checkout: &[u8], source: &[u8]) -> bool {
    compiler && schema && version && source.len() == 40 && equal_bytes(checkout, source)
}

pub(crate) struct SavedPlan {
    pub data: Vec<u8>,
    pub lanes: usize,
    pub shards: usize,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn source_commit(source: String) -> bool {
        let bytes = vstd::utf8::encode_utf8(source@);
        bytes.len() == 40 && forall|i:int| 0 <= i < 40 ==>
            ('0' as u8) <= (#[trigger] bytes[i]) <= ('9' as u8)
                || ('a' as u8) <= bytes[i] <= ('f' as u8)
    }
}

// A missing Release can authorize checkout only for the verified source.
// If it exists, both the release ref and its assets must be checked.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        head.requires(()),
        forall|source:&String| #[trigger] check_head.requires((source,)),
        forall|source:&String| #[trigger] lookup.requires((source,)),
        forall|source:&String, item:T| #[trigger] read.requires((source, item)),
        forall|message:&str| #[trigger] error.requires((message,)),
    ensures
        repository matches Err(e) ==> out == Err(e),
        out matches Ok((source, saved)) ==> {
            &&& repository matches Ok(repo) && repo@ == expected@
            &&& head.ensures((), Ok(source))
            &&& source_commit(source)
            &&& check_head.ensures((&source,), Ok(()))
            &&& ((lookup.ensures((&source,), Ok(None)) && saved is None)
                || (exists|item:T| #[trigger] lookup.ensures((&source,), Ok(Some(item)))
                    && read.ensures((&source, item), Ok(saved))))
        },
))]
fn lookup_saved_plan<T, E, H, V, L, R, F>(
    repository: Result<String, E>,
    expected: &str,
    head: H,
    check_head: V,
    lookup: L,
    read: R,
    error: F,
) -> Result<(String, Option<SavedPlan>), E>
where
    H: FnOnce() -> Result<String, E>,
    V: FnOnce(&String) -> Result<(), E>,
    L: FnOnce(&String) -> Result<Option<T>, E>,
    R: FnOnce(&String, T) -> Result<Option<SavedPlan>, E>,
    F: FnOnce(&'static str) -> E,
{
    if repository?.as_str() != expected {
        return Err(error("unexpected compiler repository"));
    }
    let source = head()?;
    if !crate::publication_policy::commit_id(source.as_str().as_bytes()) {
        return Err(error("invalid compiler checkout"));
    }
    check_head(&source)?;
    let saved = match lookup(&source)? {
        None => None,
        Some(item) => read(&source, item)?,
    };
    Ok((source, saved))
}

// Only the decoded header and counts are needed after checking the raw asset.
// The standalone replay must return those original bytes, including whitespace.
struct PlanFields {
    data: Vec<u8>,
    compiler: bool,
    schema: bool,
    version: bool,
    source: Vec<u8>,
    lanes: Option<usize>,
    shards: Option<usize>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        forall|item:T| #[trigger] read.requires((item,)),
        forall|message:&str| #[trigger] error.requires((message,)),
    ensures
        match asset {
            Err(e) => out == Err(e),
            Ok(None) => out == Ok(None),
            Ok(Some((item, starter, size))) => {
                &&& (out == Ok(None)) == (starter && size == Some(0u64))
                &&& out matches Ok(Some(plan)) ==> exists|f:PlanFields|
                    #[trigger] read.ensures((item,), Ok(f)) && f.compiler && f.schema && f.version
                    && f.source@ == source@ && source.len() == 40 && f.data == plan.data
                    && f.lanes == Some(plan.lanes) && f.shards == Some(plan.shards)
            },
        },
))]
fn read_saved_plan<T, E, R, F>(
    source: &[u8],
    asset: Result<Option<(T, bool, Option<u64>)>, E>,
    read: R,
    error: F,
) -> Result<Option<SavedPlan>, E>
where
    R: FnOnce(T) -> Result<PlanFields, E>,
    F: FnOnce(&'static str) -> E,
{
    let Some((item, starter, size)) = asset? else {
        return Ok(None);
    };
    if missing_plan(true, starter, size.unwrap_or(u64::MAX)) {
        return Ok(None);
    }
    let fields = read(item)?;
    if !saved_plan(fields.compiler, fields.schema, fields.version, source, &fields.source) {
        return Err(error("saved compiler plan differs from pinned source"));
    }
    let Some(lanes) = fields.lanes else {
        return Err(error("invalid saved lanes"));
    };
    let Some(shards) = fields.shards else {
        return Err(error("invalid saved shards"));
    };
    Ok(Some(SavedPlan {
        data: fields.data,
        lanes,
        shards,
    }))
}

#[cfg_attr(verus_keep_ghost, verus_spec(code =>
    requires
        forall|source:&String| #[trigger] check_head.requires((source,)),
        forall|data:&Vec<u8>| #[trigger] write.requires((data,)),
        forall|lanes:usize| #[trigger] outputs.requires((lanes,)),
    ensures match observed {
        Err(e) => code == Err(e),
        Ok((_, None)) => code == Ok(3u8),
        Ok((source, Some(plan))) => match code {
            Ok(status) => status == 0 && check_head.ensures((&source,), Ok(()))
                && write.ensures((&plan.data,), Ok(())) && outputs.ensures((plan.lanes,), Ok(())),
            Err(e) => check_head.ensures((&source,), Err(e))
                || (check_head.ensures((&source,), Ok(())) && (
                    write.ensures((&plan.data,), Err(e))
                    || (write.ensures((&plan.data,), Ok(())) && outputs.ensures((plan.lanes,), Err(e))))),
        },
    },
))]
fn replay<E, V, W, O>(
    observed: Result<(String, Option<SavedPlan>), E>,
    check_head: V,
    write: W,
    outputs: O,
) -> Result<u8, E>
where
    V: FnOnce(&String) -> Result<(), E>,
    W: FnOnce(&Vec<u8>) -> Result<(), E>,
    O: FnOnce(usize) -> Result<(), E>,
{
    let (source, Some(saved)) = observed? else {
        return Ok(3);
    };
    check_head(&source)?;
    write(&saved.data)?;
    outputs(saved.lanes)?;
    Ok(0)
}

// Keep the original gh contract. On a successful process the stderr
// diagnostic cannot suppress decoding. A failed process is never decoded.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires not_found.requires(()), decode.requires(()), failed.requires(()),
    ensures
        out == Ok(None) ==> !success && not_found.ensures((), true),
        out matches Ok(Some(body)) ==> success && decode.ensures((), Ok(body)),
        out matches Err(e) ==> if success { decode.ensures((), Err(e)) }
            else { not_found.ensures((), false) && failed.ensures((), e) },
))]
fn optional_response<T, E, N, D, F>(
    success: bool,
    not_found: N,
    decode: D,
    failed: F,
) -> Result<Option<T>, E>
where
    N: FnOnce() -> bool,
    D: FnOnce() -> Result<T, E>,
    F: FnOnce() -> E,
{
    if success {
        Ok(Some(decode()?))
    } else if not_found() {
        Ok(None)
    } else {
        Err(failed())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Upload) == !present,
    (action is Recover) == (present && named && starter && empty && !retried),
    (action is ReadBack) == (present && named && !starter && uploaded && identical),
    (action is Conflict) == (present && (!named || if starter { !empty || retried } else { !uploaded || !identical }))
))]
fn transfer(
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
fn accepted(
    read_back: &[u8],
    verified: &[u8],
    metadata_matches: bool,
    verified_label: bool,
) -> bool {
    !read_back.is_empty() && equal_bytes(read_back, verified) && metadata_matches && verified_label
}

// #334 and #631 use the same readback, optional PATCH and final identity
// check. Record the PATCH request and the response used for acceptance.
#[cfg(verus_keep_ghost)]
verus! {
trait FinalIndex {
    type Asset;
    type Error;
    spec fn patches(&self) -> Seq<(u64, Seq<char>, Result<Self::Asset, Self::Error>)>;
    spec fn identity(&self, asset: &Self::Asset, label: Seq<char>) -> Result<(u64, bool), Self::Error>;
    spec fn metadata(&self, asset: &Self::Asset, report: bool) -> Result<(u64, bool, bool), Self::Error>;
    fn current(&self, asset: &Self::Asset, label: &str) -> (r: Result<(u64, bool), Self::Error>)
        ensures r == self.identity(asset, label@);
    fn patch(&mut self, id: u64, label: &str) -> (r: Result<Self::Asset, Self::Error>)
        ensures final(self).patches() == old(self).patches().push((id, label@, r));
    fn inspect(&self, asset: &Self::Asset, report: bool) -> (r: Result<(u64, bool, bool), Self::Error>)
        ensures r == self.metadata(asset, report);
    fn error(&self, message: &'static str) -> Self::Error;
}
}

#[cfg(not(verus_keep_ghost))]
trait FinalIndex {
    type Asset;
    type Error;
    fn current(&self, asset: &Self::Asset, label: &str) -> Result<(u64, bool), Self::Error>;
    fn patch(&mut self, id: u64, label: &str) -> Result<Self::Asset, Self::Error>;
    fn inspect(&self, asset: &Self::Asset, report: bool) -> Result<(u64, bool, bool), Self::Error>;
    fn error(&self, message: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    final(io).patches().len() <= old(io).patches().len() + 1,
    readback@ != data@ ==> out.is_err() && final(io).patches() == old(io).patches(),
    match old(io).identity(&asset, if report { "verified-report-index"@ } else { "verified-compiler-index"@ }) {
        Err(_) => out.is_err() && final(io).patches() == old(io).patches(),
        Ok((id, marked)) => if marked || readback@ != data@ {
            final(io).patches() == old(io).patches() &&
            (out.is_ok() ==> final(io).metadata(&asset, report) == Ok((id, true, true)))
        } else {
            let last = final(io).patches().last();
            final(io).patches() == old(io).patches().push(last) &&
            last.0 == id &&
            last.1 == (if report { "verified-report-index"@ } else { "verified-compiler-index"@ }) &&
            (out.is_ok() ==> last.2 is Ok &&
                final(io).metadata(&(last.2->Ok_0), report) == Ok((id, true, true)))
        },
    },
    out.is_ok() ==> readback@ == data@ && data@.len() > 0,
))]
fn finalize<I: FinalIndex>(
    io: &mut I,
    asset: I::Asset,
    report: bool,
    data: &[u8],
    readback: &[u8],
) -> Result<(), I::Error> {
    if !equal_bytes(readback, data) {
        return Err(io.error("final index differs from verified input"));
    }
    let label = if report {
        "verified-report-index"
    } else {
        "verified-compiler-index"
    };
    let (id, marked) = io.current(&asset, label)?;
    let final_asset = if marked { asset } else { io.patch(id, label)? };
    let (actual_id, matching, verified) = io.inspect(&final_asset, report)?;
    if !accepted(readback, data, actual_id == id && matching, verified) {
        return Err(io.error("acceptance label update did not persist"));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (uploaded && exact_metadata && fingerprint@.len() == 64 && label@ == fingerprint@
        && forall|i:int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] fingerprint@[i]) <= ('9' as u8)
         || ('a' as u8) <= fingerprint@[i] <= ('f' as u8)))
))]
fn temporary_label(label: &[u8], fingerprint: &[u8], uploaded: bool, exact_metadata: bool) -> bool {
    uploaded && exact_metadata && lowercase_hex(fingerprint, 64) && equal_bytes(label, fingerprint)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (local && layout && stored@ == calculated@ && stored@ == label@)
))]
fn split_matches(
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
fn cleared(same_identity: bool, same_content: bool, no_label: bool) -> bool {
    same_identity && same_content && no_label
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (size>0 && size==actual && expected@==digest@)
))]
fn payload_matches(size: u64, actual: u64, expected: &[u8], digest: &[u8]) -> bool {
    size > 0 && size == actual && equal_bytes(expected, digest)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (magic==0x1f8b0808 && end==0 && name@.len()==64 && name@==fingerprint@)
))]
fn unit_header(magic: u32, end: u8, name: &[u8], fingerprint: &[u8]) -> bool {
    magic == 0x1f8b0808 && end == 0 && name.len() == 64 && equal_bytes(name, fingerprint)
}

// An archive may be an ordinary shard or an addressed compiler unit.
// Keep absent and malformed cache_id distinct: only absence reuses the fingerprint.
struct ArchiveFields<'a> {
    digest: Option<&'a str>,
    size: u64,
    asset: Option<&'a str>,
    fingerprint: Option<&'a str>,
    version: Option<&'a str>,
    cache_id: Option<Option<&'a str>>,
    key: Option<&'a str>,
}

enum ArchiveSource<'a> {
    Unit(&'a str),
    Module(&'a str),
}

struct ArchiveRequest<'a> {
    digest: &'a str,
    size: u64,
    fingerprint: Option<&'a str>,
    source: ArchiveSource<'a>,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn archive_hex(s: &str) -> bool {
        let bytes = s.spec_bytes();
        bytes.len() == 64 && forall|i: int| 0 <= i < 64 ==>
            (48 <= (#[trigger] bytes[i]) <= 57 || 97 <= bytes[i] <= 102)
    }

    spec fn expected_unit<'a>(r: &ArchiveFields<'a>) -> Result<Option<&'a str>, &'static str> {
        match r.asset {
            None => Err("invalid asset"),
            Some(name) => {
                let bytes = name.spec_bytes();
                if bytes.len() >= 14 && bytes.subrange(0, 14) == "compiler-unit-".spec_bytes() {
                    match r.fingerprint {
                        None => Err("invalid fingerprint"),
                        Some(fp) => if archive_hex(fp) && bytes.len() == 85
                            && bytes.subrange(14, 78) == fp.spec_bytes()
                            && bytes.subrange(78, 85) == ".tar.gz".spec_bytes() {
                            Ok(Some(fp))
                        } else { Err("invalid compiler unit identity") },
                    }
                } else {
                    match r.version {
                        None => Err("invalid version"),
                        Some(v) => if v@ == "actions-cache"@ {
                            Err("missing compiler unit fingerprint")
                        } else { Ok(None) },
                    }
                }
            },
        }
    }

    spec fn expected_request<'a>(r: &ArchiveFields<'a>) -> Result<ArchiveRequest<'a>, &'static str> {
        match r.digest {
            None => Err("invalid sha256"),
            Some(digest) => if r.size == 0 || !archive_hex(digest) {
                Err("invalid compiler download address")
            } else {
                match expected_unit(r) {
                    Err(e) => Err(e),
                    Ok(fp) => match r.version {
                        None => Err("invalid version"),
                        Some(v) => if v@ == "actions-cache"@ {
                            match fp {
                                None => Err("missing compiler unit fingerprint"),
                                Some(name) => match r.cache_id.unwrap_or(Some(name)) {
                                    None => Err("invalid cache_id"),
                                    Some(id) => if archive_hex(id) {
                                        Ok(ArchiveRequest { digest, size: r.size, fingerprint: fp,
                                            source: ArchiveSource::Unit(id) })
                                    } else { Err("invalid compiler cache ID") },
                                }
                            }
                        } else {
                            match r.key {
                                None => Err("invalid key"),
                                Some(key) => Ok(ArchiveRequest { digest, size: r.size,
                                    fingerprint: fp, source: ArchiveSource::Module(key) }),
                            }
                        },
                    },
                }
            },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == expected_unit(r)))]
fn archive_identity<'a>(r: &ArchiveFields<'a>) -> Result<Option<&'a str>, &'static str> {
    let asset = r.asset.ok_or("invalid asset")?.as_bytes();
    if asset.len() >= 14 && equal_bytes(&asset[..14], "compiler-unit-".as_bytes()) {
        let fp = r.fingerprint.ok_or("invalid fingerprint")?;
        if !lowercase_hex(fp.as_bytes(), 64)
            || asset.len() != 85
            || !equal_bytes(&asset[14..78], fp.as_bytes())
            || !equal_bytes(&asset[78..85], ".tar.gz".as_bytes())
        {
            return Err("invalid compiler unit identity");
        }
        Ok(Some(fp))
    } else if r.version.ok_or("invalid version")? == "actions-cache" {
        Err("missing compiler unit fingerprint")
    } else {
        Ok(None)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == expected_request(r)))]
fn archive_request<'a>(r: &ArchiveFields<'a>) -> Result<ArchiveRequest<'a>, &'static str> {
    let digest = r.digest.ok_or("invalid sha256")?;
    if !receipt_metadata(true, r.size, digest.as_bytes()) {
        return Err("invalid compiler download address");
    }
    let fingerprint = archive_identity(r)?;
    let source = if r.version.ok_or("invalid version")? == "actions-cache" {
        let fp = fingerprint.ok_or("missing compiler unit fingerprint")?;
        let id = r.cache_id.unwrap_or(Some(fp)).ok_or("invalid cache_id")?;
        if !lowercase_hex(id.as_bytes(), 64) {
            return Err("invalid compiler cache ID");
        }
        ArchiveSource::Unit(id)
    } else {
        ArchiveSource::Module(r.key.ok_or("invalid key")?)
    };
    Ok(ArchiveRequest { digest, size: r.size, fingerprint, source })
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == if magic == 0x1f8b0808 && end == 0 && name@.len() == 64 && name@ == fp@ {
        Ok(())
    } else { Err("compiler unit header differs from requested inputs") }
))]
fn archive_header(magic: u32, end: u8, name: &[u8], fp: &[u8]) -> Result<(), &'static str> {
    if !unit_header(magic, end, name, fp) {
        return Err("compiler unit header differs from requested inputs");
    }
    Ok(())
}

// The address is checked before any transport. The optional read is the
// existing module_hit operation: it includes verification of "archive".
// A Release read always targets a different file, even after an SDK failure.
type WorkerOutput<E> = Result<Option<(&'static str, &'static str)>, E>;

#[cfg(verus_keep_ghost)]
verus! {
    trait ArchiveIo: Sized {
        type Error;
        spec fn failure(message: &str) -> Self::Error;
        spec fn unit(self, id: &str, digest: &str, size: u64, file: &str) -> (Self, Result<bool, Self::Error>);
        spec fn optional(self, key: &str, digest: &str, size: u64, file: &str) -> (Self, bool);
        spec fn released(self, file: &str) -> (Self, Result<(), Self::Error>);
        spec fn verified(self, file: &str, size: u64, digest: &str) -> (Self, Result<bool, Self::Error>);
        spec fn checked(self, file: &str, fp: &str) -> (Self, Result<(), Self::Error>);

        fn error(message: &'static str) -> (e: Self::Error)
            ensures e == Self::failure(message);
        fn get_unit(&mut self, id: &str, digest: &str, size: u64, file: &str) -> (r: Result<bool, Self::Error>)
            ensures (*final(self), r) == old(self).unit(id, digest, size, file);
        fn module_hit(&mut self, key: &str, digest: &str, size: u64, file: &str) -> (hit: bool)
            ensures (*final(self), hit) == old(self).optional(key, digest, size, file);
        fn fetch(&mut self, file: &str) -> (r: Result<(), Self::Error>)
            ensures (*final(self), r) == old(self).released(file);
        fn verify(&mut self, file: &str, size: u64, digest: &str) -> (r: Result<bool, Self::Error>)
            ensures (*final(self), r) == old(self).verified(file, size, digest);
        fn header(&mut self, file: &str, fp: &str) -> (r: Result<(), Self::Error>)
            ensures (*final(self), r) == old(self).checked(file, fp);
    }

    spec fn complete_archive<I: ArchiveIo>(
        io: I, fp: Option<&str>, transport: &'static str, file: &'static str,
    ) -> (I, WorkerOutput<I::Error>) {
        match fp {
            None => (io, Ok(Some((transport, file)))),
            Some(name) => {
                let (after, status) = io.checked(file, name);
                (after, match status {
                    Err(e) => Err(e),
                    Ok(()) => Ok(Some((transport, file))),
                })
            }
        }
    }

    spec fn verified_archive<I: ArchiveIo>(
        io: I, req: ArchiveRequest, transport: &'static str, file: &'static str, invalid: &'static str,
    ) -> (I, WorkerOutput<I::Error>) {
        let (after, checked) = io.verified(file, req.size, req.digest);
        match checked {
            Err(e) => (after, Err(e)),
            Ok(false) => (after, Err(I::failure(invalid))),
            Ok(true) => complete_archive(after, req.fingerprint, transport, file),
        }
    }

    spec fn expected_archive<I: ArchiveIo>(io: I, row: &ArchiveFields) -> (I, WorkerOutput<I::Error>) {
        match expected_request(row) {
            Err(message) => (io, Err(I::failure(message))),
            Ok(req) => match req.source {
                ArchiveSource::Unit(id) => {
                    let (after, result) = io.unit(id, req.digest, req.size, "archive");
                    match result {
                        Err(e) => (after, Err(e)),
                        Ok(false) => (after, Ok(None)),
                        Ok(true) => verified_archive(after, req, "actions-cache", "archive",
                            "invalid compiler cache payload"),
                    }
                }
                ArchiveSource::Module(key) => {
                    let (after, hit) = io.optional(key, req.digest, req.size, "archive");
                    if hit {
                        complete_archive(after, req.fingerprint, "actions-cache", "archive")
                    } else {
                        let (fetched, result) = after.released("release");
                        match result {
                            Err(e) => (fetched, Err(e)),
                            Ok(()) => verified_archive(fetched, req, "github-release", "release",
                                "invalid compiler release payload"),
                        }
                    }
                }
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
trait ArchiveIo: Sized {
    type Error;
    fn error(message: &'static str) -> Self::Error;
    fn get_unit(&mut self, id: &str, digest: &str, size: u64, file: &str) -> Result<bool, Self::Error>;
    fn module_hit(&mut self, key: &str, digest: &str, size: u64, file: &str) -> bool;
    fn fetch(&mut self, file: &str) -> Result<(), Self::Error>;
    fn verify(&mut self, file: &str, size: u64, digest: &str) -> Result<bool, Self::Error>;
    fn header(&mut self, file: &str, fp: &str) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io), out) == expected_archive(*old(io), row),
))]
fn read_worker_archive<I: ArchiveIo>(row: &ArchiveFields<'_>, io: &mut I) -> WorkerOutput<I::Error> {
    let req = match archive_request(row) {
        Ok(req) => req,
        Err(message) => return Err(I::error(message)),
    };
    let mut transport = "actions-cache";
    let mut payload = "archive";
    match req.source {
        ArchiveSource::Unit(id) => {
            if !io.get_unit(id, req.digest, req.size, payload)? {
                return Ok(None);
            }
            if !io.verify(payload, req.size, req.digest)? {
                return Err(I::error("invalid compiler cache payload"));
            }
        }
        ArchiveSource::Module(key) => {
            if !io.module_hit(key, req.digest, req.size, payload) {
                payload = "release";
                io.fetch(payload)?;
                if !io.verify(payload, req.size, req.digest)? {
                    return Err(I::error("invalid compiler release payload"));
                }
                transport = "github-release";
            }
        }
    }
    if let Some(fp) = req.fingerprint {
        io.header(payload, fp)?;
    }
    Ok(Some((transport, payload)))
}

// A shard can use a different physical release than the index. Compiler
// and report roots have different lengths. The part suffix is shared with
// the staged reader and is deliberately not parsed as a machine integer.
#[cfg(verus_keep_ghost)]
verus! {
spec fn physical_tag(tag: Seq<u8>, report: bool) -> bool {
    let end = if report { 60int } else { 53int };
    tag.len() >= end && tag.take(13) == "lean-modules-".spec_bytes()
        && (forall|j:int| 13 <= j < 53 ==>
            48 <= (#[trigger] tag[j]) <= 57 || 97 <= tag[j] <= 102)
        && (!report || tag.subrange(53,60) == "-report".spec_bytes())
        && crate::staged_compiler::valid_part(tag.skip(end))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == physical_tag(tag.spec_bytes(), report)))]
fn shard_owner(tag: &str, report: bool) -> bool {
    let bytes = tag.as_bytes();
    let end = if report { 60 } else { 53 };
    if bytes.len() < end {
        return false;
    }
    let root = &bytes[..end];
    let source = &bytes[13..53];
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("lean-modules-");
        reveal_strlit("-report");
        reveal_strlit("");
        vstd::string::is_ascii_spec_bytes("lean-modules-");
        vstd::string::is_ascii_spec_bytes("-report");
        vstd::string::is_ascii_spec_bytes("");
        let rest = root@.skip(13);
        assert(root@.take(13) == bytes@.take(13));
        assert(rest.take(40) == source@);
        assert(rest.skip(40) == bytes@.subrange(53,end as int));
        assert((forall|j:int| 13 <= j < 53 ==>
            48 <= (#[trigger] bytes@[j]) <= 57 || 97 <= bytes@[j] <= 102) ==
            (forall|i:int| 0 <= i < 40 ==>
            48 <= (#[trigger] source@[i]) <= 57 || 97 <= source@[i] <= 102)) by {
            assert forall|i:int| 0 <= i < 40 implies
                #[trigger] source@[i] == bytes@[13+i] by {}
            assert forall|j:int| 13 <= j < 53 implies
                #[trigger] bytes@[j] == source@[j-13] by {}
        }
        if !report {
            vstd::assert_seqs_equal!(rest.skip(40), "".spec_bytes());
        }
    }
    crate::publication_policy::addressed_tag(root, source, report)
        && crate::staged_compiler::canonical_part(&bytes[end..])
}

struct PhysicalAsset<'a> {
    state: Option<&'a str>,
    size: Option<u64>,
    digest: Option<&'a str>,
    id: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn digest_field_matches(field: Option<&str>, digest: &str) -> bool {
    field is Some && field.unwrap().spec_bytes() == "sha256:".spec_bytes() + digest.spec_bytes()
}

spec fn physical_metadata(row: &ArchiveFields, asset: Option<PhysicalAsset>) -> Result<u64, &'static str> {
    match asset {
        None => Err("missing compiler asset"),
        Some(a) => if row.size == 0 { Err("invalid compiler size") }
        else if a.state is None || a.state.unwrap()@ != "uploaded"@ || a.size != Some(row.size) {
            Err("versioned compiler metadata differs from index")
        } else {
            match row.digest {
                None => Err("invalid sha256"),
                Some(digest) => if !digest_field_matches(a.digest, digest) {
                    Err("versioned compiler metadata differs from index")
                } else { Ok(a.id) },
            }
        },
    }
}
}

// Preserve the original exact, prefixed comparison. The caller owns digest
// format validation: this reader must not accept a bare GitHub digest.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == digest_field_matches(field, digest)))]
fn shard_digest(field: Option<&str>, digest: &str) -> bool {
    let Some(raw) = field else { return false };
    let bytes = raw.as_bytes();
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("sha256:");
        vstd::string::is_ascii_spec_bytes("sha256:");
        if bytes@ == "sha256:".spec_bytes() + digest.spec_bytes() {
            assert(bytes@.take(7) == "sha256:".spec_bytes());
            assert(bytes@.skip(7) == digest.spec_bytes());
        }
        if bytes.len() >= 7 {
            assert(bytes@ == bytes@.take(7) + bytes@.skip(7));
        }
    }
    bytes.len() >= 7 && equal_bytes(&bytes[..7], "sha256:".as_bytes())
        && equal_bytes(&bytes[7..], digest.as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == physical_metadata(row, asset)))]
fn shard_metadata(row: &ArchiveFields<'_>, asset: Option<PhysicalAsset<'_>>) -> Result<u64, &'static str> {
    let asset = asset.ok_or("missing compiler asset")?;
    if row.size == 0 {
        return Err("invalid compiler size");
    }
    if asset.state != Some("uploaded")
        || asset.size != Some(row.size)
        || !shard_digest(asset.digest, row.digest.ok_or("invalid sha256")?)
    {
        return Err("versioned compiler metadata differs from index");
    }
    Ok(asset.id)
}

// A confirmed 404 is cached as None. Failed requests, non-regular releases
// and rejected asset lists must never populate the map.
#[cfg(verus_keep_ghost)]
verus! {
trait OwnerCatalog {
    type Entries;
    spec fn saved(&self) -> Map<Seq<char>, Option<Self::Entries>>;
    fn known(&self, owner: &str) -> (found: bool)
        ensures found == self.saved().contains_key(owner@);
    fn save(&mut self, owner: &str, records: Option<Self::Entries>)
        ensures final(self).saved() == old(self).saved().insert(owner@, records);
}
}

#[cfg(not(verus_keep_ghost))]
trait OwnerCatalog {
    type Entries;
    fn known(&self, owner: &str) -> bool;
    fn save(&mut self, owner: &str, records: Option<Self::Entries>);
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        read.requires((owner,)), invalid.requires(()),
        forall |r: &R| #[trigger] valid.requires((r, owner)),
        forall |r: &R| #[trigger] entries.requires((r,)),
    ensures
        old(catalog).saved().contains_key(owner@) ==>
            out is Ok && final(catalog).saved() == old(catalog).saved(),
        out is Ok ==> final(catalog).saved().contains_key(owner@),
        out is Ok && !old(catalog).saved().contains_key(owner@) ==> (
            (read.ensures((owner,), Ok(None)) &&
                final(catalog).saved() == old(catalog).saved().insert(owner@, None))
            || exists |r: R, items: C::Entries| read.ensures((owner,), Ok(Some(r)))
                && valid.ensures((&r, owner), true)
                && #[trigger] entries.ensures((&r,), Ok(items))
                && final(catalog).saved() == old(catalog).saved().insert(owner@, Some(items))
        ),
        out matches Err(e) ==> final(catalog).saved() == old(catalog).saved() &&
            !old(catalog).saved().contains_key(owner@) && (
                read.ensures((owner,), Err(e))
                || exists |r: R| #[trigger] read.ensures((owner,), Ok(Some(r))) && (
                    valid.ensures((&r, owner), false) && invalid.ensures((), e)
                    || valid.ensures((&r, owner), true) && entries.ensures((&r,), Err(e))))
))]
fn cache_owner<C, R, E, G, V, I, F>(
    catalog: &mut C,
    owner: &str,
    read: G,
    valid: V,
    entries: I,
    invalid: F,
) -> Result<(), E>
where
    C: OwnerCatalog,
    G: FnOnce(&str) -> Result<Option<R>, E>,
    V: FnOnce(&R, &str) -> bool,
    I: FnOnce(&R) -> Result<C::Entries, E>,
    F: FnOnce() -> E,
{
    if !catalog.known(owner) {
        let records = if let Some(release) = read(owner)? {
            if !valid(&release, owner) {
                return Err(invalid());
            }
            Some(entries(&release)?)
        } else {
            None
        };
        catalog.save(owner, records);
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
trait ShardTransfer: Sized {
    type Entries;
    type File;
    type Error;
    spec fn failure(message: &str) -> Self::Error;
    spec fn directory(self, owner: &str) -> (Self, Result<Option<&Self::Entries>, Self::Error>);
    spec fn record<'a>(catalog: &'a Self::Entries, name: &str) -> Option<PhysicalAsset<'a>>;
    spec fn created(self) -> (Self, Result<Self::File, Self::Error>);
    spec fn downloaded(self, id: u64, file: Self::File) -> (Self, Result<(), Self::Error>);
    spec fn measured(self) -> (Self, Result<u64, Self::Error>);

    fn error(message: &'static str) -> (e: Self::Error)
        ensures e == Self::failure(message);
    fn lookup<'a>(&'a mut self, owner: &str) -> (r: Result<Option<&'a Self::Entries>, Self::Error>)
        ensures (*final(self), r) == old(self).directory(owner);
    fn asset<'a>(catalog: &'a Self::Entries, name: &str) -> (a: Option<PhysicalAsset<'a>>)
        ensures a == Self::record(catalog, name);
    fn create(&mut self) -> (r: Result<Self::File, Self::Error>)
        ensures (*final(self), r) == old(self).created();
    fn download(&mut self, id: u64, file: Self::File) -> (r: Result<(), Self::Error>)
        ensures (*final(self), r) == old(self).downloaded(id, file);
    fn length(&mut self) -> (r: Result<u64, Self::Error>)
        ensures (*final(self), r) == old(self).measured();
}

spec fn download_result<I: ShardTransfer>(io: I, id: u64, size: u64) -> (I, Result<(), I::Error>) {
    let (created, file) = io.created();
    match file {
        Err(e) => (created, Err(e)),
        Ok(handle) => if id == 0 { (created, Err(I::failure("invalid GitHub id"))) }
        else {
            let (sent, outcome) = created.downloaded(id, handle);
            match outcome {
                Err(e) => (sent, Err(e)),
                Ok(()) => {
                    let (after, result) = sent.measured();
                    (after, match result {
                        Err(e) => Err(e),
                        Ok(len) => if len == size { Ok(()) }
                            else { Err(I::failure("compiler asset length differs")) },
                    })
                },
            }
        },
    }
}

spec fn expected_shard<I: ShardTransfer>(
    io: I, row: &ArchiveFields, report: bool,
) -> (I, Result<(), I::Error>) {
    match row.version {
        None => (io, Err(I::failure("invalid version"))),
        Some(owner) => if !physical_tag(owner.spec_bytes(), report) {
            (io, Err(I::failure("invalid publication owner")))
        } else {
            let (after, lookup) = io.directory(owner);
            match lookup {
                Err(e) => (after, Err(e)),
                Ok(None) => (after, Err(I::failure("missing compiler release"))),
                Ok(Some(catalog)) => match row.asset {
                    None => (after, Err(I::failure("invalid asset"))),
                    Some(name) => match physical_metadata(row, I::record(catalog, name)) {
                        Err(e) => (after, Err(I::failure(e))),
                        Ok(id) => download_result(after, id, row.size),
                    }
                }
            }
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait ShardTransfer: Sized {
    type Entries;
    type File;
    type Error;
    fn error(message: &'static str) -> Self::Error;
    fn lookup(&mut self, owner: &str) -> Result<Option<&Self::Entries>, Self::Error>;
    fn asset<'a>(catalog: &'a Self::Entries, name: &str) -> Option<PhysicalAsset<'a>>;
    fn create(&mut self) -> Result<Self::File, Self::Error>;
    fn download(&mut self, id: u64, file: Self::File) -> Result<(), Self::Error>;
    fn length(&mut self) -> Result<u64, Self::Error>;
}

// In the original reader create_new precedes identifier(asset). An existing
// destination wins over an invalid id and is never truncated.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io), out) == expected_shard(*old(io), row, report)
))]
fn fetch_physical<I: ShardTransfer>(
    io: &mut I,
    row: &ArchiveFields<'_>,
    report: bool,
) -> Result<(), I::Error> {
    let Some(owner) = row.version else {
        return Err(I::error("invalid version"));
    };
    if !shard_owner(owner, report) {
        return Err(I::error("invalid publication owner"));
    }
    let Some(catalog) = io.lookup(owner)? else {
        return Err(I::error("missing compiler release"));
    };
    let Some(name) = row.asset else {
        return Err(I::error("invalid asset"));
    };
    let id = match shard_metadata(row, I::asset(catalog, name)) {
        Ok(id) => id,
        Err(message) => return Err(I::error(message)),
    };
    let file = io.create()?;
    let Some(id) = github_id(id) else {
        return Err(I::error("invalid GitHub id"));
    };
    io.download(id, file)?;
    if io.length()? != row.size {
        return Err(I::error("compiler asset length differs"));
    }
    Ok(())
}

// A duplicate name is an error even when the two GitHub rows are identical.
#[cfg(verus_keep_ghost)]
verus! {
trait AssetTable<'a, T: 'a> {
    type Error;
    spec fn inserted(&self) -> Seq<T>;
    fn insert(&mut self, item: &'a T) -> (r: Result<bool, Self::Error>)
        ensures r == Ok::<bool, Self::Error>(false) ==>
            final(self).inserted() == old(self).inserted().push(*item);
    fn duplicate(&self) -> Self::Error;
}
}

#[cfg(not(verus_keep_ghost))]
trait AssetTable<'a, T: 'a> {
    type Error;
    fn insert(&mut self, item: &'a T) -> Result<bool, Self::Error>;
    fn duplicate(&self) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r is Ok ==> final(output).inserted() == old(output).inserted() + items@,
))]
fn index_assets<'a, T, M: AssetTable<'a, T>>(
    items: &'a [T],
    output: &mut M,
) -> Result<(), M::Error> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(),
            output.inserted() == old(output).inserted() + items@.take(i as int),
        decreases items.len() - i,
    ))]
    while i < items.len() {
        if output.insert(&items[i])? {
            return Err(output.duplicate());
        }
        #[cfg(verus_keep_ghost)]
        proof! { vstd::assert_seqs_equal!(output.inserted(), old(output).inserted() + items@.take(i as int + 1)); }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(items@.take(i as int) == items@); }
    Ok(())
}

// The read callback performs the original gh request. No request is made
// until size, state and the numeric GitHub ID have passed in that order.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        forall|n: u64| #[trigger] read.requires((n,)),
        forall|bytes: &Vec<u8>| #[trigger] digest.requires((bytes,)),
        forall|msg: &str| #[trigger] error.requires((msg,)),
    ensures
        out matches Ok(data) ==> crate::publication_policy::metadata_fits(name, size) && uploaded && id != 0
            && read.ensures((id,), Ok(data)) && data@.len() == size
            && exists|actual: String| #[trigger] digest.ensures((&data,), actual)
                && actual@ == expected@,
        !crate::publication_policy::metadata_fits(name, size) || !uploaded || id == 0 ==> out is Err,
))]
fn release_bytes<E, R, H, F>(
    name: &str,
    size: u64,
    uploaded: bool,
    id: u64,
    expected: &str,
    read: R,
    digest: H,
    error: F,
) -> Result<Vec<u8>, E>
where
    R: FnOnce(u64) -> Result<Vec<u8>, E>,
    H: FnOnce(&Vec<u8>) -> String,
    F: FnOnce(&'static str) -> E,
{
    if !release_metadata_size(name, size) {
        return Err(error("invalid index size"));
    }
    if !uploaded {
        return Err(error("incomplete release asset"));
    }
    if id == 0 {
        return Err(error("invalid GitHub id"));
    }
    let data = read(id)?;
    if data.len() as u64 != size || digest(&data).as_str() != expected {
        return Err(error("Release asset readback differs from metadata"));
    }
    Ok(data)
}

const LIMIT: u64 = 128 * 1024 * 1024;

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires get.requires(()), length.requires(()), read.requires(()),
        forall|bytes: &Vec<u8>| #[trigger] digest.requires((bytes,)),
        forall|msg: &str| #[trigger] error.requires((msg,)),
    ensures
        out matches Ok(None) ==> get.ensures((), Ok(false)),
        out matches Ok(Some(data)) ==> get.ensures((), Ok(true))
            && length.ensures((), Ok(size)) && read.ensures((), Ok(data))
            && data@.len() == size
            && exists|actual: String| #[trigger] digest.ensures((&data,), actual) && actual@ == id@,
))]
fn catalog_bytes<E, G, L, R, H, F>(
    id: &str,
    size: u64,
    get: G,
    length: L,
    read: R,
    digest: H,
    error: F,
) -> Result<Option<Vec<u8>>, E>
where
    G: FnOnce() -> Result<bool, E>,
    L: FnOnce() -> Result<u64, E>,
    R: FnOnce() -> Result<Vec<u8>, E>,
    H: FnOnce(&Vec<u8>) -> String,
    F: FnOnce(&'static str) -> E,
{
    if !get()? {
        return Ok(None);
    }
    if length()? != size {
        return Err(error("compiler catalog length mismatch"));
    }
    let bytes = read()?;
    if bytes.len() as u64 != size || {
        let actual = digest(&bytes);
        let mismatch = actual.as_str() != id;
        #[cfg(verus_keep_ghost)]
        proof! {
            if !mismatch {
                assert(exists|value: String| #[trigger] digest.ensures((&bytes,), value) && value@ == id@) by {
                    assert(digest.ensures((&bytes,), actual) && actual@ == id@);
                }
            }
        }
        mismatch
    } {
        return Err(error("compiler catalog digest mismatch"));
    }
    Ok(Some(bytes))
}

// The binding is fixed at compilation. A cache failure never invokes the
// other implementation, including on a failed put or inventory request.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires sdk.requires(()), original.requires(()),
    ensures bound ==> sdk.ensures((), out), !bound ==> original.ensures((), out),
))]
fn cache_call<T, S: FnOnce() -> T, O: FnOnce() -> T>(bound: bool, sdk: S, original: O) -> T {
    if bound { sdk() } else { original() }
}

// Original GET: only an absent status is a timeout. Signal termination and
// exit 5 must propagate even if the invocation left a payload.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires failed.requires(()),
    ensures
        (out == Ok::<bool, E>(false)) == (code == Some(4i32)),
        (out == Ok::<bool, E>(true)) == (code == Some(0i32)),
        out matches Err(e) ==> failed.ensures((), e),
))]
fn get_exit<E, F: FnOnce() -> E>(code: Option<i32>, failed: F) -> Result<bool, E> {
    match code {
        Some(4) => Ok(false),
        Some(0) => Ok(true),
        _ => Err(failed()),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires hash.requires(()),
    ensures
        out == Ok::<bool, E>(true) ==> regular && len == size && size > 0
            && exists|pair: (u64, Vec<u8>)| #[trigger] hash.ensures((), Ok(pair))
                && pair.0 == size && pair.1@ == digest@,
        !regular || len != size ==> out == Ok::<bool, E>(false),
        out matches Err(e) ==> hash.ensures((), Err(e)),
))]
fn check_payload<E, H: FnOnce() -> Result<(u64, Vec<u8>), E>>(
    regular: bool,
    len: u64,
    size: u64,
    digest: &[u8],
    hash: H,
) -> Result<bool, E> {
    if !regular || len != size {
        return Ok(false);
    }
    let (actual, computed) = hash()?;
    Ok(payload_matches(size, actual, digest, &computed))
}

#[cfg_attr(verus_keep_ghost, verus_spec(warn =>
    requires put.requires(()),
    ensures
        warn ==> flag is Some && flag->Some_0@ == "1"@ && put.ensures((), false),
        !warn && flag is Some && flag->Some_0@ == "1"@ ==> put.ensures((), true),
))]
fn module_put_failed<P: FnOnce() -> bool>(flag: Option<&str>, put: P) -> bool {
    match flag {
        Some(value) => value == "1" && !put(),
        None => false,
    }
}

// The optional module cache cannot supply a trusted archive on its own.
#[cfg_attr(verus_keep_ghost, verus_spec(enabled => ensures
    enabled == (flag is Some && flag->Some_0@ == "1"@)
))]
fn module_cache_enabled(flag: Option<&str>) -> bool {
    match flag {
        Some(v) => v == "1",
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(hit =>
    requires fetch.requires(()), valid_archive.requires(()),
    ensures hit ==> enabled && fetch.ensures((), true) && valid_archive.ensures((), true),
        !hit ==> !enabled || fetch.ensures((), false) || valid_archive.ensures((), false),
))]
fn module_hit<G: FnOnce() -> bool, V: FnOnce() -> bool>(
    enabled: bool,
    fetch: G,
    valid_archive: V,
) -> bool {
    enabled && fetch() && valid_archive()
}

#[cfg_attr(verus_keep_ghost, verus_spec(hit => ensures
    hit == (verified == Ok::<bool, E>(true))
))]
fn optional_payload<E>(verified: Result<bool, E>) -> bool {
    matches!(verified, Ok(true))
}

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures
    120 <= seconds <= 1800,
    seconds == if size / 524288 >= 1680 { 1800 } else { 120 + size / 524288 }
))]
fn cache_get_seconds(size: u64) -> u64 {
    let blocks = size / 524288;
    if blocks >= 1680 { 1800 } else { 120 + blocks }
}

#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    retry == (attempt == 0 && time_left)
))]
fn retry_cache_timeout(attempt: u8, time_left: bool) -> bool {
    attempt == 0 && time_left
}

// #589 GET: a fresh staging directory belongs to each attempt. A timeout
// is the only result that can consume the second attempt. The executor owns
// the clock and the path handles, including cleanup when a stage is dropped.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires
        forall|c: C, n: u8| #[trigger] run.requires((c,n)),
        forall|p: &P| #[trigger] regular.requires((p,)),
        forall|p: &P| #[trigger] rename.requires((p,)),
        forall|msg: &str| #[trigger] error.requires((msg,)),
        time_left.requires(()), warn.requires(()),
    ensures
        out matches Ok(found) ==> exists|c: C, n: u8, result: (C,P,Option<bool>)|
            #[trigger] run.ensures((c,n), Ok(result)) && result.2 == Some(found)
            && ((n == 0 && c == command) || (n == 1 && time_left.ensures((), true) && warn.ensures((), ())
                && exists|prior: (C,P,Option<bool>)| #[trigger] run.ensures((command,0u8), Ok(prior))
                    && prior.0 == c && prior.2 is None))
            && (found ==> regular.ensures((&result.1,), Ok(true))
                && rename.ensures((&result.1,), Ok(()))),
))]
fn run_get<C, P, E, R, T, W, I, M, F>(
    command: C,
    run: R,
    time_left: T,
    warn: W,
    regular: I,
    rename: M,
    error: F,
) -> Result<bool, E>
where
    R: Fn(C, u8) -> Result<(C, P, Option<bool>), E>,
    T: Fn() -> bool,
    W: Fn(),
    I: FnOnce(&P) -> Result<bool, E>,
    M: FnOnce(&P) -> Result<(), E>,
    F: FnOnce(&'static str) -> E,
{
    let mut attempt = 0u8;
    let mut next = command;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            attempt <= 1,
            attempt == 0 ==> next == command,
            attempt == 1 ==> time_left.ensures((), true) && warn.ensures((), ())
                && exists|prior: (C,P,Option<bool>)| #[trigger] run.ensures((command,0u8), Ok(prior))
                    && prior.0 == next && prior.2 is None,
            forall|c: C, n: u8| #[trigger] run.requires((c,n)),
            forall|p: &P| #[trigger] regular.requires((p,)),
            forall|p: &P| #[trigger] rename.requires((p,)),
            forall|msg: &str| #[trigger] error.requires((msg,)),
            time_left.requires(()), warn.requires(()),
        decreases 1 - attempt,
    ))]
    loop {
        let (returned, payload, status) = run(next, attempt)?;
        let Some(found) = status else {
            if retry_cache_timeout(attempt, time_left()) {
                warn();
                next = returned;
                attempt += 1;
                continue;
            }
            return Err(error("compiler cache GET timed out"));
        };
        if !found {
            return Ok(false);
        }
        if !regular(&payload)? {
            return Err(error("invalid compiler cache payload"));
        }
        rename(&payload)?;
        return Ok(true);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (supported && regular && expected > 0 && actual == expected)
))]
fn archive_allowed(supported: bool, regular: bool, expected: u64, actual: u64) -> bool {
    supported && regular && expected > 0 && actual == expected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (regular && listed_once)))]
fn inventory_entry(regular: bool, listed_once: bool) -> bool {
    regular && listed_once
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && expected == written)
))]
fn staged_output(regular: bool, expected: u64, written: u64) -> bool {
    regular && expected == written
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (verified && pending == 0)
))]
fn stage_complete(verified: bool, pending: usize) -> bool {
    verified && pending == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (plugin || variants || conditional)
))]
fn backend_required(plugin: bool, variants: bool, conditional: bool) -> bool {
    plugin || variants || conditional
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (complete && matching && valid)
))]
fn backend_checked(complete: bool, matching: bool, valid: bool) -> bool {
    complete && matching && valid
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (trace && (has_extra || conditional || plugin))
))]
fn compare_trace(trace: bool, has_extra: bool, conditional: bool, plugin: bool) -> bool {
    trace && (has_extra || conditional || plugin)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (conflicts == 0)
))]
fn restore_module(conflicts: usize) -> bool {
    conflicts == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!primary && !root)
))]
fn distinct_overlay(primary: bool, root: bool) -> bool {
    !primary && !root
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && unchanged && bytes == copied)
))]
fn packable(regular: bool, unchanged: bool, bytes: u64, copied: u64) -> bool {
    regular && unchanged && bytes == copied
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (lane < count && assigned && unique)
))]
fn owns_shard(lane: usize, count: usize, assigned: bool, unique: bool) -> bool {
    lane < count && assigned && unique
}

#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip == (starter || (!exists && count >= 900))
))]
fn occupied_part(exists: bool, starter: bool, count: usize) -> bool {
    starter || (!exists && count >= 900)
}

enum Unavailable {
    Retry,
    Rebuild,
    Skip,
    Missing,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Retry) == (coherent && conflict),
    (choice is Rebuild) == !coherent,
    (choice is Skip) == (coherent && !conflict && candidate),
    (choice is Missing) == (coherent && !conflict && !candidate)
))]
fn unavailable(coherent: bool, conflict: bool, candidate: bool) -> Unavailable {
    if !coherent {
        Unavailable::Rebuild
    } else if conflict {
        Unavailable::Retry
    } else if candidate {
        Unavailable::Skip
    } else {
        Unavailable::Missing
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (reserve as int + needed as int <= available as int)
))]
fn restore_space(available: u64, reserve: u64, needed: u64) -> bool {
    available >= reserve && available - reserve >= needed
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!facts && (!report || combined))
))]
fn archive_flags(combined: bool, report: bool, facts: bool) -> bool {
    !facts && (!report || combined)
}

#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
verus! {
type PathText = Seq<char>;
trait ArchivePaths: Sized {
    spec fn names(&self) -> Set<PathText>;
    fn empty() -> (out:Self) ensures out.names() == Set::<PathText>::empty();
    fn add(&mut self, path:String)
        ensures final(self).names() == old(self).names().insert(path@);
}
spec fn path_prefix(root: PathText) -> PathText {
    if root == "."@ { Seq::empty() } else { root.push('/') }
}
spec fn path_stem(name: PathText) -> PathText {
    name.map_values(|c:char| if c == '.' { '/' } else { c })
}
spec fn companions(s: Set<PathText>, file: PathText) -> Set<PathText> {
    s.insert(file).insert(file + ".hash"@).insert(file + ".trace"@)
}
spec fn plugin_files(
    before: Set<PathText>, name: PathText, root: PathText, portable: bool, host: PathText,
) -> Set<PathText> {
    let p = path_prefix(root);
    let obj = companions(before, p + "ir/"@ + path_stem(name) + ".c.o.export"@);
    if name == "OmegaChecks.InitCompiler"@ {
        let linux = if portable || host == "so"@ {
            companions(obj, p + "lib/libtrureturing_OmegaChecks_InitCompiler.so"@)
        } else { obj };
        let mac = if portable || host == "dylib"@ {
            companions(linux, p + "lib/libtrureturing_OmegaChecks_InitCompiler.dylib"@)
        } else { linux };
        if portable || host == "dll"@ {
            companions(mac, p + "lib/trureturing_OmegaChecks_InitCompiler.dll"@)
        } else { mac }
    } else { obj }
}
}

#[cfg(not(verus_keep_ghost))]
trait ArchivePaths: Sized {
    fn empty() -> Self;
    fn add(&mut self, path: String);
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == path_prefix(root@)))]
fn build_prefix(root: &str) -> String {
    let mut out = String::new();
    if root != "." {
        out.push_str(root);
        out.push('/');
    }
    out
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out@ == path_stem(name@)))]
fn module_stem(name: &str) -> String {
    let mut chars = name.chars();
    let mut stem = String::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant stem@ + path_stem(chars.remaining()) == path_stem(name@),
        decreases chars.remaining().len()
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let left: Ghost<Seq<char>> = verus_exec_expr!(Ghost(chars.remaining()));
        let Some(c) = chars.next() else {
            #[cfg(verus_keep_ghost)]
            proof! { vstd::assert_seqs_equal!(path_stem(left@), Seq::<char>::empty()); }
            return stem;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(path_stem(left@),
                seq![if c == '.' { '/' } else { c }] + path_stem(chars.remaining()));
        }
        stem.push(if c == '.' { '/' } else { c });
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(path => ensures path@ == base@ + suffix@))]
fn with_suffix(base: &str, suffix: &str) -> String {
    let mut path = String::new();
    path.push_str(base);
    path.push_str(suffix);
    path
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(paths).names() == companions(old(paths).names(), file@)
))]
fn add_companions<P: ArchivePaths>(paths: &mut P, file: String) {
    let hash = with_suffix(&file, ".hash");
    let trace = with_suffix(&file, ".trace");
    paths.add(file);
    paths.add(hash);
    paths.add(trace);
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(paths).names() == plugin_files(old(paths).names(), name@, root@, portable, host@)
))]
fn add_plugin_paths<P: ArchivePaths>(paths: &mut P, name: &str, root: &str, portable: bool, host: &str) {
    let prefix = build_prefix(root);
    let mut object = with_suffix(&prefix, "ir/");
    object.push_str(&module_stem(name));
    object.push_str(".c.o.export");
    add_companions(paths, object);
    if name == "OmegaChecks.InitCompiler" {
        if portable || host == "so" {
            add_companions(paths, with_suffix(&prefix, "lib/libtrureturing_OmegaChecks_InitCompiler.so"));
        }
        if portable || host == "dylib" {
            add_companions(paths, with_suffix(&prefix, "lib/libtrureturing_OmegaChecks_InitCompiler.dylib"));
        }
        if portable || host == "dll" {
            add_companions(paths, with_suffix(&prefix, "lib/trureturing_OmegaChecks_InitCompiler.dll"));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(paths => ensures
    paths.names() == plugin_files(Set::empty(), name@, root@, portable, host@)
))]
fn plugin_inventory<P: ArchivePaths>(name: &str, root: &str, portable: bool, host: &str) -> P {
    let mut paths = P::empty();
    add_plugin_paths(&mut paths, name, root, portable, host);
    paths
}

// First collect build variants, then validate their path components. Reversing
// those phases changes which error wins on a malformed archive.
#[cfg(verus_keep_ghost)]
verus! {
spec fn clean_at(s:Seq<u8>, i:int) -> bool {
    &&& s[i] != 0 && s[i] != 92
    &&& (s[i] != 47 || (i + 1 < s.len() && s[i+1] != 47))
    &&& (i == 0 || s[i-1] == 47) ==> (
        s[i] != 47 && (s[i] == 46 ==> (
            i+1 < s.len() && s[i+1] != 47 &&
            (s[i+1] == 46 ==> i+2 < s.len() && s[i+2] != 47))))
}
spec fn build_root(root:&str) -> bool {
    let s = root.spec_bytes();
    root@ == "."@ || (s.len() > 0 && forall|i:int| 0 <= i < s.len() ==> #[trigger] clean_at(s,i))
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok == build_root(root)))]
fn valid_build_root(root: &str) -> bool {
    if root == "." {
        return true;
    }
    let s = root.as_bytes();
    if s.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(), s@ == root.spec_bytes(), root@ != "."@, s.len() > 0,
            forall |j:int| 0 <= j < i ==> #[trigger] clean_at(s@,j),
        decreases s.len()-i,
    ))]
    while i < s.len() {
        let c = s[i];
        if c == 0 || c == b'\\'
            || (c == b'/' && (i + 1 == s.len() || s[i + 1] == b'/'))
        {
            #[cfg(verus_keep_ghost)]
            proof! { if build_root(root) { assert(clean_at(s@,i as int)); } }
            return false;
        }
        if i == 0 || s[i - 1] == b'/' {
            if c == b'/' || (c == b'.' && (i + 1 == s.len()
                || s[i + 1] == b'/'
                || (s[i + 1] == b'.' && (i + 2 == s.len() || s[i + 2] == b'/'))))
            {
                #[cfg(verus_keep_ghost)]
                proof! { if build_root(root) { assert(clean_at(s@,i as int)); } }
                return false;
            }
        }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn add_hash(paths:Set<PathText>, file:PathText) -> Set<PathText> {
    paths.insert(file + ".hash"@).insert(file)
}
spec fn build_files(paths:Set<PathText>, root:PathText, stem:PathText) -> Set<PathText> {
    let prefix = path_prefix(root);
    let lib = prefix + "lib/lean/"@ + stem;
    let ir = prefix + "ir/"@ + stem;
    let p = add_hash(paths, lib + ".olean"@);
    let p = add_hash(p, lib + ".olean.server"@);
    let p = add_hash(p, lib + ".olean.private"@);
    let p = add_hash(p, lib + ".ilean"@);
    let p = add_hash(p, lib + ".ir"@);
    let p = add_hash(p, lib + ".ir.sig"@);
    let p = add_hash(p, lib + ".trace"@);
    let p = add_hash(p, ir + ".c"@);
    add_hash(p, ir + ".bc"@)
}
}
#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(paths).names() == add_hash(old(paths).names(), base@ + suffix@)
))]
fn add_build_file<P: ArchivePaths>(paths: &mut P, base: &str, suffix: &str) {
    let file = with_suffix(base, suffix);
    paths.add(with_suffix(&file, ".hash"));
    paths.add(file);
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(paths).names() == build_files(old(paths).names(), root@, stem@)
))]
fn add_build_files<P: ArchivePaths>(paths: &mut P, root: &str, stem: &str) {
    let prefix = build_prefix(root);
    let mut lib = with_suffix(&prefix, "lib/lean/");
    lib.push_str(stem);
    let mut ir = with_suffix(&prefix, "ir/");
    ir.push_str(stem);
    add_build_file(paths, &lib, ".olean");
    add_build_file(paths, &lib, ".olean.server");
    add_build_file(paths, &lib, ".olean.private");
    add_build_file(paths, &lib, ".ilean");
    add_build_file(paths, &lib, ".ir");
    add_build_file(paths, &lib, ".ir.sig");
    add_build_file(paths, &lib, ".trace");
    add_build_file(paths, &ir, ".c");
    add_build_file(paths, &ir, ".bc");
}

struct MemberFiles<'a, V> {
    plugin: Option<Option<bool>>,
    report: Option<Option<bool>>,
    facts: bool,
    primary: Option<&'a str>,
    extras: Option<Option<&'a [V]>>,
    paths: Option<&'a [V]>,
}

type BuildRoots<'a> = std::collections::BTreeSet<&'a str>;

#[cfg(verus_keep_ghost)]
verus! {
trait MemberFile: Sized {
    spec fn text(&self) -> Option<&str>;
    spec fn ordered<'a>(roots:Set<&'a str>) -> Seq<&'a str>;
    fn as_text(&self) -> (s: Option<&str>) ensures s == self.text();
    fn roots<'a>(primary:&'a str) -> (r:BuildRoots<'a>) ensures r@ == set![primary];
    fn insert_root<'a>(roots:&mut BuildRoots<'a>, root:&'a str) -> (added:bool)
        ensures added == !old(roots)@.contains(root), final(roots)@ == old(roots)@.insert(root);
    fn ordered_roots<'a>(roots:BuildRoots<'a>) -> (rows:Vec<&'a str>)
        ensures rows@ == Self::ordered(roots@), rows@.to_set() == roots@,
            forall|i:int,j:int| 0<=i<j<rows.len() ==>
                (#[trigger] rows@[i])@!=(#[trigger] rows@[j])@ &&
                crate::compiler_keys::runtime::before(rows@[i]@,rows@[j]@);
}

spec fn included<V:MemberFile>(items:Seq<V>, path:PathText) -> bool {
    exists|i:int| 0 <= i < items.len() && (#[trigger] items[i].text()) is Some
        && items[i].text().unwrap()@ == path
}

spec fn collect_roots<'a,V:MemberFile>(
    roots:Set<&'a str>, rest:Seq<V>
) -> Result<Set<&'a str>, &'static str>
    decreases rest.len()
{
    if rest.len() == 0 { Ok(roots) }
    else { match rest[0].text() {
        None => Err("invalid build root"),
        Some(root) => if root@ == "."@ || roots.contains(root) {
            Err("duplicate compiler build root")
        } else { collect_roots(roots.insert(root), rest.drop_first()) }
    }}
}

spec fn root_paths(roots:Seq<&str>, stem:PathText, paths:Set<PathText>)
    -> Result<Set<PathText>, &'static str>
    decreases roots.len()
{
    if roots.len() == 0 { Ok(paths) }
    else if !build_root(roots[0]) { Err("invalid compiler build root") }
    else { root_paths(roots.drop_first(), stem, build_files(paths,roots[0]@,stem)) }
}
}

#[cfg(not(verus_keep_ghost))]
trait MemberFile: Sized {
    fn as_text(&self) -> Option<&str>;
    fn roots(primary: &str) -> BuildRoots<'_>;
    fn insert_root<'a>(roots: &mut BuildRoots<'a>, root: &'a str) -> bool;
    fn ordered_roots(roots: BuildRoots<'_>) -> Vec<&str>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures found == included(items@, path@)))]
fn lists_path<V: MemberFile>(items: &[V], path: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= items.len(), forall|j:int| 0 <= j < i ==>
            (#[trigger] items@[j].text()) is Some ==> items@[j].text().unwrap()@ != path@,
        decreases items.len()-i,
    ))]
    while i < items.len() {
        if let Some(value) = items[i].as_text() {
            if value == path {
                #[cfg(verus_keep_ghost)]
                proof! { assert(items@[i as int].text().unwrap()@ == path@); }
                return true;
            }
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    collect_roots(set![primary],extra@) == match out {
        Ok(roots) => Ok(roots@), Err(e) => Err(e),
    }
))]
fn collect_builds<'a, V: MemberFile>(
    primary: &'a str, extra: &'a [V],
) -> Result<BuildRoots<'a>, &'static str> {
    let mut roots = V::roots(primary);
    #[cfg(verus_keep_ghost)]
    proof! { assert(extra@.skip(0) == extra@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= extra.len(),
            collect_roots(set![primary],extra@) == collect_roots(roots@,extra@.skip(i as int)),
        decreases extra.len()-i,
    ))]
    while i < extra.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest = extra@.skip(i as int);
            assert(rest[0] == extra@[i as int]);
            assert(rest.drop_first() == extra@.skip(i as int + 1));
        }
        let root = extra[i].as_text().ok_or("invalid build root")?;
        if root == "." || !V::insert_root(&mut roots, root) {
            return Err("duplicate compiler build root");
        }
        i += 1;
    }
    Ok(roots)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    root_paths(roots@,stem@,Set::empty()) == match out {
        Ok(files) => Ok(files.names()), Err(e) => Err(e),
    }
))]
fn build_inventory<P: ArchivePaths>(roots: &[&str], stem: &str) -> Result<P, &'static str> {
    let mut files = P::empty();
    #[cfg(verus_keep_ghost)]
    proof! { assert(roots@.skip(0) == roots@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= roots.len(),
            root_paths(roots@,stem@,Set::empty()) ==
                root_paths(roots@.skip(i as int),stem@,files.names()),
        decreases roots.len()-i,
    ))]
    while i < roots.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest = roots@.skip(i as int);
            assert(rest[0] == roots@[i as int]);
            assert(rest.drop_first() == roots@.skip(i as int + 1));
        }
        let root = roots[i];
        if !valid_build_root(root) {
            return Err("invalid compiler build root");
        }
        add_build_files(&mut files, root, stem);
        i += 1;
    }
    Ok(files)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn listed_report<V:MemberFile>(
    paths:Set<PathText>, files:Option<&[V]>, name:PathText,
) -> Result<Set<PathText>, &'static str> {
    let zip = "lean-inspector/modules/"@ + name + ".zip"@;
    match files {
        None => Err("missing report paths"),
        Some(rows) => if included(rows@,zip) && included(rows@,zip+".hash"@)
            && included(rows@,zip+".trace"@) {
            Ok(companions(paths,zip))
        } else { Err("incomplete combined report inventory") }
    }
}

spec fn expected_files<V:MemberFile>(
    name:PathText, row:&MemberFiles<V>, combined:bool, portable:bool, host:PathText,
) -> Result<Set<PathText>, &'static str> {
    let plugin = row.plugin.unwrap_or(Some(false));
    let report = row.report.unwrap_or(Some(false));
    if plugin is None || report is None { Err("invalid compiler archive flag") }
    else if row.facts || (report.unwrap() && !combined) { Err("unexpected report in compiler shard") }
    else if row.primary is None { Err("invalid build") }
    else if row.extras == Some(None) { Err("invalid build variants") }
    else {
        let primary = row.primary.unwrap();
        let extra = if row.extras is None { Seq::empty() } else { row.extras.unwrap().unwrap()@ };
        match collect_roots(set![primary],extra) {
            Err(e) => Err(e),
            Ok(roots) => match root_paths(V::ordered(roots),path_stem(name),Set::empty()) {
                Err(e) => Err(e),
                Ok(base) => {
                    let allowed = if plugin.unwrap() && (portable || extra.len()==0) {
                        plugin_files(base,name,primary@,portable,host)
                    } else { base };
                    if report.unwrap() { listed_report(allowed,row.paths,name) } else { Ok(allowed) }
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    listed_report(old(paths).names(),files,name@) == match out {
        Ok(()) => Ok(final(paths).names()), Err(e) => Err(e),
    }
))]
fn include_report<P: ArchivePaths, V: MemberFile>(
    paths: &mut P, files: Option<&[V]>, name: &str,
) -> Result<(), &'static str> {
    let files = files.ok_or("missing report paths")?;
    let mut zip = with_suffix("lean-inspector/modules/", name);
    zip.push_str(".zip");
    if !lists_path(files, &zip)
        || !lists_path(files, &with_suffix(&zip, ".hash"))
        || !lists_path(files, &with_suffix(&zip, ".trace"))
    {
        return Err("incomplete combined report inventory");
    }
    add_companions(paths, zip);
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    expected_files(name@,row,combined,portable,host@) == match out {
        Ok(files) => Ok(files.names()), Err(e) => Err(e),
    }
))]
fn declared_inventory<P: ArchivePaths, V: MemberFile>(
    name: &str, row: &MemberFiles<'_, V>, combined: bool, portable: bool, host: &str,
) -> Result<P, &'static str> {
    let plugin = row.plugin.unwrap_or(Some(false)).ok_or("invalid compiler archive flag")?;
    let report = row.report.unwrap_or(Some(false)).ok_or("invalid compiler archive flag")?;
    if !archive_flags(combined, report, row.facts) {
        return Err("unexpected report in compiler shard");
    }
    let primary = row.primary.ok_or("invalid build")?;
    let extra: &[V] = match row.extras {
        None => &[],
        Some(entries) => entries.ok_or("invalid build variants")?,
    };
    let roots = V::ordered_roots(collect_builds(primary, extra)?);
    let stem = module_stem(name);
    let mut allowed = build_inventory(&roots, &stem)?;
    // A portable archive may contain unselected siblings built on other hosts.
    if plugin && (portable || extra.is_empty()) {
        add_plugin_paths(&mut allowed, name, primary, portable, host);
    }
    if report {
        include_report(&mut allowed, row.paths, name)?;
    }
    Ok(allowed)
}

// Keep the request order within each owner. Traversal between owners is
// the original BTreeMap order, including which failure is observed first.
use crate::staged_compiler::ReleaseRow;
type MemberNames = std::collections::BTreeSet<String>;
type OwnerGroups<'a> = std::collections::BTreeMap<&'a str, Vec<String>>;
type OwnerBatch<'a> = (&'a str, Vec<String>);
type Materialized<V> = std::collections::BTreeMap<String, V>;
type RestoreResult<V, T> = Result<T, <V as ReleaseRow>::Fault>;

struct RestoreInputs<'a, V> {
    modules: &'a V,
    owners: &'a V,
    fallbacks: &'a V,
    rows: &'a V,
    coherent: Option<Option<bool>>,
    candidates: bool,
    alternate: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
type Grouped = Map<PathText,Seq<PathText>>;
trait RestoreJson: ReleaseRow {
    spec fn invalid_owner(name:PathText) -> Self::Fault;
    spec fn byte_count(&self) -> Option<u64>;
    fn bad_owner(name:&str) -> (e:Self::Fault) ensures e==Self::invalid_owner(name@);
    fn archive_size(&self) -> (n:Option<u64>) ensures n==self.byte_count();
    fn remember(names:&mut MemberNames, name:String) -> (new:bool)
        ensures new == !old(names).deep_view().contains(name@),
            final(names).deep_view()==old(names).deep_view().insert(name@),
            // The returned native set has a BTreeSet::len representable as usize.
            final(names).deep_view().len()<=usize::MAX;
    fn present(names:&MemberNames, name:&str) -> (yes:bool)
        ensures yes == names.deep_view().contains(name@);
    fn append<'a>(groups:&mut OwnerGroups<'a>, owner:&'a str, name:String)
        ensures final(groups).deep_view() == add_member(old(groups).deep_view(),owner@,name@);
}

spec fn add_member(groups:Grouped, owner:PathText, name:PathText)
    -> Grouped {
    let prior = if groups.contains_key(owner) { groups[owner] } else { Seq::empty() };
    groups.insert(owner, prior.push(name))
}

spec fn initial_members<V:RestoreJson>(modules:&V, prior:Set<PathText>, left:Seq<String>)
    -> RestoreResult<V, Set<PathText>>
    decreases left.len()
{
    if left.len()==0 { Ok(prior) }
    else if modules.item(left[0]@) is None || prior.contains(left[0]@) {
        Err(V::diagnostic("invalid installed compiler member"@))
    } else { initial_members(modules,prior.insert(left[0]@),left.drop_first()) }
}

spec fn by_owner<'a,V:RestoreJson>(
    modules:&V, owners:&'a V, rows:&V, installed:Set<PathText>,
    seen:Set<PathText>, grouped:Grouped, left:Seq<String>,
) -> RestoreResult<V,Grouped>
    decreases left.len()
{
    if left.len()==0 { Ok(grouped) } else {
        let name=left[0];
        match owners.at(name@).as_name() {
            None => Err(V::invalid_owner(name@)),
            Some(key) => if modules.item(name@) is None || seen.contains(name@) || rows.item(key@) is None {
                Err(V::diagnostic("invalid requested compiler member"@))
            } else {
                let next=if installed.contains(name@) { grouped } else { add_member(grouped,key@,name@) };
                by_owner(modules,owners,rows,installed,seen.insert(name@),next,left.drop_first())
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait RestoreJson: ReleaseRow {
    fn bad_owner(name: &str) -> Self::Fault;
    fn archive_size(&self) -> Option<u64>;
    fn remember(names: &mut MemberNames, name: String) -> bool;
    fn present(names: &MemberNames, name: &str) -> bool;
    fn append<'a>(groups: &mut OwnerGroups<'a>, owner: &'a str, name: String);
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    initial_members(modules,Set::empty(),names@) == match out {
        Err(e)=>Err(e), Ok(installed)=>Ok(installed.deep_view()),
    },
))]
fn installed_members<V: RestoreJson>(
    modules: &V, names: Vec<String>,
) -> RestoreResult<V, MemberNames> {
    let mut installed = MemberNames::new();
    let mut it = names.into_iter();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(installed.deep_view() == Set::<PathText>::empty());
        assert(it.remaining() == names@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant initial_members(modules,Set::empty(),names@)
            == initial_members(modules,installed.deep_view(),it.remaining()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(name) = it.next() else { return Ok(installed) };
        if !modules.has_field(name.as_str()) || !V::remember(&mut installed, name) {
            return Err(V::problem("invalid installed compiler member"));
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    by_owner(modules,owners,rows,installed.deep_view(),Set::empty(),Map::empty(),names@) ==
        match out { Err(e)=>Err(e), Ok(groups)=>Ok(groups.deep_view()) },
))]
fn group_members<'a, V: RestoreJson>(
    modules: &V, owners: &'a V, rows: &V, installed: &MemberNames, names: Vec<String>,
) -> RestoreResult<V, OwnerGroups<'a>> {
    let mut seen = MemberNames::new();
    let mut groups = OwnerGroups::new();
    let mut it = names.into_iter();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(seen.deep_view() == Set::<PathText>::empty());
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(groups);
        assert(groups.deep_view().dom() == Set::<PathText>::empty());
        assert(groups.deep_view() == Grouped::empty());
        assert(it.remaining() == names@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant by_owner(modules,owners,rows,installed.deep_view(),Set::empty(),Map::empty(),names@)
            == by_owner(modules,owners,rows,installed.deep_view(),seen.deep_view(),groups.deep_view(),it.remaining()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(name) = it.next() else { return Ok(groups) };
        let Some(key) = owners.text_field(name.as_str()) else {
            return Err(V::bad_owner(name.as_str()));
        };
        if !modules.has_field(name.as_str()) || !V::remember(&mut seen, name.clone())
            || !rows.has_field(key)
        {
            return Err(V::problem("invalid requested compiler member"));
        }
        if !V::present(installed, name.as_str()) {
            V::append(&mut groups, key, name);
        }
    }
}

struct Applied<V> {
    restored: Materialized<V>,
    skipped: MemberNames,
    rebuild: MemberNames,
}

#[cfg(verus_keep_ghost)]
verus! {
struct Changes<V> {
    restored: Map<String,V>,
    skipped: Set<String>,
    rebuild: Set<String>,
}
impl<V> Applied<V> {
    spec fn changes(&self) -> Changes<V> {
        Changes { restored:self.restored@, skipped:self.skipped@, rebuild:self.rebuild@ }
    }
}
impl<V> Changes<V> {
    spec fn add(self, records:Map<String,V>) -> Self {
        Self { restored:self.restored.union_prefer_right(records), ..self }
    }
    spec fn skip(self, names:Seq<String>) -> Self {
        Self { skipped:self.skipped.union(names.to_set()), ..self }
    }
    spec fn build(self, names:Seq<String>) -> Self {
        Self { rebuild:self.rebuild.union(names.to_set()), ..self }
    }
}

trait RestoreFields: RestoreJson {
    spec fn records(&self) -> RestoreResult<Self, Materialized<Self>>;
    spec fn names(&self) -> RestoreResult<Self, Vec<String>>;
    spec fn receipt(installed:Set<PathText>, sets:Changes<Self>) -> Self;

    fn restored(&mut self) -> (r:RestoreResult<Self, Materialized<Self>>)
        ensures r==old(self).at("restored"@).records(),
            final(self).at("skipped"@)==old(self).at("skipped"@),
            final(self).at("conflicts"@)==old(self).at("conflicts"@);
    fn take_names(&mut self, key:&str) -> (r:RestoreResult<Self, Vec<String>>)
        ensures r==old(self).at(key@).names(),
            key@!="conflicts"@ ==> final(self).at("conflicts"@)==old(self).at("conflicts"@);
    fn merge(rows:&mut Materialized<Self>, extra:Materialized<Self>)
        ensures final(rows)@==old(rows)@.union_prefer_right(extra@);
    fn extend(names:&mut MemberNames, extra:Vec<String>)
        ensures final(names)@==old(names)@.union(extra@.to_set());
    fn include_keys(names:&mut MemberNames, rows:&Materialized<Self>)
        ensures final(names).deep_view()==old(names).deep_view().union(rows@.dom().map(|s:String|s@));
    fn report(installed:MemberNames, applied:Applied<Self>) -> (out:Self)
        ensures out==Self::receipt(installed.deep_view(),applied.changes());
}

spec fn empty_list<V:RestoreFields>(v:&V) -> bool {
    v.list() is Some && v.list().unwrap().len()==0
}
spec fn restored_once<V:RestoreFields>(prior:Changes<V>, result:V)
    -> RestoreResult<V,(Changes<V>,Vec<String>)> {
    match result.at("restored"@).records() {
        Err(e)=>Err(e),
        Ok(entries)=>match result.at("skipped"@).names() {
            Err(e)=>Err(e),
            Ok(skipped)=>match result.at("conflicts"@).names() {
                Err(e)=>Err(e),
                Ok(conflicts)=>Ok((prior.add(entries@).skip(skipped@),conflicts)),
            }
        }
    }
}
spec fn restored_twice<V:RestoreFields>(prior:Changes<V>, result:V) -> RestoreResult<V,Changes<V>> {
    if !empty_list(result.at("conflicts"@)) || !empty_list(result.at("skipped"@)) {
        Err(V::diagnostic("failed to restore pinned compiler artifact"@))
    } else {
        match result.at("restored"@).records() {
            Err(e)=>Err(e), Ok(entries)=>Ok(prior.add(entries@)),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait RestoreFields: RestoreJson {
    fn restored(&mut self) -> RestoreResult<Self, Materialized<Self>>;
    fn take_names(&mut self, key: &str) -> RestoreResult<Self, Vec<String>>;
    fn merge(rows: &mut Materialized<Self>, extra: Materialized<Self>);
    fn extend(names: &mut MemberNames, extra: Vec<String>);
    fn include_keys(names: &mut MemberNames, rows: &Materialized<Self>);
    fn report(installed: MemberNames, applied: Applied<Self>) -> Self;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    restored_once(before.changes(),data)==match out {
        Err(e)=>Err(e), Ok((after,conflicts))=>Ok((after.changes(),conflicts)),
    }
))]
fn initial_install<V: RestoreFields>(
    before: Applied<V>, data: V,
) -> RestoreResult<V, (Applied<V>, Vec<String>)> {
    let mut applied = before;
    let mut result = data;
    V::merge(&mut applied.restored, result.restored()?);
    V::extend(&mut applied.skipped, result.take_names("skipped")?);
    let conflicts = result.take_names("conflicts")?;
    Ok((applied, conflicts))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out==empty_list(value)))]
fn empty_array<V: RestoreFields>(value: &V) -> bool {
    match value.array() {
        Some(list) => list.is_empty(),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    restored_twice(before.changes(),data)==match out {
        Err(e)=>Err(e), Ok(after)=>Ok(after.changes()),
    }
))]
fn retried_install<V: RestoreFields>(
    before: Applied<V>, data: V,
) -> RestoreResult<V, Applied<V>> {
    let mut applied = before;
    let mut retry = data;
    if !empty_array(retry.get_field("conflicts")) || !empty_array(retry.get_field("skipped")) {
        return Err(V::problem("failed to restore pinned compiler artifact"));
    }
    V::merge(&mut applied.restored, retry.restored()?);
    Ok(applied)
}

// Environment, file, transport and archive calls are effects. A group owns its
// scratch directory until both installation attempts (if needed) are finished.
#[cfg(verus_keep_ghost)]
verus! {
trait RestoreIo<V:RestoreFields>: Sized {
    type Location;
    type Scratch;
    type Archive;
    spec fn cwd(self) -> (Self,RestoreResult<V,Self::Location>);
    spec fn safe(self,dir:&Self::Location) -> (Self,RestoreResult<V,bool>);
    spec fn create(self,dir:&Self::Location) -> (Self,RestoreResult<V,Self::Scratch>);
    spec fn space(self,temp:&Self::Scratch,size:u64) -> (Self,RestoreResult<V,()>);
    spec fn get(self,row:&V,temp:&Self::Scratch) -> (Self,RestoreResult<V,Option<Self::Archive>>);
    spec fn installed(self,dir:&Self::Location,key:&str,archive:&Self::Archive,
        names:Seq<String>,candidates:bool,verify_outputs:bool,replace:bool) -> (Self,RestoreResult<V,V>);
    spec fn verified(self,source:&str) -> (Self,RestoreResult<V,()>);
    spec fn cleared(self,dir:&Self::Location,names:Seq<String>,modules:&V) -> (Self,RestoreResult<V,()>);

    fn location(&mut self) -> (r:RestoreResult<V,Self::Location>)
        ensures (*final(self),r)==old(self).cwd();
    fn is_directory(&mut self,dir:&Self::Location) -> (r:RestoreResult<V,bool>)
        ensures (*final(self),r)==old(self).safe(dir);
    fn scratch(&mut self,dir:&Self::Location) -> (r:RestoreResult<V,Self::Scratch>)
        ensures (*final(self),r)==old(self).create(dir);
    fn check_space(&mut self,temp:&Self::Scratch,size:u64) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).space(temp,size);
    fn download(&mut self,row:&V,temp:&Self::Scratch) -> (r:RestoreResult<V,Option<Self::Archive>>)
        ensures (*final(self),r)==old(self).get(row,temp);
    fn install(&mut self,dir:&Self::Location,key:&str,archive:&Self::Archive,
        names:Vec<String>,candidates:bool,verify_outputs:bool,replace:bool) -> (r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).installed(dir,key,archive,names@,candidates,verify_outputs,replace);
    fn verify(&mut self,source:&str) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).verified(source);
    fn clear(&mut self,dir:&Self::Location,names:&[String],modules:&V) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).cleared(dir,names@,modules);
}

spec fn installation<V:RestoreFields,I:RestoreIo<V>>(
    io:I, dir:&I::Location, source:&str, modules:&V, owner:&str, archive:&I::Archive,
    names:Seq<String>, coherent:bool, candidates:bool, prior:Changes<V>,
) -> (I,RestoreResult<V,Changes<V>>) {
    let (read,data)=io.installed(dir,owner,archive,names,candidates,true,true);
    match data {
        Err(e)=>(read,Err(e)),
        Ok(v)=>match restored_once(prior,v) {
            Err(e)=>(read,Err(e)),
            Ok((after,conflicts))=>if conflicts.len()==0 { (read,Ok(after)) } else {
                let (checked,status)=read.verified(source);
                match status {
                    Err(e)=>(checked,Err(e)),
                    Ok(())=>{
                        let (cleared,r)=checked.cleared(dir,conflicts@,modules);
                        match r {
                            Err(e)=>(cleared,Err(e)),
                            Ok(())=>if !coherent { (cleared,Ok(after.build(conflicts@))) }
                            else {
                                let (done,retry)=cleared.installed(dir,owner,archive,conflicts@,candidates,true,true);
                                (done,match retry { Err(e)=>Err(e),Ok(v)=>restored_twice(after,v) })
                            }
                        }
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait RestoreIo<V: RestoreFields>: Sized {
    type Location;
    type Scratch;
    type Archive;
    fn location(&mut self) -> RestoreResult<V, Self::Location>;
    fn is_directory(&mut self, dir: &Self::Location) -> RestoreResult<V, bool>;
    fn scratch(&mut self, dir: &Self::Location) -> RestoreResult<V, Self::Scratch>;
    fn check_space(&mut self, temp: &Self::Scratch, size: u64) -> RestoreResult<V, ()>;
    fn download(&mut self, row: &V, temp: &Self::Scratch) -> RestoreResult<V, Option<Self::Archive>>;
    fn install(
        &mut self, dir: &Self::Location, key: &str, archive: &Self::Archive,
        names: Vec<String>, candidates: bool, verify_outputs: bool, replace: bool,
    ) -> RestoreResult<V, V>;
    fn verify(&mut self, source: &str) -> RestoreResult<V, ()>;
    fn clear(&mut self, dir: &Self::Location, names: &[String], modules: &V) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    installation(*old(io),dir,source,modules,owner,archive,names@,coherent,candidates,before.changes())
        == (*final(io),match out { Err(e)=>Err(e),Ok(after)=>Ok(after.changes()) }),
))]
fn install_members<V: RestoreFields, I: RestoreIo<V>>(
    io: &mut I, dir: &I::Location, source: &str, modules: &V, owner: &str, archive: &I::Archive,
    names: Vec<String>, coherent: bool, candidates: bool, before: Applied<V>,
) -> RestoreResult<V, Applied<V>> {
    let data = io.install(dir, owner, archive, names, candidates, true, true)?;
    let (mut applied, conflicts) = initial_install(before, data)?;
    if conflicts.is_empty() {
        return Ok(applied);
    }
    io.verify(source)?;
    io.clear(dir, &conflicts, modules)?;
    match unavailable(coherent, true, candidates) {
        Unavailable::Rebuild => V::extend(&mut applied.rebuild, conflicts),
        Unavailable::Retry => {
            let retry = io.install(dir, owner, archive, conflicts, candidates, true, true)?;
            return retried_install(applied, retry);
        }
        _ => unreachable!(),
    }
    Ok(applied)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn prepare_group<V:RestoreFields,I:RestoreIo<V>>(
    io:I, dir:&I::Location, row:&V,
) -> (I,RestoreResult<V,I::Scratch>) {
    let (inspected,safe)=io.safe(dir);
    match safe {
        Err(e)=>(inspected,Err(e)),
        Ok(false)=>(inspected,Err(V::diagnostic("unsafe Lake directory"@))),
        Ok(true)=>{
            let (created,scratch)=inspected.create(dir);
            match scratch {
                Err(e)=>(created,Err(e)),
                Ok(temp)=>match row.byte_count() {
                    None=>(created,Err(V::diagnostic("missing compiler archive size"@))),
                    Some(size)=>{
                        let (after,checked)=created.space(&temp,size);
                        (after,match checked { Err(e)=>Err(e),Ok(())=>Ok(temp) })
                    }
                }
            }
        }
    }
}
spec fn applied_group<V:RestoreFields,I:RestoreIo<V>>(
    io:I, dir:&I::Location, source:&str, input:&RestoreInputs<V>, owner:&str,
    names:Seq<String>, coherent:bool, prior:Changes<V>,
) -> (I,RestoreResult<V,Option<Changes<V>>>) {
    let row=input.rows.at(owner@);
    let (prepared,ready)=prepare_group(io,dir,row);
    match ready {
        Err(e)=>(prepared,Err(e)),
        Ok(temp)=>{
            let (read,payload)=prepared.get(row,&temp);
            match payload {
                Err(e)=>(read,Err(e)),
                Ok(None)=>if !coherent { (read,Ok(Some(prior.build(names)))) }
                else if input.candidates { (read,Ok(Some(prior.skip(names)))) }
                else {
                    let (checked,r)=read.verified(source);
                    (checked,match r { Err(e)=>Err(e),Ok(())=>Ok(None) })
                },
                Ok(Some(archive))=>{
                    let (after,r)=installation(read,dir,source,input.modules,owner,&archive,
                        names,coherent,input.candidates,prior);
                    (after,match r { Err(e)=>Err(e),Ok(changes)=>Ok(Some(changes)) })
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io),out)==prepare_group(*old(io),dir,row),
))]
fn reserve_archive<V: RestoreFields, I: RestoreIo<V>>(
    io: &mut I, dir: &I::Location, row: &V,
) -> RestoreResult<V, I::Scratch> {
    if !io.is_directory(dir)? {
        return Err(V::problem("unsafe Lake directory"));
    }
    let scratch = io.scratch(dir)?;
    let Some(size) = row.archive_size() else {
        return Err(V::problem("missing compiler archive size"));
    };
    io.check_space(&scratch, size)?;
    Ok(scratch)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    applied_group(*old(io),dir,source,input,owner,names@,coherent,before.changes())
        == (*final(io),match out {
            Err(e)=>Err(e),Ok(None)=>Ok(None),Ok(Some(applied))=>Ok(Some(applied.changes())),
        }),
))]
fn apply_group<V: RestoreFields, I: RestoreIo<V>>(
    io: &mut I, dir: &I::Location, source: &str, input: &RestoreInputs<'_, V>,
    owner: &str, names: Vec<String>, coherent: bool, before: Applied<V>,
) -> RestoreResult<V, Option<Applied<V>>> {
    let row = input.rows.get_field(owner);
    let scratch = reserve_archive(io, dir, row)?;
    let Some(archive) = io.download(row, &scratch)? else {
        let mut applied = before;
        match unavailable(coherent, false, input.candidates) {
            Unavailable::Rebuild => V::extend(&mut applied.rebuild, names),
            Unavailable::Skip => V::extend(&mut applied.skipped, names),
            Unavailable::Missing => {
                io.verify(source)?;
                return Ok(None);
            }
            Unavailable::Retry => unreachable!(),
        }
        return Ok(Some(applied));
    };
    Ok(Some(install_members(
        io, dir, source, input.modules, owner, &archive, names, coherent, input.candidates, before,
    )?))
}

// Ascending UTF-8 owner keys, with each owner's request vector intact.
#[cfg(verus_keep_ghost)]
verus! {
spec fn owner_order(groups:Grouped, items:Seq<OwnerBatch>) -> bool {
    &&& groups.dom() == items.map_values(|item:OwnerBatch| item.0@).to_set()
    &&& forall|i:int| 0<=i<items.len() ==> groups[items[i].0@] == (#[trigger] items[i]).1.deep_view()
    &&& forall|i:int,j:int| 0<=i<j<items.len() ==>
        (#[trigger] items[i]).0@ != (#[trigger] items[j]).0@ &&
        crate::compiler_keys::runtime::before(items[i].0@,items[j].0@)
}
trait OwnerOrder<'a>: Sized {
    spec fn batches(groups:Grouped) -> Seq<OwnerBatch<'a>>;
    spec fn remaining(&self) -> Seq<OwnerBatch<'a>>;
    fn ordered(groups:OwnerGroups<'a>) -> (out:Self)
        ensures out.remaining()==Self::batches(groups.deep_view()),
            owner_order(groups.deep_view(),out.remaining());
    fn next_owner(&mut self) -> (out:Option<OwnerBatch<'a>>)
        ensures match out {
            None=>old(self).remaining().len()==0,
            Some(item)=>old(self).remaining().len()>0 && old(self).remaining()[0]==item
                && final(self).remaining()==old(self).remaining().drop_first(),
        };
}

spec fn install_sequence<V:RestoreFields,I:RestoreIo<V>>(
    io:I, dir:&I::Location, source:&str, input:&RestoreInputs<V>,
    coherent:bool, installed:Set<PathText>, changes:Changes<V>, items:Seq<OwnerBatch>,
) -> (I,RestoreResult<V,Option<V>>)
    decreases items.len()
{
    if items.len()==0 {
        let complete=installed.union(changes.restored.dom().map(|s:String|s@));
        let (done,r)=io.verified(source);
        (done,match r { Err(e)=>Err(e),Ok(())=>Ok(Some(V::receipt(complete,changes))) })
    } else {
        let (after,r)=applied_group(io,dir,source,input,items[0].0,items[0].1@,coherent,changes);
        match r {
            Err(e)=>(after,Err(e)),
            Ok(None)=>(after,Ok(None)),
            Ok(Some(next))=>install_sequence(after,dir,source,input,coherent,installed,next,items.drop_first()),
        }
    }
}
spec fn no_changes<V>() -> Changes<V> {
    Changes { restored: Map::empty(), skipped: Set::empty(), rebuild: Set::empty() }
}
spec fn apply_plan<'a,V:RestoreFields,I:RestoreIo<V>,O:OwnerOrder<'a>>(
    io:I, source:&str, input:&RestoreInputs<'a,V>, previous:Seq<String>, requested:Seq<String>,
) -> (I,RestoreResult<V,Option<V>>) {
    let coherent=input.coherent.unwrap_or(Some(false));
    if coherent is None { (io,Err(V::diagnostic("invalid compiler coherence flag"@))) }
    else if input.alternate && !input.candidates {
        (io,Err(V::diagnostic("fallback compiler inputs must be candidates"@)))
    } else {
        let owners=if input.alternate { input.fallbacks } else { input.owners };
        match initial_members(input.modules,Set::empty(),previous) {
            Err(e)=>(io,Err(e)),
            Ok(installed)=>match by_owner(input.modules,owners,input.rows,installed,Set::empty(),Map::empty(),requested) {
                Err(e)=>(io,Err(e)),
                Ok(groups)=>{
                    let (located,dir)=io.cwd();
                    match dir {
                        Err(e)=>(located,Err(e)),
                        Ok(where_to)=>install_sequence(located,&where_to,source,input,coherent.unwrap(),
                            installed,no_changes(),O::batches(groups)),
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait OwnerOrder<'a>: Sized {
    fn ordered(groups: OwnerGroups<'a>) -> Self;
    fn next_owner(&mut self) -> Option<OwnerBatch<'a>>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io),out)==install_sequence(*old(io),dir,source,input,coherent,previous.deep_view(),
        no_changes(),order.remaining()),
))]
fn install_in_order<'a, V: RestoreFields, I: RestoreIo<V>, O: OwnerOrder<'a>>(
    io: &mut I, dir: &I::Location, source: &str, input: &RestoreInputs<'a, V>,
    coherent: bool, previous: MemberNames, order: O,
) -> RestoreResult<V, Option<V>> {
    let mut it = order;
    let mut applied = Applied {
        restored: Materialized::new(),
        skipped: MemberNames::new(),
        rebuild: MemberNames::new(),
    };
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant install_sequence(*old(io),dir,source,input,coherent,previous.deep_view(),
            no_changes(),order.remaining()) ==
            install_sequence(*io,dir,source,input,coherent,previous.deep_view(),applied.changes(),it.remaining()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((owner, names)) = it.next_owner() else {
            let mut installed = previous;
            V::include_keys(&mut installed, &applied.restored);
            io.verify(source)?;
            return Ok(Some(V::report(installed, applied)));
        };
        let Some(next) = apply_group(io, dir, source, input, owner, names, coherent, applied)? else {
            return Ok(None);
        };
        applied = next;
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (*final(io),out)==apply_plan::<V,I,O>(*old(io),source,input,previous@,requested@),
))]
fn apply_members<'a, V: RestoreFields, I: RestoreIo<V>, O: OwnerOrder<'a>>(
    io: &mut I, source: &str, input: &RestoreInputs<'a, V>,
    previous: Vec<String>, requested: Vec<String>,
) -> RestoreResult<V, Option<V>> {
    let Some(coherent) = input.coherent.unwrap_or(Some(false)) else {
        return Err(V::problem("invalid compiler coherence flag"));
    };
    if input.alternate && !input.candidates {
        return Err(V::problem("fallback compiler inputs must be candidates"));
    }
    let owners = if input.alternate { input.fallbacks } else { input.owners };
    let installed = installed_members(input.modules, previous)?;
    let groups = group_members(input.modules, owners, input.rows, &installed, requested)?;
    let dir = io.location()?;
    install_in_order(io, &dir, source, input, coherent, installed, O::ordered(groups))
}

#[cfg(verus_keep_ghost)]
verus! {
trait DiskErrors {
    type Error;
    spec fn failure(message:PathText) -> Self::Error;
    spec fn no_space() -> Self::Error;
    spec fn decoded(text:PathText) -> Result<u64,Self::Error>;
    spec fn variable(key:PathText) -> Result<Option<String>,Self::Error>;
    fn read(key:&str) -> (r:Result<Option<String>,Self::Error>) ensures r==Self::variable(key@);
    fn parse(text:&str) -> (r:Result<u64,Self::Error>) ensures r==Self::decoded(text@);
    fn blocks(bytes:u64, block:u64) -> (n:u64)
        requires block>0, ensures n==(bytes as int+block-1)/(block as int);
    fn invalid(message:&'static str) -> (e:Self::Error) ensures e==Self::failure(message@);
    fn full() -> (e:Self::Error) ensures e==Self::no_space();
}
spec fn expected_allocation<D:DiskErrors>(
    mib:Result<Option<String>,D::Error>, block:u64, available:u64, bytes:u64,
) -> Result<(),D::Error> {
    let supplied=match mib {
        Err(e)=>Err(e), Ok(None)=>Ok(512u64), Ok(Some(text))=>D::decoded(text@),
    };
    match supplied {
        Err(e)=>Err(e),
        Ok(configured)=>{
            let reserve=configured as int * 1048576;
            if reserve>u64::MAX {Err(D::failure("compiler reserve overflow"@))}
            else if block==0 {Err(D::failure("invalid compiler filesystem block size"@))}
            else {
                let needed=((bytes as int + block - 1) / (block as int)) * block;
                let free=available as int * block;
                if needed>u64::MAX {Err(D::failure("compiler allocation overflow"@))}
                else if reserve+needed>free || reserve+needed>u64::MAX {Err(D::no_space())}
                else {Ok(())}
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait DiskErrors {
    type Error;
    fn read(key: &str) -> Result<Option<String>, Self::Error>;
    fn parse(text: &str) -> Result<u64, Self::Error>;
    fn blocks(bytes: u64, block: u64) -> u64;
    fn invalid(message: &'static str) -> Self::Error;
    fn full() -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==expected_allocation::<D>(mib,block,available,bytes),
))]
fn check_capacity<D: DiskErrors>(
    mib: Result<Option<String>, D::Error>, block: u64, available: u64, bytes: u64,
) -> Result<(), D::Error> {
    let configured = match mib? {
        Some(text) => D::parse(text.as_str())?,
        None => 512,
    };
    let Some(reserve) = configured.checked_mul(1024 * 1024) else {
        return Err(D::invalid("compiler reserve overflow"));
    };
    if block == 0 {
        return Err(D::invalid("invalid compiler filesystem block size"));
    }
    let Some(needed) = D::blocks(bytes, block).checked_mul(block) else {
        return Err(D::invalid("compiler allocation overflow"));
    };
    let free = available.saturating_mul(block);
    if !restore_space(free, reserve, needed) {
        return Err(D::full());
    }
    Ok(())
}

// statvfs must succeed before the environment is consulted. Overlay writes
// use the descriptor's fstatvfs result and the same allocation calculation.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out==match stat {
        Err(e)=>Err(e),
        Ok((block,available))=>expected_allocation::<D>(
            D::variable("LEAN_CACHE_COMPILER_RESTORE_MIN_FREE_MIB"@),block,available,bytes),
    }
))]
fn require_space<D: DiskErrors>(stat: Result<(u64, u64), D::Error>, bytes: u64) -> Result<(), D::Error> {
    let (block, available) = stat?;
    let setting = D::read("LEAN_CACHE_COMPILER_RESTORE_MIN_FREE_MIB");
    check_capacity::<D>(setting, block, available, bytes)
}

type PendingFiles<'a> = std::collections::BTreeSet<&'a str>;

#[cfg(verus_keep_ghost)]
verus! {
trait FileLists<'a>: MemberFile + ReleaseRow + 'a {
    type Values;
    spec fn arrays(&'a self) -> Option<Seq<&'a Self>>;
    spec fn left(it:&Self::Values) -> Seq<&'a Self>;
    fn values(&'a self) -> (r:Option<Self::Values>) ensures
        self.arrays()==match r {None=>None, Some(it)=>Some(Self::left(&it))};
    fn next_files(it:&mut Self::Values) -> (r:Option<&'a Self>)
        ensures match r {
            None=>Self::left(old(it)).len()==0,
            Some(files)=>Self::left(old(it)).len()>0 && files==Self::left(old(it))[0]
                && Self::left(final(it))==Self::left(old(it)).drop_first(),
        };
}
spec fn add_selection<'a,V:MemberFile+ReleaseRow>(
    paths:Set<&'a str>, left:Seq<V>,
) -> RestoreResult<V, Set<&'a str>>
    decreases left.len()
{
    if left.len()==0 {Ok(paths)}
    else {match left[0].text(){
        None=>Err(V::diagnostic("invalid selected file"@)),
        Some(path)=>add_selection(paths.insert(path),left.drop_first()),
    }}
}

spec fn selected_paths<'a,V:MemberFile+ReleaseRow>(
    paths:Set<&'a str>, lists:Seq<&V>,
) -> RestoreResult<V, Set<&'a str>>
    decreases lists.len()
{
    if lists.len()==0 {Ok(paths)}
    else {match lists[0].list() {
        None=>Err(V::diagnostic("invalid selected files"@)),
        Some(files)=>match add_selection(paths,files@) {
            Err(e)=>Err(e),
            Ok(next)=>selected_paths(next,lists.drop_first()),
        }
    }}
}
spec fn requested_files<'a,V:FileLists<'a>>(result:&'a V) -> RestoreResult<V, Set<&'a str>> {
    match result.at("selected"@).arrays() {
        None=>Err(V::diagnostic("missing compiler selection"@)),
        Some(lists)=>selected_paths(Set::empty(),lists),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait FileLists<'a>: MemberFile + ReleaseRow + 'a {
    type Values;
    fn values(&'a self) -> Option<Self::Values>;
    fn next_files(it: &mut Self::Values) -> Option<&'a Self>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
    add_selection(prior@,files@)==match out {Err(e)=>Err(e),Ok(p)=>Ok(p@)},
))]
fn add_selected_files<'a, V: MemberFile + ReleaseRow>(
    prior: PendingFiles<'a>, files: &'a [V],
) -> RestoreResult<V, PendingFiles<'a>> {
    let mut pending = prior;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(files@.skip(0)==files@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=files.len(),
            add_selection(prior@,files@)==add_selection(pending@,files@.skip(i as int)),
        decreases files.len()-i,
    ))]
    while i < files.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=files@.skip(i as int);
            assert(rest[0]==files@[i as int]);
            assert(rest.drop_first()==files@.skip(i as int+1));
        }
        let Some(path) = files[i].as_text() else {
            return Err(V::problem("invalid selected file"));
        };
        V::insert_root(&mut pending, path);
        i += 1;
    }
    Ok(pending)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
    requested_files(result)==match out {Err(e)=>Err(e),Ok(p)=>Ok(p@)},
))]
fn pending_files<'a, V: FileLists<'a>>(result: &'a V) -> RestoreResult<V, PendingFiles<'a>> {
    let Some(mut lists) = result.get_field("selected").values() else {
        return Err(V::problem("missing compiler selection"));
    };
    let mut pending = PendingFiles::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant requested_files(result)==selected_paths(pending@,V::left(&lists)),
        decreases V::left(&lists).len(),
    ))]
    loop {
        let Some(files) = V::next_files(&mut lists) else { return Ok(pending) };
        let Some(items) = files.array() else {
            return Err(V::problem("invalid selected files"));
        };
        pending = add_selected_files(pending, items)?;
    }
}

// The stream is consumed in archive order, not selection order. A pending
// name is removed only on its first occurrence, before allocating its output.
#[cfg(verus_keep_ghost)]
verus! {
trait Staging<V:ReleaseRow>: Sized {
    type Reader;
    type Entry;
    type File;
    type Target;
    type Parent: ?Sized;
    spec fn opened(self,mode:u32) -> RestoreResult<V,Self::Reader>;
    spec fn unread(reader:&Self::Reader) -> Seq<RestoreResult<V,Self::Entry>>;
    spec fn path(entry:&Self::Entry) -> RestoreResult<V,&str>;
    spec fn size(entry:&Self::Entry) -> u64;
    spec fn space(entry:&Self::Entry,bytes:u64) -> RestoreResult<V,()>;
    spec fn target(entry:&Self::Entry,path:&str) -> Self::Target;
    spec fn parent(location:&Self::Target) -> Option<&Self::Parent>;
    spec fn created(location:&Self::Target,parent:&Self::Parent) -> RestoreResult<V,Self::File>;
    spec fn copied(entry:Self::Entry,output:Self::File) -> RestoreResult<V,(Self::Entry,Self::File,u64)>;
    spec fn regular(entry:&Self::Entry) -> bool;
    spec fn permissions(entry:&Self::Entry) -> RestoreResult<V,u32>;
    spec fn changed(output:Self::File,mode:u32) -> RestoreResult<V,()>;
    fn count(pending:&PendingFiles) -> (n:usize) ensures n==pending@.len();

    fn open(self,mode:u32) -> (r:RestoreResult<V,Self::Reader>) ensures r==self.opened(mode);
    fn advance(it:&mut Self::Reader) -> (r:Option<RestoreResult<V,Self::Entry>>)
        ensures match r {
            None=>Self::unread(old(it)).len()==0,
            Some(item)=>Self::unread(old(it)).len()>0 && item==Self::unread(old(it))[0] &&
                Self::unread(final(it))==Self::unread(old(it)).drop_first(),
        };
    fn take<'a>(entry:&Self::Entry,pending:&mut PendingFiles<'a>)
        -> (r:RestoreResult<V,Option<&'a str>>) ensures
        match Self::path(entry) {
            Err(e)=>r==Err(e) && final(pending)@==old(pending)@,
            Ok(path)=>if old(pending)@.contains(path) {
                final(pending)@==old(pending)@.remove(path) && r==Ok(Some(path))
            } else { final(pending)@==old(pending)@ && r==Ok(None) },
        };
    fn length(entry:&Self::Entry) -> (n:u64) ensures n==Self::size(entry);
    fn check(entry:&Self::Entry,bytes:u64) -> (r:RestoreResult<V,()>) ensures r==Self::space(entry,bytes);
    fn join(entry:&Self::Entry,path:&str) -> (out:Self::Target) ensures out==Self::target(entry,path);
    fn parent_dir(location:&Self::Target) -> (p:Option<&Self::Parent>) ensures p==Self::parent(location);
    fn create(location:&Self::Target,parent:&Self::Parent) -> (r:RestoreResult<V,Self::File>)
        ensures r==Self::created(location,parent);
    fn copy(entry:Self::Entry,output:Self::File) -> (r:RestoreResult<V,(Self::Entry,Self::File,u64)>)
        ensures r==Self::copied(entry,output);
    fn is_file(entry:&Self::Entry) -> (yes:bool) ensures yes==Self::regular(entry);
    fn mode(entry:&Self::Entry) -> (r:RestoreResult<V,u32>) ensures r==Self::permissions(entry);
    fn chmod(output:Self::File,mode:u32) -> (r:RestoreResult<V,()>) ensures r==Self::changed(output,mode);
}

spec fn staged_entry<V:ReleaseRow,S:Staging<V>>(entry:S::Entry,path:&str) -> RestoreResult<V,()> {
    let location=S::target(&entry,path);
    match S::space(&entry,S::size(&entry)) {
        Err(e)=>Err(e),
        Ok(())=>if S::parent(&location) is None { Err(V::diagnostic("missing output parent"@)) }
        else { match S::created(&location,S::parent(&location).unwrap()) {
            Err(e)=>Err(e),
            Ok(file)=>match S::copied(entry,file) {
                Err(e)=>Err(e),
                Ok((after,out,n))=>if !S::regular(&after) || S::size(&after)!=n {
                    Err(V::diagnostic("invalid staged compiler output"@))
                } else { match S::permissions(&after) {
                    Err(e)=>Err(e), Ok(mode)=>S::changed(out,mode & 0o777u32),
                }}
            }
        }}
    }
}
spec fn stage_end<V:ReleaseRow>(verified:bool,complete:bool) -> RestoreResult<V,()> {
    if verified && complete {Ok(())} else {Err(V::diagnostic("missing or unchecked staged compiler output"@))}
}
spec fn stage_walk<V:ReleaseRow,S:Staging<V>>(
    items:Seq<RestoreResult<V,S::Entry>>, pending:Set<&str>, verified:bool,
) -> RestoreResult<V,()>
    decreases items.len()
{
    if items.len()==0 { stage_end::<V>(verified,pending.len()==0) }
    else { match items[0] {
        Err(e)=>Err(e),
        Ok(entry)=>match S::path(&entry) {
            Err(e)=>Err(e),
            Ok(path)=>if !pending.contains(path) {
                stage_walk::<V,S>(items.drop_first(),pending,verified)
            } else {match staged_entry::<V,S>(entry,path){
                Err(e)=>Err(e),
                Ok(())=>{
                    let next=pending.remove(path);
                    if next.len()==0 { stage_end::<V>(verified,true) }
                    else { stage_walk::<V,S>(items.drop_first(),next,verified) }
                }
            }}
        }
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Staging<V: ReleaseRow>: Sized {
    type Reader;
    type Entry;
    type File;
    type Target;
    type Parent: ?Sized;
    fn count(pending: &PendingFiles<'_>) -> usize;
    fn open(self, mode: u32) -> RestoreResult<V, Self::Reader>;
    fn advance(it: &mut Self::Reader) -> Option<RestoreResult<V, Self::Entry>>;
    fn take<'a>(entry: &Self::Entry, pending: &mut PendingFiles<'a>) -> RestoreResult<V, Option<&'a str>>;
    fn length(entry: &Self::Entry) -> u64;
    fn check(entry: &Self::Entry, bytes: u64) -> RestoreResult<V, ()>;
    fn join(entry: &Self::Entry, path: &str) -> Self::Target;
    fn parent_dir(location: &Self::Target) -> Option<&Self::Parent>;
    fn create(location: &Self::Target, parent: &Self::Parent) -> RestoreResult<V, Self::File>;
    fn copy(entry: Self::Entry, output: Self::File) -> RestoreResult<V, (Self::Entry, Self::File, u64)>;
    fn is_file(entry: &Self::Entry) -> bool;
    fn mode(entry: &Self::Entry) -> RestoreResult<V, u32>;
    fn chmod(output: Self::File, mode: u32) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==staged_entry::<V,S>(entry,path)))]
fn extract_selected<V: ReleaseRow, S: Staging<V>>(entry: S::Entry, path: &str) -> RestoreResult<V, ()> {
    let target = S::join(&entry, path);
    S::check(&entry, S::length(&entry))?;
    let Some(parent) = S::parent_dir(&target) else {
        return Err(V::problem("missing output parent"));
    };
    let file = S::create(&target, parent)?;
    let (after, output, count) = S::copy(entry, file)?;
    if !staged_output(S::is_file(&after), S::length(&after), count) {
        return Err(V::problem("invalid staged compiler output"));
    }
    S::chmod(output, S::mode(&after)? & 0o777)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==stage_walk::<V,S>(S::unread(&reader),files@,verified),
))]
fn stage_entries<V: ReleaseRow, S: Staging<V>>(
    reader: S::Reader, files: PendingFiles<'_>, verified: bool,
) -> RestoreResult<V, ()> {
    let mut it = reader;
    let mut pending = files;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant_except_break stage_walk::<V,S>(S::unread(&reader),files@,verified)
            ==stage_walk::<V,S>(S::unread(&it),pending@,verified),
        ensures stage_walk::<V,S>(S::unread(&reader),files@,verified)
            ==stage_end::<V>(verified,pending@.len()==0),
        decreases S::unread(&it).len(),
    ))]
    loop {
        let Some(item) = S::advance(&mut it) else { break };
        let entry = item?;
        let Some(path) = S::take(&entry, &mut pending)? else { continue };
        extract_selected::<V, S>(entry, path)?;
        if pending.is_empty() {
            break;
        }
    }
    if !stage_complete(verified, S::count(&pending)) {
        return Err(V::problem("missing or unchecked staged compiler output"));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==match requested_files(result) {
        Err(e)=>Err(e),
        Ok(paths)=>match source.opened(0o700) {
            Err(e)=>Err(e),Ok(reader)=>stage_walk::<V,S>(S::unread(&reader),paths,verified),
        }
    },
))]
fn stage_selection<'a, V: FileLists<'a>, S: Staging<V>>(
    source: S, result: &'a V, verified: bool,
) -> RestoreResult<V, ()> {
    let pending = pending_files(result)?;
    // Reopen the private copy only after the inventory has passed.
    let reader = source.open(0o700)?;
    stage_entries::<V, S>(reader, pending, verified)
}

// Only absence while looking up the root, parent or leaf metadata is a
// cache miss. Reopening or reading a previously observed file can still fail.
#[cfg(verus_keep_ghost)]
verus! {
trait LocalOutput<V:ReleaseRow>: Sized {
    type Dir;
    type Parts;
    type Part;
    type OsError;
    type Info;
    type File;
    spec fn absent(error:&Self::OsError) -> bool;
    spec fn raised(error:Self::OsError) -> V::Fault;
    spec fn root(&self) -> Result<Self::Dir,Self::OsError>;
    spec fn parents(&self) -> Option<Self::Parts>;
    spec fn remaining(it:&Self::Parts) -> Seq<Self::Part>;
    spec fn child(dir:&Self::Dir,part:Self::Part) -> Result<Self::Dir,Self::OsError>;
    spec fn base(&self) -> Option<Self::Part>;
    spec fn info(dir:&Self::Dir,base:Self::Part) -> Result<Self::Info,Self::OsError>;
    spec fn link(info:&Self::Info) -> bool;
    spec fn regular(info:&Self::Info) -> bool;
    spec fn local(dir:&Self::Dir,base:Self::Part) -> RestoreResult<V,Self::File>;
    spec fn checked(file:&Self::File) -> RestoreResult<V,bool>;
    spec fn staged(&self) -> RestoreResult<V,Self::File>;
    spec fn json(file:Self::File) -> RestoreResult<V,V>;
    spec fn size(file:&Self::File) -> RestoreResult<V,u64>;
    spec fn sha(file:Self::File) -> RestoreResult<V,[u8;32]>;

    fn not_found(error:&Self::OsError) -> (r:bool) ensures r==Self::absent(error);
    fn raise(error:Self::OsError) -> (e:V::Fault) ensures e==Self::raised(error);
    fn open_root(&self) -> (r:Result<Self::Dir,Self::OsError>) ensures r==self.root();
    fn parts(&self) -> (r:Option<Self::Parts>) ensures r==self.parents();
    fn next(it:&mut Self::Parts) -> (r:Option<Self::Part>)
        ensures match r {
            None=>Self::remaining(old(it)).len()==0,
            Some(part)=>Self::remaining(old(it)).len()>0 && part==Self::remaining(old(it))[0] &&
                Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
        };
    fn open_child(dir:&Self::Dir,part:Self::Part) -> (r:Result<Self::Dir,Self::OsError>)
        ensures r==Self::child(dir,part);
    fn basename(&self) -> (r:Option<Self::Part>) ensures r==self.base();
    fn stat(dir:&Self::Dir,base:&Self::Part) -> (r:Result<Self::Info,Self::OsError>)
        ensures r==Self::info(dir,*base);
    fn is_link(info:&Self::Info) -> (r:bool) ensures r==Self::link(info);
    fn is_regular(info:&Self::Info) -> (r:bool) ensures r==Self::regular(info);
    fn open_file(dir:&Self::Dir,base:Self::Part) -> (r:RestoreResult<V,Self::File>)
        ensures r==Self::local(dir,base);
    fn still_regular(file:&Self::File) -> (r:RestoreResult<V,bool>) ensures r==Self::checked(file);
    fn open_staged(&self) -> (r:RestoreResult<V,Self::File>) ensures r==self.staged();
    fn read_json(file:Self::File) -> (r:RestoreResult<V,V>) ensures r==Self::json(file);
    fn len(file:&Self::File) -> (r:RestoreResult<V,u64>) ensures r==Self::size(file);
    fn digest(file:Self::File) -> (r:RestoreResult<V,[u8;32]>) ensures r==Self::sha(file);
}

spec fn looked_up<V:ReleaseRow,L:LocalOutput<V>,T>(r:Result<T,L::OsError>)
    -> RestoreResult<V,Option<T>> {
    match r {
        Err(e)=>if L::absent(&e) {Ok(None)} else {Err(L::raised(e))},
        Ok(v)=>Ok(Some(v)),
    }
}
spec fn parent_path<V:ReleaseRow,L:LocalOutput<V>>(dir:L::Dir,remaining:Seq<L::Part>)
    -> RestoreResult<V,Option<L::Dir>>
    decreases remaining.len()
{
    if remaining.len()==0 {Ok(Some(dir))}
    else {match looked_up::<V,L,_>(L::child(&dir,remaining[0])) {
        Err(e)=>Err(e), Ok(None)=>Ok(None),
        Ok(Some(next))=>parent_path::<V,L>(next,remaining.drop_first()),
    }}
}
spec fn trace_same<V:ReleaseRow>(existing:&V,published:&V)->bool {
    &&& published.at("depHash"@).as_name() is Some
    &&& existing.at("schemaVersion"@).equal_json(published.at("schemaVersion"@))
    &&& existing.at("depHash"@).equal_json(published.at("depHash"@))
    &&& existing.at("outputs"@).equal_json(published.at("outputs"@))
}
spec fn compared<V:ReleaseRow,L:LocalOutput<V>>(local:L::File,staged:L::File,trace:bool)
    -> RestoreResult<V,bool> {
    if trace {
        match L::json(local){
            Err(_)=>Ok(false),
            Ok(existing)=>match L::json(staged){
                Err(e)=>Err(e),Ok(published)=>Ok(trace_same(&existing,&published)),
            }
        }
    } else {match L::size(&local){
        Err(e)=>Err(e),
        Ok(n)=>match L::size(&staged){
            Err(e)=>Err(e),Ok(m)=>if n!=m {Ok(false)} else {match L::sha(local){
                Err(e)=>Err(e),
                Ok(a)=>match L::sha(staged){
                    Err(e)=>Err(e),Ok(b)=>Ok(a@==b@),
                }
            }}
        }
    }}
}
spec fn existing_output<V:ReleaseRow,L:LocalOutput<V>>(io:&L,dir:L::Dir,trace:bool)
    -> RestoreResult<V,Option<bool>> {
    match io.base(){
        None=>Err(V::diagnostic("invalid local file"@)),
        Some(base)=>match looked_up::<V,L,_>(L::info(&dir,base)) {
            Err(e)=>Err(e),Ok(None)=>Ok(None),
            Ok(Some(info))=>if L::link(&info) {Err(V::diagnostic("unsafe local compiler link"@))}
                else if !L::regular(&info) {Ok(Some(false))}
                else {match L::local(&dir,base){
                    Err(e)=>Err(e),
                    Ok(file)=>match L::checked(&file){
                        Err(e)=>Err(e),
                        Ok(false)=>Err(V::diagnostic("changed local compiler output"@)),
                        Ok(true)=>match io.staged(){
                            Err(e)=>Err(e),
                            Ok(staged)=>match compared::<V,L>(file,staged,trace){
                                Err(e)=>Err(e),Ok(b)=>Ok(Some(b)),
                            }
                        }
                    }
                }}
        }
    }
}
spec fn local_result<V:ReleaseRow,L:LocalOutput<V>>(io:&L,trace:bool) -> RestoreResult<V,Option<bool>> {
    match looked_up::<V,L,_>(io.root()){
        Err(e)=>Err(e),Ok(None)=>Ok(None),
        Ok(Some(root))=>match io.parents(){
            None=>Err(V::diagnostic("missing local parent"@)),
            Some(parts)=>match parent_path::<V,L>(root,L::remaining(&parts)) {
                Err(e)=>Err(e),Ok(None)=>Ok(None),
                Ok(Some(dir))=>existing_output::<V,L>(io,dir,trace),
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait LocalOutput<V: ReleaseRow>: Sized {
    type Dir;
    type Parts;
    type Part;
    type OsError;
    type Info;
    type File;
    fn not_found(error: &Self::OsError) -> bool;
    fn raise(error: Self::OsError) -> V::Fault;
    fn open_root(&self) -> Result<Self::Dir, Self::OsError>;
    fn parts(&self) -> Option<Self::Parts>;
    fn next(it: &mut Self::Parts) -> Option<Self::Part>;
    fn open_child(dir: &Self::Dir, part: Self::Part) -> Result<Self::Dir, Self::OsError>;
    fn basename(&self) -> Option<Self::Part>;
    fn stat(dir: &Self::Dir, base: &Self::Part) -> Result<Self::Info, Self::OsError>;
    fn is_link(info: &Self::Info) -> bool;
    fn is_regular(info: &Self::Info) -> bool;
    fn open_file(dir: &Self::Dir, base: Self::Part) -> RestoreResult<V, Self::File>;
    fn still_regular(file: &Self::File) -> RestoreResult<V, bool>;
    fn open_staged(&self) -> RestoreResult<V, Self::File>;
    fn read_json(file: Self::File) -> RestoreResult<V, V>;
    fn len(file: &Self::File) -> RestoreResult<V, u64>;
    fn digest(file: Self::File) -> RestoreResult<V, [u8; 32]>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==looked_up::<V,L,_>(r)))]
fn optional_local<V: ReleaseRow, L: LocalOutput<V>, T>(
    r: Result<T, L::OsError>,
) -> RestoreResult<V, Option<T>> {
    match r {
        Ok(value) => Ok(Some(value)),
        Err(e) => if L::not_found(&e) { Ok(None) } else { Err(L::raise(e)) },
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==parent_path::<V,L>(root,L::remaining(&parts)),
))]
fn open_parents<V: ReleaseRow, L: LocalOutput<V>>(
    root: L::Dir, parts: L::Parts,
) -> RestoreResult<V, Option<L::Dir>> {
    let mut dir = root;
    let mut it = parts;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant parent_path::<V,L>(root,L::remaining(&parts))==parent_path::<V,L>(dir,L::remaining(&it)),
        decreases L::remaining(&it).len(),
    ))]
    loop {
        let Some(part) = L::next(&mut it) else { return Ok(Some(dir)) };
        let Some(next) = optional_local::<V, L, _>(L::open_child(&dir, part))? else {
            return Ok(None);
        };
        dir = next;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==compared::<V,L>(local,staged,trace)))]
fn compare_files<V: ReleaseRow, L: LocalOutput<V>>(
    local: L::File, staged: L::File, trace: bool,
) -> RestoreResult<V, bool> {
    if trace {
        let Ok(existing) = L::read_json(local) else { return Ok(false) };
        let published = L::read_json(staged)?;
        return Ok(published.string_field("depHash")
            && existing.same_field(&published, "schemaVersion")
            && existing.same_field(&published, "depHash")
            && existing.same_field(&published, "outputs"));
    }
    if L::len(&local)? != L::len(&staged)? {
        return Ok(false);
    }
    let left = L::digest(local)?;
    let right = L::digest(staged)?;
    Ok(equal_bytes(&left, &right))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==existing_output::<V,L>(io,dir,trace)))]
fn compare_existing<V: ReleaseRow, L: LocalOutput<V>>(
    io: &L, dir: L::Dir, trace: bool,
) -> RestoreResult<V, Option<bool>> {
    let Some(base) = io.basename() else { return Err(V::problem("invalid local file")) };
    let Some(info) = optional_local::<V, L, _>(L::stat(&dir, &base))? else {
        return Ok(None);
    };
    if L::is_link(&info) {
        return Err(V::problem("unsafe local compiler link"));
    }
    if !L::is_regular(&info) {
        return Ok(Some(false));
    }
    let local = L::open_file(&dir, base)?;
    if !L::still_regular(&local)? {
        return Err(V::problem("changed local compiler output"));
    }
    let staged = io.open_staged()?;
    Ok(Some(compare_files::<V, L>(local, staged, trace)?))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==local_result::<V,L>(io,trace)))]
fn match_selected<V: ReleaseRow, L: LocalOutput<V>>(io: &L, trace: bool) -> RestoreResult<V, Option<bool>> {
    let Some(root) = optional_local::<V, L, _>(io.open_root())? else { return Ok(None) };
    let Some(parts) = io.parts() else { return Err(V::problem("missing local parent")) };
    let Some(dir) = open_parents::<V, L>(root, parts)? else { return Ok(None) };
    compare_existing::<V, L>(io, dir, trace)
}

// Keys use native Path equality (for example, "lib/./A" equals "lib/A").
// Values retain the source spelling. Insertion on a duplicate overwrites
// its value even though this particular restore will then be rejected.
type ManifestIter<'a, V> = std::collections::btree_map::Iter<'a, String, V>;

#[cfg(verus_keep_ghost)]
verus! {
type OverlayMap = Map<Seq<u8>, PathText>;
type OverlayStep<V> = (OverlayMap, RestoreResult<V, ()>);
type ManifestRows<'a,V> = Seq<(&'a String,&'a V)>;

trait OverlayPaths: MemberFile + ReleaseRow {
    type Paths;
    type Relative: ?Sized;
    type Target;
    spec fn mappings(paths:&Self::Paths) -> OverlayMap;
    spec fn key(path:&str) -> Seq<u8>;
    spec fn full(path:&str) -> &Self::Relative;
    spec fn suffix<'a>(path:&'a str,primary:&str) -> RestoreResult<Self,&'a Self::Relative>;
    spec fn destination(overlay:&str,relative:&Self::Relative) -> Self::Target;
    spec fn target_key(target:&Self::Target) -> Seq<u8>;
    spec fn members(rows:&Materialized<Self>) -> ManifestRows<Self>;
    spec fn remaining<'a>(iter:&ManifestIter<'a,Self>) -> ManifestRows<'a,Self>;

    fn build_path(&self) -> (out:RestoreResult<Self,&str>) ensures
        out==match self.at("build"@).text() {
            Some(s)=>Ok(s), None=>Err(Self::diagnostic("invalid build"@)),
        };
    fn same_path(a:&str,b:&str) -> (out:bool) ensures out==(Self::key(a)==Self::key(b));
    fn as_path(path:&str) -> (out:&Self::Relative) ensures out==Self::full(path);
    fn strip<'a>(path:&'a str,primary:&str) -> (r:RestoreResult<Self,&'a Self::Relative>)
        ensures r==Self::suffix(path,primary);
    fn join_path(overlay:&str,relative:&Self::Relative) -> (out:Self::Target)
        ensures out==Self::destination(overlay,relative);
    fn same_target(target:&Self::Target,path:&str) -> (r:bool)
        ensures r==(Self::target_key(target)==Self::key(path));
    fn replace(paths:&mut Self::Paths,target:Self::Target,path:&str) -> (replaced:bool)
        ensures replaced==Self::mappings(old(paths)).contains_key(Self::target_key(&target)),
            Self::mappings(final(paths))==Self::mappings(old(paths)).insert(Self::target_key(&target),path@);
    fn no_targets(paths:&Self::Paths) -> (r:bool) ensures r==(Self::mappings(paths)==Map::empty());
    fn occupied(paths:&Self::Paths,path:&str) -> (r:bool)
        ensures r==Self::mappings(paths).contains_key(Self::key(path));
    fn manifest_rows(rows:&Materialized<Self>) -> (it:ManifestIter<'_,Self>)
        ensures Self::remaining(&it)==Self::members(rows), manifest_order(rows,Self::remaining(&it));
    fn member<'a>(it:&mut ManifestIter<'a,Self>) -> (out:Option<(&'a String,&'a Self)>)
        ensures match out {
            None=>Self::remaining(old(it)).len()==0,
            Some(row)=>Self::remaining(old(it)).len()>0 && row==Self::remaining(old(it))[0] &&
                Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
        };
}
spec fn manifest_order<V>(rows:&Materialized<V>,items:ManifestRows<V>) -> bool {
    &&& rows@.dom()==items.map_values(|pair:(&String,&V)| *pair.0).to_set()
    &&& forall|i:int| 0<=i<items.len() ==> rows@[*items[i].0]==*(#[trigger] items[i]).1
    &&& forall|i:int,j:int| 0<=i<j<items.len() ==>
        (#[trigger] items[i]).0@ != (#[trigger] items[j]).0@ &&
        crate::compiler_keys::runtime::before(items[i].0@,items[j].0@)
}
spec fn mapped_file<V:OverlayPaths>(
    prior:OverlayMap,primary:&str,overlay:&str,file:&V,
) -> OverlayStep<V> {
    let collision=Err(V::diagnostic("overlapping shared compiler outputs"@));
    match file.text() {
        None=>(prior,Err(V::diagnostic("invalid staged path"@))),
        Some(path)=>{
            let part=if V::key(primary)==V::key(".") {Ok(V::full(path))} else {V::suffix(path,primary)};
            match part {
                Err(e)=>(prior,Err(e)),
                Ok(relative)=>{
                    let target=V::target_key(&V::destination(overlay,relative));
                    if target==V::key(path) {(prior,collision)}
                    else {(prior.insert(target,path@),if prior.contains_key(target) {collision} else {Ok(())})}
                }
            }
        }
    }
}
spec fn mapped_files<V:OverlayPaths>(
    prior:OverlayMap,primary:&str,overlay:&str,items:Seq<V>,
) -> OverlayStep<V> decreases items.len() {
    if items.len()==0 {(prior,Ok(()))}
    else {
        let (next,r)=mapped_file(prior,primary,overlay,&items[0]);
        match r {
            Err(e)=>(next,Err(e)),
            Ok(())=>mapped_files(next,primary,overlay,items.drop_first()),
        }
    }
}
spec fn mapped_build<V:OverlayPaths>(
    prior:OverlayMap,primary:&str,build:&V,files:&V,
) -> OverlayStep<V> {
    match build.text() {
        None=>(prior,Err(V::diagnostic("invalid shared build"@))),
        Some(overlay)=>if V::key(overlay)==V::key(primary) || V::key(overlay)==V::key(".") {
            (prior,Err(V::diagnostic("shared compiler output overlaps ordinary build"@)))
        } else {match files.list() {
            None=>(prior,Err(V::diagnostic("missing staged paths"@))),
            Some(items)=>mapped_files(prior,primary,overlay,items@),
        }}
    }
}
spec fn mapped_builds<V:OverlayPaths>(
    prior:OverlayMap,primary:&str,builds:Seq<V>,files:&V,
) -> OverlayStep<V> decreases builds.len() {
    if builds.len()==0 {(prior,Ok(()))}
    else {
        let (next,r)=mapped_build(prior,primary,&builds[0],files);
        match r {
            Err(e)=>(next,Err(e)),
            Ok(())=>mapped_builds(next,primary,builds.drop_first(),files),
        }
    }
}
spec fn mapped_module<V:OverlayPaths>(prior:OverlayMap,module:&V,files:&V) -> OverlayStep<V> {
    match module.at("build"@).text() {
        None=>(prior,Err(V::diagnostic("invalid build"@))),
        Some(primary)=>match module.at("shared_builds"@).list() {
            None=>(prior,Err(V::diagnostic("missing shared builds"@))),
            Some(builds)=>mapped_builds(prior,primary,builds@,files),
        }
    }
}
spec fn disjoint_files<V:OverlayPaths>(paths:OverlayMap,files:Seq<V>) -> RestoreResult<V,()>
    decreases files.len()
{
    if files.len()==0 { Ok(()) }
    else { match files[0].text() {
        None=>Err(V::diagnostic("invalid compiler path"@)),
        Some(path)=>if paths.contains_key(V::key(path)) {
            Err(V::diagnostic("shared target is an ordinary compiler output"@))
        } else {disjoint_files(paths,files.drop_first())},
    }}
}
spec fn disjoint_members<V:OverlayPaths>(paths:OverlayMap,items:ManifestRows<V>) -> RestoreResult<V,()>
    decreases items.len()
{
    if items.len()==0 { Ok(()) }
    else {match items[0].1.at("paths"@).list() {
        None=>Err(V::diagnostic("missing compiler paths"@)),
        Some(files)=>match disjoint_files(paths,files@){
            Err(e)=>Err(e), Ok(())=>disjoint_members(paths,items.drop_first()),
        }
    }}
}
spec fn checked_overlays<V:OverlayPaths>(paths:OverlayMap,manifest:&Materialized<V>) -> RestoreResult<V,()> {
    if paths==Map::empty() {Ok(())} else {disjoint_members(paths,V::members(manifest))}
}
}

#[cfg(not(verus_keep_ghost))]
trait OverlayPaths: MemberFile + ReleaseRow {
    type Paths;
    type Relative: ?Sized;
    type Target;
    fn build_path(&self) -> RestoreResult<Self, &str>;
    fn same_path(a: &str, b: &str) -> bool;
    fn as_path(path: &str) -> &Self::Relative;
    fn strip<'a>(path: &'a str, primary: &str) -> RestoreResult<Self, &'a Self::Relative>;
    fn join_path(overlay: &str, relative: &Self::Relative) -> Self::Target;
    fn same_target(target: &Self::Target, path: &str) -> bool;
    fn replace(paths: &mut Self::Paths, target: Self::Target, path: &str) -> bool;
    fn no_targets(paths: &Self::Paths) -> bool;
    fn occupied(paths: &Self::Paths, path: &str) -> bool;
    fn manifest_rows(rows: &Materialized<Self>) -> ManifestIter<'_, Self>;
    fn member<'a>(it: &mut ManifestIter<'a, Self>) -> Option<(&'a String, &'a Self)>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (V::mappings(final(paths)),out)==mapped_file(V::mappings(old(paths)),primary,overlay,file),
))]
fn map_overlay_file<V: OverlayPaths>(
    paths: &mut V::Paths, primary: &str, overlay: &str, file: &V,
) -> RestoreResult<V, ()> {
    let Some(path) = file.as_text() else { return Err(V::problem("invalid staged path")) };
    let relative = if V::same_path(primary, ".") {
        V::as_path(path)
    } else {
        V::strip(path, primary)?
    };
    let target = V::join_path(overlay, relative);
    if V::same_target(&target, path) || V::replace(paths, target, path) {
        return Err(V::problem("overlapping shared compiler outputs"));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (V::mappings(final(paths)),out)==mapped_build(V::mappings(old(paths)),primary,build,files),
))]
fn map_overlay_build<V: OverlayPaths>(
    paths: &mut V::Paths, primary: &str, build: &V, files: &V,
) -> RestoreResult<V, ()> {
    let Some(overlay) = build.as_text() else { return Err(V::problem("invalid shared build")) };
    if !distinct_overlay(V::same_path(overlay, primary), V::same_path(overlay, ".")) {
        return Err(V::problem("shared compiler output overlaps ordinary build"));
    }
    let Some(items) = files.array() else { return Err(V::problem("missing staged paths")) };
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(items@.skip(0)==items@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),
            mapped_build(V::mappings(old(paths)),primary,build,files)
                ==mapped_files(V::mappings(paths),primary,overlay,items@.skip(i as int)),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=items@.skip(i as int);
            assert(left[0]==items@[i as int]);
            assert(left.drop_first()==items@.skip(i as int+1));
        }
        map_overlay_file(paths, primary, overlay, &items[i])?;
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (V::mappings(final(overlays)),out)==mapped_module(V::mappings(old(overlays)),module,files),
))]
fn add_overlays<V: OverlayPaths>(
    overlays: &mut V::Paths, module: &V, files: &V,
) -> RestoreResult<V, ()> {
    let primary = module.build_path()?;
    let Some(builds) = module.get_field("shared_builds").array() else {
        return Err(V::problem("missing shared builds"));
    };
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(builds@.skip(0)==builds@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=builds.len(),
            mapped_module(V::mappings(old(overlays)),module,files)
                ==mapped_builds(V::mappings(overlays),primary,builds@.skip(i as int),files),
        decreases builds.len()-i,
    ))]
    while i < builds.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=builds@.skip(i as int);
            assert(left[0]==builds@[i as int]);
            assert(left.drop_first()==builds@.skip(i as int+1));
        }
        map_overlay_build(overlays, primary, &builds[i], files)?;
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==disjoint_files(V::mappings(overlays),files@),
))]
fn check_overlay_files<V: OverlayPaths>(overlays: &V::Paths, files: &[V]) -> RestoreResult<V, ()> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(files@.skip(0)==files@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=files.len(),
            disjoint_files(V::mappings(overlays),files@)
                ==disjoint_files(V::mappings(overlays),files@.skip(i as int)),
        decreases files.len()-i,
    ))]
    while i < files.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=files@.skip(i as int);
            assert(left[0]==files@[i as int]);
            assert(left.drop_first()==files@.skip(i as int+1));
        }
        let Some(path) = files[i].as_text() else { return Err(V::problem("invalid compiler path")) };
        if V::occupied(overlays, path) {
            return Err(V::problem("shared target is an ordinary compiler output"));
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==checked_overlays(V::mappings(overlays),manifest),
))]
fn check_overlays<V: OverlayPaths>(
    overlays: &V::Paths, manifest: &Materialized<V>,
) -> RestoreResult<V, ()> {
    if V::no_targets(overlays) {
        return Ok(());
    }
    let mut items = V::manifest_rows(manifest);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant checked_overlays(V::mappings(overlays),manifest)
            ==disjoint_members(V::mappings(overlays),V::remaining(&items)),
        decreases V::remaining(&items).len(),
    ))]
    loop {
        let Some((_, member)) = V::member(&mut items) else { return Ok(()) };
        let Some(files) = member.get_field("paths").array() else {
            return Err(V::problem("missing compiler paths"));
        };
        check_overlay_files(overlays, files)?;
    }
}

// The same checks precede both writers. A snapshot reads ordinary files
// from its private copy. Restoration reads them from the installed tree.
#[cfg(verus_keep_ghost)]
verus! {
trait OverlayOutput: OverlayPaths + RestoreJson {
    type Copies;
    spec fn ordered_pairs(paths:OverlayMap) -> Seq<(Self::Target,Self::Target)>;
    spec fn copies(it:&Self::Copies) -> Seq<(Self::Target,Self::Target)>;
    spec fn native_before(left:&Self::Target,right:&Self::Target) -> bool;
    spec fn source_text(path:&Self::Target) -> PathText;
    spec fn empty_extra() -> Self;
    spec fn receipt_value(self,restored:Map<String,Self>,conflicts:Set<PathText>) -> Self;
    fn empty_paths() -> (p:Self::Paths) ensures Self::mappings(&p)==Map::empty();
    fn sorted_pairs(paths:Self::Paths) -> (it:Self::Copies)
        ensures Self::copies(&it)==Self::ordered_pairs(Self::mappings(&paths)),
            Self::mappings(&paths).dom()==Self::copies(&it).map_values(
                |pair:(Self::Target,Self::Target)| Self::target_key(&pair.0)).to_set(),
            forall|i:int| 0<=i<Self::copies(&it).len() ==>
                Self::mappings(&paths)[Self::target_key(&(#[trigger] Self::copies(&it)[i]).0)]
                    ==Self::source_text(&Self::copies(&it)[i].1),
            forall|i:int,j:int| 0<=i<j<Self::copies(&it).len() ==>
                Self::target_key(&(#[trigger] Self::copies(&it)[i]).0)
                    !=Self::target_key(&(#[trigger] Self::copies(&it)[j]).0)
                && Self::native_before(&Self::copies(&it)[i].0,&Self::copies(&it)[j].0);
    fn next_pair(it:&mut Self::Copies) -> (r:Option<(Self::Target,Self::Target)>)
        ensures match r {
            None=>Self::copies(old(it)).len()==0,
            Some(pair)=>Self::copies(old(it)).len()>0 && Self::copies(old(it))[0]==pair
                && Self::copies(final(it))==Self::copies(old(it)).drop_first(),
        };
    fn extra_field(&self) -> (r:Option<Self>) ensures
        r==match self.item("extra_builds"@) {None=>None,Some(v)=>Some(*v)};
    fn default_extra() -> (v:Self) ensures v==Self::empty_extra(), v.list() is Some, v.list().unwrap().len()==0;
    fn manifest_entry<'a>(manifest:&'a Materialized<Self>,name:&String) -> (v:&'a Self)
        requires manifest@.contains_key(*name),
        ensures *v==manifest@[*name];
    fn include(names:&mut MemberNames,more:MemberNames)
        ensures final(names).deep_view()==old(names).deep_view().union(more.deep_view());
    fn record(restored:&mut Materialized<Self>,name:&String,extra:Self)
        ensures final(restored)@==old(restored)@.insert(*name,extra);
    fn updated(self,restored:Materialized<Self>,conflicts:MemberNames) -> (v:Self)
        ensures v==self.receipt_value(restored@,conflicts.deep_view());
}
trait InstallIo<V:OverlayOutput>:Sized {
    type Dir: ?Sized;
    spec fn read(self,dest:&Self::Dir,stage:&Self::Dir,path:&str,trace:bool)
        -> (Self,RestoreResult<V,Option<bool>>);
    spec fn verified(self,source:&str) -> (Self,RestoreResult<V,()>);
    spec fn installed(self,dest:&Self::Dir,stage:&Self::Dir,paths:Set<PathText>)
        -> (Self,RestoreResult<V,()>);
    spec fn copied(self,from:&Self::Dir,dest:&Self::Dir,source:&V::Target,target:&V::Target)
        -> (Self,RestoreResult<V,()>);
    fn compare(&mut self,dest:&Self::Dir,stage:&Self::Dir,path:&str,trace:bool)
        -> (r:RestoreResult<V,Option<bool>>) ensures (*final(self),r)==old(self).read(dest,stage,path,trace);
    fn checkout(&mut self,source:&str) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).verified(source);
    fn install(&mut self,dest:&Self::Dir,stage:&Self::Dir,paths:&MemberNames) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).installed(dest,stage,paths.deep_view());
    fn copy(&mut self,from:&Self::Dir,dest:&Self::Dir,source:&V::Target,target:&V::Target)
        -> (r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).copied(from,dest,source,target);
}
spec fn copied_pairs<V:OverlayOutput,I:InstallIo<V>>(
    io:I,from:&I::Dir,dest:&I::Dir,items:Seq<(V::Target,V::Target)>,
) -> (I,RestoreResult<V,()>) decreases items.len() {
    if items.len()==0 {(io,Ok(()))}
    else {
        let (after,r)=io.copied(from,dest,&items[0].1,&items[0].0);
        match r {
            Err(e)=>(after,Err(e)),
            Ok(())=>copied_pairs::<V,I>(after,from,dest,items.drop_first()),
        }
    }
}
spec fn snapshot_map<V:OverlayOutput>(
    prior:OverlayMap,modules:&V,entries:ManifestRows<V>,
) -> RestoreResult<V,OverlayMap> decreases entries.len() {
    if entries.len()==0 {Ok(prior)}
    else {
        let (next,r)=mapped_module(prior,modules.at(entries[0].0@),entries[0].1.at("paths"@));
        match r {
            Err(e)=>Err(e), Ok(())=>snapshot_map(next,modules,entries.drop_first()),
        }
    }
}
spec fn snapshot_result<V:OverlayOutput,I:InstallIo<V>>(
    io:I,root:&I::Dir,files:&I::Dir,modules:&V,manifest:&Materialized<V>,
) -> (I,RestoreResult<V,()>) {
    match snapshot_map(Map::empty(),modules,V::members(manifest)) {
        Err(e)=>(io,Err(e)),
        Ok(paths)=>match checked_overlays(paths,manifest) {
            Err(e)=>(io,Err(e)),
            Ok(())=>copied_pairs::<V,I>(io,files,root,V::ordered_pairs(paths)),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait OverlayOutput: OverlayPaths + RestoreJson {
    type Copies;
    fn empty_paths() -> Self::Paths;
    fn sorted_pairs(paths: Self::Paths) -> Self::Copies;
    fn next_pair(it: &mut Self::Copies) -> Option<(Self::Target, Self::Target)>;
    fn extra_field(&self) -> Option<Self>;
    fn default_extra() -> Self;
    fn manifest_entry<'a>(manifest: &'a Materialized<Self>, name: &String) -> &'a Self;
    fn include(names: &mut MemberNames, more: MemberNames);
    fn record(restored: &mut Materialized<Self>, name: &String, extra: Self);
    fn updated(self, restored: Materialized<Self>, conflicts: MemberNames) -> Self;
}
#[cfg(not(verus_keep_ghost))]
trait InstallIo<V: OverlayOutput> {
    type Dir: ?Sized;
    fn compare(&mut self, dest: &Self::Dir, stage: &Self::Dir, path: &str, trace: bool)
        -> RestoreResult<V, Option<bool>>;
    fn checkout(&mut self, source: &str) -> RestoreResult<V, ()>;
    fn install(&mut self, dest: &Self::Dir, stage: &Self::Dir, paths: &MemberNames)
        -> RestoreResult<V, ()>;
    fn copy(&mut self, from: &Self::Dir, dest: &Self::Dir, source: &V::Target, target: &V::Target)
        -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==copied_pairs::<V,I>(*old(io),from,dest,V::ordered_pairs(V::mappings(&paths))),
))]
fn copy_outputs<V: OverlayOutput, I: InstallIo<V>>(
    io: &mut I, from: &I::Dir, dest: &I::Dir, paths: V::Paths,
) -> RestoreResult<V, ()> {
    let mut pairs = V::sorted_pairs(paths);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant copied_pairs::<V,I>(*old(io),from,dest,V::ordered_pairs(V::mappings(&paths)))
            ==copied_pairs::<V,I>(*io,from,dest,V::copies(&pairs)),
        decreases V::copies(&pairs).len(),
    ))]
    loop {
        let Some((target, source)) = V::next_pair(&mut pairs) else { return Ok(()) };
        io.copy(from, dest, &source, &target)?;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    snapshot_map(Map::empty(),modules,V::members(manifest))==match out {
        Err(e)=>Err(e),Ok(paths)=>Ok(V::mappings(&paths)),
    },
))]
fn snapshot_paths<V: OverlayOutput>(
    modules: &V, manifest: &Materialized<V>,
) -> RestoreResult<V, V::Paths> {
    let mut overlays = V::empty_paths();
    let mut members = V::manifest_rows(manifest);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant snapshot_map(Map::empty(),modules,V::members(manifest))
            ==snapshot_map(V::mappings(&overlays),modules,V::remaining(&members)),
        decreases V::remaining(&members).len(),
    ))]
    loop {
        let Some((name, member)) = V::member(&mut members) else { return Ok(overlays) };
        add_overlays(&mut overlays, modules.get_field(name.as_str()), member.get_field("paths"))?;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==snapshot_result(*old(io),root,files,modules,manifest),
))]
fn share_files<V: OverlayOutput, I: InstallIo<V>>(
    io: &mut I, root: &I::Dir, files: &I::Dir, modules: &V, manifest: &Materialized<V>,
) -> RestoreResult<V, ()> {
    let overlays = snapshot_paths(modules, manifest)?;
    check_overlays(&overlays, manifest)?;
    copy_outputs::<V, I>(io, files, root, overlays)
}

use crate::staged_compiler::JsonShape;

#[cfg(verus_keep_ghost)]
verus! {
spec fn trace_requested<V:OverlayOutput>(path:&str,extra:&V,module:&V) -> bool {
    let bytes=path.spec_bytes();
    &&& bytes.len()>=6
    &&& bytes.skip(bytes.len()-6)==".trace".spec_bytes()
    &&& ((extra.list() is Some && extra.list().unwrap().len()>0)
        || module.at("conditional_backends"@).shape()==JsonShape::Bool(true)
        || module.at("plugin_input"@).shape()==JsonShape::Bool(true))
}

spec fn read_outputs<V:OverlayOutput,I:InstallIo<V>>(
    io:I,dest:&I::Dir,stage:&I::Dir,extra:&V,module:&V,items:Seq<V>,missing:Set<PathText>,blocked:nat,
) -> (I,RestoreResult<V,(Set<PathText>,nat)>) decreases items.len() {
    if items.len()==0 {(io,Ok((missing,blocked)))}
    else {match items[0].text() {
        None=>(io,Err(V::diagnostic("invalid staged path"@))),
        Some(path)=>{
            let (after,r)=io.read(dest,stage,path,trace_requested(path,extra,module));
            match r {
                Err(e)=>(after,Err(e)),
                Ok(hit)=>read_outputs(after,dest,stage,extra,module,items.drop_first(),
                    if hit is None {missing.insert(path@)} else {missing},
                    if hit==Some(false) {blocked+1} else {blocked}),
            }
        }
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==trace_requested(path,extra,module)))]
fn use_trace<V: OverlayOutput>(path: &str, extra: &V, module: &V) -> bool {
    let bytes = path.as_bytes();
    let trace = bytes.len() >= 6 && equal_bytes(&bytes[bytes.len() - 6..], ".trace".as_bytes());
    let has_extra = match extra.array() {
        Some(items) => !items.is_empty(),
        None => false,
    };
    compare_trace(
        trace, has_extra,
        matches!(module.get_field("conditional_backends").json_shape(), JsonShape::Bool(true)),
        matches!(module.get_field("plugin_input").json_shape(), JsonShape::Bool(true)),
    )
}

// Continue past conflicts: a later unreadable path is still the first error.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    read_outputs(*old(io),dest,stage,extra,module,items@,Set::empty(),0)
        ==(*final(io),match out {Err(e)=>Err(e),Ok((missing,n))=>Ok((missing.deep_view(),n as nat))}),
))]
fn check_selected_files<V: OverlayOutput, I: InstallIo<V>>(
    io: &mut I, dest: &I::Dir, stage: &I::Dir, extra: &V, module: &V, items: &[V],
) -> RestoreResult<V, (MemberNames, usize)> {
    let mut missing = MemberNames::new();
    let mut blocked = 0usize;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(items@.skip(0)==items@); assert(missing.deep_view()==Set::<PathText>::empty()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant blocked<=i<=items.len(),
            read_outputs(*old(io),dest,stage,extra,module,items@,Set::empty(),0)
                ==read_outputs(*io,dest,stage,extra,module,items@.skip(i as int),missing.deep_view(),blocked as nat),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=items@.skip(i as int);
            assert(left[0]==items@[i as int]);
            assert(left.drop_first()==items@.skip(i as int+1));
        }
        let Some(path) = items[i].as_text() else { return Err(V::problem("invalid staged path")) };
        match io.compare(dest, stage, path, use_trace(path, extra, module))? {
            None => { V::remember(&mut missing, path.to_string()); }
            Some(false) => blocked += 1,
            Some(true) => (),
        }
        i += 1;
    }
    Ok((missing, blocked))
}

struct Installation<V: OverlayOutput> {
    install: MemberNames,
    restored: Materialized<V>,
    conflicts: MemberNames,
    overlays: V::Paths,
}

#[cfg(verus_keep_ghost)]
verus! {
struct InstallPlan<V> {
    install:Set<PathText>,
    restored:Map<String,V>,
    conflicts:Set<PathText>,
    overlays:OverlayMap,
}
impl<V:OverlayOutput> Installation<V> {
    spec fn plan(&self) -> InstallPlan<V> {
        InstallPlan {
            install:self.install.deep_view(), restored:self.restored@,
            conflicts:self.conflicts.deep_view(), overlays:V::mappings(&self.overlays),
        }
    }
}
spec fn empty_plan<V>() -> InstallPlan<V> {
    InstallPlan {install:Set::empty(),restored:Map::empty(),conflicts:Set::empty(),overlays:Map::empty()}
}
spec fn module_installation<V:OverlayOutput,I:InstallIo<V>>(
    io:I,dest:&I::Dir,stage:&I::Dir,prior:InstallPlan<V>,module:&V,name:&String,entry:&V,files:&V,
) -> (I,RestoreResult<V,InstallPlan<V>>) {
    let extra=match entry.item("extra_builds"@) {None=>V::empty_extra(),Some(v)=>*v};
    match files.list() {
        None=>(io,Err(V::diagnostic("missing staged paths"@))),
        Some(items)=>{
            let (after,r)=read_outputs(io,dest,stage,&extra,module,items@,Set::empty(),0);
            (after,match r {
                Err(e)=>Err(e),
                Ok((missing,n))=>if n>0 {
                    Ok(InstallPlan {conflicts:prior.conflicts.insert(name@),..prior})
                } else {
                    let (paths,check)=mapped_module(prior.overlays,module,files);
                    match check {
                        Err(e)=>Err(e),
                        Ok(())=>Ok(InstallPlan {
                            install:prior.install.union(missing),
                            restored:prior.restored.insert(*name,extra),
                            conflicts:prior.conflicts,overlays:paths,
                        }),
                    }
                }
            })
        }
    }
}
trait Selection<'a>:OverlayOutput+'a {
    type Cursor;
    spec fn selected_rows(&'a self) -> Option<ManifestRows<'a,Self>>;
    spec fn unread(it:&Self::Cursor) -> ManifestRows<'a,Self>;
    fn selected_entries(&'a self) -> (r:Option<Self::Cursor>)
        ensures self.selected_rows()==match r {None=>None,Some(it)=>Some(Self::unread(&it))};
    fn next_selected(it:&mut Self::Cursor) -> (r:Option<(&'a String,&'a Self)>)
        ensures match r {
            None=>Self::unread(old(it)).len()==0,
            Some(row)=>Self::unread(old(it)).len()>0 && row==Self::unread(old(it))[0]
                && Self::unread(final(it))==Self::unread(old(it)).drop_first(),
        };
}
spec fn in_manifest<V>(members:ManifestRows<V>,manifest:&Materialized<V>) -> bool {
    forall|i:int| 0<=i<members.len() ==> manifest@.contains_key(*(#[trigger] members[i]).0)
}
spec fn has_entries<'a,V:Selection<'a>>(result:&'a V,manifest:&Materialized<V>) -> bool {
    match result.at("selected"@).selected_rows() {
        None=>true,Some(items)=>in_manifest(items,manifest),
    }
}
spec fn selection_results<V:OverlayOutput,I:InstallIo<V>>(
    io:I,dest:&I::Dir,stage:&I::Dir,prior:InstallPlan<V>,manifest:&Materialized<V>,
    modules:&V,items:ManifestRows<V>,
) -> (I,RestoreResult<V,InstallPlan<V>>) decreases items.len() {
    if items.len()==0 {(io,Ok(prior))}
    else {
        let (name,files)=items[0];
        let (after,r)=module_installation(io,dest,stage,prior,modules.at(name@),name,&manifest@[*name],files);
        match r {
            Err(e)=>(after,Err(e)),
            Ok(next)=>selection_results(after,dest,stage,next,manifest,modules,items.drop_first()),
        }
    }
}
spec fn selected_plan<'a,V:Selection<'a>,I:InstallIo<V>>(
    io:I,dest:&I::Dir,stage:&I::Dir,result:&'a V,manifest:&Materialized<V>,modules:&V,
) -> (I,RestoreResult<V,InstallPlan<V>>) {
    match result.at("selected"@).selected_rows() {
        None=>(io,Err(V::diagnostic("missing staged selection"@))),
        Some(items)=>selection_results(io,dest,stage,empty_plan(),manifest,modules,items),
    }
}
spec fn completed_plan<V:OverlayOutput,I:InstallIo<V>>(
    io:I,dest:&I::Dir,stage:&I::Dir,result:V,manifest:&Materialized<V>,source:&str,p:InstallPlan<V>,
) -> (I,RestoreResult<V,V>) {
    match checked_overlays(p.overlays,manifest) {
        Err(e)=>(io,Err(e)),
        Ok(())=>{
            let receipt=result.receipt_value(p.restored,p.conflicts);
            let (checked,r)=io.verified(source);
            match r {
                Err(e)=>(checked,Err(e)),
                Ok(())=>{
                    let (written,installed)=checked.installed(dest,stage,p.install);
                    match installed {
                        Err(e)=>(written,Err(e)),
                        Ok(())=>{
                            let (done,copies)=copied_pairs::<V,I>(written,dest,dest,V::ordered_pairs(p.overlays));
                            (done,match copies {Err(e)=>Err(e),Ok(())=>Ok(receipt)})
                        }
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Selection<'a>: OverlayOutput + 'a {
    type Cursor;
    fn selected_entries(&'a self) -> Option<Self::Cursor>;
    fn next_selected(it: &mut Self::Cursor) -> Option<(&'a String, &'a Self)>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    module_installation(*old(io),dest,stage,initial.plan(),module,name,entry,files)
        ==(*final(io),match out {Err(e)=>Err(e),Ok(p)=>Ok(p.plan())}),
))]
fn select_module<V: OverlayOutput, I: InstallIo<V>>(
    io: &mut I, dest: &I::Dir, stage: &I::Dir, initial: Installation<V>, module: &V,
    name: &String, entry: &V, files: &V,
) -> RestoreResult<V, Installation<V>> {
    let mut plan = initial;
    let extra = match entry.extra_field() {
        Some(extra) => extra,
        None => V::default_extra(),
    };
    let Some(items) = files.array() else { return Err(V::problem("missing staged paths")) };
    let (missing, blocked) = check_selected_files(io, dest, stage, &extra, module, items)?;
    if restore_module(blocked) {
        add_overlays(&mut plan.overlays, module, files)?;
        V::include(&mut plan.install, missing);
        V::record(&mut plan.restored, name, extra);
    } else {
        V::remember(&mut plan.conflicts, name.clone());
    }
    Ok(plan)
}

// selected_files checks manifest membership before adding a name. Preserve
// that input precondition at the original manifest[name] lookup.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires has_entries(result,manifest), ensures
    selected_plan(*old(io),dest,stage,result,manifest,modules)
        ==(*final(io),match out {Err(e)=>Err(e),Ok(p)=>Ok(p.plan())}),
))]
fn select_installation<'a, V: Selection<'a>, I: InstallIo<V>>(
    io: &mut I, dest: &I::Dir, stage: &I::Dir, result: &'a V, manifest: &Materialized<V>, modules: &V,
) -> RestoreResult<V, Installation<V>> {
    let mut plan = Installation::<V> {
        install: MemberNames::new(), restored: Materialized::new(),
        conflicts: MemberNames::new(), overlays: V::empty_paths(),
    };
    let Some(mut it) = result.get_field("selected").selected_entries() else {
        return Err(V::problem("missing staged selection"));
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(plan.install.deep_view()==Set::<PathText>::empty());
        assert(plan.conflicts.deep_view()==Set::<PathText>::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant in_manifest(V::unread(&it),manifest),
            selected_plan(*old(io),dest,stage,result,manifest,modules)
                ==selection_results(*io,dest,stage,plan.plan(),manifest,modules,V::unread(&it)),
        decreases V::unread(&it).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let left: Ghost<ManifestRows<'a, V>> = verus_exec_expr!(Ghost(V::unread(&it)));
        let Some((name, files)) = V::next_selected(&mut it) else { return Ok(plan) };
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=left@;
            assert(remaining[0].0==name);
            assert forall|i:int| 0<=i<V::unread(&it).len() implies
                manifest@.contains_key(*(#[trigger] V::unread(&it)[i]).0) by {
                assert(V::unread(&it)[i]==remaining[i+1]);
            }
        }
        let module = modules.get_field(name.as_str());
        let entry = V::manifest_entry(manifest, name);
        plan = select_module(io, dest, stage, plan, module, name, entry, files)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn installation_result<'a,V:Selection<'a>,I:InstallIo<V>>(
    io:I,dest:&I::Dir,stage:&I::Dir,result:V,manifest:&Materialized<V>,modules:&V,source:&str,
) -> (I,RestoreResult<V,V>) {
    let (after,r)=selected_plan(io,dest,stage,&result,manifest,modules);
    match r {
        Err(e)=>(after,Err(e)),
        Ok(p)=>completed_plan(after,dest,stage,result,manifest,source,p),
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires has_entries(&result,manifest), ensures
    (*final(io),out)==installation_result(*old(io),dest,stage,result,manifest,modules,source),
))]
fn install_files<V: for<'a> Selection<'a>, I: InstallIo<V>>(
    io: &mut I, dest: &I::Dir, stage: &I::Dir, result: V,
    manifest: &Materialized<V>, modules: &V, source: &str,
) -> RestoreResult<V, V> {
    let plan = select_installation(io, dest, stage, &result, manifest, modules)?;
    check_overlays(&plan.overlays, manifest)?;
    let result = result.updated(plan.restored, plan.conflicts);
    io.checkout(source)?;
    io.install(dest, stage, &plan.install)?;
    copy_outputs::<V, I>(io, dest, dest, plan.overlays)?;
    Ok(result)
}

// A malformed description makes this trace unavailable. Deciding whether
// an unavailable output can be skipped belongs to the selecting caller.
struct TraceOutputs {
    multi: bool,
    ir: bool,
    signature: bool,
    bitcode: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn described<V:MemberFile>(field:&V) -> bool {
    match field.text() { Some(s)=>s@.len()>0, None=>false }
}
spec fn descriptions<V:MemberFile>(items:Seq<V>) -> bool decreases items.len() {
    items.len()==0 || (described(&items[0]) && descriptions(items.drop_first()))
}
spec fn trace_description<V:ReleaseRow+MemberFile>(trace:&V) -> Option<TraceOutputs> {
    let out=trace.at("outputs"@);
    let multi=out.at("m"@).shape()==JsonShape::Bool(true);
    match out.at("o"@).list() {
        None=>None,
        Some(libs)=>if libs.len()==(if multi {3usize} else {1usize})
            && descriptions(libs@) && described(out.at("i"@)) && described(out.at("c"@)) {
            Some(TraceOutputs {
                multi, ir:out.item("r"@) is Some, signature:out.item("rs"@) is Some,
                bitcode:out.item("b"@) is Some,
            })
        } else {None}
    }
}
trait OutputPaths {
    spec fn outputs(&self) -> Set<PathText>;
    fn has_output(&self,path:&str) -> (found:bool) ensures found==self.outputs().contains(path@);
}
trait TraceIndex {
    spec fn data(&self) -> Map<Seq<u8>,TraceOutputs>;
    fn trace_at(&self,bytes:&[u8]) -> (r:Option<&TraceOutputs>)
        ensures match r {
            None=>!self.data().contains_key(bytes@),
            Some(t)=>self.data().contains_key(bytes@) && *t==self.data()[bytes@],
        };
}

spec fn output_pair(paths:Set<PathText>,file:PathText,required:bool) -> bool {
    &&& required ==> paths.contains(file)
    &&& paths.contains(file) ==> paths.contains(file+".hash"@)
}
spec fn all_outputs(t:&TraceOutputs,lib:PathText,ir:PathText,paths:Set<PathText>) -> bool {
    &&& output_pair(paths,lib+".olean"@,true)
    &&& output_pair(paths,lib+".ilean"@,true)
    &&& output_pair(paths,ir+".c"@,true)
    &&& output_pair(paths,lib+".olean.server"@,t.multi)
    &&& output_pair(paths,lib+".olean.private"@,t.multi)
    &&& output_pair(paths,lib+".ir"@,t.ir)
    &&& output_pair(paths,lib+".ir.sig"@,t.signature)
    &&& output_pair(paths,ir+".bc"@,t.bitcode)
}
spec fn root_outputs<V:MemberFile>(
    stem:PathText,root:&V,paths:Set<PathText>,traces:Map<Seq<u8>,TraceOutputs>,
) -> bool {
    match root.text() {
        None=>false,
        Some(dir)=>{
            let prefix=path_prefix(dir@);
            let lib=prefix+"lib/lean/"@+stem;
            let name=lib+".trace"@;
            let key=vstd::utf8::encode_utf8(name);
            paths.contains(name) && traces.contains_key(key)
                && all_outputs(&traces[key],lib,prefix+"ir/"@+stem,paths)
        }
    }
}
spec fn variant_outputs<V:MemberFile>(
    stem:PathText,extra:Seq<V>,paths:Set<PathText>,traces:Map<Seq<u8>,TraceOutputs>,
) -> bool decreases extra.len() {
    extra.len()==0 || (root_outputs(stem,&extra[0],paths,traces)
        && variant_outputs(stem,extra.drop_first(),paths,traces))
}
spec fn member_outputs<V:MemberFile+ReleaseRow>(
    name:PathText,entry:&V,paths:Set<PathText>,traces:Map<Seq<u8>,TraceOutputs>,
) -> bool {
    let stem=path_stem(name);
    root_outputs(stem,entry.at("build"@),paths,traces) &&
        match entry.at("extra_builds"@).list() {
            None=>true,Some(extra)=>variant_outputs(stem,extra@,paths,traces),
        }
}
}

#[cfg(not(verus_keep_ghost))]
trait OutputPaths {
    fn has_output(&self, path: &str) -> bool;
}
#[cfg(not(verus_keep_ghost))]
trait TraceIndex {
    fn trace_at(&self, bytes: &[u8]) -> Option<&TraceOutputs>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==described(field)))]
fn nonempty_description<V: MemberFile>(field: &V) -> bool {
    match field.as_text() {
        Some(value) => !value.is_empty(),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==descriptions(items@)))]
fn library_descriptions<V: MemberFile>(items: &[V]) -> bool {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(items@.skip(0)==items@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(), descriptions(items@)==descriptions(items@.skip(i as int)),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=items@.skip(i as int);
            assert(left[0]==items@[i as int]);
            assert(left.drop_first()==items@.skip(i as int+1));
        }
        if !nonempty_description(&items[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==output_pair(paths.outputs(),base@+suffix@,required),
))]
fn output_present<P: OutputPaths>(paths: &P, base: &str, suffix: &str, required: bool) -> bool {
    let path = with_suffix(base, suffix);
    compiler_output(
        required,
        paths.has_output(&path),
        paths.has_output(&with_suffix(&path, ".hash")),
    )
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==match decoded {None=>None,Some(t)=>trace_description(&t)}))]
fn describe_trace<V: MemberFile + ReleaseRow>(decoded: Option<V>) -> Option<TraceOutputs> {
    let trace = decoded?;
    let outputs = trace.get_field("outputs");
    let multi = matches!(outputs.get_field("m").json_shape(), JsonShape::Bool(true));
    let libraries = outputs.get_field("o").array()?;
    let values = library_descriptions(libraries)
        && nonempty_description(outputs.get_field("i"))
        && nonempty_description(outputs.get_field("c"));
    if !trace_libraries(multi, libraries.len(), values) {
        return None;
    }
    Some(TraceOutputs {
        multi,
        ir: outputs.has_field("r"),
        signature: outputs.has_field("rs"),
        bitcode: outputs.has_field("b"),
    })
}

impl TraceOutputs {
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
        ok==all_outputs(self,lib@,ir@,paths.outputs()),
    ))]
    fn complete<P: OutputPaths>(&self, lib: &str, ir: &str, paths: &P) -> bool {
        output_present(paths, lib, ".olean", true)
            && output_present(paths, lib, ".ilean", true)
            && output_present(paths, ir, ".c", true)
            && output_present(paths, lib, ".olean.server", self.multi)
            && output_present(paths, lib, ".olean.private", self.multi)
            && output_present(paths, lib, ".ir", self.ir)
            && output_present(paths, lib, ".ir.sig", self.signature)
            && output_present(paths, ir, ".bc", self.bitcode)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==root_outputs(stem@,build,paths.outputs(),traces.data()),
))]
fn complete_build<V: MemberFile, P: OutputPaths, T: TraceIndex>(
    stem: &str, build: &V, paths: &P, traces: &T,
) -> bool {
    let Some(root) = build.as_text() else { return false };
    let prefix = build_prefix(root);
    let mut lib = with_suffix(&prefix, "lib/lean/");
    lib.push_str(stem);
    let trace = with_suffix(&lib, ".trace");
    if !paths.has_output(&trace) {
        return false;
    }
    let Some(outputs) = traces.trace_at(trace.as_str().as_bytes()) else { return false };
    let mut ir = with_suffix(&prefix, "ir/");
    ir.push_str(stem);
    outputs.complete(&lib, &ir, paths)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==member_outputs(name@,entry,paths.outputs(),traces.data()),
))]
fn complete_outputs<V: ReleaseRow + MemberFile, P: OutputPaths, T: TraceIndex>(
    name: &str, entry: &V, paths: &P, traces: &T,
) -> bool {
    let stem = module_stem(name);
    if !complete_build(&stem, entry.get_field("build"), paths, traces) {
        return false;
    }
    let Some(extra) = entry.get_field("extra_builds").array() else { return true };
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(extra@.skip(0)==extra@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=extra.len(), member_outputs(name@,entry,paths.outputs(),traces.data())
            ==variant_outputs(stem@,extra@.skip(i as int),paths.outputs(),traces.data()),
        decreases extra.len()-i,
    ))]
    while i < extra.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=extra@.skip(i as int);
            assert(left[0]==extra@[i as int]);
            assert(left.drop_first()==extra@.skip(i as int+1));
        }
        if !complete_build(&stem, &extra[i], paths, traces) {
            return false;
        }
        i += 1;
    }
    true
}

// Checked worker modules precede coherence and request checks. The manifest
// and seeds stay borrowed until the original JSON receipt is serialized.
struct ArchiveQuery<'a, V, T> {
    candidates: bool,
    verify: bool,
    seeds: &'a MemberNames,
    traces: &'a T,
    manifest: &'a Materialized<V>,
    owners: &'a V,
    fallbacks: &'a V,
    owner: &'a str,
    host: &'a str,
}

#[cfg(verus_keep_ghost)]
verus! {
type ChosenFiles = Map<String,Set<PathText>>;
type Picked = (ChosenFiles,Set<String>);

trait ArchiveRow<'a>:Selection<'a>+RestoreFields {
    type Inventory: ArchivePaths;
    type Files: OutputPaths;
    type Decisions;
    spec fn picks(d:&Self::Decisions) -> Picked;
    spec fn receipt_json(digest:PathText,p:Picked) -> Self;
    fn inventory_has(set:&Self::Inventory,path:&str) -> (ok:bool)
        ensures ok==set.names().contains(path@);
    spec fn plugin_order(paths:Set<PathText>) -> Seq<String>;
    fn ordered_plugin(set:Self::Inventory) -> (files:Vec<String>)
        ensures files.deep_view().to_set()==set.names(), files@==Self::plugin_order(set.names()),
            forall|i:int,j:int| 0<=i<j<files.len() ==>
                (#[trigger] files@[i])@!=(#[trigger] files@[j])@ &&
                crate::compiler_keys::runtime::before(files@[i]@,files@[j]@);
    fn discard(p:&mut Self::Files,path:&str) -> (removed:bool)
        ensures removed==old(p).outputs().contains(path@),
            final(p).outputs()==old(p).outputs().remove(path@);
    fn no_files(p:&Self::Files) -> (empty:bool) ensures empty==(p.outputs()==Set::empty());
    fn paths() -> (p:Self::Files) ensures p.outputs()==Set::empty();
    fn keep(p:&mut Self::Files,path:&'a str)
        ensures final(p).outputs()==old(p).outputs().insert(path@);
    fn find_entry(manifest:&'a Materialized<Self>,name:&String) -> (entry:Option<&'a Self>)
        ensures match entry {
            None=>!manifest@.contains_key(*name),
            Some(v)=>manifest@.contains_key(*name) && *v==manifest@[*name],
        };
    fn named_error(prefix:&'static str,name:&str) -> (e:Self::Fault)
        ensures e==Self::diagnostic(prefix@+name@);
    fn no_decisions() -> (d:Self::Decisions) ensures Self::picks(&d)==(Map::empty(),Set::empty());
    fn chosen(d:&Self::Decisions,name:&String) -> (found:bool)
        ensures found==Self::picks(d).0.contains_key(*name);
    fn skipped(d:&Self::Decisions,name:&String) -> (found:bool)
        ensures found==Self::picks(d).1.contains(*name);
    fn accept(d:&mut Self::Decisions,name:&'a String,files:Self::Files)
        ensures Self::picks(final(d))==(Self::picks(old(d)).0.insert(*name,files.outputs()),Self::picks(old(d)).1);
    fn skip(d:&mut Self::Decisions,name:&'a String)
        ensures Self::picks(final(d))==(Self::picks(old(d)).0,Self::picks(old(d)).1.insert(*name));
    fn serialize_selection(d:Self::Decisions,digest:&str) -> (v:Self)
        ensures v==Self::receipt_json(digest@,Self::picks(&d)),
            v.at("selected"@).selected_rows() is Some,
            v.at("selected"@).selected_rows().unwrap().map_values(
                |pair:(&String,&Self)| *pair.0).to_set()==Self::picks(&d).0.dom();
}

spec fn flag<V:ReleaseRow>(entry:&V,key:PathText) -> Option<Option<bool>> {
    if entry.item(key) is None { None }
    else { Some(match entry.at(key).shape() { JsonShape::Bool(b)=>Some(b), _=>None }) }
}

spec fn archive_row<V:MemberFile+ReleaseRow>(entry:&V) -> MemberFiles<V> {
    MemberFiles {
        plugin:flag(entry,"plugin_input"@), report:flag(entry,"report"@),
        facts:entry.item("report_facts"@) is Some, primary:entry.at("build"@).text(),
        extras:if entry.item("extra_builds"@) is None {None} else {Some(entry.at("extra_builds"@).list())},
        paths:entry.at("paths"@).list(),
    }
}

spec fn report_file(path:&str) -> bool {
    let prefix="lean-inspector/modules/".spec_bytes();
    path.spec_bytes().len()>=prefix.len() && path.spec_bytes().take(prefix.len() as int)==prefix
}
spec fn bitcode_file(path:&str) -> bool {
    let bytes=path.spec_bytes();
    bytes.len()>=3 && bytes.skip(bytes.len()-3)==".bc".spec_bytes()
}
spec fn member_paths<V:MemberFile+ReleaseRow>(
    allowed:Set<PathText>,items:Seq<V>,paths:Set<PathText>,bitcode:bool,
) -> RestoreResult<V,(Set<PathText>,bool)> decreases items.len() {
    if items.len()==0 {Ok((paths,bitcode))}
    else { match items[0].text() {
        None=>Err(V::diagnostic("invalid archive path"@)),
        Some(p)=>if !allowed.contains(p@) {
            Err(V::diagnostic("compiler plugin belongs to another platform"@))
        } else if report_file(p) { member_paths(allowed,items.drop_first(),paths,bitcode) }
        else { member_paths(allowed,items.drop_first(),paths.insert(p@),bitcode || bitcode_file(p)) },
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait ArchiveRow<'a>: Selection<'a> + RestoreFields {
    type Inventory: ArchivePaths;
    type Files: OutputPaths;
    type Decisions;
    fn inventory_has(set: &Self::Inventory, path: &str) -> bool;
    fn ordered_plugin(set: Self::Inventory) -> Vec<String>;
    fn discard(p: &mut Self::Files, path: &str) -> bool;
    fn no_files(p: &Self::Files) -> bool;
    fn paths() -> Self::Files;
    fn keep(files: &mut Self::Files, path: &'a str);
    fn find_entry(manifest: &'a Materialized<Self>, name: &String) -> Option<&'a Self>;
    fn named_error(prefix: &'static str, name: &str) -> Self::Fault;
    fn no_decisions() -> Self::Decisions;
    fn chosen(d: &Self::Decisions, name: &String) -> bool;
    fn skipped(d: &Self::Decisions, name: &String) -> bool;
    fn accept(d: &mut Self::Decisions, name: &'a String, files: Self::Files);
    fn skip(d: &mut Self::Decisions, name: &'a String);
    fn serialize_selection(d: Self::Decisions, digest: &str) -> Self;
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==flag(entry,key@)))]
fn optional_flag<V: ReleaseRow>(entry: &V, key: &str) -> Option<Option<bool>> {
    if !entry.has_field(key) {
        return None;
    }
    Some(match entry.get_field(key).json_shape() {
        JsonShape::Bool(b) => Some(b),
        _ => None,
    })
}

#[cfg_attr(verus_keep_ghost,verus_spec(row=>ensures row==archive_row(entry)))]
fn member_fields<V: MemberFile + ReleaseRow>(entry: &V) -> MemberFiles<'_, V> {
    MemberFiles {
        plugin: optional_flag(entry, "plugin_input"),
        report: optional_flag(entry, "report"),
        facts: entry.has_field("report_facts"),
        primary: entry.get_field("build").as_text(),
        extras: if entry.has_field("extra_builds") {
            Some(entry.get_field("extra_builds").array())
        } else {
            None
        },
        paths: entry.get_field("paths").array(),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==report_file(path)))]
fn report_member(path: &str) -> bool {
    let prefix = "lean-inspector/modules/".as_bytes();
    let bytes = path.as_bytes();
    bytes.len() >= prefix.len() && equal_bytes(&bytes[..prefix.len()], prefix)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==bitcode_file(path)))]
fn bitcode_member(path: &str) -> bool {
    let bytes = path.as_bytes();
    bytes.len() >= 3 && equal_bytes(&bytes[bytes.len() - 3..], ".bc".as_bytes())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    member_paths(allowed.names(),items@,Set::empty(),false)==match out {
        Err(e)=>Err(e),Ok((paths,bc))=>Ok((paths.outputs(),bc)),
    },
))]
fn filter_paths<'a, V: ArchiveRow<'a>>(
    allowed: &V::Inventory, items: &'a [V],
) -> RestoreResult<V, (V::Files, bool)> {
    let mut paths = V::paths();
    let mut bitcode = false;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(items@.skip(0)==items@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),
            member_paths(allowed.names(),items@,Set::empty(),false)
                ==member_paths(allowed.names(),items@.skip(i as int),paths.outputs(),bitcode),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=items@.skip(i as int);
            assert(left[0]==items@[i as int]);
            assert(left.drop_first()==items@.skip(i as int+1));
        }
        let Some(path) = items[i].as_text() else {
            return Err(V::problem("invalid archive path"));
        };
        if !V::inventory_has(allowed, path) {
            return Err(V::problem("compiler plugin belongs to another platform"));
        }
        if !report_member(path) {
            V::keep(&mut paths, path);
            bitcode = bitcode || bitcode_member(path);
        }
        i += 1;
    }
    Ok((paths, bitcode))
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==(required.deep_view().to_set().subset_of(paths.outputs())),
))]
fn covers_plugin<P: OutputPaths>(paths: &P, required: Vec<String>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=required.len(),
            forall|j:int| 0<=j<i ==> paths.outputs().contains(#[trigger] required.deep_view()[j]),
        decreases required.len()-i,
    ))]
    while i < required.len() {
        if !paths.has_output(required[i].as_str()) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(required.deep_view().to_set().contains(required.deep_view()[i as int])); }
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|p:PathText| required.deep_view().to_set().contains(p) implies
            paths.outputs().contains(p) by {
            let j=choose|j:int| 0<=j<required.len() && required.deep_view()[j]==p;
        }
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn plain_variants<V:ReleaseRow>(entry:&V) -> bool {
    let extra=entry.at("extra_builds"@);
    entry.item("extra_builds"@) is None || (extra.list() is Some && extra.list().unwrap().len()==0)
}
spec fn layout_ok<V:ReleaseRow>(entry:&V,module:&V,plugin:bool) -> bool {
    let extra=if entry.item("extra_builds"@) is None {
        let planned=module.at("extra_builds"@).list();
        planned is Some && planned.unwrap().len()==0
    } else {module.at("extra_builds"@).equal_json(entry.at("extra_builds"@))};
    &&& entry.at("build"@).equal_json(module.at("build"@))
    &&& module.at("plugin_input"@).shape()==JsonShape::Bool(plugin)
    &&& extra || (module.at("conditional_backends"@).shape()==JsonShape::Bool(true) && plain_variants(entry))
}

spec fn usable_payload<V:MemberFile+ReleaseRow,T:TraceIndex>(
    q:&ArchiveQuery<V,T>,name:PathText,entry:&V,coherent:bool,seed:bool,plugin:bool,
    files:Set<PathText>,bc:bool,
) -> RestoreResult<V,bool> {
    if seed && (bc || plugin || !plain_variants(entry)) {Ok(false)}
    else if coherent && q.candidates && plugin && entry.at("build"@).text() is None {
        Err(V::diagnostic("invalid build"@))
    } else if coherent && q.candidates && plugin &&
        !plugin_files(Set::empty(),name,entry.at("build"@).text().unwrap()@,false,q.host@).subset_of(files) {
        Ok(false)
    } else if !q.verify || member_outputs(name,entry,files,q.traces.data()) {Ok(true)}
    else if coherent && (q.candidates || seed) {Ok(false)}
    else {Err(V::diagnostic("invalid compiler outputs for "@+name))}
}
spec fn chosen_payload<V:MemberFile+ReleaseRow,T:TraceIndex>(
    q:&ArchiveQuery<V,T>,name:PathText,entry:&V,module:&V,coherent:bool,seed:bool,
) -> RestoreResult<V,Option<Set<PathText>>> {
    let plugin=entry.at("plugin_input"@).shape()==JsonShape::Bool(true);
    if !layout_ok(entry,module,plugin) {
        if coherent && (q.candidates || seed) {Ok(None)}
        else {Err(V::diagnostic("compiler layout differs for "@+name))}
    } else {match expected_files(name,&archive_row(entry),true,false,q.host@) {
        Err(e)=>Err(V::diagnostic(e@)),
        Ok(local)=>match entry.at("paths"@).list() {
            None=>Err(V::diagnostic("missing archive paths"@)),
            Some(items)=>match member_paths(local,items@,Set::empty(),false) {
                Err(e)=>Err(e),
                Ok((paths,bc))=>match usable_payload(q,name,entry,coherent,seed,plugin,paths,bc) {
                    Err(e)=>Err(e), Ok(yes)=>if yes {Ok(Some(paths))} else {Ok(None)},
                },
            }
        }
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    chosen_payload(q,name@,entry,module,coherent,seed)==match out {
        Err(e)=>Err(e),Ok(None)=>Ok(None),Ok(Some(files))=>Ok(Some(files.outputs())),
    },
))]
fn select_payload<'a, V: ArchiveRow<'a>, T: TraceIndex>(
    q: &ArchiveQuery<'a, V, T>, name: &str, entry: &'a V, module: &V, coherent: bool, seed: bool,
) -> RestoreResult<V, Option<V::Files>> {
    let candidate = q.candidates || seed;
    let plugin = matches!(entry.get_field("plugin_input").json_shape(), JsonShape::Bool(true));
    let (extra, plain) = if entry.has_field("extra_builds") {
        (module.same_field(entry, "extra_builds"), empty_array(entry.get_field("extra_builds")))
    } else {
        (empty_array(module.get_field("extra_builds")), true)
    };
    match restore_choice(
        entry.same_field(module, "build"),
        matches!(module.get_field("plugin_input").json_shape(), JsonShape::Bool(b) if b == plugin),
        extra,
        matches!(module.get_field("conditional_backends").json_shape(), JsonShape::Bool(true)),
        plain, coherent, candidate,
    ) {
        RestoreChoice::Use => (),
        RestoreChoice::Skip => return Ok(None),
        RestoreChoice::Reject => return Err(V::named_error("compiler layout differs for ", name)),
    }
    let local = match declared_inventory::<V::Inventory, V>(name, &member_fields(entry), true, false, q.host) {
        Ok(files) => files,
        Err(e) => return Err(V::problem(e)),
    };
    let Some(items) = entry.get_field("paths").array() else {
        return Err(V::problem("missing archive paths"));
    };
    let (paths, bitcode) = filter_paths::<V>(&local, items)?;
    if !seed_payload(seed, bitcode, plugin, !plain) {
        return Ok(None);
    }
    if coherent && q.candidates && plugin {
        let required = plugin_inventory::<V::Inventory>(name, entry.build_path()?, false, q.host);
        if !covers_plugin(&paths, V::ordered_plugin(required)) {
            return Ok(None);
        }
    }
    if q.verify {
        match output_choice(complete_outputs(name, entry, &paths, q.traces), coherent, candidate) {
            RestoreChoice::Use => (),
            RestoreChoice::Skip => return Ok(None),
            RestoreChoice::Reject => return Err(V::named_error("invalid compiler outputs for ", name)),
        }
    }
    Ok(Some(paths))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn selected_request<'a,V:ArchiveRow<'a>,T:TraceIndex>(
    q:&ArchiveQuery<'a,V,T>,modules:&V,coherent:bool,left:Seq<String>,p:Picked,digest:PathText,
) -> RestoreResult<V,V> decreases left.len() {
    if left.len()==0 { Ok(V::receipt_json(digest,p)) }
    else {
        let name=left[0];
        let primary=match q.owners.at(name@).as_name(){None=>false,Some(s)=>s@==q.owner@};
        let alternate=match q.fallbacks.at(name@).as_name(){None=>false,Some(s)=>s@==q.owner@};
        if p.0.contains_key(name) || p.1.contains(name) {
            Err(V::diagnostic("repeated restore member"@))
        } else if !primary && !(q.candidates && alternate) {
            Err(V::diagnostic("compiler archive does not own requested member"@))
        } else if modules.item(name@) is None {
            Err(V::diagnostic("missing compiler worker module"@))
        } else if !q.manifest@.contains_key(name) {
            Err(V::diagnostic("requested member missing from archive"@))
        } else {
            let seed=q.seeds.deep_view().contains(name@);
            match chosen_payload(q,name@,&q.manifest@[name],modules.at(name@),coherent,seed) {
                Err(e)=>Err(e),
                Ok(files)=>{
                    let next=match files {
                        Some(paths)=>(p.0.insert(name,paths),p.1),
                        None=>(p.0,p.1.insert(name)),
                    };
                    selected_request(q,modules,coherent,left.drop_first(),next,digest)
                }
            }
        }
    }
}
spec fn archive_decision<'a,V:ArchiveRow<'a>,T:TraceIndex>(
    q:&ArchiveQuery<'a,V,T>,checked:RestoreResult<V,V>,dag:&V,members:Seq<String>,digest:PathText,
) -> RestoreResult<V,V> {
    match checked {
        Err(e)=>Err(e),
        Ok(modules)=>match flag(dag,"coherent"@).unwrap_or(Some(false)) {
            None=>Err(V::diagnostic("invalid compiler coherence flag"@)),
            Some(coherent)=>selected_request(q,&modules,coherent,members,(Map::empty(),Set::empty()),digest),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==archive_decision(q,checked,dag,members@,digest@),
    match out { Ok(v)=>has_entries(&v,q.manifest), Err(_)=>true },
))]
fn choose_archive<'a, V: ArchiveRow<'a>, T: TraceIndex>(
    q: &ArchiveQuery<'a, V, T>, checked: RestoreResult<V, V>, dag: &V, members: &'a [String],
    digest: &str,
) -> RestoreResult<V, V> {
    let modules = checked?;
    let Some(coherent) = optional_flag(dag, "coherent").unwrap_or(Some(false)) else {
        return Err(V::problem("invalid compiler coherence flag"));
    };
    let mut decisions = V::no_decisions();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(members@.skip(0)==members@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(), V::picks(&decisions).0.dom().subset_of(q.manifest@.dom()),
            archive_decision(q,checked,dag,members@,digest@)
                ==selected_request(q,&modules,coherent,members@.skip(i as int),V::picks(&decisions),digest@),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=members@.skip(i as int);
            assert(left[0]==members@[i as int]);
            assert(left.drop_first()==members@.skip(i as int+1));
        }
        let name = &members[i];
        let key = name.as_str();
        let seed = V::present(q.seeds, key);
        if V::chosen(&decisions, name) || V::skipped(&decisions, name) {
            return Err(V::problem("repeated restore member"));
        }
        if !requested_owner(
            matches!(q.owners.text_field(key), Some(s) if s == q.owner), q.candidates,
            matches!(q.fallbacks.text_field(key), Some(s) if s == q.owner),
        ) {
            return Err(V::problem("compiler archive does not own requested member"));
        }
        if !modules.has_field(key) {
            return Err(V::problem("missing compiler worker module"));
        }
        let module = modules.get_field(key);
        let Some(entry) = V::find_entry(q.manifest, name) else {
            return Err(V::problem("requested member missing from archive"));
        };
        match select_payload(q, key, entry, module, coherent, seed)? {
            Some(paths) => V::accept(&mut decisions, name, paths),
            None => V::skip(&mut decisions, name),
        }
        i += 1;
    }
    let result = V::serialize_selection(decisions, digest);
    #[cfg(verus_keep_ghost)]
    proof! {
        let rows=result.at("selected"@).selected_rows().unwrap();
        let names=rows.map_values(|pair:(&String,&V)| *pair.0);
        assert(names.len()==rows.len());
        assert forall|j:int| 0<=j<rows.len() implies
            q.manifest@.contains_key(*(#[trigger] rows[j]).0) by {
            assert(names[j]==*rows[j].0);
            assert(names.to_set().contains(names[j]));
        }
    }
    Ok(result)
}

// A descriptor is checked before any sidecar read. A failed second claim
// must not replace the first digest for the same path.
#[cfg(verus_keep_ghost)]
verus! {
trait BackendIo<V:ReleaseRow>: Sized {
    type Root: ?Sized;
    spec fn stripped<'a>(text:PathText,tail:PathText) -> Option<&'a str>;
    spec fn sidecar(self,root:&Self::Root,path:PathText) -> (Self,RestoreResult<V,Vec<u8>>);
    spec fn recorded(self,root:&Self::Root,path:PathText,digest:PathText) -> Self;
    spec fn trace(self,root:&Self::Root,path:PathText) -> (Self,RestoreResult<V,V>);
    spec fn traced(self,root:&Self::Root,path:PathText) -> Self;
    fn read_trace(&mut self,root:&Self::Root,path:&str) -> (r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).trace(root,path@);
    fn record_plugin(&mut self,root:&Self::Root,path:&str)
        ensures *final(self)==old(self).traced(root,path@);
    fn strip<'a>(text:&'a str,tail:&str) -> (r:Option<&'a str>)
        ensures r==Self::stripped(text@,tail@),
            (r is Some)==(text@.len()>=tail@.len() && text@.skip(text@.len()-tail@.len())==tail@),
            r is Some ==> text@==r.unwrap()@+tail@;
    fn read_sidecar(&mut self,root:&Self::Root,path:&str) -> (r:RestoreResult<V,Vec<u8>>)
        ensures (*final(self),r)==old(self).sidecar(root,path@);
    fn record_hash(&mut self,root:&Self::Root,path:&str,digest:&str)
        ensures *final(self)==old(self).recorded(root,path@,digest@);
}
spec fn lake_digest(d:&str)->bool {
    let b=d.spec_bytes();
    &&& b.len()==16
    &&& forall|i:int| 0<=i<b.len() ==>
        ('0' as u8 <= (#[trigger] b[i]) <= '9' as u8 || 'a' as u8 <= b[i] <= 'f' as u8)
}
spec fn claimed<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    io:B,root:&B::Root,path:PathText,suffix:PathText,value:&V,
) -> (B,RestoreResult<V,()>) {
    let descriptor=match value.text() {
        None=>None, Some(s)=>B::stripped(s@,"."@+suffix),
    };
    if descriptor is None || !lake_digest(descriptor.unwrap()) {
        (io,Err(V::diagnostic("invalid Lake output descriptor for "@+path)))
    } else {
        let digest=descriptor.unwrap();
        let (after,r)=io.sidecar(root,path+".hash"@);
        match r {
            Err(e)=>(after,Err(e)),
            Ok(actual)=>if actual@!=digest.spec_bytes() {
                (after,Err(V::diagnostic("Lake sidecar differs for "@+path)))
            } else {(after.recorded(root,path,digest@),Ok(()))},
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait BackendIo<V: ReleaseRow>: Sized {
    type Root: ?Sized;
    fn strip<'a>(text: &'a str, tail: &str) -> Option<&'a str>;
    fn read_sidecar(&mut self, root: &Self::Root, path: &str) -> RestoreResult<V, Vec<u8>>;
    fn read_trace(&mut self, root: &Self::Root, path: &str) -> RestoreResult<V, V>;
    fn record_plugin(&mut self, root: &Self::Root, path: &str);
    fn record_hash(&mut self, root: &Self::Root, path: &str, digest: &str);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==claimed(*old(io),root,path@,suffix@,value),
))]
fn claim_output<'a, V: ArchiveRow<'a>, B: BackendIo<V>>(
    io: &mut B, root: &B::Root, path: &str, suffix: &str, value: &V,
) -> RestoreResult<V, ()> {
    let digest = match value.as_text() {
        None => None,
        Some(text) => B::strip(text, &with_suffix(".", suffix)),
    };
    let Some(hash) = digest else {
        return Err(V::named_error("invalid Lake output descriptor for ", path));
    };
    if !lowercase_hex(hash.as_bytes(), 16) {
        return Err(V::named_error("invalid Lake output descriptor for ", path));
    }
    let bytes = io.read_sidecar(root, &with_suffix(path, ".hash"))?;
    if !equal_bytes(&bytes, hash.as_bytes()) {
        return Err(V::named_error("Lake sidecar differs for ", path));
    }
    io.record_hash(root, path, hash);
    Ok(())
}

// One ordered hash per file, then one status per plugin trace. The file
// iterator is the value half of the BTreeMap used to send the keys to Lake.
#[cfg(verus_keep_ghost)]
verus! {
trait LakeBatch: Sized {
    type Error;
    type Values;
    spec fn digests(&self) -> Seq<String>;
    spec fn plugins(&self) -> nat;
    spec fn answer(self) -> Result<Vec<String>,Self::Error>;
    spec fn remaining(values:&Self::Values) -> Seq<String>;
    spec fn mismatch() -> Self::Error;
    fn file_count(&self) -> (n:usize) ensures n==self.digests().len();
    fn trace_count(&self) -> (n:usize) ensures n==self.plugins();
    fn read(self) -> (r:Result<(Vec<String>,Self::Values),Self::Error>)
        ensures match r {
            Err(e)=>self.answer()==Err(e),
            Ok((lines,values))=>self.answer()==Ok(lines) && Self::remaining(&values)==self.digests()
                && lines.len()>=self.digests().len(),
        };
    fn next_hash(values:&mut Self::Values) -> (hash:Option<String>)
        requires Self::remaining(old(values)).len()>0,
        ensures hash==Some(Self::remaining(old(values))[0]),
            Self::remaining(final(values))==Self::remaining(old(values)).drop_first();
    fn different() -> (e:Self::Error) ensures e==Self::mismatch();
}

spec fn same_hashes(expected:Seq<String>,actual:Seq<String>) -> bool decreases expected.len() {
    expected.len()==0 || (actual.len()>0 && expected[0]@==actual[0]@
        && same_hashes(expected.drop_first(),actual.drop_first()))
}
spec fn valid_plugins(lines:Seq<String>) -> bool decreases lines.len() {
    lines.len()==0 || (lines[0]@=="valid"@ && valid_plugins(lines.drop_first()))
}
spec fn lake_result<B:LakeBatch>(batch:B) -> Result<(),B::Error> {
    let n=batch.digests().len();
    if n==0 {Ok(())} else {match batch.answer() {
        Err(e)=>Err(e),
        Ok(lines)=>if lines.len()==n+batch.plugins() && same_hashes(batch.digests(),lines@)
            && valid_plugins(lines@.skip(n as int)) {Ok(())} else {Err(B::mismatch())},
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait LakeBatch: Sized {
    type Error;
    type Values;
    fn file_count(&self) -> usize;
    fn trace_count(&self) -> usize;
    fn read(self) -> Result<(Vec<String>, Self::Values), Self::Error>;
    fn next_hash(values: &mut Self::Values) -> Option<String>;
    fn different() -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>
    requires B::remaining(&expected).len()==count, count<=lines.len(),
    ensures ok==same_hashes(B::remaining(&expected),lines@),
))]
fn matching_hashes<B: LakeBatch>(expected: B::Values, lines: &[String], count: usize) -> bool {
    let mut values = expected;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(lines@.skip(0)==lines@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=count<=lines.len(), B::remaining(&values).len()==count-i,
            same_hashes(B::remaining(&expected),lines@)
                ==same_hashes(B::remaining(&values),lines@.skip(i as int)),
        decreases count-i,
    ))]
    while i < count {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=lines@.skip(i as int);
            assert(left[0]==lines@[i as int]);
            assert(left.drop_first()==lines@.skip(i as int+1));
        }
        let Some(expected_hash) = B::next_hash(&mut values) else { return false };
        if expected_hash.as_str() != lines[i].as_str() {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>
    requires count<=lines.len(),
    ensures ok==valid_plugins(lines@.skip(count as int)),
))]
fn matching_traces(lines: &[String], count: usize) -> bool {
    let mut i = count;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=lines.len(),
            valid_plugins(lines@.skip(count as int))==valid_plugins(lines@.skip(i as int)),
        decreases lines.len()-i,
    ))]
    while i < lines.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=lines@.skip(i as int);
            assert(left[0]==lines@[i as int]);
            assert(left.drop_first()==lines@.skip(i as int+1));
        }
        if lines[i].as_str() != "valid" {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==lake_result(batch)))]
fn verify_backend<B: LakeBatch>(batch: B) -> Result<(), B::Error> {
    let n = batch.file_count();
    if n == 0 {
        return Ok(());
    }
    let traces = batch.trace_count();
    let (lines, expected) = batch.read()?;
    if !backend_checked(
        lines.len() - n == traces,
        matching_hashes::<B>(expected, &lines, n),
        matching_traces(&lines, n),
    ) {
        return Err(B::different());
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
type BackendStep<V,B> = (B, RestoreResult<V,Set<PathText>>);
spec fn staged_paths<V:MemberFile+ReleaseRow>(items:Seq<V>, paths:Set<PathText>)
    -> RestoreResult<V,Set<PathText>> decreases items.len()
{
    if items.len()==0 {Ok(paths)}
    else {match items[0].text(){
        None=>Err(V::diagnostic("invalid staged path"@)),
        Some(p)=>staged_paths(items.drop_first(),paths.insert(p@)),
    }}
}

spec fn plugin_claim<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    io:B,root:&B::Root,paths:Set<PathText>,path:PathText,host:&str,
) -> BackendStep<V,B> {
    if !paths.contains(path) {
        (io,Err(V::diagnostic("missing native plugin output "@+path)))
    } else {match B::stripped(path,".trace"@) {
        None=>(io,Ok(paths.remove(path))),
        Some(file)=>{
            let suffix=if B::stripped(file@,".c.o.export"@) is Some {"o"} else {host};
            let (after,r)=io.trace(root,path);
            match r {
                Err(e)=>(after,Err(e)),
                Ok(doc)=>{
                    let (saved,r)=claimed(after,root,file@,suffix@,doc.at("outputs"@));
                    match r {
                        Err(e)=>(saved,Err(e)),
                        Ok(())=>(saved.traced(root,path),Ok(paths.remove(path))),
                    }
                }
            }
        }
    }}
}

spec fn plugin_claims<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    io:B,root:&B::Root,paths:Set<PathText>,needed:Seq<String>,host:&str,
) -> BackendStep<V,B> decreases needed.len() {
    if needed.len()==0 {(io,Ok(paths))}
    else {
        let (after,r)=plugin_claim(io,root,paths,needed[0]@,host);
        match r {
            Err(e)=>(after,Err(e)),
            Ok(left)=>plugin_claims(after,root,left,needed.drop_first(),host),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    staged_paths(items@,Set::empty())==match out {
        Err(e)=>Err(e), Ok(paths)=>Ok(paths.outputs()),
    },
))]
fn backend_paths<'a, V: ArchiveRow<'a>>(items: &'a [V]) -> RestoreResult<V, V::Files> {
    let mut paths = V::paths();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(items@.skip(0)==items@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),
            staged_paths(items@,Set::empty())==staged_paths(items@.skip(i as int),paths.outputs()),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=items@.skip(i as int);
            assert(left[0]==items@[i as int]);
            assert(left.drop_first()==items@.skip(i as int+1));
        }
        let Some(path) = items[i].as_text() else {
            return Err(V::problem("invalid staged path"));
        };
        V::keep(&mut paths, path);
        i += 1;
    }
    Ok(paths)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    plugin_claims(*old(io),root,initial.outputs(),needed@,host)==
        (*final(io),match out {Err(e)=>Err(e), Ok(p)=>Ok(p.outputs())}),
))]
fn collect_plugins<'a, V: ArchiveRow<'a>, B: BackendIo<V>>(
    io: &mut B, root: &B::Root, initial: V::Files, needed: Vec<String>, host: &str,
) -> RestoreResult<V, V::Files> {
    let mut paths = initial;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(needed@.skip(0)==needed@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=needed.len(),
            plugin_claims(*old(io),root,initial.outputs(),needed@,host)
                ==plugin_claims(*io,root,paths.outputs(),needed@.skip(i as int),host),
        decreases needed.len()-i,
    ))]
    while i < needed.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=needed@.skip(i as int);
            assert(left[0]==needed@[i as int]);
            assert(left.drop_first()==needed@.skip(i as int+1));
        }
        let path = needed[i].as_str();
        if !V::discard(&mut paths, path) {
            return Err(V::named_error("missing native plugin output ", path));
        }
        if let Some(file) = B::strip(path, ".trace") {
            let suffix = if B::strip(file, ".c.o.export").is_some() { "o" } else { host };
            let metadata = io.read_trace(root, path)?;
            claim_output(io, root, file, suffix, metadata.get_field("outputs"))?;
            io.record_plugin(root, path);
        }
        i += 1;
    }
    Ok(paths)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn output_at<'b,V:ReleaseRow>(o:&'b V,libs:&'b [V],i:int) -> Option<(&'static str,&'b V)> {
    if i<3 {
        if i<0 || i>=libs.len() { None }
        else {Some((if i==0 {"olean"} else if i==1 {"olean.server"} else {"olean.private"},&libs@[i]))}
    } else if i==3 {Some(("ilean",o.at("i"@)))}
    else if i==4 {Some(("c",o.at("c"@)))}
    else if i==5 && o.item("rs"@) is Some {Some(("ir.sig",o.at("rs"@)))}
    else if i==6 && o.item("r"@) is Some {Some(("ir",o.at("r"@)))}
    else if i==7 && o.item("b"@) is Some {Some(("bc",o.at("b"@)))}
    else {None}
}
spec fn output_claims<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    io:B,root:&B::Root,files:Set<PathText>,lib:PathText,ir:PathText,o:&V,libs:&[V],i:int,
) -> BackendStep<V,B> decreases 8-i {
    if i>=8 {(io,Ok(files))}
    else { match output_at(o,libs,i) {
        None=>output_claims(io,root,files,lib,ir,o,libs,i+1),
        Some((suffix,item))=>{
            let base=if suffix@=="c"@ || suffix@=="bc"@ {ir} else {lib};
            let path=base+"."@+suffix@;
            let hash=path+".hash"@;
            if !files.contains(path) || !files.remove(path).contains(hash) {
                (io,Err(V::diagnostic("missing staged compiler output "@+path)))
            } else {
                let (after,r)=claimed(io,root,path,suffix@,item);
                match r {
                    Err(e)=>(after,Err(e)),
                    Ok(())=>output_claims(after,root,files.remove(path).remove(hash),lib,ir,o,libs,i+1),
                }
            }
        }
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==output_at(o,libs,i as int)))]
fn output_descriptor<'b, V: ReleaseRow>(
    o: &'b V, libs: &'b [V], i: usize,
) -> Option<(&'static str, &'b V)> {
    if i < 3 {
        if i >= libs.len() { return None; }
        let suffix = if i == 0 { "olean" } else if i == 1 { "olean.server" } else { "olean.private" };
        return Some((suffix, &libs[i]));
    }
    match i {
        3 => Some(("ilean", o.get_field("i"))),
        4 => Some(("c", o.get_field("c"))),
        5 if o.has_field("rs") => Some(("ir.sig", o.get_field("rs"))),
        6 if o.has_field("r") => Some(("ir", o.get_field("r"))),
        7 if o.has_field("b") => Some(("bc", o.get_field("b"))),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    output_claims(*old(io),root,initial.outputs(),lib@,ir@,o,libs,0)==
        (*final(io),match out {Err(e)=>Err(e),Ok(p)=>Ok(p.outputs())}),
))]
fn collect_descriptors<'a, V: ArchiveRow<'a>, B: BackendIo<V>>(
    io: &mut B, root: &B::Root, initial: V::Files, lib: &str, ir: &str, o: &V, libs: &[V],
) -> RestoreResult<V, V::Files> {
    let mut paths = initial;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=8,
            output_claims(*old(io),root,initial.outputs(),lib@,ir@,o,libs,0)
                ==output_claims(*io,root,paths.outputs(),lib@,ir@,o,libs,i as int),
        decreases 8-i,
    ))]
    while i < 8 {
        if let Some((suffix, item)) = output_descriptor(o, libs, i) {
            let dir = if suffix == "c" || suffix == "bc" { ir } else { lib };
            let mut path = with_suffix(dir, ".");
            path.push_str(suffix);
            if !V::discard(&mut paths, &path) || !V::discard(&mut paths, &with_suffix(&path, ".hash")) {
                return Err(V::named_error("missing staged compiler output ", &path));
            }
            claim_output(io, root, &path, suffix, item)?;
        }
        i += 1;
    }
    Ok(paths)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn backend_build<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    io:B,root:&B::Root,paths:Set<PathText>,stem:PathText,build:&V,
) -> BackendStep<V,B> {
    match build.text() {
        None=>(io,Err(V::diagnostic("invalid build"@))),
        Some(build_root)=>{
            let prefix=path_prefix(build_root@);
            let lib=prefix+"lib/lean/"@+stem;
            let ir=prefix+"ir/"@+stem;
            let trace=lib+".trace"@;
            let (after,r)=io.trace(root,trace);
            match r {
                Err(e)=>(after,Err(e)),
                Ok(doc)=>{
                    let o=doc.at("outputs"@);
                    match o.at("o"@).list() {
                        None=>(after,Err(V::diagnostic("missing olean outputs"@))),
                        Some(libs)=>output_claims(after,root,paths.remove(trace),lib,ir,o,libs,0),
                    }
                }
            }
        }
    }
}
spec fn backend_extras<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    io:B,root:&B::Root,paths:Set<PathText>,stem:PathText,extra:Seq<V>,
) -> BackendStep<V,B> decreases extra.len() {
    if extra.len()==0 {(io,Ok(paths))}
    else {
        let (after,r)=backend_build(io,root,paths,stem,&extra[0]);
        match r {
            Err(e)=>(after,Err(e)),
            Ok(left)=>backend_extras(after,root,left,stem,extra.drop_first()),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    backend_build(*old(io),root,initial.outputs(),stem@,build)==
        (*final(io),match out {Err(e)=>Err(e), Ok(p)=>Ok(p.outputs())}),
))]
fn collect_build<'a, V: ArchiveRow<'a>, B: BackendIo<V>>(
    io: &mut B, root: &B::Root, initial: V::Files, stem: &str, build: &V,
) -> RestoreResult<V, V::Files> {
    let Some(build_root) = build.as_text() else { return Err(V::problem("invalid build")) };
    let prefix = build_prefix(build_root);
    let mut lib = with_suffix(&prefix, "lib/lean/");
    lib.push_str(stem);
    let trace = with_suffix(&lib, ".trace");
    let mut paths = initial;
    // The original metadata read is unconditional, even if the set lacked the trace.
    V::discard(&mut paths, &trace);
    let metadata = io.read_trace(root, &trace)?;
    let o = metadata.get_field("outputs");
    let Some(libs) = o.get_field("o").array() else {
        return Err(V::problem("missing olean outputs"));
    };
    let mut ir = with_suffix(&prefix, "ir/");
    ir.push_str(stem);
    collect_descriptors(io, root, paths, &lib, &ir, o, libs)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    backend_extras(*old(io),root,initial.outputs(),stem@,extra@)==
        (*final(io),match out {Err(e)=>Err(e), Ok(p)=>Ok(p.outputs())}),
))]
fn collect_variants<'a, V: ArchiveRow<'a>, B: BackendIo<V>>(
    io: &mut B, root: &B::Root, initial: V::Files, stem: &str, extra: &[V],
) -> RestoreResult<V, V::Files> {
    let mut paths = initial;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(extra@.skip(0)==extra@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=extra.len(), backend_extras(*old(io),root,initial.outputs(),stem@,extra@)
            ==backend_extras(*io,root,paths.outputs(),stem@,extra@.skip(i as int)),
        decreases extra.len()-i,
    ))]
    while i < extra.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=extra@.skip(i as int);
            assert(left[0]==extra@[i as int]);
            assert(left.drop_first()==extra@.skip(i as int+1));
        }
        paths = collect_build(io, root, paths, stem, &extra[i])?;
        i += 1;
    }
    Ok(paths)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn staged_backends<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    io:B,root:&B::Root,name:PathText,member:&V,conditional:bool,paths:&V,host:&str,
) -> (B, RestoreResult<V,()>) {
    let plugin=member.at("plugin_input"@).shape()==JsonShape::Bool(true);
    let extra=match member.at("extra_builds"@).list() {None=>Seq::empty(),Some(items)=>items@};
    if !plugin && extra.len()==0 && !conditional {(io,Ok(()))}
    else { match member.at("build"@).text() {
        None=>(io,Err(V::diagnostic("invalid build"@))),
        Some(primary)=>match paths.list() {
            None=>(io,Err(V::diagnostic("missing staged paths"@))),
            Some(items)=>match staged_paths(items@,Set::empty()){
                Err(e)=>(io,Err(e)),
                Ok(files)=>{
                    let (after,r)=if plugin {
                        let needed=plugin_files(Set::empty(),name,primary@,false,host@);
                        plugin_claims(io,root,files,V::plugin_order(needed),host)
                    } else {(io,Ok(files))};
                    match r {
                        Err(e)=>(after,Err(e)),
                        Ok(left)=>if extra.len()==0 && !conditional {(after,Ok(()))}
                        else {
                            let stem=path_stem(name);
                            let (next,r)=backend_build(after,root,left,stem,member.at("build"@));
                            match r {
                                Err(e)=>(next,Err(e)),
                                Ok(rest)=>{
                                    let (last,r)=backend_extras(next,root,rest,stem,extra);
                                    match r {
                                        Err(e)=>(last,Err(e)),
                                        Ok(tail)=>if tail==Set::empty() {(last,Ok(()))}
                                            else {(last,Err(V::diagnostic("untraced compiler outputs for "@+name)))},
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==staged_backends(*old(io),root,name@,member,conditional,paths,host),
))]
fn collect_backend<'a, V: ArchiveRow<'a>, B: BackendIo<V>>(
    io: &mut B, root: &B::Root, name: &str, member: &V, conditional: bool, paths: &'a V, host: &str,
) -> RestoreResult<V, ()> {
    let plugin = matches!(member.get_field("plugin_input").json_shape(), JsonShape::Bool(true));
    let extra: &[V] = match member.get_field("extra_builds").array() {
        Some(items) => items,
        None => &[],
    };
    if !backend_required(plugin, !extra.is_empty(), conditional) {
        return Ok(());
    }
    let primary = member.build_path()?;
    let Some(items) = paths.array() else {
        return Err(V::problem("missing staged paths"));
    };
    let mut remaining = backend_paths(items)?;
    if plugin {
        let required = plugin_inventory::<V::Inventory>(name, primary, false, host);
        remaining = collect_plugins(io, root, remaining, V::ordered_plugin(required), host)?;
    }
    if extra.is_empty() && !conditional {
        return Ok(());
    }
    let stem = module_stem(name);
    remaining = collect_build(io, root, remaining, &stem, member.get_field("build"))?;
    remaining = collect_variants(io, root, remaining, &stem, extra)?;
    if !V::no_files(&remaining) {
        return Err(V::named_error("untraced compiler outputs for ", name));
    }
    Ok(())
}

// The selected names come from choose_archive. Use that membership proof
// for the backend lookup and again when installing the same selection.
#[cfg(verus_keep_ghost)]
verus! {
spec fn backend_rows<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    checks:B,root:&B::Root,manifest:&Materialized<V>,modules:&V,host:&str,rows:ManifestRows<V>,
) -> (B, RestoreResult<V,()>) decreases rows.len() {
    if rows.len()==0 {(checks,Ok(()))}
    else {
        let (name,files)=rows[0];
        let conditional=modules.at(name@).at("conditional_backends"@).shape()==JsonShape::Bool(true);
        let (after,r)=staged_backends(checks,root,name@,&manifest@[*name],conditional,files,host);
        match r {
            Err(e)=>(after,Err(e)),
            Ok(())=>backend_rows(after,root,manifest,modules,host,rows.drop_first()),
        }
    }
}
spec fn selected_backends<'a,V:ArchiveRow<'a>,B:BackendIo<V>>(
    checks:B,root:&B::Root,result:&'a V,manifest:&Materialized<V>,modules:&V,host:&str,
) -> (B, RestoreResult<V,()>) {
    match result.at("selected"@).selected_rows() {
        None=>(checks,Err(V::diagnostic("missing selection"@))),
        Some(rows)=>backend_rows(checks,root,manifest,modules,host,rows),
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires has_entries(result,manifest), ensures
    (*final(checks),out)==selected_backends(*old(checks),root,result,manifest,modules,host),
))]
fn collect_selection<'a, V: ArchiveRow<'a>, B: BackendIo<V>>(
    checks: &mut B, root: &B::Root, result: &'a V, manifest: &Materialized<V>, modules: &V, host: &str,
) -> RestoreResult<V, ()> {
    let Some(mut it) = result.get_field("selected").selected_entries() else {
        return Err(V::problem("missing selection"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant in_manifest(V::unread(&it),manifest),
            selected_backends(*old(checks),root,result,manifest,modules,host)
                ==backend_rows(*checks,root,manifest,modules,host,V::unread(&it)),
        decreases V::unread(&it).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let left: Ghost<ManifestRows<'a, V>> = verus_exec_expr!(Ghost(V::unread(&it)));
        let Some((name, files)) = V::next_selected(&mut it) else { return Ok(()) };
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=left@;
            assert(remaining[0].0==name);
            assert forall|i:int| 0<=i<V::unread(&it).len() implies
                manifest@.contains_key(*(#[trigger] V::unread(&it)[i]).0) by {
                assert(V::unread(&it)[i]==remaining[i+1]);
            }
        }
        let member = V::manifest_entry(manifest, name);
        let conditional = modules.get_field(name.as_str()).get_field("conditional_backends");
        collect_backend(checks, root, name, member,
            matches!(conditional.json_shape(), JsonShape::Bool(true)), files, host)?;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==match request {
        None=>if destination {Err(V::diagnostic("missing stage request"@))} else {Ok(false)},
        Some(verify_outputs)=>Ok(destination || verify_outputs),
    },
))]
fn inspect_verification<V: ReleaseRow>(destination: bool, request: Option<bool>) -> RestoreResult<V, bool> {
    match request {
        None if destination => Err(V::problem("missing stage request")),
        None => Ok(false),
        Some(verify) => Ok(destination || verify),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Inspection<V:OverlayOutput>: InstallIo<V> {
    type Checks: BackendIo<V,Root=Self::Dir>;
    type Stage;
    spec fn empty() -> Self::Checks;
    spec fn path(stage:&Self::Stage) -> &Self::Dir;
    spec fn snapshot(self,dag:&V) -> (Self,RestoreResult<V,V>);
    spec fn extracted(self,copy:&Self::Dir,work:&Self::Dir,result:&V,verify:bool)
        -> (Self,RestoreResult<V,Self::Stage>);
    spec fn checked(self,work:&Self::Dir,checks:Self::Checks) -> (Self,RestoreResult<V,()>);
    spec fn renamed(self,root:&Self::Dir,dest:&Self::Dir) -> (Self,RestoreResult<V,()>);
    fn new_checks() -> (b:Self::Checks) ensures b==Self::empty();
    fn root(stage:&Self::Stage) -> (d:&Self::Dir) ensures d==Self::path(stage);
    fn modules(&mut self,dag:&V) -> (r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).snapshot(dag);
    fn extract(&mut self,copy:&Self::Dir,work:&Self::Dir,result:&V,verify:bool)
        -> (r:RestoreResult<V,Self::Stage>) ensures (*final(self),r)==old(self).extracted(copy,work,result,verify);
    fn verify(&mut self,work:&Self::Dir,checks:Self::Checks) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).checked(work,checks);
    fn rename(&mut self,root:&Self::Dir,dest:&Self::Dir) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).renamed(root,dest);
}
}

#[cfg(not(verus_keep_ghost))]
trait Inspection<V: OverlayOutput>: InstallIo<V> {
    type Checks: BackendIo<V, Root = Self::Dir>;
    type Stage;
    fn new_checks() -> Self::Checks;
    fn root(stage: &Self::Stage) -> &Self::Dir;
    fn modules(&mut self, dag: &V) -> RestoreResult<V, V>;
    fn extract(&mut self, copy: &Self::Dir, work: &Self::Dir, result: &V, verify: bool)
        -> RestoreResult<V, Self::Stage>;
    fn verify(&mut self, work: &Self::Dir, checks: Self::Checks) -> RestoreResult<V, ()>;
    fn rename(&mut self, root: &Self::Dir, dest: &Self::Dir) -> RestoreResult<V, ()>;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn inspection_checkout<V:OverlayOutput,I:Inspection<V>>(
    io:I,source:&str,result:V,rename:Option<(&I::Dir,&I::Dir)>,
) -> (I,RestoreResult<V,V>) {
    let (after,r)=io.verified(source);
    match r {
        Err(e)=>(after,Err(e)),
        Ok(())=>match rename {
            None=>(after,Ok(result)),
            Some((root,dest))=>{
                let (done,r)=after.renamed(root,dest);
                (done,match r {Err(e)=>Err(e),Ok(())=>Ok(result)})
            }
        }
    }
}

spec fn staged_inspection<'a,V:ArchiveRow<'a>,I:Inspection<V>>(
    io:I,work:&I::Dir,root:&I::Dir,dest:&I::Dir,restore:bool,result:V,
    manifest:&Materialized<V>,modules:&V,host:&str,source:&str,
) -> (I,RestoreResult<V,V>) {
    let (checks,r)=selected_backends(I::empty(),root,&result,manifest,modules,host);
    match r {
        Err(e)=>(io,Err(e)),
        Ok(())=>{
            let (after,r)=io.checked(work,checks);
            match r {
                Err(e)=>(after,Err(e)),
                Ok(())=>if restore {
                    installation_result(after,dest,root,result,manifest,modules,source)
                } else {inspection_checkout(after,source,result,Some((root,dest)))},
            }
        }
    }
}
spec fn stage_result<'a,V:ArchiveRow<'a>,I:Inspection<V>>(
    io:I,copy:&I::Dir,work:&I::Dir,dest:&I::Dir,restore:bool,result:V,
    manifest:&Materialized<V>,dag:&V,host:&str,source:&str,verify:bool,
) -> (I,RestoreResult<V,V>) {
    let (after,r)=io.extracted(copy,work,&result,verify);
    match r {
        Err(e)=>(after,Err(e)),
        Ok(stage)=>{
            let (next,r)=after.snapshot(dag);
            match r {
                Err(e)=>(next,Err(e)),
                Ok(modules)=>staged_inspection(next,work,I::path(&stage),dest,restore,result,
                    manifest,&modules,host,source),
            }
        }
    }
}
spec fn inspection_result<'a,V:ArchiveRow<'a>,T:TraceIndex,I:Inspection<V>>(
    io:I,q:&ArchiveQuery<'a,V,T>,dag:&V,members:Seq<String>,digest:PathText,source:&str,
    copy:&I::Dir,work:&I::Dir,dest:Option<&I::Dir>,restore:bool,
) -> (I,RestoreResult<V,V>) {
    let (after,first)=io.snapshot(dag);
    match archive_decision(q,first,dag,members,digest) {
        Err(e)=>(after,Err(e)),
        Ok(result)=>match dest {
            None=>inspection_checkout(after,source,result,None),
            Some(dir)=>stage_result(after,copy,work,dir,restore,result,q.manifest,dag,q.host,source,q.verify),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires has_entries(&result,manifest), ensures
    (*final(io),out)==stage_result(*old(io),copy,work,dest,restore,result,manifest,dag,host,source,verify_outputs),
))]
fn install_selected<V: for<'a> ArchiveRow<'a>, I: Inspection<V>>(
    io: &mut I, copy: &I::Dir, work: &I::Dir, dest: &I::Dir, restore: bool, result: V,
    manifest: &Materialized<V>, dag: &V, host: &str, source: &str, verify_outputs: bool,
) -> RestoreResult<V, V> {
    let stage = io.extract(copy, work, &result, verify_outputs)?;
    let root = I::root(&stage);
    let modules = io.modules(dag)?;
    let mut checks = I::new_checks();
    collect_selection(&mut checks, root, &result, manifest, &modules, host)?;
    io.verify(work, checks)?;
    if restore {
        return install_files(io, dest, root, result, manifest, &modules, source);
    }
    io.checkout(source)?;
    io.rename(root, dest)?;
    Ok(result)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==inspection_result(*old(io),q,dag,members@,digest@,source,copy,work,dest,restore),
))]
fn selected_files<'a, V: for<'b> ArchiveRow<'b>, T: TraceIndex, I: Inspection<V>>(
    io: &mut I, q: &ArchiveQuery<'a, V, T>, dag: &V, members: &'a [String], digest: &str,
    source: &str, copy: &I::Dir, work: &I::Dir, dest: Option<&I::Dir>, restore: bool,
) -> RestoreResult<V, V> {
    let first = io.modules(dag);
    let result = choose_archive(q, first, dag, members, digest)?;
    if let Some(dir) = dest {
        return install_selected(
            io, copy, work, dir, restore, result, q.manifest, dag, q.host, source, q.verify,
        );
    }
    io.checkout(source)?;
    Ok(result)
}

#[cfg(verus_keep_ghost)]
verus! {
trait InventoryIo<V:ReleaseRow>: Sized {
    type Arg;
    type Plan;
    type Request;
    spec fn planned(self,path:&Self::Arg,receipts:&Self::Arg) -> (Self,RestoreResult<V,Self::Plan>);
    spec fn decoded(self,file:&Self::Arg) -> (Self,RestoreResult<V,Self::Request>);
    spec fn text(arg:&Self::Arg) -> Option<&str>;
    spec fn inspected(self,plan:&Self::Plan,owner:&str,archive:&Self::Arg,
        request:Option<Self::Request>,dest:Option<(&Self::Arg,bool)>) -> (Self,RestoreResult<V,V>);
    fn plan(&mut self,path:&Self::Arg,receipts:&Self::Arg) -> (r:RestoreResult<V,Self::Plan>)
        ensures (*final(self),r)==old(self).planned(path,receipts);
    fn request(&mut self,file:&Self::Arg) -> (r:RestoreResult<V,Self::Request>)
        ensures (*final(self),r)==old(self).decoded(file);
    fn owner(arg:&Self::Arg) -> (s:Option<&str>) ensures s==Self::text(arg);
    fn inspect(&mut self,plan:&Self::Plan,owner:&str,archive:&Self::Arg,
        request:Option<Self::Request>,dest:Option<(&Self::Arg,bool)>) -> (r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).inspected(plan,owner,archive,request,dest);
}

spec fn inventory_result<V:ReleaseRow,I:InventoryIo<V>>(
    io:I,args:Seq<I::Arg>,file:Option<&I::Arg>,dest:Option<(&I::Arg,bool)>,
) -> (I,RestoreResult<V,V>) {
    if args.len()!=4 {
        (io,Err(V::diagnostic("usage: compiler-archive-inventory PLAN RECEIPTS OWNER ARCHIVE"@)))
    } else {
        let (after,r)=io.planned(&args[0],&args[1]);
        match r {
            Err(e)=>(after,Err(e)),
            Ok(plan)=>{
                let (ready,r)=match file {
                    None=>(after,Ok(None)),
                    Some(path)=>{
                        let (next,r)=after.decoded(path);
                        (next,match r {Err(e)=>Err(e),Ok(q)=>Ok(Some(q))})
                    }
                };
                match r {
                    Err(e)=>(ready,Err(e)),
                    Ok(request)=>match I::text(&args[2]) {
                        None=>(ready,Err(V::diagnostic("invalid owner"@))),
                        Some(key)=>ready.inspected(&plan,key,&args[3],request,dest),
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait InventoryIo<V: ReleaseRow> {
    type Arg;
    type Plan;
    type Request;
    fn plan(&mut self, path: &Self::Arg, receipts: &Self::Arg) -> RestoreResult<V, Self::Plan>;
    fn request(&mut self, file: &Self::Arg) -> RestoreResult<V, Self::Request>;
    fn owner(arg: &Self::Arg) -> Option<&str>;
    fn inspect(&mut self, plan: &Self::Plan, owner: &str, archive: &Self::Arg,
        request: Option<Self::Request>, dest: Option<(&Self::Arg, bool)>) -> RestoreResult<V, V>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==inventory_result(*old(io),args@,file,dest),
))]
fn inspect_inventory<V: ReleaseRow, I: InventoryIo<V>>(
    io: &mut I, args: &[I::Arg], file: Option<&I::Arg>, dest: Option<(&I::Arg, bool)>,
) -> RestoreResult<V, V> {
    if args.len() != 4 {
        return Err(V::problem("usage: compiler-archive-inventory PLAN RECEIPTS OWNER ARCHIVE"));
    }
    let plan = io.plan(&args[0], &args[1])?;
    let request = match file {
        None => None,
        Some(path) => Some(io.request(path)?),
    };
    let Some(key) = I::owner(&args[2]) else { return Err(V::problem("invalid owner")) };
    io.inspect(&plan, key, &args[3], request, dest)
}

#[cfg(verus_keep_ghost)]
verus! {
trait OverlayWrite<V:ReleaseRow>:Sized {
    spec fn copied(self)->(Self,RestoreResult<V,u64>);
    spec fn permissions(self)->(Self,RestoreResult<V,()>);
    spec fn times(self)->(Self,RestoreResult<V,()>);
    spec fn renamed(self)->(Self,RestoreResult<V,()>);
    spec fn removed(self)->Self;
    fn copy(&mut self)->(r:RestoreResult<V,u64>) ensures (*final(self),r)==old(self).copied();
    fn set_permissions(&mut self)->(r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).permissions();
    fn set_times(&mut self)->(r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).times();
    fn rename(&mut self)->(r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).renamed();
    fn cleanup(&mut self) ensures *final(self)==old(self).removed();
}
spec fn overlay_commit<V:ReleaseRow,W:OverlayWrite<V>>(out:W,size:u64)->(W,RestoreResult<V,()>){
    let (after,r)=out.copied();
    match r {
        Err(e)=>(after,Err(e)),
        Ok(n) if n!=size=>(after,Err(V::diagnostic("ordinary compiler output changed"@))),
        Ok(_)=>{
            let (next,r)=after.permissions();
            match r {
                Err(e)=>(next,Err(e)),
                Ok(())=>{
                    let (ready,r)=next.times();
                    match r {
                        Err(e)=>(ready,Err(e)),
                        Ok(())=>ready.renamed(),
                    }
                }
            }
        }
    }
}
spec fn overlay_result<V:ReleaseRow,W:OverlayWrite<V>>(out:W,size:u64)->(W,RestoreResult<V,()>){
    let (after,r)=overlay_commit(out,size);
    (if r is Err {after.removed()} else {after},r)
}
}

#[cfg(not(verus_keep_ghost))]
trait OverlayWrite<V: ReleaseRow> {
    fn copy(&mut self) -> RestoreResult<V, u64>;
    fn set_permissions(&mut self) -> RestoreResult<V, ()>;
    fn set_times(&mut self) -> RestoreResult<V, ()>;
    fn rename(&mut self) -> RestoreResult<V, ()>;
    fn cleanup(&mut self);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(file),out)==overlay_commit(*old(file),size)))]
fn commit_overlay<V: ReleaseRow, W: OverlayWrite<V>>(file: &mut W, size: u64) -> RestoreResult<V, ()> {
    if file.copy()? != size {
        return Err(V::problem("ordinary compiler output changed"));
    }
    file.set_permissions()?;
    file.set_times()?;
    file.rename()
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(file),out)==overlay_result(*old(file),size)))]
fn finish_overlay<V: ReleaseRow, W: OverlayWrite<V>>(file: &mut W, size: u64) -> RestoreResult<V, ()> {
    let result = commit_overlay(file, size);
    if let Err(_) = &result {
        file.cleanup();
    }
    result
}

// Open only the destination's missing parents. A racing creator is harmless
// only if the second NOFOLLOW open succeeds.
#[cfg(verus_keep_ghost)]
verus! {
trait OverlayDir<V:ReleaseRow>:LocalOutput<V> where Self::Part:Copy {
    type Metadata;
    type Pending: OverlayWrite<V>;
    spec fn created(dir:&Self::Dir,part:&Self::Part)->Result<(),Self::OsError>;
    spec fn present(e:&Self::OsError)->bool;
    spec fn reopened(dir:&Self::Dir,part:Self::Part)->Result<Self::Dir,Self::OsError>;
    spec fn attributes(input:&Self::File)->RestoreResult<V,(Self::Metadata,bool,u64)>;
    spec fn allocated(dir:&Self::Dir,size:u64)->RestoreResult<V,()>;
    spec fn pending(dir:Self::Dir,name:Self::Part,input:Self::File,meta:Self::Metadata)
        ->RestoreResult<V,Self::Pending>;
    fn create(dir:&Self::Dir,part:&Self::Part)->(r:Result<(),Self::OsError>)
        ensures r==Self::created(dir,part);
    fn exists(e:&Self::OsError)->(ok:bool) ensures ok==Self::present(e);
    fn reopen(dir:&Self::Dir,part:Self::Part)->(r:Result<Self::Dir,Self::OsError>)
        ensures r==Self::reopened(dir,part);
    fn metadata(input:&Self::File)->(r:RestoreResult<V,(Self::Metadata,bool,u64)>)
        ensures r==Self::attributes(input);
    fn allocate(dir:&Self::Dir,size:u64)->(r:RestoreResult<V,()>)
        ensures r==Self::allocated(dir,size);
    fn begin(dir:Self::Dir,name:Self::Part,input:Self::File,meta:Self::Metadata)
        ->(r:RestoreResult<V,Self::Pending>) ensures r==Self::pending(dir,name,input,meta);
}

spec fn overlay_walk<V:ReleaseRow,L:OverlayDir<V,Part:Copy>>(
    dir:L::Dir,parts:Seq<L::Part>,create:bool,
) -> RestoreResult<V,L::Dir> decreases parts.len() {
    if parts.len()==0 {Ok(dir)}
    else {
        let part=parts[0];
        let opened=match L::child(&dir,part) {
            Err(e) if create && L::absent(&e)=>match L::created(&dir,&part) {
                Err(e) if !L::present(&e)=>Err(e),
                _=>L::reopened(&dir,part),
            },
            other=>other,
        };
        match opened {
            Err(e)=>Err(L::raised(e)),
            Ok(next)=>overlay_walk::<V,L>(next,parts.drop_first(),create),
        }
    }
}
spec fn overlay_parent<V:ReleaseRow,L:OverlayDir<V,Part:Copy>>(path:&L,create:bool) -> RestoreResult<V,L::Dir>{
    match path.root() {
        Err(e)=>Err(L::raised(e)),
        Ok(dir)=>match path.parents(){
            None=>Err(V::diagnostic("invalid compiler path"@)),
            Some(it)=>overlay_walk::<V,L>(dir,L::remaining(&it),create),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait OverlayDir<V: ReleaseRow>: LocalOutput<V> where Self::Part: Copy {
    type Metadata;
    type Pending: OverlayWrite<V>;
    fn create(dir: &Self::Dir, part: &Self::Part) -> Result<(), Self::OsError>;
    fn exists(e: &Self::OsError) -> bool;
    fn reopen(dir: &Self::Dir, part: Self::Part) -> Result<Self::Dir, Self::OsError>;
    fn metadata(input: &Self::File) -> RestoreResult<V, (Self::Metadata, bool, u64)>;
    fn allocate(dir: &Self::Dir, size: u64) -> RestoreResult<V, ()>;
    fn begin(dir: Self::Dir, name: Self::Part, input: Self::File, meta: Self::Metadata)
        -> RestoreResult<V, Self::Pending>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==overlay_parent::<V,L>(path,create)))]
fn open_overlay<V: ReleaseRow, L: OverlayDir<V, Part: Copy>>(path: &L, create: bool) -> RestoreResult<V, L::Dir> {
    let mut dir = match path.open_root() {
        Ok(dir) => dir,
        Err(e) => return Err(L::raise(e)),
    };
    let Some(mut it) = path.parts() else { return Err(V::problem("invalid compiler path")) };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant overlay_parent::<V,L>(path,create)==overlay_walk::<V,L>(dir,L::remaining(&it),create),
        decreases L::remaining(&it).len(),
    ))]
    loop {
        let Some(part) = L::next(&mut it) else { return Ok(dir) };
        dir = match L::open_child(&dir, part) {
            Ok(next) => next,
            Err(e) => {
                if !create || !L::not_found(&e) { return Err(L::raise(e)); }
                if let Err(e) = L::create(&dir, &part) {
                    if !L::exists(&e) { return Err(L::raise(e)); }
                }
                match L::reopen(&dir, part) {
                    Ok(next) => next,
                    Err(e) => return Err(L::raise(e)),
                }
            }
        };
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn overlay_destination<V:ReleaseRow,L:OverlayDir<V,Part:Copy>>(
    path:&L,input:L::File,meta:L::Metadata,size:u64,
) -> RestoreResult<V,()> {
    match overlay_parent::<V,L>(path,true) {
        Err(e)=>Err(e),
        Ok(dir)=>match path.base() {
            None=>Err(V::diagnostic("missing overlay name"@)),
            Some(name)=>{
                let safe=match L::info(&dir,name) {
                    Err(e)=>L::absent(&e),
                    Ok(kind)=>L::regular(&kind),
                };
                if !safe {Err(V::diagnostic("unsafe shared compiler output"@))}
                else {match L::allocated(&dir,size) {
                    Err(e)=>Err(e),
                    Ok(())=>match L::pending(dir,name,input,meta) {
                        Err(e)=>Err(e),
                        Ok(file)=>overlay_result::<V,L::Pending>(file,size).1,
                    },
                }}
            }
        }
    }
}
spec fn overlay_copy<V:ReleaseRow,L:OverlayDir<V,Part:Copy>>(
    source:&L,dest:&L,
) -> RestoreResult<V,()> {
    match overlay_parent::<V,L>(source,false) {
        Err(e)=>Err(e),
        Ok(dir)=>match source.base() {
            None=>Err(V::diagnostic("missing source name"@)),
            Some(name)=>match L::local(&dir,name) {
                Err(e)=>Err(e),
                Ok(input)=>match L::attributes(&input){
                    Err(e)=>Err(e),
                    Ok((meta,regular,size))=>if !regular {Err(V::diagnostic("invalid ordinary compiler output"@))}
                        else {overlay_destination::<V,L>(dest,input,meta,size)},
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==overlay_copy::<V,L>(source,dest)))]
fn copy_checked<V: ReleaseRow, L: OverlayDir<V, Part: Copy>>(
    source: &L, dest: &L,
) -> RestoreResult<V, ()> {
    let input = {
        let dir = open_overlay::<V, L>(source, false)?;
        let Some(name) = source.basename() else { return Err(V::problem("missing source name")) };
        L::open_file(&dir, name)?
    };
    let (meta, regular, size) = L::metadata(&input)?;
    if !regular {
        return Err(V::problem("invalid ordinary compiler output"));
    }
    let dir = open_overlay::<V, L>(dest, true)?;
    let Some(name) = dest.basename() else { return Err(V::problem("missing overlay name")) };
    let safe = match L::stat(&dir, &name) {
        Ok(info) => L::is_regular(&info),
        Err(e) => L::not_found(&e),
    };
    if !safe {
        return Err(V::problem("unsafe shared compiler output"));
    }
    L::allocate(&dir, size)?;
    let mut file = L::begin(dir, name, input, meta)?;
    finish_overlay::<V, _>(&mut file, size)
}

type ArchiveFiles<'a> = std::collections::BTreeSet<&'a [u8]>;

#[cfg(verus_keep_ghost)]
verus! {
trait ManifestValue:OverlayOutput {
    spec fn object(&self)->bool;
    spec fn assembly(group:PathText,origins:&Self)->Self;
    fn is_map(&self)->(ok:bool) ensures ok==self.object();
    fn assembly_is(&self,group:&str,origins:&Self)->(ok:bool)
        ensures ok==self.equal_json(&Self::assembly(group@,origins));
    fn mark<'a>(paths:&mut ArchiveFiles<'a>,key:&'a [u8])->(added:bool)
        ensures added==!old(paths).deep_view().contains(key@),final(paths).deep_view()==old(paths).deep_view().insert(key@);
}
spec fn indexed_names<'a,V:ManifestValue>(prior:Set<&'a str>,items:Seq<V>)
    ->RestoreResult<V,Set<&'a str>> decreases items.len() {
    if items.len()==0 {Ok(prior)}
    else {match items[0].text() {
        None=>Err(V::diagnostic("invalid member"@)),
        Some(s)=>indexed_names(prior.insert(s),items.drop_first()),
    }}
}
spec fn matching_names<V>(names:Seq<&str>,rows:ManifestRows<V>)->bool decreases names.len() {
    if names.len()==0 {rows.len()==0}
    else {rows.len()>0 && names[0]@==rows[0].0@
        && matching_names(names.drop_first(),rows.drop_first())}
}
spec fn provenance<V:ManifestValue>(row:&V,first:&V)->RestoreResult<V,()> {
    if row.item("origins"@) is None {Ok(())}
    else {match row.at("group"@).text(){
        None=>Err(V::diagnostic("invalid group"@)),
        Some(group)=>{
            let origins=row.at("origins"@);
            if !origins.object() || !first.at("compiler_assembly"@).equal_json(&V::assembly(group@,origins)) {
                Err(V::diagnostic("wrong compiler archive provenance"@))
            }else{Ok(())}
        }
    }}
}
spec fn identity_result<V:ManifestValue>(row:&V,rows:ManifestRows<V>)->RestoreResult<V,()> {
    match row.at("members"@).list() {
        None=>Err(V::diagnostic("missing compiler members"@)),
        Some(items)=>match indexed_names(Set::empty(),items@) {
            Err(e)=>Err(e),
            Ok(set)=>{
                let names=V::ordered(set);
                if names.len()==0 || names.len()!=items.len() || !matching_names(names,rows) || rows.len()==0 {
                    Err(V::diagnostic("wrong compiler archive members"@))
                } else {provenance(row,rows[0].1)}
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ManifestValue: OverlayOutput {
    fn is_map(&self) -> bool;
    fn assembly_is(&self, group: &str, origins: &Self) -> bool;
    fn mark<'a>(paths: &mut ArchiveFiles<'a>, key: &'a [u8]) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    indexed_names(Set::empty(),items@)==match out {Err(e)=>Err(e),Ok(set)=>Ok(set@)},
))]
fn index_members<V: ManifestValue>(items: &[V]) -> RestoreResult<V, BuildRoots<'_>> {
    let mut set = BuildRoots::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(items@.skip(0)==items@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),indexed_names(Set::empty(),items@)==indexed_names(set@,items@.skip(i as int)),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=items@.skip(i as int);
            assert(rest[0]==items@[i as int]);
            assert(rest.drop_first()==items@.skip(i as int+1));
        }
        let Some(name) = items[i].as_text() else { return Err(V::problem("invalid member")) };
        V::insert_root(&mut set, name);
        i += 1;
    }
    Ok(set)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==matching_names(names@,V::remaining(&it)),
))]
fn names_match<V: ManifestValue>(names: &[&str], it: ManifestIter<'_, V>) -> bool {
    let mut rows = it;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(names@.skip(0)==names@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(), matching_names(names@,V::remaining(&it))==
            matching_names(names@.skip(i as int),V::remaining(&rows)),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=names@.skip(i as int);
            assert(left[0]==names@[i as int]);
            assert(left.drop_first()==names@.skip(i as int+1));
        }
        let Some((key, _)) = V::member(&mut rows) else { return false };
        if names[i] != key.as_str() { return false; }
        i += 1;
    }
    V::member(&mut rows).is_none()
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==identity_result(row,V::members(manifest))))]
fn manifest_identity<V: ManifestValue>(row: &V, manifest: &Materialized<V>) -> RestoreResult<V, ()> {
    let Some(items) = row.get_field("members").array() else {
        return Err(V::problem("missing compiler members"));
    };
    let names = V::ordered_roots(index_members(items)?);
    if names.is_empty() || names.len() != items.len() || !names_match(&names, V::manifest_rows(manifest)) {
        return Err(V::problem("wrong compiler archive members"));
    }
    let Some((_, first)) = V::member(&mut V::manifest_rows(manifest)) else {
        return Err(V::problem("wrong compiler archive members"));
    };
    if row.has_field("origins") {
        let Some(group) = row.get_field("group").as_text() else { return Err(V::problem("invalid group")) };
        let origins = row.get_field("origins");
        if !origins.is_map() || !first.get_field("compiler_assembly").assembly_is(group, origins) {
            return Err(V::problem("wrong compiler archive provenance"));
        }
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn listed_files<V:ManifestValue>(seen:Set<Seq<u8>>,items:Seq<V>,allowed:Set<PathText>)
    ->RestoreResult<V,Set<Seq<u8>>> decreases items.len() {
    if items.len()==0 {Ok(seen)}
    else {match items[0].text() {
        None=>Err(V::diagnostic("invalid compiler path"@)),
        Some(s)=>{
            let key=s.spec_bytes();
            if !allowed.contains(s@) || seen.contains(key) {
                Err(V::diagnostic("unsafe or repeated compiler file"@))
            } else {listed_files(seen.insert(key),items.drop_first(),allowed)}
        }
    }}
}
spec fn member_inventory<V:ManifestValue>(
    seen:Set<Seq<u8>>,name:&String,member:&V,combined:bool,host:PathText,
) -> RestoreResult<V,Set<Seq<u8>>> {
    if !crate::shard_plan::module_name(vstd::utf8::encode_utf8(name@)) {
        Err(V::diagnostic("invalid compiler module name"@))
    } else {match member.at("paths"@).list() {
        Some(items) if items.len()>0=>match expected_files(name@,&archive_row(member),combined,true,host) {
            Err(e)=>Err(V::diagnostic(e@)),
            Ok(allowed)=>listed_files(seen,items@,allowed),
        },
        _=>Err(V::diagnostic("empty compiler file inventory"@)),
    }}
}
spec fn archive_inventory<V:ManifestValue>(
    seen:Set<Seq<u8>>,rows:ManifestRows<V>,combined:bool,host:PathText,
) -> RestoreResult<V,Set<Seq<u8>>> decreases rows.len() {
    if rows.len()==0 {Ok(seen)}
    else {match member_inventory(seen,rows[0].0,rows[0].1,combined,host) {
        Err(e)=>Err(e),
        Ok(next)=>archive_inventory(next,rows.drop_first(),combined,host),
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    listed_files(prior.deep_view(),items@,allowed.names())==match out {Err(e)=>Err(e), Ok(p)=>Ok(p.deep_view())},
))]
fn check_member_files<'a,V: ManifestValue + ArchiveRow<'a>>(
    prior: ArchiveFiles<'a>, items: &'a [V], allowed: &V::Inventory,
) -> RestoreResult<V, ArchiveFiles<'a>> {
    let mut seen = prior;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(items@.skip(0)==items@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),
            listed_files(prior.deep_view(),items@,allowed.names())==listed_files(seen.deep_view(),items@.skip(i as int),allowed.names()),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=items@.skip(i as int);
            assert(rest[0]==items@[i as int]);
            assert(rest.drop_first()==items@.skip(i as int+1));
        }
        let Some(path) = items[i].as_text() else { return Err(V::problem("invalid compiler path")) };
        if !archive_owner(V::inventory_has(allowed, path), V::mark(&mut seen, path.as_bytes())) {
            return Err(V::problem("unsafe or repeated compiler file"));
        }
        i += 1;
    }
    Ok(seen)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    member_inventory(prior.deep_view(),name,member,combined,host@)==match out {Err(e)=>Err(e),Ok(p)=>Ok(p.deep_view())},
))]
fn check_manifest_row<'a,V: ManifestValue + ArchiveRow<'a>>(
    prior: ArchiveFiles<'a>, name: &String, member: &'a V, combined: bool, host: &str,
) -> RestoreResult<V, ArchiveFiles<'a>> {
    if !crate::shard_plan::valid_name(name) {
        return Err(V::problem("invalid compiler module name"));
    }
    let files = match member.get_field("paths").array() {
        Some(items) if !items.is_empty() => items,
        _ => return Err(V::problem("empty compiler file inventory")),
    };
    let allowed = match declared_inventory::<V::Inventory, V>(name, &member_fields(member), combined, true, host) {
        Ok(allowed) => allowed,
        Err(e) => return Err(V::problem(e)),
    };
    check_member_files(prior, files, &allowed)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match identity_result(row,V::members(manifest)){
        Err(e)=>Err(e),Ok(())=>archive_inventory(Set::empty(),V::members(manifest),combined,host@),
    })==match out {Err(e)=>Err(e),Ok(p)=>Ok(p.deep_view())},
))]
fn manifest_files<'a,V: ManifestValue + ArchiveRow<'a>>(
    row: &V, manifest: &'a Materialized<V>, combined: bool, host: &str,
) -> RestoreResult<V, ArchiveFiles<'a>> {
    manifest_identity(row, manifest)?;
    let mut rows = V::manifest_rows(manifest);
    let mut paths = ArchiveFiles::new();
    #[cfg(verus_keep_ghost)]
    proof! { assert(paths.deep_view()==Set::<Seq<u8>>::empty()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant identity_result(row,V::members(manifest))==Ok(()),
            archive_inventory(Set::empty(),V::members(manifest),combined,host@)
            ==archive_inventory(paths.deep_view(),V::remaining(&rows),combined,host@),
        decreases V::remaining(&rows).len(),
    ))]
    loop {
        let Some((name, member)) = V::member(&mut rows) else { return Ok(paths) };
        paths = check_manifest_row(paths, name, member, combined, host)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type TraceMap = Map<Seq<u8>,TraceOutputs>;
trait InventoryStream<V:ManifestValue>:Sized {
    type Entry;
    type Limited;
    type Traces:TraceIndex;
    spec fn left(&self)->Seq<RestoreResult<V,Self::Entry>>;
    spec fn file(e:&Self::Entry)->bool;
    spec fn key(e:&Self::Entry)->Seq<u8>;
    spec fn bytes(e:&Self::Entry)->u64;
    spec fn decoded(e:Self::Entry)->RestoreResult<V,Materialized<V>>;
    spec fn limited(e:Self::Entry,n:u64)->Self::Limited;
    spec fn probed(s:Self::Limited)->(Self::Limited,Option<TraceOutputs>);
    spec fn drained(s:Self::Limited)->RestoreResult<V,u64>;
    fn next_item(&mut self)->(r:Option<RestoreResult<V,Self::Entry>>)
        ensures match r {
            None=>old(self).left().len()==0,
            Some(item)=>old(self).left().len()>0 && item==old(self).left()[0]
                && final(self).left()==old(self).left().drop_first(),
        };
    fn regular(e:&Self::Entry)->(ok:bool) ensures ok==Self::file(e);
    fn named(e:&Self::Entry,name:&[u8])->(ok:bool) ensures ok==(Self::key(e)==name@);
    fn ends(e:&Self::Limited,suffix:&[u8])->(ok:bool) ensures
        ok==(Self::stream_key(e).len()>=suffix.len() && Self::stream_key(e).skip(Self::stream_key(e).len()-suffix.len())==suffix@);
    fn size(e:&Self::Entry)->(n:u64) ensures n==Self::bytes(e);
    fn decode(e:Self::Entry)->(r:RestoreResult<V,Materialized<V>>) ensures r==Self::decoded(e);
    fn remove(e:&Self::Entry,paths:&mut ArchiveFiles)->(ok:bool)
        ensures ok==old(paths).deep_view().contains(Self::key(e)),
            final(paths).deep_view()==old(paths).deep_view().remove(Self::key(e));
    fn empty(paths:&ArchiveFiles)->(ok:bool) ensures ok==(paths.deep_view()==Set::empty());
    fn traces()->(m:Self::Traces) ensures m.data()==Map::empty();
    fn limit(e:Self::Entry,n:u64)->(s:Self::Limited) ensures s==Self::limited(e,n), Self::stream_key(&s)==Self::key(&e);
    fn probe(s:&mut Self::Limited)->(t:Option<TraceOutputs>)
        ensures (*final(s),t)==Self::probed(*old(s)), Self::stream_key(final(s))==Self::stream_key(old(s));
    fn record(m:&mut Self::Traces,s:&Self::Limited,t:TraceOutputs)
        ensures final(m).data()==old(m).data().insert(Self::stream_key(s),t);
    spec fn stream_key(s:&Self::Limited)->Seq<u8>;
    fn drain(s:Self::Limited)->(r:RestoreResult<V,u64>) ensures r==Self::drained(s);
}

spec fn process_item<V:ManifestValue,S:InventoryStream<V>>(entry:S::Entry,verify:bool,traces:TraceMap)
    ->RestoreResult<V,TraceMap> {
    let path=S::key(&entry);
    let stream=S::limited(entry,S::bytes(&entry));
    let suffix=".trace".spec_bytes();
    let (after,next)=if verify && path.len()>=suffix.len() && path.skip(path.len()-suffix.len())==suffix{
        let (s,t)=S::probed(stream);
        (s,match t {None=>traces,Some(desc)=>traces.insert(path,desc)})
    } else {(stream,traces)};
    match S::drained(after){
        Err(e)=>Err(e),
        Ok(n)=>if n!=0 {Err(V::diagnostic("truncated compiler archive"@))} else {Ok(next)},
    }
}
spec fn walked<V:ManifestValue,S:InventoryStream<V>>(
    items:Seq<RestoreResult<V,S::Entry>>,paths:Set<Seq<u8>>,verify:bool,traces:TraceMap,
)->RestoreResult<V,TraceMap> decreases items.len() {
    if items.len()==0 {
        if paths==Set::empty(){Ok(traces)}else{Err(V::diagnostic("missing compiler archive entries"@))}
    } else {match items[0] {
        Err(e)=>Err(e),
        Ok(entry)=>{
            let key=S::key(&entry);
            if !S::file(&entry) || !paths.contains(key){Err(V::diagnostic("invalid compiler archive entry"@))}
            else {match process_item::<V,S>(entry,verify,traces) {
                Err(e)=>Err(e),
                Ok(next)=>walked::<V,S>(items.drop_first(),paths.remove(key),verify,next),
            }}
        }
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait InventoryStream<V: ManifestValue>: Sized {
    type Entry;
    type Limited;
    type Traces: TraceIndex;
    fn next_item(&mut self) -> Option<RestoreResult<V, Self::Entry>>;
    fn regular(e: &Self::Entry) -> bool;
    fn named(e: &Self::Entry, name: &[u8]) -> bool;
    fn ends(e: &Self::Limited, suffix: &[u8]) -> bool;
    fn size(e: &Self::Entry) -> u64;
    fn decode(e: Self::Entry) -> RestoreResult<V, Materialized<V>>;
    fn remove(e: &Self::Entry, paths: &mut ArchiveFiles<'_>) -> bool;
    fn empty(paths: &ArchiveFiles<'_>) -> bool;
    fn traces() -> Self::Traces;
    fn limit(e: Self::Entry, n: u64) -> Self::Limited;
    fn probe(s: &mut Self::Limited) -> Option<TraceOutputs>;
    fn record(m: &mut Self::Traces, s: &Self::Limited, t: TraceOutputs);
    fn drain(s: Self::Limited) -> RestoreResult<V, u64>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    process_item::<V,S>(entry,check,prior.data())==match out {Err(e)=>Err(e),Ok(m)=>Ok(m.data())},
))]
fn read_inventory_item<V: ManifestValue, S: InventoryStream<V>>(
    entry: S::Entry, check: bool, prior: S::Traces,
) -> RestoreResult<V, S::Traces> {
    let size = S::size(&entry);
    let mut stream = S::limit(entry, size);
    let mut traces = prior;
    if check && S::ends(&stream, ".trace".as_bytes()) {
        // Unusable output metadata only affects a selected module. Still drain this entry.
        if let Some(outputs) = S::probe(&mut stream) {
            S::record(&mut traces, &stream, outputs);
        }
    }
    if S::drain(stream)? != 0 {
        return Err(V::problem("truncated compiler archive"));
    }
    Ok(traces)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    walked::<V,S>(reader.left(),files.deep_view(),check,Map::empty())==
        match out {Err(e)=>Err(e),Ok(m)=>Ok(m.data())},
))]
fn check_inventory_entries<V: ManifestValue, S: InventoryStream<V>>(
    reader: S, files: ArchiveFiles<'_>, check: bool,
) -> RestoreResult<V, S::Traces> {
    let mut entries = reader;
    let mut paths = files;
    let mut traces = S::traces();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant walked::<V,S>(reader.left(),files.deep_view(),check,Map::empty())==
            walked::<V,S>(entries.left(),paths.deep_view(),check,traces.data()),
        decreases entries.left().len(),
    ))]
    loop {
        let Some(next) = entries.next_item() else {
            if !S::empty(&paths) {
                return Err(V::problem("missing compiler archive entries"));
            }
            return Ok(traces);
        };
        let entry = next?;
        if !inventory_entry(S::regular(&entry), S::remove(&entry, &mut paths)) {
            return Err(V::problem("invalid compiler archive entry"));
        }
        traces = read_inventory_item::<V, S>(entry, check, traces)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn inventory_check<V:ManifestValue,S:InventoryStream<V>>(
    items:Seq<RestoreResult<V,S::Entry>>,row:&V,combined:bool,host:PathText,dest:bool,request:Option<bool>,
)->RestoreResult<V,(Materialized<V>,bool,TraceMap)> {
    if items.len()==0 {Err(V::diagnostic("missing shard manifest"@))}
    else {match items[0] {
        Err(e)=>Err(e),
        Ok(first)=>if !S::file(&first) || S::key(&first)!="shard-members.json".spec_bytes()
            || S::bytes(&first)==0 || S::bytes(&first)>134217728 {Err(V::diagnostic("invalid shard manifest"@))}
        else {match S::decoded(first){
            Err(e)=>Err(e),
            Ok(m)=>{
                let rows=V::members(&m);
                let check=match identity_result(row,rows) {
                    Err(e)=>Err(e),
                    Ok(())=>archive_inventory(Set::empty(),rows,combined,host),
                };
                match check {
                    Err(e)=>Err(e),
                    Ok(paths)=>if dest && request is None {Err(V::diagnostic("missing stage request"@))}
                    else {
                        let verify=dest || request==Some(true);
                        match walked::<V,S>(items.drop_first(),paths,verify,Map::empty()){
                            Err(e)=>Err(e),
                            Ok(t)=>Ok((m,verify,t)),
                        }
                    },
                }
            }
        }},
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    inventory_check::<V,S>(reader.left(),row,combined,host@,dest,request)==
        match out {Err(e)=>Err(e),Ok((m,v,t))=>Ok((m,v,t.data()))},
))]
fn scan_inventory<V: ManifestValue + for<'a> ArchiveRow<'a>, S: InventoryStream<V>>(
    reader: S, row: &V, combined: bool, host: &str, dest: bool, request: Option<bool>,
) -> RestoreResult<V, (Materialized<V>, bool, S::Traces)> {
    let mut entries = reader;
    let Some(first) = entries.next_item() else { return Err(V::problem("missing shard manifest")) };
    let first = first?;
    if !crate::compiler_receipts::manifest_allowed(
        S::regular(&first), S::named(&first, "shard-members.json".as_bytes()), S::size(&first),
    ) {
        return Err(V::problem("invalid shard manifest"));
    }
    let manifest = S::decode(first)?;
    let paths = manifest_files(row, &manifest, combined, host)?;
    let verify = inspect_verification::<V>(dest, request)?;
    let traces = check_inventory_entries::<V, S>(entries, paths, verify)?;
    Ok((manifest, verify, traces))
}

// Only parse the private copy whose complete compressed digest was checked.
struct PrivateCopy<'a,V,P,W> {
    row: &'a V,
    digest: &'a str,
    combined: bool,
    restore: bool,
    destination: Option<P>,
    stage: W,
    copy: P,
}
type CheckedCopy<'a,V,I> = PrivateCopy<'a,V,<I as CopyIo<V>>::Location,<I as CopyIo<V>>::Scratch>;

#[cfg(verus_keep_ghost)]
verus! {
trait CopyIo<V:ManifestValue>: Sized {
    type Arg;
    type Location;
    type Scratch;
    type Parent: ?Sized;
    spec fn stat(self)->(Self,RestoreResult<V,(bool,u64)>);
    spec fn absolute(self,path:&Self::Arg)->(Self,RestoreResult<V,Self::Location>);
    spec fn exists(self,path:&Self::Location)->(Self,RestoreResult<V,bool>);
    spec fn parent(path:&Self::Location)->Option<&Self::Parent>;
    spec fn created(self,path:Option<&Self::Parent>)->(Self,RestoreResult<V,Self::Scratch>);
    spec fn allocated(self,stage:&Self::Scratch,size:u64)->(Self,RestoreResult<V,()>);
    spec fn copied(self,stage:&Self::Scratch,limit:u64)->(Self,RestoreResult<V,Self::Location>);
    spec fn verified(self,copy:&Self::Location,size:u64,digest:&str)->(Self,RestoreResult<V,bool>);
    spec fn unit_fields(row:&V)->ArchiveFields;
    spec fn header(self,copy:&Self::Location,fp:&str)->(Self,RestoreResult<V,()>);
    fn metadata(&mut self)->(r:RestoreResult<V,(bool,u64)>) ensures (*final(self),r)==old(self).stat();
    fn resolve(&mut self,path:&Self::Arg)->(r:RestoreResult<V,Self::Location>)
        ensures (*final(self),r)==old(self).absolute(path);
    fn present(&mut self,path:&Self::Location)->(r:RestoreResult<V,bool>)
        ensures (*final(self),r)==old(self).exists(path);
    fn parent_dir(path:&Self::Location)->(dir:Option<&Self::Parent>) ensures dir==Self::parent(path);
    fn in_directory(&mut self,path:&Self::Parent)->(r:RestoreResult<V,Self::Scratch>)
        ensures (*final(self),r)==old(self).created(Some(path));
    fn temporary(&mut self)->(r:RestoreResult<V,Self::Scratch>)
        ensures (*final(self),r)==old(self).created(None);
    fn space(&mut self,stage:&Self::Scratch,size:u64)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).allocated(stage,size);
    fn duplicate(&mut self,stage:&Self::Scratch,limit:u64)->(r:RestoreResult<V,Self::Location>)
        ensures (*final(self),r)==old(self).copied(stage,limit);
    fn matches(&mut self,copy:&Self::Location,size:u64,digest:&str)->(r:RestoreResult<V,bool>)
        ensures (*final(self),r)==old(self).verified(copy,size,digest);
    fn identity<'a>(row:&'a V)->(r:RestoreResult<V,Option<&'a str>>)
        ensures r==match expected_unit(&Self::unit_fields(row)) {
            Err(e)=>Err(V::diagnostic(e@)),Ok(fp)=>Ok(fp),
        };
    fn check_header(&mut self,copy:&Self::Location,fp:&str)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).header(copy,fp);
}
spec fn resolve_stage<V:ManifestValue,I:CopyIo<V>>(io:I,dest:Option<(&I::Arg,bool)>)
    ->(I,RestoreResult<V,(Option<I::Location>,bool)>) {
    match dest {
        None=>(io,Ok((None,false))),
        Some((path,restore))=>{
            let (after,r)=io.absolute(path);
            match r {
                Err(e)=>(after,Err(e)),
                Ok(dir)=>{
                    let (next,q)=if restore {(after,Ok(false))}else{after.exists(&dir)};
                    (next,match q {
                        Err(e)=>Err(e),
                        Ok(true)=>Err(V::diagnostic("compiler staging destination exists"@)),
                        Ok(false)=>Ok((Some(dir),restore)),
                    })
                }
            }
        }
    }
}
spec fn private_bytes<V:ManifestValue,I:CopyIo<V>>(
    io:I,stage:&I::Scratch,row:&V,size:u64,digest:&str,
)->(I,RestoreResult<V,I::Location>) {
    let (after,r)=io.copied(stage,if size==u64::MAX{size}else{(size+1) as u64});
    match r {
        Err(e)=>(after,Err(e)),
        Ok(copy)=>{
            let (next,v)=after.verified(&copy,size,digest);
            match v {
                Err(e)=>(next,Err(e)),
                Ok(false)=>(next,Err(V::diagnostic("compiler archive digest mismatch"@))),
                Ok(true)=>match expected_unit(&I::unit_fields(row)){
                    Err(e)=>(next,Err(V::diagnostic(e@))),
                    Ok(None)=>(next,Ok(copy)),
                    Ok(Some(fp))=>{
                        let (end,r)=next.header(&copy,fp);
                        (end,match r {Err(e)=>Err(e),Ok(())=>Ok(copy)})
                    },
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait CopyIo<V: ManifestValue>: Sized {
    type Arg;
    type Location;
    type Scratch;
    type Parent: ?Sized;
    fn metadata(&mut self) -> RestoreResult<V, (bool, u64)>;
    fn resolve(&mut self, path: &Self::Arg) -> RestoreResult<V, Self::Location>;
    fn present(&mut self, path: &Self::Location) -> RestoreResult<V, bool>;
    fn parent_dir(path: &Self::Location) -> Option<&Self::Parent>;
    fn in_directory(&mut self, path: &Self::Parent) -> RestoreResult<V, Self::Scratch>;
    fn temporary(&mut self) -> RestoreResult<V, Self::Scratch>;
    fn space(&mut self, stage: &Self::Scratch, size: u64) -> RestoreResult<V, ()>;
    fn duplicate(&mut self, stage: &Self::Scratch, limit: u64) -> RestoreResult<V, Self::Location>;
    fn matches(&mut self, copy: &Self::Location, size: u64, digest: &str) -> RestoreResult<V, bool>;
    fn identity(row: &V) -> RestoreResult<V, Option<&str>>;
    fn check_header(&mut self, copy: &Self::Location, fp: &str) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==resolve_stage::<V,I>(*old(io),dest),
))]
fn resolve_destination<V: ManifestValue, I: CopyIo<V>>(
    io: &mut I, dest: Option<(&I::Arg, bool)>,
) -> RestoreResult<V, (Option<I::Location>, bool)> {
    let Some((path, restore)) = dest else { return Ok((None, false)) };
    let dir = io.resolve(path)?;
    if !restore && io.present(&dir)? {
        return Err(V::problem("compiler staging destination exists"));
    }
    Ok((Some(dir), restore))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==private_bytes(*old(io),stage,row,size,digest),
))]
fn duplicate_archive<V: ManifestValue, I: CopyIo<V>>(
    io: &mut I, stage: &I::Scratch, row: &V, size: u64, digest: &str,
) -> RestoreResult<V, I::Location> {
    let copy = io.duplicate(stage, size.saturating_add(1))?;
    if !io.matches(&copy, size, digest)? {
        return Err(V::problem("compiler archive digest mismatch"));
    }
    if let Some(fp) = I::identity(row)? {
        io.check_header(&copy, fp)?;
    }
    Ok(copy)
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn prepared_data<'a,V:ManifestValue,I:CopyIo<V>>(
    io:I,row:&'a V,size:u64,digest:&'a str,combined:bool,dest:Option<(&I::Arg,bool)>,
)->(I,RestoreResult<V,CheckedCopy<'a,V,I>>) {
    let (after,loc)=resolve_stage::<V,I>(io,dest);
    match loc {
        Err(e)=>(after,Err(e)),
        Ok((destination,restore))=>{
            let (next,tmp)=match destination {
                None=>after.created(None),
                Some(dir)=>match I::parent(&dir) {
                    None=>(after,Err(V::diagnostic("missing compiler staging parent"@))),
                    Some(p)=>after.created(Some(p)),
                },
            };
            match tmp {
                Err(e)=>(next,Err(e)),
                Ok(stage)=>{
                    let (ready,r)=if destination is Some {next.allocated(&stage,size)} else {(next,Ok(()))};
                    match r {
                        Err(e)=>(ready,Err(e)),
                        Ok(())=>{
                            let (end,bytes)=private_bytes(ready,&stage,row,size,digest);
                            (end,match bytes {
                                Err(e)=>Err(e),
                                Ok(copy)=>Ok(PrivateCopy{row,digest,combined,restore,destination,stage,copy}),
                            })
                        }
                    }
                }
            }
        }
    }
}
spec fn prepared_archive<'a,V:ManifestValue,I:CopyIo<V>>(
    io:I,rows:&'a V,key:&str,dest:Option<(&I::Arg,bool)>,
)->(I,RestoreResult<V,CheckedCopy<'a,V,I>>) {
    if rows.item(key@) is None {(io,Err(V::diagnostic("unknown archive owner"@)))}
    else {
        let row=rows.at(key@);
        match row.byte_count(){
            None=>(io,Err(V::diagnostic("missing archive size"@))),
            Some(size)=>match row.at("sha256"@).text() {
                None=>(io,Err(V::diagnostic("invalid sha256"@))),
                Some(digest)=>{
                    let kind=row.at("artifact_kind"@).text();
                    let combined=row.item("artifact_kind"@) is None ||
                        (kind is Some && kind.unwrap()@=="combined"@);
                    let (next,r)=io.stat();
                    match r {
                        Err(e)=>(next,Err(e)),
                        Ok((regular,len))=>if !(combined || (kind is Some && kind.unwrap()@=="compiler"@)) || !regular ||
                            size==0 || size!=len || !archive_hex(digest) {
                            (next,Err(V::diagnostic("invalid compiler archive metadata"@)))
                        } else {prepared_data(next,row,size,digest,combined,dest)},
                    }
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==prepared_data(*old(io),row,size,digest,combined,dest),
))]
fn prepare_data<'a, V: ManifestValue, I: CopyIo<V>>(
    io: &mut I, row: &'a V, size: u64, digest: &'a str, combined: bool, dest: Option<(&I::Arg, bool)>,
) -> RestoreResult<V, CheckedCopy<'a, V, I>> {
    let (destination, restore) = resolve_destination::<V, I>(io, dest)?;
    let stage = match &destination {
        Some(dir) => {
            let Some(parent) = I::parent_dir(dir) else {
                return Err(V::problem("missing compiler staging parent"));
            };
            io.in_directory(parent)?
        }
        None => io.temporary()?,
    };
    if destination.is_some() {
        io.space(&stage, size)?;
    }
    let copy = duplicate_archive(io, &stage, row, size, digest)?;
    Ok(PrivateCopy { row, digest, combined, restore, destination, stage, copy })
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==prepared_archive(*old(io),rows,key,dest),
))]
fn prepare_archive<'a, V: ManifestValue, I: CopyIo<V>>(
    io: &mut I, rows: &'a V, key: &str, dest: Option<(&I::Arg, bool)>,
) -> RestoreResult<V, CheckedCopy<'a, V, I>> {
    if !rows.has_field(key) {
        return Err(V::problem("unknown archive owner"));
    }
    let row = rows.get_field(key);
    let Some(size) = row.archive_size() else { return Err(V::problem("missing archive size")) };
    let Some(digest) = row.get_field("sha256").as_text() else { return Err(V::problem("invalid sha256")) };
    let kind = if row.has_field("artifact_kind") {
        row.get_field("artifact_kind").as_text()
    } else {
        Some("combined")
    };
    let (regular, len) = io.metadata()?;
    let combined = matches!(kind, Some(value) if value == "combined");
    if !archive_allowed(combined || matches!(kind, Some(value) if value == "compiler"), regular, size, len)
        || !receipt_metadata(true, size, digest.as_bytes())
    {
        return Err(V::problem("invalid compiler archive metadata"));
    }
    prepare_data(io, row, size, digest, combined, dest)
}

type ReportFiles<'a> = std::collections::BTreeMap<&'a str, [String; 3]>;
type ReportIter<'a> = std::collections::btree_set::Iter<'a, &'a str>;

#[cfg(verus_keep_ghost)]
verus! {
trait ReportValue:ManifestValue {
    spec fn left_names<'a>(it:&ReportIter<'a>)->Seq<&'a str>;
    spec fn selected_reports(files:&ReportFiles)->Self;
    spec fn members_receipt(files:&ReportFiles)->Self;
    spec fn archive_receipt(digest:PathText,manifest:&Materialized<Self>)->Self;
    spec fn row<'a>(manifest:&'a Materialized<Self>,name:&str)->Option<&'a Self>;
    fn report_names<'a>(names:&'a BuildRoots<'a>)->(it:ReportIter<'a>)
        ensures Self::left_names(&it)==Self::ordered(names@),Self::left_names(&it).to_set()==names@;
    fn next_name<'a>(it:&mut ReportIter<'a>)->(r:Option<&'a str>)
        ensures match r {
            None=>Self::left_names(old(it)).len()==0,
            Some(name)=>Self::left_names(old(it)).len()>0 && name==Self::left_names(old(it))[0] &&
                Self::left_names(final(it))==Self::left_names(old(it)).drop_first(),
        };
    fn lookup_member<'a>(manifest:&'a Materialized<Self>,name:&str)->(r:Option<&'a Self>)
        ensures r==Self::row(manifest,name);
    fn remember_report<'a>(files:&mut ReportFiles<'a>,name:&'a str,paths:[String;3])
        ensures final(files)@==old(files)@.insert(name,paths);
    fn selection(files:&ReportFiles)->(v:Self) ensures v==Self::selected_reports(files);
    fn proof_list(files:&ReportFiles)->(v:Self) ensures v==Self::members_receipt(files);
    fn inventory(digest:&str,manifest:&Materialized<Self>)->(v:Self) ensures v==Self::archive_receipt(digest@,manifest);
}
trait ReportStage<V:ReportValue>:InstallIo<V> {
    spec fn staged(self,copy:&Self::Dir,root:&Self::Dir,selection:&V,verify:bool)->(Self,RestoreResult<V,()>);
    fn stage_reports(&mut self,copy:&Self::Dir,root:&Self::Dir,selection:&V,verify:bool)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).staged(copy,root,selection,verify);
}

spec fn report_triplet(name:&str,paths:[String;3])->bool {
    let zip="lean-inspector/modules/"@+name@+".zip"@;
    paths[0]@==zip && paths[1]@==zip+".hash"@ && paths[2]@==zip+".trace"@
}
spec fn report_ok<V:ReportValue>(m:&Materialized<V>,combined:bool,name:&str)->bool {
    combined && match V::row(m,name){
        None=>false,
        Some(row)=>row.at("report"@).shape()==JsonShape::Bool(true),
    }
}
spec fn all_reports<V:ReportValue>(m:&Materialized<V>,combined:bool,names:Set<&str>)->bool {
    forall|name:&str| names.contains(name) ==> report_ok(m,combined,name)
}
spec fn correct_reports(files:&ReportFiles,names:Set<&str>)->bool {
    files@.dom()==names && forall|name:&str| names.contains(name) ==> report_triplet(name,files@[name])
}
}
#[cfg(not(verus_keep_ghost))]
trait ReportValue: ManifestValue {
    fn report_names<'a>(names: &'a BuildRoots<'a>) -> ReportIter<'a>;
    fn next_name<'a>(it: &mut ReportIter<'a>) -> Option<&'a str>;
    fn lookup_member<'a>(manifest: &'a Materialized<Self>, name: &str) -> Option<&'a Self>;
    fn remember_report<'a>(files: &mut ReportFiles<'a>, name: &'a str, paths: [String; 3]);
    fn selection(files: &ReportFiles<'_>) -> Self;
    fn proof_list(files: &ReportFiles<'_>) -> Self;
    fn inventory(digest: &str, manifest: &Materialized<Self>) -> Self;
}
#[cfg(not(verus_keep_ghost))]
trait ReportStage<V: ReportValue>: InstallIo<V> {
    fn stage_reports(&mut self, copy: &Self::Dir, root: &Self::Dir, selection: &V, verify: bool) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Ok(files)=>all_reports(manifest,combined,names@) && correct_reports(&files,names@),
        Err(e)=>!all_reports(manifest,combined,names@) && e==V::diagnostic("missing combined report member"@),
    },
))]
fn report_files<'a, V: ReportValue>(
    manifest: &Materialized<V>, combined: bool, names: &'a BuildRoots<'a>,
) -> RestoreResult<V, ReportFiles<'a>> {
    let mut files = ReportFiles::new();
    let mut it = V::report_names(names);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant names@==files@.dom().union(V::left_names(&it).to_set()),
            correct_reports(&files,files@.dom()), all_reports(manifest,combined,files@.dom()),
        decreases V::left_names(&it).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<&str>> = verus_exec_expr!(Ghost(V::left_names(&it)));
        let Some(name) = V::next_name(&mut it) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(prior@,Seq::<&str>::empty());
                vstd::assert_sets_equal!(names@,files@.dom());
            }
            return Ok(files);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=V::left_names(&it);
            vstd::assert_seqs_equal!(prior@,seq![name]+rest);
            vstd::assert_sets_equal!(prior@.to_set(),rest.to_set().insert(name));
            assert(names@.contains(name));
        }
        if !combined || !matches!(V::lookup_member(manifest, name), Some(m)
            if matches!(m.get_field("report").json_shape(), JsonShape::Bool(true))) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!report_ok(manifest,combined,name)); }
            return Err(V::problem("missing combined report member"));
        }
        // The manifest check required this triplet before report extraction.
        let mut zip = with_suffix("lean-inspector/modules/", name);
        zip.push_str(".zip");
        let hash = with_suffix(&zip, ".hash");
        let trace = with_suffix(&zip, ".trace");
        V::remember_report(&mut files, name, [zip, hash, trace]);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn completed_report<V:ReportValue,I:ReportStage<V>>(
    io:I,files:&ReportFiles,copy:&I::Dir,root:&I::Dir,source:&str,
)->(I,RestoreResult<V,V>) {
    let (next,r)=io.staged(copy,root,&V::selected_reports(files),true);
    match r {
        Err(e)=>(next,Err(e)),
        Ok(())=>{
            let (after,r)=next.verified(source);
            (after,match r {Err(e)=>Err(e),Ok(())=>Ok(V::members_receipt(files))})
        }
    }
}
spec fn report_result<V:ReportValue,I:ReportStage<V>>(
    io:I,manifest:&Materialized<V>,digest:&str,combined:bool,copy:&I::Dir,source:&str,
    reports:Option<(&BuildRoots,&I::Dir)>,after:I,out:RestoreResult<V,V>,
)->bool {
    match reports {
        None=>{
            let (next,r)=io.verified(source);
            after==next && out==match r {Err(e)=>Err(e),Ok(())=>Ok(V::archive_receipt(digest@,manifest))}
        }
        Some((names,root))=>if all_reports(manifest,combined,names@) {
            exists|files:ReportFiles| correct_reports(&files,names@)
                && (after,out)==completed_report::<V,I>(io,&files,copy,root,source)
        } else {after==io && out==Err(V::diagnostic("missing combined report member"@))},
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==completed_report::<V,I>(*old(io),files,copy,root,source),
))]
fn submit_report<V: ReportValue, I: ReportStage<V>>(
    io: &mut I, files: &ReportFiles<'_>, copy: &I::Dir, root: &I::Dir, source: &str,
) -> RestoreResult<V, V> {
    io.stage_reports(copy, root, &V::selection(files), true)?;
    io.checkout(source)?;
    Ok(V::proof_list(files))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    report_result(*old(io),manifest,digest,combined,copy,source,reports,*final(io),out),
))]
fn reports_or_members<V: ReportValue, I: ReportStage<V>>(
    io: &mut I, manifest: &Materialized<V>, digest: &str, combined: bool, copy: &I::Dir,
    source: &str, reports: Option<(&BuildRoots<'_>, &I::Dir)>,
) -> RestoreResult<V, V> {
    if let Some((names, root)) = reports {
        let files = report_files(manifest, combined, names)?;
        return submit_report(io, &files, copy, root, source);
    }
    let result = V::inventory(digest, manifest);
    io.checkout(source)?;
    Ok(result)
}

#[cfg(verus_keep_ghost)]
verus! {
trait ArchiveInput<V:ReportValue>:CopyIo<V> {
    type Decoder;
    type Traces:TraceIndex;
    spec fn stage_path(stage:&Self::Scratch)->&Self::Location;
    fn stage_dir(stage:&Self::Scratch)->(path:&Self::Location) ensures path==Self::stage_path(stage);
    spec fn opened(copy:&Self::Location)->RestoreResult<V,Self::Decoder>;
    spec fn finished(d:Self::Decoder)->RestoreResult<V,()>;
    fn open_copy(copy:&Self::Location)->(r:RestoreResult<V,Self::Decoder>)
        ensures r==Self::opened(copy);
    fn finish(d:Self::Decoder)->(r:RestoreResult<V,()>) ensures r==Self::finished(d);
}
trait BorrowEntries<'a,V:ReportValue>:ArchiveInput<V> {
    type Stream:InventoryStream<V,Traces=Self::Traces>;
    spec fn borrowed(d:Self::Decoder)->(Self::Decoder,RestoreResult<V,Self::Stream>);
    fn entries(d:&'a mut Self::Decoder)->(r:RestoreResult<V,Self::Stream>)
        ensures (*final(d),r)==Self::borrowed(*old(d));
}
spec fn private_inventory<'a,V:ReportValue,I:BorrowEntries<'a,V>>(
    p:&CheckedCopy<V,I>,host:&str,request:Option<bool>,
)->RestoreResult<V,(Materialized<V>,bool,TraceMap)> {
    match I::opened(&p.copy){
        Err(e)=>Err(e),
        Ok(d)=>{
            let (end,r)=I::borrowed(d);
            match r {
                Err(e)=>Err(e),
                Ok(stream)=>match inventory_check::<V,I::Stream>(
                    stream.left(),p.row,p.combined,host@,p.destination is Some,request,
                ){
                    Err(e)=>Err(e),
                    Ok(data)=>match I::finished(end){Err(e)=>Err(e),Ok(())=>Ok(data)},
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ArchiveInput<V: ReportValue>: CopyIo<V> {
    type Decoder;
    type Traces: TraceIndex;
    fn stage_dir(stage: &Self::Scratch) -> &Self::Location;
    fn open_copy(copy: &Self::Location) -> RestoreResult<V, Self::Decoder>;
    fn finish(d: Self::Decoder) -> RestoreResult<V, ()>;
}
#[cfg(not(verus_keep_ghost))]
trait BorrowEntries<'a, V: ReportValue>: ArchiveInput<V> {
    type Stream: InventoryStream<V, Traces = Self::Traces>;
    fn entries(d: &'a mut Self::Decoder) -> RestoreResult<V, Self::Stream>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    private_inventory::<V,I>(p,host,request)==match out {
        Err(e)=>Err(e),Ok((m,v,t))=>Ok((m,v,t.data())),
    },
))]
fn read_private<V: ReportValue + for<'a> ArchiveRow<'a>, I: for<'a> BorrowEntries<'a, V>>(
    p: &CheckedCopy<'_, V, I>, host: &str, request: Option<bool>,
) -> RestoreResult<V, (Materialized<V>, bool, I::Traces)> {
    let mut decoder = I::open_copy(&p.copy)?;
    let data = scan_inventory(
        I::entries(&mut decoder)?, p.row, p.combined, host, p.destination.is_some(), request,
    )?;
    I::finish(decoder)?;
    Ok(data)
}

struct InspectionPlan<'a, V> {
    rows: &'a V,
    owner: &'a str,
    source: &'a str,
    dag: &'a V,
    owners: &'a V,
    fallbacks: &'a V,
    host: &'a str,
}
struct InspectionRequest<'a> {
    members: &'a [String],
    candidates: bool,
    lake_seeds: &'a MemberNames,
    verify_outputs: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn inspect_result<'a,V:ReportValue+ArchiveRow<'a>,I:BorrowEntries<'a,V>,J:ReportStage<V>+Inspection<V,Stage=I::Location>>(
    start:I,io:J,plan:&InspectionPlan<V>,request:Option<InspectionRequest>,
    dest:Option<(&I::Arg,bool)>,reports:Option<(&BuildRoots,&J::Dir)>,end:I,after:J,out:RestoreResult<V,V>,
)->bool {
    let (ready,r)=prepared_archive(start,plan.rows,plan.owner,dest);
    end==ready && match r {
        Err(e)=>after==io && out==Err(e),
        Ok(p)=>{
            let flags=match request {None=>None,Some(q)=>Some(q.verify_outputs)};
            match private_inventory::<V,I>(&p,plan.host,flags){
                Err(e)=>after==io && out==Err(e),
                Ok((manifest,verify,trace_map))=>{
                    let copy=J::path(&p.copy);
                    match (reports,request){
                        (None,Some(q))=>exists|traces:I::Traces| #[trigger] traces.data()==trace_map && {
                            let target=match p.destination{None=>None,Some(dir)=>Some(J::path(&dir))};
                            let query=ArchiveQuery {
                                candidates:q.candidates,verify,seeds:q.lake_seeds,traces:&traces,
                                manifest:&manifest,owners:plan.owners,fallbacks:plan.fallbacks,
                                owner:plan.owner,host:plan.host,
                            };
                            (after,out)==inspection_result(io,&query,plan.dag,q.members@,p.digest@,plan.source,
                                copy,J::path(I::stage_path(&p.stage)),target,p.restore)
                        },
                        _=>report_result(io,&manifest,p.digest,p.combined,copy,plan.source,reports,after,out),
                    }
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    inspect_result(*old(input),*old(io),plan,request,dest,reports,*final(input),*final(io),out),
))]
fn inspect_contents<
    V: ReportValue + for<'a> ArchiveRow<'a>, I: for<'a> BorrowEntries<'a, V>,
    J: ReportStage<V> + Inspection<V, Stage = I::Location>,
>(
    input: &mut I, io: &mut J, plan: &InspectionPlan<'_, V>, request: Option<InspectionRequest<'_>>,
    dest: Option<(&I::Arg, bool)>, reports: Option<(&BuildRoots<'_>, &J::Dir)>,
) -> RestoreResult<V, V> {
    let p = prepare_archive(input, plan.rows, plan.owner, dest)?;
    let flags = match &request { None => None, Some(q) => Some(q.verify_outputs) };
    let (manifest, verify, traces) = read_private::<V, I>(&p, plan.host, flags)?;
    let copy = J::root(&p.copy);
    // Exact report projection takes precedence even if there is a selection.
    let (None, Some(q)) = (reports, request) else {
        return reports_or_members(io, &manifest, p.digest, p.combined, copy, plan.source, reports);
    };
    let target = match &p.destination { None => None, Some(dir) => Some(J::root(dir)) };
    selected_files(
        io,
        &ArchiveQuery {
            candidates: q.candidates,
            verify,
            seeds: q.lake_seeds,
            traces: &traces,
            manifest: &manifest,
            owners: plan.owners,
            fallbacks: plan.fallbacks,
            owner: plan.owner,
            host: plan.host,
        },
        plan.dag, q.members, p.digest, plan.source, copy, J::root(I::stage_dir(&p.stage)), target,
        p.restore,
    )
}

#[cfg(verus_keep_ghost)]
verus! {
trait ConflictFile<V:ReleaseRow>:LocalOutput<V> {
    spec fn cloned(root:&Self::Dir)->RestoreResult<V,Self::Dir>;
    spec fn unlinked(self,dir:&Self::Dir,base:Self::Part)->(Self,RestoreResult<V,()>);
    fn copy_root(root:&Self::Dir)->(r:RestoreResult<V,Self::Dir>) ensures r==Self::cloned(root);
    fn unlink(&mut self,dir:&Self::Dir,base:Self::Part)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).unlinked(dir,base);
}
spec fn conflict_file<V:ReleaseRow,L:ConflictFile<V>>(path:L,root:&L::Dir,remove:bool)
    ->(L,RestoreResult<V,()>) {
    match L::cloned(root) {
        Err(e)=>(path,Err(e)),
        Ok(fd)=>match path.parents(){
            None=>(path,Err(V::diagnostic("missing compiler parent"@))),
            Some(it)=>match parent_path::<V,L>(fd,L::remaining(&it)){
                Err(e)=>(path,Err(e)),
                Ok(None)=>(path,Ok(())),
                Ok(Some(dir))=>match path.base(){
                    None=>(path,Err(V::diagnostic("missing compiler file"@))),
                    Some(base)=>match L::info(&dir,base){
                        Err(e) if L::absent(&e)=>(path,Ok(())),
                        Ok(info) if L::regular(&info)=>if remove {path.unlinked(&dir,base)} else {(path,Ok(()))},
                        _=>(path,Err(V::diagnostic("unsafe local compiler artifact"@))),
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ConflictFile<V: ReleaseRow>: LocalOutput<V> {
    fn copy_root(root: &Self::Dir) -> RestoreResult<V, Self::Dir>;
    fn unlink(&mut self, dir: &Self::Dir, base: Self::Part) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(path),out)==conflict_file::<V,L>(*old(path),root,remove),
))]
fn clear_path<V: ReleaseRow, L: ConflictFile<V>>(
    path: &mut L, root: &L::Dir, remove: bool,
) -> RestoreResult<V, ()> {
    let fd = L::copy_root(root)?;
    let Some(parts) = path.parts() else { return Err(V::problem("missing compiler parent")) };
    let Some(dir) = open_parents::<V, L>(fd, parts)? else { return Ok(()) };
    let Some(base) = path.basename() else { return Err(V::problem("missing compiler file")) };
    match L::stat(&dir, &base) {
        Err(e) if L::not_found(&e) => return Ok(()),
        Ok(info) if L::is_regular(&info) => (),
        _ => return Err(V::problem("unsafe local compiler artifact")),
    }
    if remove {
        path.unlink(&dir, base)?;
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
trait ConflictTree<'a,V:ArchiveRow<'a>>:Sized {
    type Root;
    spec fn opened(self)->(Self,RestoreResult<V,Self::Root>);
    spec fn visited(self,root:&Self::Root,path:PathText,remove:bool)->(Self,RestoreResult<V,()>);
    fn open(&mut self)->(r:RestoreResult<V,Self::Root>) ensures (*final(self),r)==old(self).opened();
    fn extend(files:&mut V::Inventory,more:V::Inventory)
        ensures final(files).names()==old(files).names().union(more.names());
    fn visit(&mut self,root:&Self::Root,path:&str,remove:bool)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).visited(root,path@,remove);
}
spec fn conflict_files<V:MemberFile+ReleaseRow>(
    paths:Set<PathText>,names:Seq<String>,modules:&V,host:PathText,
)->RestoreResult<V,Set<PathText>> decreases names.len() {
    if names.len()==0 {Ok(paths)}
    else {
        let n=names[0]@;
        match expected_files(n,&archive_row(modules.at(n)),false,false,host){
            Err(e)=>Err(V::diagnostic(e@)),
            Ok(more)=>conflict_files(paths.union(more),names.drop_first(),modules,host),
        }
    }
}
spec fn visit_files<'a,V:ArchiveRow<'a>,I:ConflictTree<'a,V>>(
    io:I,root:&I::Root,paths:Seq<String>,remove:bool,
)->(I,RestoreResult<V,()>) decreases paths.len() {
    if paths.len()==0 {(io,Ok(()))}
    else {
        let (next,r)=io.visited(root,paths[0]@,remove);
        match r {
            Err(e)=>(next,Err(e)),
            Ok(())=>visit_files::<V,I>(next,root,paths.drop_first(),remove),
        }
    }
}
spec fn cleared_outputs<'a,V:ArchiveRow<'a>,I:ConflictTree<'a,V>>(
    io:I,names:Seq<String>,modules:&V,host:PathText,
)->(I,RestoreResult<V,()>) {
    let (ready,r)=io.opened();
    match r {
        Err(e)=>(ready,Err(e)),
        Ok(root)=>match conflict_files(Set::empty(),names,modules,host) {
            Err(e)=>(ready,Err(e)),
            Ok(files)=>{
                let paths=V::plugin_order(files);
                let (next,r)=visit_files::<V,I>(ready,&root,paths,false);
                match r {
                    Err(e)=>(next,Err(e)),
                    Ok(())=>visit_files::<V,I>(next,&root,paths,true),
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ConflictTree<'a, V: ArchiveRow<'a>> {
    type Root;
    fn open(&mut self) -> RestoreResult<V, Self::Root>;
    fn extend(files: &mut V::Inventory, more: V::Inventory);
    fn visit(&mut self, root: &Self::Root, path: &str, remove: bool) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    conflict_files(Set::empty(),names@,modules,host@)==match out {Err(e)=>Err(e),Ok(p)=>Ok(p.names())},
))]
fn conflicting_outputs<'a, V: ArchiveRow<'a>, I: ConflictTree<'a, V>>(
    names: &[String], modules: &V, host: &str,
) -> RestoreResult<V, V::Inventory> {
    let mut files = V::Inventory::empty();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(names@.skip(0)==names@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(), conflict_files(Set::empty(),names@,modules,host@)==
            conflict_files(files.names(),names@.skip(i as int),modules,host@),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=names@.skip(i as int);
            assert(rest[0]==names@[i as int]);
            assert(rest.drop_first()==names@.skip(i as int+1));
        }
        let name = names[i].as_str();
        let fields = member_fields(modules.get_field(name));
        match declared_inventory::<V::Inventory, V>(name, &fields, false, false, host) {
            Err(e) => return Err(V::problem(e)),
            Ok(more) => I::extend(&mut files, more),
        }
        i += 1;
    }
    Ok(files)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==visit_files::<V,I>(*old(io),root,paths@,remove),
))]
fn visit_conflicts<'a, V: ArchiveRow<'a>, I: ConflictTree<'a, V>>(
    io: &mut I, root: &I::Root, paths: &[String], remove: bool,
) -> RestoreResult<V, ()> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(paths@.skip(0)==paths@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=paths.len(), visit_files::<V,I>(*old(io),root,paths@,remove)==
            visit_files::<V,I>(*io,root,paths@.skip(i as int),remove),
        decreases paths.len()-i,
    ))]
    while i < paths.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=paths@.skip(i as int);
            assert(rest[0]==paths@[i as int]);
            assert(rest.drop_first()==paths@.skip(i as int+1));
        }
        io.visit(root, paths[i].as_str(), remove)?;
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==cleared_outputs(*old(io),names@,modules,host@),
))]
fn clear_outputs<'a, V: ArchiveRow<'a>, I: ConflictTree<'a, V>>(
    io: &mut I, names: &[String], modules: &V, host: &str,
) -> RestoreResult<V, ()> {
    let root = io.open()?;
    let paths = V::ordered_plugin(conflicting_outputs::<V, I>(names, modules, host)?);
    // Check all siblings first, then recheck each leaf before unlinking.
    visit_conflicts::<V, I>(io, &root, &paths, false)?;
    visit_conflicts::<V, I>(io, &root, &paths, true)
}

// Preserve the shape used by inventory, the assigned worker and pending.
// Transfer the selected JSON fields after receipt validation, without cloning the DAG.
pub(crate) struct ResolvedArchive<V> {
    pub(crate) source: String,
    pub(crate) rows: V,
    pub(crate) dag: V,
    pub(crate) owners: V,
    pub(crate) fallbacks: V,
}

#[cfg(verus_keep_ghost)]
verus! {
trait ArchiveReader<V:OverlayOutput>: Sized {
    type Arg;
    type Request;
    spec fn decoded(self,file:&Self::Arg) -> (Self,RestoreResult<V,Self::Request>);
    spec fn planned(self,path:&Self::Arg) -> (Self,RestoreResult<V,(String,V)>);
    spec fn parsed(self,file:&Self::Arg) -> (Self,RestoreResult<V,V>);
    spec fn validated(self,plan:&V,receipts:&V) -> (Self,RestoreResult<V,V>);
    spec fn resolved(self,plan:&V,order:&V,rows:V) -> (Self,RestoreResult<V,V>);
    spec fn snapshot(self,dag:&V) -> (Self,RestoreResult<V,V>);
    spec fn applied(self,plan:&ResolvedArchive<V>,modules:&V,req:Self::Request)
        -> (Self,RestoreResult<V,Option<V>>);

    fn read_request(&mut self,file:&Self::Arg) -> (r:RestoreResult<V,Self::Request>)
        ensures (*final(self),r)==old(self).decoded(file);
    fn read_plan(&mut self,path:&Self::Arg) -> (r:RestoreResult<V,(String,V)>)
        ensures (*final(self),r)==old(self).planned(path);
    fn read_receipts(&mut self,file:&Self::Arg) -> (r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).parsed(file);
    fn check_rows(&mut self,plan:&V,receipts:&V) -> (r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).validated(plan,receipts);
    fn inputs(&mut self,plan:&V,order:&V,rows:V) -> (r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).resolved(plan,order,rows);
    fn take_field(value:&mut V,key:&str) -> (field:V)
        ensures field==*old(value).at(key@),
            forall|other:Seq<char>| other!=key@ ==> #[trigger] final(value).at(other)==old(value).at(other);
    fn modules(&mut self,dag:&V) -> (r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).snapshot(dag);
    fn apply(&mut self,plan:&ResolvedArchive<V>,modules:&V,req:Self::Request)
        -> (r:RestoreResult<V,Option<V>>) ensures (*final(self),r)==old(self).applied(plan,modules,req);
}

spec fn archive_read<V:OverlayOutput,I:ArchiveReader<V>>(io:I,path:&I::Arg,file:&I::Arg)
    -> (I,RestoreResult<V,ResolvedArchive<V>>) {
    match io.planned(path) {
        (a,Err(e))=>(a,Err(e)),
        (a,Ok((source,plan)))=>match a.parsed(file) {
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(receipts))=>match b.validated(&plan,&receipts) {
                (c,Err(e))=>(c,Err(e)),
                (c,Ok(rows))=>match c.resolved(&plan,&V::empty_extra(),rows) {
                    (d,Err(e))=>(d,Err(e)),
                    (d,Ok(inputs))=>(d,Ok(ResolvedArchive {
                        source,rows:*inputs.at("rows"@),dag:*plan.at("compiler_dag"@),
                        owners:*inputs.at("owners"@),fallbacks:*inputs.at("fallbacks"@),
                    })),
                }
            }
        }
    }
}

spec fn restore_read<V:OverlayOutput,I:ArchiveReader<V>>(io:I,args:Seq<I::Arg>)
    -> (I,RestoreResult<V,Option<V>>) {
    if args.len()!=3 {
        (io,Err(V::diagnostic("usage: restore-compiler-members PLAN RECEIPTS REQUEST"@)))
    } else {
        match io.decoded(&args[2]) {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(request))=>match archive_read(a,&args[0],&args[1]) {
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(plan))=>match b.snapshot(&plan.dag) {
                    (c,Err(e))=>(c,Err(e)),
                    (c,Ok(modules))=>c.applied(&plan,&modules,request),
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait ArchiveReader<V: OverlayOutput> {
    type Arg;
    type Request;
    fn read_request(&mut self, file: &Self::Arg) -> RestoreResult<V, Self::Request>;
    fn read_plan(&mut self, path: &Self::Arg) -> RestoreResult<V, (String, V)>;
    fn read_receipts(&mut self, file: &Self::Arg) -> RestoreResult<V, V>;
    fn check_rows(&mut self, plan: &V, receipts: &V) -> RestoreResult<V, V>;
    fn inputs(&mut self, plan: &V, order: &V, rows: V) -> RestoreResult<V, V>;
    fn take_field(value: &mut V, key: &str) -> V;
    fn modules(&mut self, dag: &V) -> RestoreResult<V, V>;
    fn apply(&mut self, plan: &ResolvedArchive<V>, modules: &V, req: Self::Request)
        -> RestoreResult<V, Option<V>>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==archive_read(*old(io),path,file),
))]
fn load_archive<V: OverlayOutput, I: ArchiveReader<V>>(
    io: &mut I, path: &I::Arg, file: &I::Arg,
) -> RestoreResult<V, ResolvedArchive<V>> {
    let (source, mut plan) = io.read_plan(path)?;
    let received = {
        let receipts = io.read_receipts(file)?;
        io.check_rows(&plan, &receipts)?
    };
    let mut inputs = io.inputs(&plan, &V::default_extra(), received)?;
    Ok(ResolvedArchive {
        source,
        rows: I::take_field(&mut inputs, "rows"),
        dag: I::take_field(&mut plan, "compiler_dag"),
        owners: I::take_field(&mut inputs, "owners"),
        fallbacks: I::take_field(&mut inputs, "fallbacks"),
    })
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==restore_read(*old(io),args@),
))]
fn restore_request<V: OverlayOutput, I: ArchiveReader<V>>(
    io: &mut I, args: &[I::Arg],
) -> RestoreResult<V, Option<V>> {
    if args.len() != 3 {
        return Err(V::problem("usage: restore-compiler-members PLAN RECEIPTS REQUEST"));
    }
    let req = io.read_request(&args[2])?;
    let plan = load_archive(io, &args[0], &args[1])?;
    let modules = io.modules(&plan.dag)?;
    io.apply(&plan, &modules, req)
}

// Compare the descriptor observed before the copy with the path observed
// after it. Preserve subsecond changes even when both lengths still match.
struct OutputStamp {
    device: u64,
    inode: u64,
    size: u64,
    mtime: i64,
    mtime_ns: i64,
    ctime: i64,
    ctime_ns: i64,
}

#[cfg_attr(verus_keep_ghost,verus_spec(same=>ensures same==(*left==*right)))]
fn same_output(left: &OutputStamp, right: &OutputStamp) -> bool {
    left.device == right.device && left.inode == right.inode && left.size == right.size
        && left.mtime == right.mtime && left.mtime_ns == right.mtime_ns
        && left.ctime == right.ctime && left.ctime_ns == right.ctime_ns
}

#[cfg(verus_keep_ghost)]
verus! {
trait SnapshotWrite<V:ReleaseRow>: Sized {
    type Mode;
    type Output;
    spec fn first(self) -> (Self,RestoreResult<V,(bool,OutputStamp,Self::Mode)>);
    spec fn has_parent(&self) -> bool;
    spec fn parent_created(self) -> (Self,RestoreResult<V,()>);
    spec fn reserved(self,size:u64) -> (Self,RestoreResult<V,()>);
    spec fn opened(self) -> (Self,RestoreResult<V,Self::Output>);
    spec fn transferred(self,out:Self::Output) -> (Self,RestoreResult<V,(Self::Output,u64)>);
    spec fn last(self) -> (Self,RestoreResult<V,(bool,OutputStamp)>);
    spec fn permitted(self,out:Self::Output,mode:Self::Mode) -> (Self,RestoreResult<V,()>);

    fn before(&mut self) -> (r:RestoreResult<V,(bool,OutputStamp,Self::Mode)>)
        ensures (*final(self),r)==old(self).first();
    fn parent(&self) -> (yes:bool) ensures yes==self.has_parent();
    fn mkdir(&mut self) -> (r:RestoreResult<V,()>) requires old(self).has_parent(),
        ensures (*final(self),r)==old(self).parent_created();
    fn space(&mut self,size:u64) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).reserved(size);
    fn create_new(&mut self) -> (r:RestoreResult<V,Self::Output>)
        ensures (*final(self),r)==old(self).opened();
    fn copy_to(&mut self,out:Self::Output) -> (r:RestoreResult<V,(Self::Output,u64)>)
        ensures (*final(self),r)==old(self).transferred(out);
    fn after(&mut self) -> (r:RestoreResult<V,(bool,OutputStamp)>)
        ensures (*final(self),r)==old(self).last();
    fn set_mode(&mut self,out:Self::Output,mode:Self::Mode) -> (r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).permitted(out,mode);
}

spec fn saved_output<V:ReleaseRow,W:SnapshotWrite<V>>(io:W) -> (W,RestoreResult<V,()>) {
    match io.first() {
        (a,Err(e))=>(a,Err(e)),
        (a,Ok((false,_,_)))=>(a,Err(V::diagnostic("invalid local compiler output"@))),
        (a,Ok((true,before,mode)))=>if !a.has_parent() {
            (a,Err(V::diagnostic("missing temporary directory"@)))
        } else {match a.parent_created() {
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(()))=>match b.reserved(before.size) {
                (c,Err(e))=>(c,Err(e)),
                (c,Ok(()))=>match c.opened() {
                    (d,Err(e))=>(d,Err(e)),
                    (d,Ok(file))=>match d.transferred(file) {
                        (f,Err(e))=>(f,Err(e)),
                        (f,Ok((dest,n)))=>match f.last() {
                            (g,Err(e))=>(g,Err(e)),
                            (g,Ok((regular,after)))=>if regular && before==after && n==before.size {
                                g.permitted(dest,mode)
                            } else {(g,Err(V::diagnostic("compiler output changed during snapshot"@)))}
                        }
                    }
                }
            }
        }}
    }
}

trait SnapshotPath<V:ReleaseRow>:LocalOutput<V> {
    type Writer:SnapshotWrite<V>;
    spec fn leaf(dir:&Self::Dir,name:Self::Part)->Result<Self::File,Self::OsError>;
    spec fn writer(&self,file:Self::File)->Self::Writer;
    fn open_leaf(dir:&Self::Dir,name:Self::Part)->(r:Result<Self::File,Self::OsError>)
        ensures r==Self::leaf(dir,name);
    fn writer_for(&self,file:Self::File)->(w:Self::Writer) ensures w==self.writer(file);
}

spec fn snapshot_path<V:ReleaseRow,L:SnapshotPath<V>>(path:&L) -> RestoreResult<V,bool> {
    match path.root() {
        Err(e)=>Err(L::raised(e)),
        Ok(root)=>match path.parents() {
            None=>Err(V::diagnostic("invalid output path"@)),
            Some(parts)=>match parent_path::<V,L>(root,L::remaining(&parts)) {
                Err(e)=>Err(e),
                Ok(None)=>Ok(false),
                Ok(Some(dir))=>match path.base() {
                    None=>Err(V::diagnostic("invalid output file"@)),
                    Some(name)=>match looked_up::<V,L,_>(L::leaf(&dir,name)) {
                        Err(e)=>Err(e),
                        Ok(None)=>Ok(false),
                        Ok(Some(file))=>match saved_output(path.writer(file)).1 {
                            Err(e)=>Err(e),Ok(())=>Ok(true)
                        }
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait SnapshotWrite<V: ReleaseRow> {
    type Mode;
    type Output;
    fn before(&mut self) -> RestoreResult<V, (bool, OutputStamp, Self::Mode)>;
    fn parent(&self) -> bool;
    fn mkdir(&mut self) -> RestoreResult<V, ()>;
    fn space(&mut self, size: u64) -> RestoreResult<V, ()>;
    fn create_new(&mut self) -> RestoreResult<V, Self::Output>;
    fn copy_to(&mut self, out: Self::Output) -> RestoreResult<V, (Self::Output, u64)>;
    fn after(&mut self) -> RestoreResult<V, (bool, OutputStamp)>;
    fn set_mode(&mut self, out: Self::Output, mode: Self::Mode) -> RestoreResult<V, ()>;
}

#[cfg(not(verus_keep_ghost))]
trait SnapshotPath<V: ReleaseRow>: LocalOutput<V> {
    type Writer: SnapshotWrite<V>;
    fn open_leaf(dir: &Self::Dir, name: Self::Part) -> Result<Self::File, Self::OsError>;
    fn writer_for(&self, file: Self::File) -> Self::Writer;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==saved_output(*old(io)),
))]
fn save_snapshot<V: ReleaseRow, W: SnapshotWrite<V>>(io: &mut W) -> RestoreResult<V, ()> {
    let (regular, before, mode) = io.before()?;
    if !regular {
        return Err(V::problem("invalid local compiler output"));
    }
    if !io.parent() {
        return Err(V::problem("missing temporary directory"));
    }
    io.mkdir()?;
    io.space(before.size)?;
    let target = io.create_new()?;
    let (target, copied) = io.copy_to(target)?;
    let (regular, after) = io.after()?;
    if !packable(regular, same_output(&before, &after), before.size, copied) {
        return Err(V::problem("compiler output changed during snapshot"));
    }
    io.set_mode(target, mode)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==snapshot_path(path)))]
fn snapshot_file<V: ReleaseRow, L: SnapshotPath<V>>(path: &L) -> RestoreResult<V, bool> {
    let root = match path.open_root() {
        Err(e) => return Err(L::raise(e)),
        Ok(dir) => dir,
    };
    let Some(parts) = path.parts() else { return Err(V::problem("invalid output path")) };
    let Some(dir) = open_parents::<V, L>(root, parts)? else { return Ok(false) };
    let Some(base) = path.basename() else { return Err(V::problem("invalid output file")) };
    let Some(file) = optional_local::<V, L, _>(L::open_leaf(&dir, base))? else {
        return Ok(false);
    };
    save_snapshot(&mut path.writer_for(file))?;
    Ok(true)
}

// A checkpoint includes only files copied to the private snapshot. The
// declared paths are visited in order even when optional files are absent.
#[cfg(verus_keep_ghost)]
verus! {
trait PackedValue:OverlayOutput {
    type Descriptions:TraceIndex;
    spec fn base_entry(build:&Self)->Self;
    spec fn plugin_entry(self)->Self;
    spec fn variants(self,extra:&Self)->Self;
    spec fn with_paths(self,files:Set<PathText>)->Self;
    spec fn index(manifest:&Materialized<Self>)->Map<PathText,Self>;
    fn pack_module<'a>(&'a self,name:&str)->(m:Option<&'a Self>) ensures m==self.item(name@);
    fn for_build(build:&Self)->(v:Self) ensures v==Self::base_entry(build);
    fn enable_plugin(&mut self) ensures *final(self)==(*old(self)).plugin_entry();
    fn set_variants(&mut self,extra:&Self) ensures *final(self)==(*old(self)).variants(extra);
    fn set_paths(&mut self,files:MemberNames)
        ensures *final(self)==(*old(self)).with_paths(files.deep_view());
    fn blank()->(m:Materialized<Self>) ensures Self::index(&m)==Map::empty();
    fn contains(m:&Materialized<Self>,name:&str)->(r:bool) ensures r==Self::index(m).contains_key(name@);
    fn add_entry(m:&mut Materialized<Self>,name:&str,entry:Self)
        ensures Self::index(final(m))==Self::index(old(m)).insert(name@,entry);
    fn descriptions()->(d:Self::Descriptions) ensures d.data()==Map::empty();
    fn describe(d:&mut Self::Descriptions,path:&str,t:TraceOutputs)
        ensures final(d).data()==old(d).data().insert(path.spec_bytes(),t);
    fn complete(name:&str,entry:&Self,files:&MemberNames,traces:&Self::Descriptions)->(yes:bool)
        ensures yes==member_outputs(name@,entry,files.deep_view(),traces.data());
}

trait PackIo<V:PackedValue>:Sized {
    spec fn created(self)->(Self,RestoreResult<V,()>);
    spec fn captured(self,path:PathText)->(Self,RestoreResult<V,bool>);
    spec fn decoded(self,path:PathText)->(Self,RestoreResult<V,Option<TraceOutputs>>);
    spec fn collected(self,name:PathText,entry:&V,conditional:bool,paths:&V)->(Self,RestoreResult<V,()>);
    spec fn verified(self)->(Self,RestoreResult<V,()>);
    fn create(&mut self)->(r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).created();
    fn capture(&mut self,path:&str)->(r:RestoreResult<V,bool>)
        ensures (*final(self),r)==old(self).captured(path@);
    fn trace(&mut self,path:&str)->(r:RestoreResult<V,Option<TraceOutputs>>)
        ensures (*final(self),r)==old(self).decoded(path@);
    fn collect(&mut self,name:&str,entry:&V,conditional:bool,paths:&V)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).collected(name@,entry,conditional,paths);
    fn finish(&mut self)->(r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).verified();
}

spec fn packing_row<V:PackedValue>(module:&V)->V {
    let base=V::base_entry(module.at("build"@));
    let entry=if module.at("plugin_input"@).shape()==JsonShape::Bool(true){base.plugin_entry()}else{base};
    let extra=module.at("extra_builds"@);
    match extra.list(){Some(v) if v.len()>0=>entry.variants(extra),_=>entry}
}

spec fn packed_files<V:PackedValue,I:PackIo<V>>(
    io:I,items:Seq<String>,files:Set<PathText>,traces:TraceMap,
)->(I,RestoreResult<V,(Set<PathText>,TraceMap)>) decreases items.len() {
    if items.len()==0 {(io,Ok((files,traces)))}
    else {
        let path=&items[0];
        match io.captured(path@) {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(false))=>packed_files(a,items.drop_first(),files,traces),
            (a,Ok(true))=>{
                let bytes=vstd::utf8::encode_utf8(path@);
                let (b,r)=if bytes.len()>=6 && bytes.skip(bytes.len()-6)==".trace".spec_bytes() {
                    a.decoded(path@)
                }else{(a,Ok(None))};
                match r {
                    Err(e)=>(b,Err(e)),
                    Ok(t)=>packed_files(b,items.drop_first(),files.insert(path@),
                        match t {Some(v)=>traces.insert(bytes,v),None=>traces}),
                }
            }
        }
    }
}

spec fn packed_member<'a,V:PackedValue+ArchiveRow<'a>,I:PackIo<V>>(
    io:I,name:&str,module:&V,host:PathText,
)->(I,RestoreResult<V,V>) {
    let entry=packing_row(module);
    match expected_files(name@,&archive_row(&entry),false,false,host) {
        Err(e)=>(io,Err(V::diagnostic(e@))),
        Ok(paths)=>match packed_files(io,V::plugin_order(paths),Set::empty(),Map::empty()) {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok((files,traces)))=>if !member_outputs(name@,&entry,files,traces) {
                (a,Err(V::diagnostic("incomplete compiler outputs for "@+name@)))
            }else{
                let row=entry.with_paths(files);
                let (b,r)=a.collected(name@,&row,true,row.at("paths"@));
                (b,match r {Err(e)=>Err(e),Ok(())=>Ok(row)})
            }
        }
    }
}

spec fn packed_rows<'a,V:PackedValue+ArchiveRow<'a>,I:PackIo<V>>(
    io:I,modules:&V,items:Seq<V>,rows:Map<PathText,V>,host:PathText,
)->(I,RestoreResult<V,Map<PathText,V>>) decreases items.len() {
    if items.len()==0 {
        if rows==Map::<PathText,V>::empty(){(io,Err(V::diagnostic("empty compiler archive"@)))}
        else {
            let (a,r)=io.verified();
            (a,match r {Err(e)=>Err(e),Ok(())=>Ok(rows)})
        }
    }else{match items[0].text(){
        None=>(io,Err(V::diagnostic("invalid unit member"@))),
        Some(name)=>if !crate::shard_plan::module_name(name.spec_bytes()) || rows.contains_key(name@) {
            (io,Err(V::diagnostic("invalid or repeated compiler module"@)))
        }else{match modules.item(name@){
            None=>(io,Err(V::diagnostic("missing compiler module"@))),
            Some(module)=>match packed_member(io,name,module,host){
                (a,Err(e))=>(a,Err(e)),
                (a,Ok(row))=>packed_rows(a,modules,items.drop_first(),rows.insert(name@,row),host),
            }
        }}
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait PackedValue: OverlayOutput {
    type Descriptions: TraceIndex;
    fn pack_module<'a>(&'a self, name: &str) -> Option<&'a Self>;
    fn for_build(build: &Self) -> Self;
    fn enable_plugin(&mut self);
    fn set_variants(&mut self, extra: &Self);
    fn set_paths(&mut self, files: MemberNames);
    fn blank() -> Materialized<Self>;
    fn contains(m: &Materialized<Self>, name: &str) -> bool;
    fn add_entry(m: &mut Materialized<Self>, name: &str, entry: Self);
    fn descriptions() -> Self::Descriptions;
    fn describe(d: &mut Self::Descriptions, path: &str, t: TraceOutputs);
    fn complete(name: &str, entry: &Self, files: &MemberNames, traces: &Self::Descriptions) -> bool;
}

#[cfg(not(verus_keep_ghost))]
trait PackIo<V: PackedValue> {
    fn create(&mut self) -> RestoreResult<V, ()>;
    fn capture(&mut self, path: &str) -> RestoreResult<V, bool>;
    fn trace(&mut self, path: &str) -> RestoreResult<V, Option<TraceOutputs>>;
    fn collect(&mut self, name: &str, entry: &V, conditional: bool, paths: &V) -> RestoreResult<V, ()>;
    fn finish(&mut self) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(entry=>ensures entry==packing_row(module)))]
fn pack_entry<V: PackedValue>(module: &V) -> V {
    let mut entry = V::for_build(module.get_field("build"));
    if matches!(module.get_field("plugin_input").json_shape(), JsonShape::Bool(true)) {
        entry.enable_plugin();
    }
    let extra = module.get_field("extra_builds");
    if let Some(items) = extra.array() {
        if !items.is_empty() {
            entry.set_variants(extra);
        }
    }
    entry
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    packed_files(*old(io),items@,Set::empty(),Map::empty())==
        (*final(io),match out {Err(e)=>Err(e),Ok((files,index))=>Ok((files.deep_view(),index.data()))}),
))]
fn capture_files<V: PackedValue, I: PackIo<V>>(
    io: &mut I, items: Vec<String>,
) -> RestoreResult<V, (MemberNames, V::Descriptions)> {
    let mut files = MemberNames::new();
    let mut traces = V::descriptions();
    let mut it = items.into_iter();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(files.deep_view()==Set::<PathText>::empty());
        assert(it.remaining()==items@);
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant packed_files(*old(io),items@,Set::empty(),Map::empty())
            ==packed_files(*io,it.remaining(),files.deep_view(),traces.data()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(path) = it.next() else { return Ok((files, traces)) };
        if io.capture(&path)? {
            let bytes = path.as_str().as_bytes();
            if bytes.len() >= 6 && equal_bytes(&bytes[bytes.len() - 6..], ".trace".as_bytes()) {
                if let Some(trace) = io.trace(&path)? {
                    V::describe(&mut traces, &path, trace);
                }
            }
            V::remember(&mut files, path);
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==packed_member(*old(io),name,module,host@),
))]
fn pack_member<'a, V: PackedValue + ArchiveRow<'a>, I: PackIo<V>>(
    io: &mut I, name: &str, module: &V, host: &str,
) -> RestoreResult<V, V> {
    let mut entry = pack_entry(module);
    let paths = match declared_inventory::<V::Inventory, V>(name, &member_fields(&entry), false, false, host) {
        Ok(paths) => paths,
        Err(e) => return Err(V::problem(e)),
    };
    let (files, traces) = capture_files(io, V::ordered_plugin(paths))?;
    if !V::complete(name, &entry, &files, &traces) {
        return Err(V::named_error("incomplete compiler outputs for ", name));
    }
    entry.set_paths(files);
    // Checkpoints verify ordinary outputs as well as variants.
    io.collect(name, &entry, true, entry.get_field("paths"))?;
    Ok(entry)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),match out {Err(e)=>Err(e),Ok(m)=>Ok(V::index(&m))})==
        match old(io).created() {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(()))=>packed_rows(a,modules,members@,Map::empty(),host@),
        },
))]
fn make_manifest<'a, V: PackedValue + ArchiveRow<'a>, I: PackIo<V>>(
    io: &mut I, modules: &V, members: &[V], host: &str,
) -> RestoreResult<V, Materialized<V>> {
    io.create()?;
    let mut manifest = V::blank();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(members@.skip(0)==members@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(), (i==0)==(V::index(&manifest)==Map::<PathText,V>::empty()),
            old(io).created().1 is Ok,
            packed_rows(old(io).created().0,modules,members@,Map::empty(),host@)
                ==packed_rows(*io,modules,members@.skip(i as int),V::index(&manifest),host@),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=members@.skip(i as int);
            assert(remaining[0]==members@[i as int]);
            assert(remaining.drop_first()==members@.skip(i as int+1));
        }
        let Some(name) = members[i].as_text() else { return Err(V::problem("invalid unit member")) };
        if !crate::shard_plan::valid_name(name) || V::contains(&manifest, name) {
            return Err(V::problem("invalid or repeated compiler module"));
        }
        let Some(module) = modules.pack_module(name) else {
            return Err(V::problem("missing compiler module"));
        };
        let entry = pack_member(io, name, module, host)?;
        V::add_entry(&mut manifest, name, entry);
        #[cfg(verus_keep_ghost)]
        proof! { assert(V::index(&manifest).contains_key(name@)); }
        i += 1;
    }
    if i == 0 {
        return Err(V::problem("empty compiler archive"));
    }
    io.finish()?;
    Ok(manifest)
}

// The byte counter is sampled after the manifest and after each module.
// Unit archives do not flush at these boundaries.
#[cfg(verus_keep_ghost)]
verus! {
trait ArchiveSink<V:OverlayPaths>:Sized {
    type File;
    type Sizes;
    type Encoder;
    spec fn encoded(manifest:&Materialized<V>)->RestoreResult<V,Vec<u8>>;
    spec fn header(self,name:PathText,mode:u32,bytes:Seq<u8>)->(Self,RestoreResult<V,()>);
    spec fn opened(self,name:PathText)->(Self,RestoreResult<V,(Self::File,u64,u32)>);
    spec fn appended(self,name:PathText,file:Self::File,len:u64,mode:u32)->(Self,RestoreResult<V,()>);
    spec fn flushed(self)->(Self,RestoreResult<V,()>);
    spec fn length(self)->(Self,RestoreResult<V,u64>);
    spec fn charged(s:Self::Sizes,name:PathText,bytes:u64)->Self::Sizes;
    spec fn counts(s:&Self::Sizes)->Map<PathText,u64>;
    spec fn closed(self)->RestoreResult<V,Self::Encoder>;
    spec fn ended(encoder:Self::Encoder)->RestoreResult<V,()>;

    fn encode(manifest:&Materialized<V>)->(r:RestoreResult<V,Vec<u8>>)
        ensures r==Self::encoded(manifest);
    fn manifest(&mut self,name:&str,mode:u32,bytes:&[u8])->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).header(name@,mode,bytes@);
    fn open(&mut self,name:&str)->(r:RestoreResult<V,(Self::File,u64,u32)>)
        ensures (*final(self),r)==old(self).opened(name@);
    fn append(&mut self,name:&str,file:Self::File,len:u64,mode:u32)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).appended(name@,file,len,mode);
    fn flush(&mut self)->(r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).flushed();
    fn bytes(&mut self)->(r:RestoreResult<V,u64>) ensures (*final(self),r)==old(self).length();
    fn charge(s:&mut Self::Sizes,name:&String,bytes:u64)
        ensures *final(s)==Self::charged(*old(s),name@,bytes),
            Self::counts(final(s))==Self::counts(old(s)).insert(name@,bytes);
    fn close(self)->(r:RestoreResult<V,Self::Encoder>) ensures r==self.closed();
    fn finish(encoder:Self::Encoder)->(r:RestoreResult<V,()>) ensures r==Self::ended(encoder);
}

spec fn emitted_files<V:OverlayPaths,W:ArchiveSink<V>>(io:W,items:Seq<V>)
    ->(W,RestoreResult<V,()>) decreases items.len() {
    if items.len()==0 {(io,Ok(()))}
    else {match items[0].text() {
        None=>(io,Err(V::diagnostic("invalid file name"@))),
        Some(name)=>match io.opened(name@){
            (a,Err(e))=>(a,Err(e)),
            (a,Ok((file,len,mode)))=>match a.appended(name@,file,len,mode&0o777u32) {
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(()))=>emitted_files(b,items.drop_first()),
            }
        }
    }}
}

spec fn measured_size<V:OverlayPaths,W:ArchiveSink<V>>(io:W)->(W,RestoreResult<V,u64>){
    match io.flushed() {(a,Err(e))=>(a,Err(e)),(a,Ok(()))=>a.length()}
}

spec fn emitted_rows<V:OverlayPaths,W:ArchiveSink<V>>(
    io:W,rows:ManifestRows<V>,sizes:Option<W::Sizes>,previous:u64,
)->(W,Option<W::Sizes>,RestoreResult<V,()>) decreases rows.len() {
    if rows.len()==0 {(io,sizes,Ok(()))}
    else {
        let (module,entry)=rows[0];
        match entry.at("paths"@).list() {
            None=>(io,sizes,Err(V::diagnostic("missing paths"@))),
            Some(paths)=>match emitted_files(io,paths@) {
                (a,Err(e))=>(a,sizes,Err(e)),
                (a,Ok(()))=>match sizes {
                    None=>emitted_rows(a,rows.drop_first(),None,previous),
                    Some(s)=>match measured_size(a) {
                        (b,Err(e))=>(b,sizes,Err(e)),
                        (b,Ok(n))=>if n<previous {
                            (b,sizes,Err(V::diagnostic("compiler archive shrank"@)))
                        }else {
                            let next=W::charged(s,module@,(n-previous) as u64);
                            emitted_rows(b,rows.drop_first(),Some(next),n)
                        }
                    }
                }
            }
        }
    }
}

spec fn emitted_body<V:OverlayPaths,W:ArchiveSink<V>>(
    io:W,manifest:&Materialized<V>,sizes:Option<W::Sizes>,
)->(W,Option<W::Sizes>,RestoreResult<V,()>) {
    match W::encoded(manifest) {
        Err(e)=>(io,sizes,Err(e)),
        Ok(data)=>if data.len()==0 || data.len()>134217728 {
            (io,sizes,Err(V::diagnostic("compiler manifest exceeds limit"@)))
        }else {match io.header("shard-members.json"@,0o644,data@) {
            (a,Err(e))=>(a,sizes,Err(e)),
            (a,Ok(()))=>{
                let (b,r)=if sizes is Some {measured_size(a)}else{(a,Ok(0u64))};
                match r {
                    Err(e)=>(b,sizes,Err(e)),
                    Ok(n)=>emitted_rows(b,V::members(manifest),sizes,n),
                }
            }
        }}
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait ArchiveSink<V: OverlayPaths> {
    type File;
    type Sizes;
    type Encoder;
    fn encode(manifest: &Materialized<V>) -> RestoreResult<V, Vec<u8>>;
    fn manifest(&mut self, name: &str, mode: u32, bytes: &[u8]) -> RestoreResult<V, ()>;
    fn open(&mut self, name: &str) -> RestoreResult<V, (Self::File, u64, u32)>;
    fn append(&mut self, name: &str, file: Self::File, len: u64, mode: u32) -> RestoreResult<V, ()>;
    fn flush(&mut self) -> RestoreResult<V, ()>;
    fn bytes(&mut self) -> RestoreResult<V, u64>;
    fn charge(s: &mut Self::Sizes, name: &String, bytes: u64);
    fn close(self) -> RestoreResult<V, Self::Encoder>;
    fn finish(encoder: Self::Encoder) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==emitted_files(*old(io),paths@),
))]
fn emit_files<V: OverlayPaths, W: ArchiveSink<V>>(
    io: &mut W, paths: &[V],
) -> RestoreResult<V, ()> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(paths@.skip(0)==paths@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=paths.len(),
            emitted_files(*old(io),paths@)==emitted_files(*io,paths@.skip(i as int)),
        decreases paths.len()-i,
    ))]
    while i < paths.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=paths@.skip(i as int);
            assert(left[0]==paths@[i as int]);
            assert(left.drop_first()==paths@.skip(i as int+1));
        }
        let Some(name) = paths[i].as_text() else { return Err(V::problem("invalid file name")) };
        let (file, len, mode) = io.open(name)?;
        io.append(name, file, len, mode & 0o777)?;
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==measured_size(*old(io)),
))]
fn measure_archive<V: OverlayPaths, W: ArchiveSink<V>>(io: &mut W) -> RestoreResult<V, u64> {
    io.flush()?;
    io.bytes()
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(sizes),out)==emitted_rows(*old(io),V::members(rows),*old(sizes),initial),
))]
fn emit_rows<V: OverlayPaths, W: ArchiveSink<V>>(
    io: &mut W, rows: &Materialized<V>, sizes: &mut Option<W::Sizes>, initial: u64,
) -> RestoreResult<V, ()> {
    let mut it = V::manifest_rows(rows);
    let mut previous = initial;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant emitted_rows(*old(io),V::members(rows),*old(sizes),initial)
            ==emitted_rows(*io,V::remaining(&it),*sizes,previous),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((module, entry)) = V::member(&mut it) else { return Ok(()) };
        let Some(paths) = entry.get_field("paths").array() else { return Err(V::problem("missing paths")) };
        emit_files(io, paths)?;
        if let Some(table) = sizes.as_mut() {
            let current = measure_archive(io)?;
            let Some(delta) = current.checked_sub(previous) else {
                return Err(V::problem("compiler archive shrank"));
            };
            W::charge(table, module, delta);
            previous = current;
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(sizes),out)==emitted_body(*old(io),rows,*old(sizes)),
))]
fn emit_body<V: OverlayPaths, W: ArchiveSink<V>>(
    io: &mut W, rows: &Materialized<V>, sizes: &mut Option<W::Sizes>,
) -> RestoreResult<V, ()> {
    let data = W::encode(rows)?;
    if !crate::compiler_receipts::manifest_allowed(true, true, data.len() as u64) {
        return Err(V::problem("compiler manifest exceeds limit"));
    }
    io.manifest("shard-members.json", 0o644, &data)?;
    let initial = if sizes.is_some() { measure_archive(io)? } else { 0 };
    emit_rows(io, rows, sizes, initial)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures ({
    let (next,after,r)=emitted_body(io,rows,*old(sizes));
    &&& *final(sizes)==after
    &&& out==match r {Err(e)=>Err(e),Ok(())=>match next.closed() {Err(e)=>Err(e),Ok(z)=>W::ended(z)}}
})))]
fn emit_archive<V: OverlayPaths, W: ArchiveSink<V>>(
    io: W, rows: &Materialized<V>, sizes: &mut Option<W::Sizes>,
) -> RestoreResult<V, ()> {
    let mut writer = io;
    emit_body(&mut writer, rows, sizes)?;
    W::finish(writer.close()?)
}

#[cfg(verus_keep_ghost)]
verus! {
trait UnitRoute<V:OverlayOutput>:ArchiveReader<V> {
    type Dest;
    spec fn authorized(self)->(Self,RestoreResult<V,()>);
    spec fn absolute_path(self,arg:&Self::Arg)->(Self,RestoreResult<V,Self::Dest>);
    spec fn key_text(arg:&Self::Arg)->Option<&str>;
    spec fn pending_row(self,plan:&V,receipts:&V,key:&str)->(Self,RestoreResult<V,V>);
    spec fn packed(self,source:PathText,plan:&V,modules:&V,row:V,key:&str,dest:Option<Self::Dest>)
        ->(Self,RestoreResult<V,V>);
    fn worker(&mut self)->(r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).authorized();
    fn absolute(&mut self,arg:&Self::Arg)->(r:RestoreResult<V,Self::Dest>)
        ensures (*final(self),r)==old(self).absolute_path(arg);
    fn key(arg:&Self::Arg)->(r:Option<&str>) ensures r==Self::key_text(arg);
    fn pending(&mut self,plan:&V,receipts:&V,key:&str)->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).pending_row(plan,receipts,key);
    fn pack(&mut self,source:&str,plan:&V,modules:&V,row:V,key:&str,dest:Option<Self::Dest>)
        ->(r:RestoreResult<V,V>) ensures (*final(self),r)==old(self).packed(source@,plan,modules,row,key,dest);
}

spec fn unit_route<V:OverlayOutput,I:UnitRoute<V>>(io:I,args:Seq<I::Arg>,publish:bool)
    ->(I,RestoreResult<V,V>){
    if args.len()!=(if publish {3nat} else {4nat}) {
        (io,Err(V::diagnostic("expected pack-compiler-unit PLAN RECEIPTS UNIT DESTINATION or publish-compiler-unit PLAN RECEIPTS UNIT"@)))
    }else{
        let gate=if publish {
            let (a,r)=io.authorized();
            (a,match r {Err(e)=>Err(e),Ok(())=>Ok(None)})
        }else{
            let (a,r)=io.absolute_path(&args[3]);
            (a,match r {Err(e)=>Err(e),Ok(p)=>Ok(Some(p))})
        };
        match gate {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(dest))=>match a.planned(&args[0]) {
                (b,Err(e))=>(b,Err(e)),
                (b,Ok((source,plan)))=>match I::key_text(&args[2]) {
                    None=>(b,Err(V::diagnostic("invalid compiler unit"@))),
                    Some(key)=>match b.parsed(&args[1]) {
                        (c,Err(e))=>(c,Err(e)),
                        (c,Ok(raw))=>match c.pending_row(&plan,&raw,key) {
                            (d,Err(e))=>(d,Err(e)),
                            (d,Ok(row))=>match d.snapshot(plan.at("compiler_dag"@)) {
                                (f,Err(e))=>(f,Err(e)),
                                (f,Ok(modules))=>f.packed(source@,&plan,&modules,row,key,dest),
                            }
                        }
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait UnitRoute<V: OverlayOutput>: ArchiveReader<V> {
    type Dest;
    fn worker(&mut self) -> RestoreResult<V, ()>;
    fn absolute(&mut self, arg: &Self::Arg) -> RestoreResult<V, Self::Dest>;
    fn key(arg: &Self::Arg) -> Option<&str>;
    fn pending(&mut self, plan: &V, receipts: &V, key: &str) -> RestoreResult<V, V>;
    fn pack(&mut self, source: &str, plan: &V, modules: &V, row: V, key: &str, dest: Option<Self::Dest>)
        -> RestoreResult<V, V>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==unit_route(*old(io),args@,publish),
))]
fn route_unit<V: OverlayOutput, I: UnitRoute<V>>(
    io: &mut I, args: &[I::Arg], publish: bool,
) -> RestoreResult<V, V> {
    let dest = if publish && args.len() == 3 {
        io.worker()?;
        None
    } else if !publish && args.len() == 4 {
        Some(io.absolute(&args[3])?)
    } else {
        return Err(V::problem("expected pack-compiler-unit PLAN RECEIPTS UNIT DESTINATION or publish-compiler-unit PLAN RECEIPTS UNIT"));
    };
    let (source, plan) = io.read_plan(&args[0])?;
    let Some(key) = I::key(&args[2]) else { return Err(V::problem("invalid compiler unit")) };
    let row = {
        let receipts = io.read_receipts(&args[1])?;
        io.pending(&plan, &receipts, key)?
    };
    let modules = io.modules(plan.get_field("compiler_dag"))?;
    io.pack(&source, &plan, &modules, row, key, dest)
}

// Saving is shared by the CLI and the assigned worker. The worker owns
// the once-only hook. A refusal must precede both publication paths.
#[cfg(verus_keep_ghost)]
verus! {
trait UnitStore<V:OverlayPaths,F>:Sized {
    type Path;
    type Scratch;
    spec fn occupied(self,dest:&Self::Path)->(Self,RestoreResult<V,bool>);
    spec fn lake_directory(self)->(Self,RestoreResult<V,bool>);
    spec fn directory(path:&Self::Path)->Option<Self::Path>;
    spec fn default_directory(self)->(Self,RestoreResult<V,Self::Path>);
    spec fn created(self,parent:&Self::Path)->(Self,RestoreResult<V,Self::Scratch>);
    spec fn build(self)->(Self,RestoreResult<V,Self::Path>);
    spec fn packed(self,root:&Self::Path,temp:&Self::Scratch,modules:&V,members:&[V])
        ->(Self,RestoreResult<V,Materialized<V>>);
    spec fn written(self,temp:&Self::Scratch,rows:&Materialized<V>,key:PathText)
        ->(Self,RestoreResult<V,Self::Path>);
    spec fn hashed(self,file:&Self::Path)->(Self,RestoreResult<V,(u64,String)>);
    spec fn described(row:V,bytes:u64,digest:PathText,version:&V)->V;
    spec fn checked(self,source:PathText)->(Self,RestoreResult<V,()>);
    spec fn approved(self,hook:F,root:&Self::Path,temp:&Self::Scratch,rows:&Materialized<V>)
        ->(Self,RestoreResult<V,()>);
    spec fn linked(self,file:&Self::Path,dest:&Self::Path)->(Self,RestoreResult<V,()>);
    spec fn saved(self,kind:PathText,id:PathText,digest:PathText,bytes:u64,file:&Self::Path)
        ->(Self,RestoreResult<V,()>);
    spec fn at_version(row:V,version:PathText)->V;

    fn exists(&mut self,dest:&Self::Path)->(r:RestoreResult<V,bool>)
        ensures (*final(self),r)==old(self).occupied(dest);
    fn lake(&mut self)->(r:RestoreResult<V,bool>) ensures (*final(self),r)==old(self).lake_directory();
    fn parent(path:&Self::Path)->(p:Option<Self::Path>) ensures p==Self::directory(path);
    fn default_parent(&mut self)->(r:RestoreResult<V,Self::Path>)
        ensures (*final(self),r)==old(self).default_directory();
    fn scratch(&mut self,parent:&Self::Path)->(r:RestoreResult<V,Self::Scratch>)
        ensures (*final(self),r)==old(self).created(parent);
    fn root(&mut self)->(r:RestoreResult<V,Self::Path>) ensures (*final(self),r)==old(self).build();
    fn manifest(&mut self,root:&Self::Path,temp:&Self::Scratch,modules:&V,members:&[V])
        ->(r:RestoreResult<V,Materialized<V>>) ensures (*final(self),r)==old(self).packed(root,temp,modules,members);
    fn archive(&mut self,temp:&Self::Scratch,rows:&Materialized<V>,key:&str)
        ->(r:RestoreResult<V,Self::Path>) ensures (*final(self),r)==old(self).written(temp,rows,key@);
    fn hash(&mut self,file:&Self::Path)->(r:RestoreResult<V,(u64,String)>)
        ensures (*final(self),r)==old(self).hashed(file);
    fn describe(row:&mut V,bytes:u64,digest:String,version:&V)
        ensures *final(row)==Self::described(*old(row),bytes,digest@,version),
            final(row).at("cache_id"@)==old(row).at("cache_id"@),
            final(row).at("sha256"@).text() is Some,
            final(row).at("sha256"@).text().unwrap()@==digest@,
            *final(row).at("version"@)==*version;
    fn checkout(&mut self,source:&str)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).checked(source@);
    fn before(&mut self,hook:F,root:&Self::Path,temp:&Self::Scratch,rows:&Materialized<V>)
        ->(r:RestoreResult<V,()>) ensures (*final(self),r)==old(self).approved(hook,root,temp,rows);
    fn link(&mut self,file:&Self::Path,dest:&Self::Path)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).linked(file,dest);
    fn checksum(row:&V)->(r:RestoreResult<V,&str>)
        ensures r==match row.at("sha256"@).text() {
            Some(v)=>Ok(v),None=>Err(V::diagnostic("invalid sha256"@))
        };
    fn put(&mut self,kind:&str,id:&str,digest:&str,bytes:u64,file:&Self::Path)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).saved(kind@,id@,digest@,bytes,file);
    fn version(row:&mut V,value:&str) ensures *final(row)==Self::at_version(*old(row),value@),
        final(row).at("version"@).text() is Some,
        final(row).at("version"@).text().unwrap()@==value@;
}

spec fn unit_location<V:OverlayPaths,F,I:UnitStore<V,F>>(io:I,dest:&Option<I::Path>)
    ->(I,RestoreResult<V,I::Path>) {
    let first=match dest {None=>(io,Ok(false)),Some(path)=>io.occupied(path)};
    match first {
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(true))=>(a,Err(V::diagnostic("occupied destination or invalid Lake directory"@))),
        (a,Ok(false))=>match a.lake_directory(){
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(false))=>(b,Err(V::diagnostic("occupied destination or invalid Lake directory"@))),
            (b,Ok(true))=>match dest {
                None=>b.default_directory(),
                Some(path)=>(b,match I::directory(path) {
                    None=>Err(V::diagnostic("missing archive parent"@)),Some(p)=>Ok(p),
                }),
            }
        }
    }
}

spec fn published_unit<V:OverlayPaths,F,I:UnitStore<V,F>>(
    io:I,row:V,key:PathText,dest:&Option<I::Path>,file:&I::Path,bytes:u64,digest:PathText,
)->(I,RestoreResult<V,V>){
    match dest {
        Some(path)=>{
            let (a,r)=io.linked(file,path);
            (a,match r {Err(e)=>Err(e),Ok(())=>Ok(row)})
        },
        None=>{
            let id=match row.at("cache_id"@).text(){None=>key,Some(s)=>s@};
            let (a,r)=io.saved("unit"@,id,digest,bytes,file);
            (a,match r {Err(e)=>Err(e),Ok(())=>Ok(I::at_version(row,"actions-cache"@))})
        }
    }
}

spec fn unit_written<V:OverlayPaths,F,I:UnitStore<V,F>>(
    io:I,source:PathText,plan:&V,root:&I::Path,temp:&I::Scratch,manifest:&Materialized<V>,
    row:V,key:PathText,dest:&Option<I::Path>,hook:F,
)->(I,RestoreResult<V,V>){
    match io.written(temp,manifest,key){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(file))=>match a.hashed(&file) {
            (b,Err(e))=>(b,Err(e)),
            (b,Ok((bytes,digest)))=>match b.checked(source) {
                (c,Err(e))=>(c,Err(e)),
                (c,Ok(()))=>match c.approved(hook,root,temp,manifest) {
                    (d,Err(e))=>(d,Err(e)),
                    (d,Ok(()))=>published_unit(d,I::described(row,bytes,digest@,plan.at("version"@)),
                        key,dest,&file,bytes,digest@),
                }
            }
        }
    }
}

spec fn saved_unit<V:OverlayPaths,F,I:UnitStore<V,F>>(
    io:I,source:PathText,plan:&V,modules:&V,row:V,key:PathText,dest:&Option<I::Path>,hook:F,
)->(I,RestoreResult<V,V>){
    match unit_location(io,dest) {
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(parent))=>match a.created(&parent){
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(temp))=>match b.build() {
                (c,Err(e))=>(c,Err(e)),
                (c,Ok(root))=>match row.at("members"@).list(){
                    None=>(c,Err(V::diagnostic("missing unit members"@))),
                    Some(members)=>match c.packed(&root,&temp,modules,members) {
                        (d,Err(e))=>(d,Err(e)),
                        (d,Ok(rows))=>unit_written(d,source,plan,&root,&temp,&rows,row,key,dest,hook),
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait UnitStore<V: OverlayPaths, F> {
    type Path;
    type Scratch;
    fn exists(&mut self, dest: &Self::Path) -> RestoreResult<V, bool>;
    fn lake(&mut self) -> RestoreResult<V, bool>;
    fn parent(path: &Self::Path) -> Option<Self::Path>;
    fn default_parent(&mut self) -> RestoreResult<V, Self::Path>;
    fn scratch(&mut self, parent: &Self::Path) -> RestoreResult<V, Self::Scratch>;
    fn root(&mut self) -> RestoreResult<V, Self::Path>;
    fn manifest(&mut self, root: &Self::Path, temp: &Self::Scratch, modules: &V, members: &[V])
        -> RestoreResult<V, Materialized<V>>;
    fn archive(&mut self, temp: &Self::Scratch, rows: &Materialized<V>, key: &str)
        -> RestoreResult<V, Self::Path>;
    fn hash(&mut self, file: &Self::Path) -> RestoreResult<V, (u64, String)>;
    fn describe(row: &mut V, bytes: u64, digest: String, version: &V);
    fn checkout(&mut self, source: &str) -> RestoreResult<V, ()>;
    fn before(&mut self, hook: F, root: &Self::Path, temp: &Self::Scratch, rows: &Materialized<V>)
        -> RestoreResult<V, ()>;
    fn link(&mut self, file: &Self::Path, dest: &Self::Path) -> RestoreResult<V, ()>;
    fn checksum(row: &V) -> RestoreResult<V, &str>;
    fn put(&mut self, kind: &str, id: &str, digest: &str, bytes: u64, file: &Self::Path)
        -> RestoreResult<V, ()>;
    fn version(row: &mut V, value: &str);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==unit_location(*old(io),dest),
))]
fn unit_parent<V: OverlayPaths, F, I: UnitStore<V, F>>(
    io: &mut I, dest: &Option<I::Path>,
) -> RestoreResult<V, I::Path> {
    let occupied = match dest {
        Some(path) => io.exists(path)?,
        None => false,
    };
    if occupied || !io.lake()? {
        return Err(V::problem("occupied destination or invalid Lake directory"));
    }
    match dest {
        None => io.default_parent(),
        Some(path) => match I::parent(path) {
            None => Err(V::problem("missing archive parent")),
            Some(parent) => Ok(parent),
        },
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==unit_written(*old(io),source@,plan,root,temp,manifest,row,key@,dest,hook),
))]
fn write_unit<V: OverlayPaths, F, I: UnitStore<V, F>>(
    io: &mut I, source: &str, plan: &V, root: &I::Path, temp: &I::Scratch, manifest: &Materialized<V>,
    row: V, key: &str, dest: &Option<I::Path>, hook: F,
) -> RestoreResult<V, V> {
    let file = io.archive(temp, manifest, key)?;
    let (bytes, digest) = io.hash(&file)?;
    let mut result = row;
    I::describe(&mut result, bytes, digest, plan.get_field("version"));
    io.checkout(source)?;
    io.before(hook, root, temp, manifest)?;
    if let Some(path) = dest {
        io.link(&file, path)?;
    } else {
        let id = result.get_field("cache_id").as_text().unwrap_or(key);
        io.put("unit", id, I::checksum(&result)?, bytes, &file)?;
        I::version(&mut result, "actions-cache");
    }
    Ok(result)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==saved_unit(*old(io),source@,plan,modules,row,key@,&dest,hook),
))]
fn store_unit<V: OverlayPaths, F, I: UnitStore<V, F>>(
    io: &mut I, source: &str, plan: &V, modules: &V, row: V, key: &str, dest: Option<I::Path>, hook: F,
) -> RestoreResult<V, V> {
    let parent = unit_parent(io, &dest)?;
    let temp = io.scratch(&parent)?;
    let root = io.root()?;
    let Some(members) = row.get_field("members").array() else {
        return Err(V::problem("missing unit members"));
    };
    let manifest = io.manifest(&root, &temp, modules, members)?;
    write_unit(io, source, plan, &root, &temp, &manifest, row, key, &dest, hook)
}

// A member restore may have no receipt. JSON null is still a receipt.
#[cfg(verus_keep_ghost)]
verus! {
trait ArchiveConsole<V,E> {
    spec fn lines(&self) -> Seq<Result<V,E>>;
    fn stdout(&mut self, value:V)
        ensures final(self).lines()==old(self).lines().push(Ok(value));
    fn stderr(&mut self, error:E)
        ensures final(self).lines()==old(self).lines().push(Err(error));
}
}

#[cfg(not(verus_keep_ghost))]
trait ArchiveConsole<V, E> {
    fn stdout(&mut self, value: V);
    fn stderr(&mut self, error: E);
}

#[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
    code==if result.is_ok() { 0u8 } else { 1u8 },
    final(io).lines()==old(io).lines().push(result),
))]
fn archive_line<V, E, C: ArchiveConsole<V, E>>(io: &mut C, result: Result<V, E>) -> u8 {
    match result {
        Ok(value) => {
            io.stdout(value);
            0
        }
        Err(error) => {
            io.stderr(error);
            1
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
    match result {
        Ok(Some(v)) => code==0 && final(io).lines()==old(io).lines().push(Ok(v)),
        Ok(None) => code==4 && final(io).lines()==old(io).lines(),
        Err(e) => code==1 && final(io).lines()==old(io).lines().push(Err(e)),
    },
))]
fn restore_line<V, E, C: ArchiveConsole<V, E>>(io: &mut C, result: Result<Option<V>, E>) -> u8 {
    let line = match result {
        Ok(Some(value)) => Ok(value),
        Ok(None) => return 4,
        Err(error) => Err(error),
    };
    archive_line(io, line)
}

// The transfer can return a miss. A changed checkout takes precedence over
// that miss, and the receipt must follow the exclusive hard link.
#[cfg(verus_keep_ghost)]
verus! {
trait ArchiveFetch<V:ReleaseRow>:Sized {
    type Arg;
    type Path;
    type Parent: ?Sized;
    type Temp;
    spec fn resolved(self,path:&Self::Arg,receipts:&Self::Arg)->(Self,RestoreResult<V,ResolvedArchive<V>>);
    spec fn text(arg:&Self::Arg)->Option<&str>;
    spec fn absolute(self,path:&Self::Arg)->(Self,RestoreResult<V,Self::Path>);
    spec fn present(self,path:&Self::Path)->(Self,RestoreResult<V,bool>);
    spec fn directory(path:&Self::Path)->Option<&Self::Parent>;
    spec fn created(self,parent:&Self::Parent)->(Self,RestoreResult<V,Self::Temp>);
    spec fn transferred(self,row:&V,temp:&Self::Temp)
        ->(Self,RestoreResult<V,Option<(&'static str,Self::Path)>>);
    spec fn checked(self,source:PathText)->(Self,RestoreResult<V,()>);
    spec fn linked(self,payload:Self::Path,dest:Self::Path)->(Self,RestoreResult<V,()>);
    spec fn printed(self,transport:PathText,digest:&V,size:&V)->Self;

    fn resolve(&mut self,path:&Self::Arg,receipts:&Self::Arg)->(r:RestoreResult<V,ResolvedArchive<V>>)
        ensures (*final(self),r)==old(self).resolved(path,receipts);
    fn owner(arg:&Self::Arg)->(s:Option<&str>) ensures s==Self::text(arg);
    fn row<'a>(rows:&'a V,key:&str)->(r:Option<&'a V>) ensures r==rows.item(key@);
    fn destination(&mut self,path:&Self::Arg)->(r:RestoreResult<V,Self::Path>)
        ensures (*final(self),r)==old(self).absolute(path);
    fn exists(&mut self,path:&Self::Path)->(r:RestoreResult<V,bool>)
        ensures (*final(self),r)==old(self).present(path);
    fn parent(path:&Self::Path)->(dir:Option<&Self::Parent>) ensures dir==Self::directory(path);
    fn scratch(&mut self,parent:&Self::Parent)->(r:RestoreResult<V,Self::Temp>)
        ensures (*final(self),r)==old(self).created(parent);
    fn transfer(&mut self,row:&V,temp:&Self::Temp)->(r:RestoreResult<V,Option<(&'static str,Self::Path)>>)
        ensures (*final(self),r)==old(self).transferred(row,temp);
    fn checkout(&mut self,source:&str)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).checked(source@);
    fn link(&mut self,payload:Self::Path,dest:Self::Path)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).linked(payload,dest);
    fn receipt(&mut self,transport:&str,digest:&V,size:&V)
        ensures *final(self)==old(self).printed(transport@,digest,size);
}

spec fn fetched_file<V:ReleaseRow,I:ArchiveFetch<V>>(
    io:I,row:&V,source:PathText,dest:I::Path,temp:&I::Temp,
)->(I,RestoreResult<V,u8>) {
    match io.transferred(row,temp) {
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(archive))=>match a.checked(source) {
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(()))=>match archive {
                None=>(b,Ok(4u8)),
                Some((transport,file))=>match b.linked(file,dest) {
                    (c,Err(e))=>(c,Err(e)),
                    (c,Ok(()))=>(c.printed(transport@,row.at("sha256"@),row.at("bytes"@)),Ok(0u8)),
                }
            }
        }
    }
}

spec fn fetch_target<V:ReleaseRow,I:ArchiveFetch<V>>(
    io:I,row:&V,source:PathText,path:&I::Arg,
)->(I,RestoreResult<V,u8>) {
    match io.absolute(path) {
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(dest))=>match a.present(&dest) {
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(true))=>(b,Err(V::diagnostic("compiler archive destination exists"@))),
            (b,Ok(false))=>match I::directory(&dest) {
                None=>(b,Err(V::diagnostic("missing compiler archive directory"@))),
                Some(parent)=>match b.created(parent) {
                    (c,Err(e))=>(c,Err(e)),
                    (c,Ok(temp))=>fetched_file(c,row,source,dest,&temp),
                }
            }
        }
    }
}

spec fn fetch_request<V:ReleaseRow,I:ArchiveFetch<V>>(
    io:I,args:Seq<I::Arg>,
)->(I,RestoreResult<V,u8>) {
    if args.len()!=4 {
        (io,Err(V::diagnostic("usage: fetch-compiler-archive PLAN RECEIPTS OWNER DESTINATION"@)))
    } else {
        match io.resolved(&args[0],&args[1]) {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(plan))=>match I::text(&args[2]) {
                None=>(a,Err(V::diagnostic("invalid archive owner"@))),
                Some(key)=>match plan.rows.item(key@) {
                    None=>(a,Err(V::diagnostic("unknown archive owner"@))),
                    Some(row)=>fetch_target(a,row,plan.source@,&args[3]),
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait ArchiveFetch<V: ReleaseRow> {
    type Arg;
    type Path;
    type Parent: ?Sized;
    type Temp;
    fn resolve(&mut self, path: &Self::Arg, receipts: &Self::Arg) -> RestoreResult<V, ResolvedArchive<V>>;
    fn owner(arg: &Self::Arg) -> Option<&str>;
    fn row<'a>(rows: &'a V, key: &str) -> Option<&'a V>;
    fn destination(&mut self, path: &Self::Arg) -> RestoreResult<V, Self::Path>;
    fn exists(&mut self, path: &Self::Path) -> RestoreResult<V, bool>;
    fn parent(path: &Self::Path) -> Option<&Self::Parent>;
    fn scratch(&mut self, parent: &Self::Parent) -> RestoreResult<V, Self::Temp>;
    fn transfer(&mut self, row: &V, temp: &Self::Temp) -> RestoreResult<V, Option<(&'static str, Self::Path)>>;
    fn checkout(&mut self, source: &str) -> RestoreResult<V, ()>;
    fn link(&mut self, payload: Self::Path, dest: Self::Path) -> RestoreResult<V, ()>;
    fn receipt(&mut self, transport: &str, digest: &V, size: &V);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==fetch_request(*old(io),args@),
    out matches Ok(code) ==> code==0 || code==4,
))]
fn fetch_archive<V: ReleaseRow, I: ArchiveFetch<V>>(
    io: &mut I, args: &[I::Arg],
) -> RestoreResult<V, u8> {
    if args.len() != 4 {
        return Err(V::problem("usage: fetch-compiler-archive PLAN RECEIPTS OWNER DESTINATION"));
    }
    let plan = io.resolve(&args[0], &args[1])?;
    let Some(key) = I::owner(&args[2]) else { return Err(V::problem("invalid archive owner")) };
    let Some(row) = I::row(&plan.rows, key) else { return Err(V::problem("unknown archive owner")) };
    let dest = io.destination(&args[3])?;
    if io.exists(&dest)? {
        return Err(V::problem("compiler archive destination exists"));
    }
    let Some(parent) = I::parent(&dest) else { return Err(V::problem("missing compiler archive directory")) };
    let temp = io.scratch(parent)?;
    let result = io.transfer(row, &temp)?;
    io.checkout(&plan.source)?;
    let Some((transport, payload)) = result else { return Ok(4) };
    io.link(payload, dest)?;
    io.receipt(transport, row.get_field("sha256"), row.get_field("bytes"));
    Ok(0)
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
    match result {
        Ok(c) => code==c && final(io).lines()==old(io).lines(),
        Err(e) => code==failure && final(io).lines()==old(io).lines().push(Err(e)),
    },
))]
fn fetch_status<V, E, T, C: ArchiveConsole<V, E>>(
    io: &mut C, result: Result<T, E>, failure: T,
) -> T {
    match result {
        Ok(code) => code,
        Err(error) => {
            io.stderr(error);
            failure
        }
    }
}

// A plan is checked before either the inventory or the checkout is trusted.
// Keep raw file and JSON errors distinct from invalid plan fields.
#[cfg(verus_keep_ghost)]
verus! {
trait UnitPlanIo<V:ReleaseRow>:Sized {
    type Path:?Sized;
    spec fn raw(self,path:&Self::Path)->(Self,RestoreResult<V,Vec<u8>>);
    spec fn decoded(self,bytes:Seq<u8>)->(Self,RestoreResult<V,V>);
    spec fn pinned(self,source:PathText)->(Self,RestoreResult<V,()>);
    spec fn inventory(self,kind:PathText)->(Self,RestoreResult<V,V>);
    fn read(&mut self,path:&Self::Path)->(r:RestoreResult<V,Vec<u8>>)
        ensures (*final(self),r)==old(self).raw(path);
    fn decode(&mut self,bytes:&[u8])->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).decoded(bytes@);
    fn check_source(&mut self,source:&str)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).pinned(source@);
    fn list(&mut self,kind:&str)->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).inventory(kind@);
}

spec fn plan_identity<V:ReleaseRow>(plan:&V,source:&str)->bool {
    let id=source.spec_bytes();
    &&& id.len()==40
    &&& forall|i:int| 0<=i<40 ==> (48<=(#[trigger] id[i])<=57 || 97<=id[i]<=102)
    &&& plan.at("kind"@).as_name() matches Some(k) && k@=="compiler"@
    &&& plan.at("schema"@).as_name() matches Some(s) && s@=="lean-module-shards-v1"@
    &&& plan.at("version"@).as_name() matches Some(v) && v@=="lean-modules-"@+source@
}

spec fn checked_plan_input<V:ReleaseRow,I:UnitPlanIo<V>>(io:I,path:&I::Path)
    ->(I,RestoreResult<V,(PathText,V)>){
    match io.raw(path) {
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(bytes))=>match a.decoded(bytes@) {
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(plan))=>match plan.at("source"@).as_name() {
                None=>(b,Err(V::diagnostic("invalid source"@))),
                Some(source)=>if !plan_identity(&plan,source) {
                    (b,Err(V::diagnostic("invalid compiler receipt plan"@)))
                }else{match b.pinned(source@) {
                    (c,Err(e))=>(c,Err(e)),
                    (c,Ok(()))=>(c,Ok((source@,plan))),
                }}
            }
        }
    }
}

spec fn compiler_count<V:ManifestValue>(plan:&V)->RestoreResult<V,usize>{
    let units=plan.at("compiler_dag"@).at("units"@);
    match units.shape() {
        JsonShape::Collection(n) if units.object()=>Ok(n),
        _=>Err(V::diagnostic("missing compiler units"@)),
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait UnitPlanIo<V: ReleaseRow> {
    type Path: ?Sized;
    fn read(&mut self, path: &Self::Path) -> RestoreResult<V, Vec<u8>>;
    fn decode(&mut self, bytes: &[u8]) -> RestoreResult<V, V>;
    fn check_source(&mut self, source: &str) -> RestoreResult<V, ()>;
    fn list(&mut self, kind: &str) -> RestoreResult<V, V>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    checked_plan_input(*old(io),path)==(*final(io),match out {
        Err(e)=>Err(e), Ok((source,plan))=>Ok((source@,plan)),
    }),
))]
fn read_receipt_plan<V: ReleaseRow, I: UnitPlanIo<V>>(
    io: &mut I, path: &I::Path,
) -> RestoreResult<V, (String, V)> {
    let plan = {
        let bytes = io.read(path)?;
        io.decode(&bytes)?
    };
    let Some(source) = plan.text_field("source") else { return Err(V::problem("invalid source")) };
    if !crate::publication_policy::commit_id(source.as_bytes())
        || !matches!(plan.text_field("kind"), Some(k) if k == "compiler")
        || !matches!(plan.text_field("schema"), Some(s) if s == "lean-module-shards-v1")
    {
        return Err(V::problem("invalid compiler receipt plan"));
    }
    let mut version = "lean-modules-".to_string();
    version.push_str(source);
    if !matches!(plan.text_field("version"), Some(v) if v == version.as_str()) {
        return Err(V::problem("invalid compiler receipt plan"));
    }
    io.check_source(source)?;
    Ok((source.to_string(), plan))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==compiler_count(plan)))]
fn compiler_unit_count<V: ManifestValue>(plan: &V) -> RestoreResult<V, usize> {
    let units = plan.get_field("compiler_dag").get_field("units");
    if units.is_map() {
        if let JsonShape::Collection(n) = units.json_shape() {
            return Ok(n);
        }
    }
    Err(V::problem("missing compiler units"))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==match compiler_count(plan) {
        Err(e)=>(*old(io),Err(e)),
        Ok(0)=>(*old(io),Ok(V::empty_extra())),
        Ok(_)=>old(io).inventory("unit"@),
    },
))]
fn read_unit_entries<V: ManifestValue, I: UnitPlanIo<V>>(
    io: &mut I, plan: &V,
) -> RestoreResult<V, V> {
    if compiler_unit_count(plan)? == 0 {
        return Ok(V::default_extra());
    }
    io.list("unit")
}

// A catalog has at least eight bytes after the first "-part-". Once
// fewer than fourteen bytes remain, no later marker can exclude the tag.
#[cfg(verus_keep_ghost)]
verus! {
spec fn ordinary_part(s:Seq<u8>)->bool decreases s.len() {
    s.len()<14 || (s.take(6)!="-part-".spec_bytes() && ordinary_part(s.drop_first()))
}

spec fn kept_tags(prefix:Seq<String>,left:Seq<String>)->Seq<String> decreases left.len() {
    if left.len()==0 {prefix}
    else{kept_tags(if ordinary_part(vstd::utf8::encode_utf8(left[0]@)) {prefix.push(left[0])} else {prefix},left.drop_first())}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ordinary_part(tag.spec_bytes())))]
fn keep_release_part(tag: &str) -> bool {
    let mut rest = tag.as_bytes();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant ordinary_part(rest@)==ordinary_part(tag.spec_bytes()),
        decreases rest.len(),
    ))]
    while rest.len() >= 14 {
        if equal_bytes(&rest[..6], "-part-".as_bytes()) {
            return false;
        }
        rest = &rest[1..];
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures match input {
    Err(e)=>out==Err(e), Ok(tags)=>out matches Ok(names) && names@==kept_tags(Seq::empty(),tags@),
}))]
fn ordinary_tags<E>(input: Result<Vec<String>, E>) -> Result<Vec<String>, E> {
    let mut tags = input?;
    #[cfg(verus_keep_ghost)]
    proof! { assert(tags@.skip(0)==tags@); assert(tags@.take(0)==Seq::<String>::empty()); }
    let mut kept = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant input is Ok, kept<=i<=tags.len(),
            kept_tags(Seq::empty(),input->Ok_0@)==kept_tags(tags@.take(kept as int),tags@.skip(i as int)),
        decreases tags.len()-i,
    ))]
    while i < tags.len() {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<String>> = verus_exec_expr!(Ghost(tags@));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(before@.skip(i as int)[0]==before@[i as int]);
            assert(before@.skip(i as int).drop_first()==before@.skip(i as int+1));
        }
        if keep_release_part(tags[i].as_str()) {
            if kept < i {
                tags.swap(kept, i);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(tags@.take(kept as int+1),before@.take(kept as int).push(before@[i as int]));
                vstd::assert_seqs_equal!(tags@.skip(i as int+1),before@.skip(i as int+1));
            }
            kept += 1;
        }
        i += 1;
    }
    tags.truncate(kept);
    Ok(tags)
}

struct ReleaseTags {
    names: Vec<String>,
    seen: MemberNames,
}

#[cfg(verus_keep_ghost)]
verus! {
type TagOrder=(Seq<PathText>,Set<PathText>);
impl ReleaseTags {
    spec fn order(&self)->TagOrder {(self.names.deep_view(),self.seen.deep_view())}
}

spec fn new_tag(tags:TagOrder,name:PathText)->TagOrder{
    if tags.1.contains(name){tags}else{(tags.0.push(name),tags.1.insert(name))}
}

trait TagSource<V:RestoreJson>:Sized {
    spec fn project(repo:PathText)->Option<(PathText,PathText)>;
    spec fn unprefixed(raw:&str)->Option<&str>;
    spec fn queried(self,owner:PathText,repo:PathText,after:Option<PathText>)->(Self,RestoreResult<V,V>);
    spec fn matching(self,prefix:PathText)->(Self,RestoreResult<V,V>);

    fn project_names(repo:&str)->(r:Option<(&str,&str)>)
        ensures Self::project(repo@)==match r {Some((a,b))=>Some((a@,b@)),None=>None},
            r.is_some()==repo@.contains('/'),
            r matches Some((a,b)) ==> repo@==a@+seq!['/']+b@ && !a@.contains('/');
    fn strip_ref(raw:&str)->(r:Option<&str>)
        ensures r==Self::unprefixed(raw),r.is_some()==(raw@.len()>="refs/tags/"@.len() &&
            raw@.take("refs/tags/"@.len() as int)=="refs/tags/"@),
            r matches Some(s) ==> raw@=="refs/tags/"@+s@;
    fn page(&mut self,owner:&str,repo:&str,after:&Option<String>)->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).queried(owner@,repo@,after.deep_view());
    fn overflow(&mut self,prefix:&str)->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).matching(prefix@);
}
}

#[cfg(not(verus_keep_ghost))]
trait TagSource<V: RestoreJson> {
    fn project_names(repo: &str) -> Option<(&str, &str)>;
    fn strip_ref(raw: &str) -> Option<&str>;
    fn page(&mut self, owner: &str, repo: &str, after: &Option<String>) -> RestoreResult<V, V>;
    fn overflow(&mut self, prefix: &str) -> RestoreResult<V, V>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(tags).order()==new_tag(old(tags).order(),name@),
))]
fn add_tag<V: RestoreJson>(tags: &mut ReleaseTags, name: &str) {
    if V::remember(&mut tags.seen, name.to_string()) {
        tags.names.push(name.to_string());
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(tags.names.deep_view(),old(tags).names.deep_view().push(name@));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn add_owned(tags:TagOrder,name:&str,report:bool)->TagOrder {
    if physical_tag(name.spec_bytes(),report){new_tag(tags,name@)}else{tags}
}

spec fn page_nodes<V:RestoreJson>(
    tags:TagOrder,base:Option<&str>,report:bool,left:Seq<V>,
)->RestoreResult<V,(TagOrder,bool)> decreases left.len() {
    if left.len()==0 {Ok((tags,false))}
    else {match left[0].at("name"@).as_name(){
        None=>Err(V::diagnostic("invalid name"@)),
        Some(s)=>if base matches Some(b) && b@==s@{Ok((tags,true))}
            else{page_nodes(add_owned(tags,s,report),base,report,left.drop_first())},
    }}
}

spec fn overflow_nodes<V:RestoreJson,I:TagSource<V>>(
    tags:TagOrder,prefix:Seq<u8>,report:bool,left:Seq<V>,
)->RestoreResult<V,TagOrder> decreases left.len(){
    if left.len()==0 {Ok(tags)}
    else{match left[0].at("ref"@).as_name(){
        None=>Err(V::diagnostic("invalid ref"@)),
        Some(raw)=>match I::unprefixed(raw){
            None=>Err(V::diagnostic("invalid tag ref"@)),
            Some(s)=>{
                let b=s.spec_bytes();
                let next=if b.len()>=prefix.len() && b.take(prefix.len() as int)==prefix
                    {add_owned(tags,s,report)}else{tags};
                overflow_nodes::<V,I>(next,prefix,report,left.drop_first())
            },
        }
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    page_nodes(initial.order(),base,report,items@)==match out {
        Err(e)=>Err(e),Ok((tags,stop))=>Ok((tags.order(),stop)),
    },
))]
fn read_page_nodes<V: RestoreJson>(
    initial: ReleaseTags, base: Option<&str>, report: bool, items: &[V],
) -> RestoreResult<V, (ReleaseTags, bool)> {
    let mut tags = initial;
    let mut rest = items;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant page_nodes(initial.order(),base,report,items@)==page_nodes(tags.order(),base,report,rest@),
        decreases rest.len(),
    ))]
    while !rest.is_empty() {
        let Some(name) = rest[0].text_field("name") else { return Err(V::problem("invalid name")) };
        if matches!(base, Some(b) if b == name) {
            return Ok((tags, true));
        }
        if shard_owner(name, report) {
            add_tag::<V>(&mut tags, name);
        }
        rest = &rest[1..];
    }
    Ok((tags, false))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    overflow_nodes::<V,I>(initial.order(),prefix.spec_bytes(),report,items@)==match out {
        Err(e)=>Err(e),Ok(tags)=>Ok(tags.order()),
    },
))]
fn read_overflow_nodes<V: RestoreJson, I: TagSource<V>>(
    initial: ReleaseTags, prefix: &str, report: bool, items: &[V],
) -> RestoreResult<V, ReleaseTags> {
    let mut tags = initial;
    let mut rest = items;
    let bytes = prefix.as_bytes();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant bytes@==prefix.spec_bytes(),
            overflow_nodes::<V,I>(initial.order(),bytes@,report,items@)
                ==overflow_nodes::<V,I>(tags.order(),bytes@,report,rest@),
        decreases rest.len(),
    ))]
    while !rest.is_empty() {
        let Some(raw) = rest[0].text_field("ref") else { return Err(V::problem("invalid ref")) };
        let Some(name) = I::strip_ref(raw) else { return Err(V::problem("invalid tag ref")) };
        let key = name.as_bytes();
        if key.len() >= bytes.len() && equal_bytes(&key[..bytes.len()], bytes)
            && shard_owner(name, report)
        {
            add_tag::<V>(&mut tags, name);
        }
        rest = &rest[1..];
    }
    Ok(tags)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn tag_page<V:RestoreJson>(
    tags:TagOrder,base:Option<&str>,report:bool,page:&V,
)->RestoreResult<V,(TagOrder,Option<PathText>)> {
    let refs=page.at("data"@).at("repository"@).at("refs"@);
    match refs.at("nodes"@).list(){
        None=>Err(V::diagnostic("invalid release tag page"@)),
        Some(nodes)=>match page_nodes(tags,base,report,nodes@){
            Err(e)=>Err(e), Ok((next,true))=>Ok((next,None)),
            Ok((next,false))=>{
                let info=refs.at("pageInfo"@);
                match info.at("hasNextPage"@).shape(){
                    JsonShape::Bool(false)=>Ok((next,None)),
                    JsonShape::Bool(true)=>match info.at("endCursor"@).as_name(){
                        None=>Err(V::diagnostic("invalid endCursor"@)),
                        Some(s)=>Ok((next,Some(s@))),
                    },
                    _=>Err(V::diagnostic("invalid release tag pagination"@)),
                }
            },
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    tag_page(tags.order(),base,report,page)==match out {
        Err(e)=>Err(e),Ok((next,after))=>Ok((next.order(),after.deep_view())),
    },
))]
fn read_tag_page<V: RestoreJson>(
    tags: ReleaseTags, base: Option<&str>, report: bool, page: &V,
) -> RestoreResult<V, (ReleaseTags, Option<String>)> {
    let refs = page.get_field("data").get_field("repository").get_field("refs");
    let Some(nodes) = refs.get_field("nodes").array() else {
        return Err(V::problem("invalid release tag page"));
    };
    let (next, stop) = read_page_nodes(tags, base, report, nodes)?;
    if stop {
        return Ok((next, None));
    }
    let info = refs.get_field("pageInfo");
    match info.get_field("hasNextPage").json_shape() {
        JsonShape::Bool(false) => Ok((next, None)),
        JsonShape::Bool(true) => {
            let Some(cursor) = info.text_field("endCursor") else {
                return Err(V::problem("invalid endCursor"));
            };
            Ok((next, Some(cursor.to_string())))
        }
        _ => Err(V::problem("invalid release tag pagination")),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type TagOutcome<V,I> = (I,RestoreResult<V,TagOrder>);

spec fn tag_pages<V:RestoreJson,I:TagSource<V>>(
    io:I,owner:PathText,repo:PathText,base:Option<&str>,report:bool,
    tags:TagOrder,cursors:Set<PathText>,after:Option<PathText>,
)->Option<TagOutcome<V,I>> decreases usize::MAX-cursors.len() {
    match io.queried(owner,repo,after){
        (a,Err(e))=>Some((a,Err(e))),
        (a,Ok(page))=>match tag_page(tags,base,report,&page){
            Err(e)=>Some((a,Err(e))),
            Ok((done,None))=>Some((a,Ok(done))),
            Ok((next,Some(token)))=>{
                if token.len()==0 || cursors.contains(token) {
                    Some((a,Err(V::diagnostic("invalid release tag cursor"@))))
                }else if cursors.len()<usize::MAX {
                    tag_pages(a,owner,repo,base,report,next,cursors.insert(token),Some(token))
                }else{None}
            }
        }
    }
}

spec fn observed_tags<V:RestoreJson>(result:RestoreResult<V,ReleaseTags>)->RestoreResult<V,TagOrder>{
    match result {Err(e)=>Err(e),Ok(tags)=>Ok(tags.order())}
}
}

// Each successful continuation inserted a previously unseen cursor. The
// bound follows from BTreeSet::len and adds no page limit to the protocol.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    tag_pages(*old(io),owner@,repo@,base,report,initial.order(),Set::empty(),None)
        ==Some((*final(io),observed_tags::<V>(out))),
))]
fn read_tag_pages<V: RestoreJson, I: TagSource<V>>(
    io: &mut I, owner: &str, repo: &str, base: Option<&str>, report: bool, initial: ReleaseTags,
) -> RestoreResult<V, ReleaseTags> {
    let mut tags = initial;
    let mut cursor = None;
    let mut cursors = MemberNames::new();
    #[cfg(verus_keep_ghost)]
    proof! { assert(cursors.deep_view()==Set::<PathText>::empty()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant cursors.deep_view().len()<=usize::MAX,
            tag_pages(*old(io),owner@,repo@,base,report,initial.order(),Set::empty(),None)
                ==tag_pages(*io,owner@,repo@,base,report,tags.order(),cursors.deep_view(),cursor.deep_view()),
        decreases usize::MAX-cursors.deep_view().len(),
    ))]
    loop {
        let page = io.page(owner, repo, &cursor)?;
        let (next, after) = read_tag_page(tags, base, report, &page)?;
        let Some(token) = after else { return Ok(next) };
        #[cfg(verus_keep_ghost)]
        let seen: Ghost<Set<PathText>> = verus_exec_expr!(Ghost(cursors.deep_view()));
        if token.is_empty() || !V::remember(&mut cursors, token.clone()) {
            return Err(V::problem("invalid release tag cursor"));
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(cursors.deep_view().len()==seen@.len()+1); }
        cursor = Some(token);
        tags = next;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn before_overflow<V:RestoreJson,I:TagSource<V>>(
    io:I,project:PathText,plan:&V,report:bool,tags:TagOrder,
)->Option<TagOutcome<V,I>>{
    if plan.at("source_only"@).shape()==JsonShape::Bool(true){Some((io,Ok(tags)))}
    else{match I::project(project){
        None=>Some((io,Err(V::diagnostic("invalid publisher repository"@)))),
        Some((owner,name))=>tag_pages(io,owner,name,plan.at("base_version"@).as_name(),report,tags,Set::empty(),None),
    }}
}

spec fn listed_tags<V:RestoreJson,I:TagSource<V>>(
    io:I,project:PathText,plan:&V,report:bool,
)->Option<TagOutcome<V,I>>{
    match plan.at("version"@).as_name(){
        None=>Some((io,Err(V::diagnostic("invalid version"@)))),
        Some(tag)=>{
            let start=new_tag((Seq::empty(),Set::empty()),tag@);
            match before_overflow(io,project,plan,report,start){
                None=>None, Some((a,Err(e)))=>Some((a,Err(e))),
                Some((a,Ok(tags)))=>{
                    let prefix=tag@+"-part-"@;
                    match a.matching(prefix){
                        (b,Err(e))=>Some((b,Err(e))),
                        (b,Ok(extra))=>Some((b,match extra.list(){
                            None=>Err(V::diagnostic("invalid overflow tags"@)),
                            Some(items)=>overflow_nodes::<V,I>(tags,vstd::utf8::encode_utf8(prefix),report,items@),
                        })),
                    }
                },
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match listed_tags(*old(io),project@,plan,report) {
        None=>false, Some((last,result))=>last==*final(io) && match result {
            Err(e)=>out==Err(e),Ok(tags)=>out matches Ok(names) && names.deep_view()==tags.0,
        }
    },
))]
fn read_release_tags<V: RestoreJson, I: TagSource<V>>(
    io: &mut I, project: &str, plan: &V, report: bool,
) -> RestoreResult<V, Vec<String>> {
    let Some(tag) = plan.text_field("version") else { return Err(V::problem("invalid version")) };
    let mut tags = ReleaseTags { names: Vec::new(), seen: MemberNames::new() };
    #[cfg(verus_keep_ghost)]
    proof! { assert(tags.order()==(Seq::<PathText>::empty(),Set::<PathText>::empty())); }
    add_tag::<V>(&mut tags, tag);
    if !matches!(plan.get_field("source_only").json_shape(), JsonShape::Bool(true)) {
        let Some((owner, name)) = I::project_names(project) else {
            return Err(V::problem("invalid publisher repository"));
        };
        tags = read_tag_pages(io, owner, name, plan.text_field("base_version"), report, tags)?;
    }
    // Sibling jobs may have published overflow parts since the tag scan.
    let mut prefix = tag.to_string();
    prefix.push_str("-part-");
    let extra = io.overflow(prefix.as_str())?;
    let Some(items) = extra.array() else { return Err(V::problem("invalid overflow tags")) };
    Ok(read_overflow_nodes::<V, I>(tags, prefix.as_str(), report, items)?.names)
}

// Both readers consume the same ordered Release asset map. Each decides
// separately whether absent metadata can be skipped or must stop the read.
type UnitAssets<'a, V> = std::collections::BTreeMap<&'a str, &'a V>;
type AssetIter<'a, 'b, V> = std::collections::btree_map::Iter<'b, &'a str, &'a V>;
type UnitInventory = std::collections::BTreeMap<String, String>;

#[cfg(verus_keep_ghost)]
verus! {
type UnitItems<'a,V> = Seq<(&'a str,&'a V)>;
trait UnitPart:ReleaseRow {
    spec fn validated(&self)->RestoreResult<Self,UnitInventory>;
    spec fn indexed(&self)->RestoreResult<Self,UnitItems<'_,Self>>;
    spec fn ordered_assets<'a>(map:&UnitAssets<'a,Self>)->UnitItems<'a,Self>;
    spec fn pending_assets<'a>(it:&AssetIter<'a,'_,Self>)->UnitItems<'a,Self>;
    spec fn stripped_sha(raw:&str)->Option<&str>;
    fn validate_inventory(&self)->(r:RestoreResult<Self,UnitInventory>) ensures r==self.validated();
    fn unit_assets(&self)->(r:RestoreResult<Self,UnitAssets<'_,Self>>)
        ensures self.indexed()==match r{Err(e)=>Err(e),Ok(map)=>Ok(Self::ordered_assets(&map))};
    fn first_asset<'a,'b>(map:&'b UnitAssets<'a,Self>)->(it:AssetIter<'a,'b,Self>)
        ensures Self::pending_assets(&it)==Self::ordered_assets(map);
    fn take_asset<'a>(it:&mut AssetIter<'a,'_,Self>)->(r:Option<(&'a str,&'a Self)>)
        ensures match r {
            None=>Self::pending_assets(old(it)).len()==0,
            Some(pair)=>Self::pending_assets(old(it)).len()>0 && pair==Self::pending_assets(old(it))[0]
                && Self::pending_assets(final(it))==Self::pending_assets(old(it)).drop_first(),
        };
    fn sha_suffix(raw:&str)->(r:Option<&str>) ensures r==Self::stripped_sha(raw),
        r.is_some()==(raw@.len()>="sha256:"@.len() && raw@.take("sha256:"@.len() as int)=="sha256:"@),
        r matches Some(s) ==> "sha256:"@+s@==raw@;
}

trait UnitReleases<V:UnitPart>:Sized {
    spec fn released(self,tag:PathText)->(Self,RestoreResult<V,Option<V>>);
    fn lookup(&mut self,tag:&str)->(r:RestoreResult<V,Option<V>>)
        ensures (*final(self),r)==old(self).released(tag@);
}

spec fn part_index<V:UnitPart>(release:&V,tag:PathText,msg:PathText)
    ->RestoreResult<V,UnitItems<V>> {
    if (release.at("tag_name"@).as_name() matches Some(s) && s@==tag) &&
        release.at("draft"@).shape()==JsonShape::Bool(false) {
        release.indexed()
    }else{Err(V::diagnostic(msg))}
}

spec fn bare_sha<V:UnitPart>(s:&str)->&str{
    match V::stripped_sha(s){None=>s,Some(sha)=>sha}
}
}

#[cfg(not(verus_keep_ghost))]
trait UnitPart: ReleaseRow {
    fn validate_inventory(&self) -> RestoreResult<Self, UnitInventory>;
    fn unit_assets(&self) -> RestoreResult<Self, UnitAssets<'_, Self>>;
    fn first_asset<'a, 'b>(map: &'b UnitAssets<'a, Self>) -> AssetIter<'a, 'b, Self>;
    fn take_asset<'a>(it: &mut AssetIter<'a, '_, Self>) -> Option<(&'a str, &'a Self)>;
    fn sha_suffix(raw: &str) -> Option<&str>;
}

#[cfg(not(verus_keep_ghost))]
trait UnitReleases<V: UnitPart> {
    fn lookup(&mut self, tag: &str) -> RestoreResult<V, Option<V>>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    part_index(release,tag@,msg@)==match out{Err(e)=>Err(e),Ok(map)=>Ok(V::ordered_assets(&map))},
))]
fn part_assets<'a, V: UnitPart>(
    release: &'a V, tag: &str, msg: &'static str,
) -> RestoreResult<V, UnitAssets<'a, V>> {
    if !matches!(release.text_field("tag_name"), Some(s) if s == tag)
        || !matches!(release.get_field("draft").json_shape(), JsonShape::Bool(false))
    {
        return Err(V::problem(msg));
    }
    release.unit_assets()
}

#[cfg_attr(verus_keep_ghost,verus_spec(sha=>ensures
    sha==bare_sha::<V>(raw),
    if (raw@.len()>="sha256:"@.len() && raw@.take("sha256:"@.len() as int)=="sha256:"@) { "sha256:"@+sha@==raw@ } else { sha==raw },
))]
fn part_digest<V: UnitPart>(raw: &str) -> &str {
    match V::sha_suffix(raw) {
        Some(sha) => sha,
        None => raw,
    }
}

// Recovery streams assets in service order. A sorted asset map would change
// which catalog wins, and pre-indexing would mask earlier visitor failures.
#[cfg(verus_keep_ghost)]
verus! {
trait RecoverySource<V:UnitPart>:UnitReleases<V> {
    spec fn queried(self,version:PathText,base:&V,source_only:bool,report:bool)
        ->(Self,RestoreResult<V,Vec<String>>);
    spec fn visited(self,tag:PathText,name:PathText,asset:&V)->(Self,RestoreResult<V,()>);
    fn candidates(&mut self,version:&str,base:&V,source_only:bool,report:bool)
        ->(r:RestoreResult<V,Vec<String>>)
        ensures (*final(self),r)==old(self).queried(version@,base,source_only,report);
    fn visit(&mut self,tag:&str,name:&str,asset:&V)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).visited(tag@,name@,asset);
}

type VisitResult<V,I> = (I,RestoreResult<V,()>);

spec fn visit_assets<V:UnitPart,I:RecoverySource<V>>(
    io:I,tag:PathText,seen:Set<&str>,left:Seq<V>,
)->VisitResult<V,I> decreases left.len(){
    if left.len()==0 {(io,Ok(()))}
    else {match left[0].at("name"@).as_name(){
        None=>(io,Err(V::diagnostic("invalid name"@))),
        Some(name)=>if seen.contains(name){(io,Err(V::diagnostic("duplicate release asset"@)))}
        else{
            let step=if left[0].at("state"@).as_name() matches Some(s) && s@=="uploaded"@ {
                io.visited(tag,name@,&left[0])
            }else{(io,Ok(()))};
            match step {
                (a,Err(e))=>(a,Err(e)),
                (a,Ok(()))=>visit_assets(a,tag,seen.insert(name),left.drop_first()),
            }
        },
    }}
}

spec fn visit_release<V:UnitPart,I:RecoverySource<V>>(io:I,tag:PathText)->VisitResult<V,I>{
    match io.released(tag){
        (a,Err(e))=>(a,Err(e)),(a,Ok(None))=>(a,Ok(())),
        (a,Ok(Some(release)))=>if (release.at("tag_name"@).as_name() matches Some(t) && t@==tag)
            && release.at("draft"@).shape()==JsonShape::Bool(false) {
            match release.at("assets"@).list(){
                None=>(a,Err(V::diagnostic("missing release assets"@))),
                Some(rows)=>visit_assets(a,tag,Set::empty(),rows@),
            }
        }else{(a,Err(V::diagnostic("unexpected compiler release"@)))}
    }
}

spec fn visit_tags<V:UnitPart,I:RecoverySource<V>>(io:I,left:Seq<String>)
    ->VisitResult<V,I> decreases left.len(){
    if left.len()==0 {(io,Ok(()))}
    else{match visit_release(io,left[0]@){
        (a,Err(e))=>(a,Err(e)),(a,Ok(()))=>visit_tags(a,left.drop_first()),
    }}
}

spec fn recovery_root(tag:Seq<u8>)->bool {
    physical_tag(tag,false) &&
        !(exists|i:int| 0<=i && i+6<=tag.len() && #[trigger] tag.subrange(i,i+6)=="-part-".spec_bytes())
}

// A physical compiler tag has a fixed prefix and 40 hex bytes. Only the
// optional part suffix can contain "-part-".
proof fn recovery_root_length(tag:Seq<u8>)
    ensures recovery_root(tag)==(physical_tag(tag,false) && tag.len()==53)
{
    reveal_strlit("-part-");
    reveal_strlit("lean-modules-");
    vstd::string::is_ascii_spec_bytes("-part-");
    vstd::string::is_ascii_spec_bytes("lean-modules-");
    if physical_tag(tag,false) {
        if tag.len()>53 {
            assert(crate::staged_compiler::valid_part(tag.skip(53)));
            assert(tag.len()>59);
            assert(tag.skip(53).take(6)==tag.subrange(53,59));
            assert(tag.subrange(53,53int+6)=="-part-".spec_bytes());
            assert(!recovery_root(tag));
        } else {
            assert forall|i:int| 0<=i && i+6<=tag.len() implies
                #[trigger] tag.subrange(i,i+6)!="-part-".spec_bytes() by {
                assert(tag.subrange(i,i+6)[1]==tag[i+1]);
                if i+1<13 {
                    assert(tag.take(13)[i+1]==tag[i+1]);
                    assert forall|j:int| 0<=j<13 implies #[trigger] "lean-modules-".spec_bytes()[j]!=112u8 by {}
                } else {
                    assert(48<=tag[i+1]<=57 || 97<=tag[i+1]<=102);
                }
            }
        }
    }
}

spec fn recovery_visits<V:UnitPart,I:RecoverySource<V>>(io:I,plan:&V)->VisitResult<V,I>{
    match plan.at("version"@).as_name() {
        None=>(io,Err(V::diagnostic("invalid version"@))),
        Some(v)=>if (plan.at("kind"@).as_name() matches Some(k) && k@=="compiler"@)
            && recovery_root(v.spec_bytes()){
            match io.queried(v@,plan.at("base_version"@),false,false){
                (a,Err(e))=>(a,Err(e)),(a,Ok(tags))=>visit_tags(a,tags@),
            }
        }else{(io,Err(V::diagnostic("invalid compiler recovery version"@)))}
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait RecoverySource<V: UnitPart>: UnitReleases<V> {
    fn candidates(&mut self, version: &str, base: &V, source_only: bool, report: bool)
        -> RestoreResult<V, Vec<String>>;
    fn visit(&mut self, tag: &str, name: &str, asset: &V) -> RestoreResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==visit_release(*old(io),tag@),
))]
fn visit_compiler_release<V: UnitPart + MemberFile, I: RecoverySource<V>>(
    io: &mut I, tag: &str,
) -> RestoreResult<V, ()> {
    let Some(release) = io.lookup(tag)? else { return Ok(()) };
    if !matches!(release.text_field("tag_name"), Some(t) if t == tag)
        || !matches!(release.get_field("draft").json_shape(), JsonShape::Bool(false))
    {
        return Err(V::problem("unexpected compiler release"));
    }
    let Some(mut rows) = release.get_field("assets").array() else {
        return Err(V::problem("missing release assets"));
    };
    let mut seen = std::collections::BTreeSet::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant visit_release(*old(io),tag@)==visit_assets(*io,tag@,seen@,rows@),
        decreases rows.len(),
    ))]
    while !rows.is_empty() {
        let asset = &rows[0];
        let Some(name) = asset.text_field("name") else { return Err(V::problem("invalid name")) };
        if !V::insert_root(&mut seen, name) {
            return Err(V::problem("duplicate release asset"));
        }
        if matches!(asset.text_field("state"), Some(s) if s == "uploaded") {
            io.visit(tag, name, asset)?;
        }
        rows = &rows[1..];
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==recovery_visits(*old(io),plan),
))]
fn visit_compiler_assets<V: UnitPart + MemberFile, I: RecoverySource<V>>(
    io: &mut I, plan: &V,
) -> RestoreResult<V, ()> {
    let Some(version) = plan.text_field("version") else { return Err(V::problem("invalid version")) };
    #[cfg(verus_keep_ghost)]
    proof! { recovery_root_length(version.spec_bytes()); }
    if !matches!(plan.text_field("kind"), Some(k) if k == "compiler")
        || !shard_owner(version, false) || version.as_bytes().len() != 53
    {
        return Err(V::problem("invalid compiler recovery version"));
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(recovery_root(version.spec_bytes())); }
    let tags = io.candidates(version, plan.get_field("base_version"), false, false)?;
    let mut rest = tags.as_slice();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant recovery_visits(*old(io),plan)==visit_tags(*io,rest@),
        decreases rest.len(),
    ))]
    while !rest.is_empty() {
        visit_compiler_release(io, rest[0].as_str())?;
        rest = &rest[1..];
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
trait HeaderRange<V:ReleaseRow>:Sized {
    spec fn downloaded(self,id:u64,range:PathText)->(Self,RestoreResult<V,Vec<u8>>);
    fn download(&mut self,id:u64,range:&str)->(r:RestoreResult<V,Vec<u8>>)
        ensures (*final(self),r)==old(self).downloaded(id,range@);
}

spec fn header_matches(bytes:Seq<u8>,fp:Seq<u8>)->bool {
    bytes.len()==75 && bytes[0]==0x1f && bytes[1]==0x8b && bytes[2]==8 && bytes[3]==8
        && bytes[74]==0 && bytes.subrange(10,74)==fp
}

spec fn checkpoint_match<V:ReleaseRow,I:HeaderRange<V>>(io:I,asset:&V,fp:&str)
    ->(I,RestoreResult<V,bool>){
    let label=asset.at("label"@).as_name();
    if label matches Some(s) && s@.len()>0 {(io,Ok(label.unwrap()@==fp@))}
    else if asset.number("size"@)<75 {(io,Ok(false))}
    else if asset.number("id"@)==0 {(io,Err(V::diagnostic("invalid GitHub id"@)))}
    else{match io.downloaded(asset.number("id"@),"Range: bytes=0-74"@){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(bytes))=>(a,Ok(header_matches(bytes@,fp.spec_bytes()))),
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait HeaderRange<V: ReleaseRow> {
    fn download(&mut self, id: u64, range: &str) -> RestoreResult<V, Vec<u8>>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==checkpoint_match(*old(io),asset,fp),
))]
fn read_checkpoint_header<V: ReleaseRow, I: HeaderRange<V>>(
    io: &mut I, asset: &V, fp: &str,
) -> RestoreResult<V, bool> {
    if let Some(label) = asset.text_field("label") {
        if !label.is_empty() {
            return Ok(label == fp);
        }
    }
    if asset.number_field("size") < 75 {
        return Ok(false);
    }
    let Some(id) = github_id(asset.number_field("id")) else {
        return Err(V::problem("invalid GitHub id"));
    };
    let bytes = io.download(id, "Range: bytes=0-74")?;
    if bytes.len() != 75 {
        return Ok(false);
    }
    let (a, b, c, d) = (bytes[0], bytes[1], bytes[2], bytes[3]);
    let magic = ((a as u32) << 24) | ((b as u32) << 16) | ((c as u32) << 8) | d as u32;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(((((a as u32) << 24) | ((b as u32) << 16) | ((c as u32) << 8) | d as u32)==0x1f8b0808)
            ==(a==0x1f && b==0x8b && c==8 && d==8)) by (bit_vector);
    }
    Ok(unit_header(magic, bytes[74], &bytes[10..74], fp.as_bytes()))
}

// Historical units are keyed by their reservation, not their physical
// overflow part. Repeated reservations retain the last key in plan order.
type Reservations<'a> = std::collections::BTreeMap<(u64, &'a str), &'a String>;

#[cfg(verus_keep_ghost)]
verus! {
type Slots = Map<(u64,PathText),PathText>;
type HistoryRows<V> = Map<PathText,V>;
trait HistoryRow:UnitPart+PackedValue {
    spec fn descriptor(&self,key:PathText)->RestoreResult<Self,Self>;
    spec fn cache_receipt(self,version:PathText,entry:&Self)->Self;
    spec fn physical_receipt(self,tag:PathText,sha:PathText,size:&Self)->Self;
    spec fn history(rows:HistoryRows<Self>)->Self;
    spec fn reserved<'a>(slots:&Reservations<'a>)->Slots;
    spec fn part_id(&self)->Option<u64>;
    spec fn suffix_of<'a>(tag:PathText,marker:PathText)->Option<&'a str>;
    spec fn decimal(s:&str)->RestoreResult<Self,u64>;
    fn make_unit(&self,key:&str)->(r:RestoreResult<Self,Self>) ensures r==self.descriptor(key@);
    fn cached_unit(self,version:&str,entry:&Self)->(r:Self) ensures r==self.cache_receipt(version@,entry);
    fn released_unit(self,tag:&str,sha:&str,size:&Self)->(r:Self)
        ensures r==self.physical_receipt(tag@,sha@,size);
    fn finish_rows(rows:Self::Assets)->(v:Self) ensures v==Self::history(Self::table(&rows));
    fn known(rows:&Self::Assets,key:&str)->(yes:bool) ensures yes==Self::table(rows).contains_key(key@);
    fn put_row(rows:&mut Self::Assets,key:&str,v:Self)
        ensures Self::table(final(rows))==Self::table(old(rows)).insert(key@,v);
    fn reservations<'a>()->(s:Reservations<'a>) ensures Self::reserved(&s)==Map::empty();
    fn reserve<'a>(slots:&mut Reservations<'a>,n:u64,name:&'a str,key:&'a String)
        ensures Self::reserved(final(slots))==Self::reserved(old(slots)).insert((n,name@),key@);
    fn has_parts(slots:&Reservations)->(b:bool) ensures b==(Self::reserved(slots)!=Map::empty());
    fn reserved_key<'a>(slots:&Reservations<'a>,n:u64,name:&str)->(key:Option<&'a String>)
        ensures match key {None=> !Self::reserved(slots).contains_key((n,name@)),
            Some(k)=>Self::reserved(slots).contains_key((n,name@)) && k@==Self::reserved(slots)[(n,name@)]};
    fn part(&self)->(p:Option<u64>) ensures p==self.part_id();
    fn part_suffix<'a>(tag:&'a str,marker:&str)->(s:Option<&'a str>) ensures s==Self::suffix_of(tag@,marker@);
    fn parse_part(s:&str)->(p:RestoreResult<Self,u64>) ensures p==Self::decimal(s);
}
trait HistorySource<V:HistoryRow>:UnitReleases<V>{
    spec fn history_tags(self,version:&V,source_only:bool,report:bool)->(Self,RestoreResult<V,Vec<String>>);
    fn historical_tags(&mut self,version:&V,source_only:bool,report:bool)->(r:RestoreResult<V,Vec<String>>)
        ensures (*final(self),r)==old(self).history_tags(version,source_only,report);
}
}
#[cfg(not(verus_keep_ghost))]
trait HistoryRow: UnitPart + PackedValue {
    fn make_unit(&self, key: &str) -> RestoreResult<Self, Self>;
    fn cached_unit(self, version: &str, entry: &Self) -> Self;
    fn released_unit(self, tag: &str, sha: &str, size: &Self) -> Self;
    fn finish_rows(rows: Self::Assets) -> Self;
    fn known(rows: &Self::Assets, key: &str) -> bool;
    fn put_row(rows: &mut Self::Assets, key: &str, v: Self);
    fn reservations<'a>() -> Reservations<'a>;
    fn reserve<'a>(slots: &mut Reservations<'a>, n: u64, name: &'a str, key: &'a String);
    fn has_parts(slots: &Reservations<'_>) -> bool;
    fn reserved_key<'a>(slots: &Reservations<'a>, n: u64, name: &str) -> Option<&'a String>;
    fn part(&self) -> Option<u64>;
    fn part_suffix<'a>(tag: &'a str, marker: &str) -> Option<&'a str>;
    fn parse_part(s: &str) -> RestoreResult<Self, u64>;
}

#[cfg(not(verus_keep_ghost))]
trait HistorySource<V: HistoryRow>: UnitReleases<V> {
    fn historical_tags(&mut self, version: &V, source_only: bool, report: bool) -> RestoreResult<V, Vec<String>>;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn cache_entry<V:HistoryRow>(units:&V,rows:HistoryRows<V>,entry:&V)
    ->RestoreResult<V,HistoryRows<V>>{
    match entry.at("id"@).as_name(){
        None=>Err(V::diagnostic("invalid id"@)),
        Some(id)=>match units.item(id@){
            Some(unit) if !rows.contains_key(id@)=>match unit.descriptor(id@){
                Err(e)=>Err(e), Ok(row)=>Ok(rows.insert(id@,row.cache_receipt("actions-cache"@,entry))),
            },
            _=>Ok(rows),
        },
    }
}

spec fn cached_history<V:HistoryRow>(units:&V,rows:HistoryRows<V>,left:Seq<V>)
    ->RestoreResult<V,HistoryRows<V>> decreases left.len(){
    if left.len()==0 {Ok(rows)}
    else{match cache_entry(units,rows,&left[0]){
        Err(e)=>Err(e),Ok(next)=>cached_history(units,next,left.drop_first()),
    }}
}

spec fn older_addresses<V:HistoryRow>(rows:HistoryRows<V>,prior:Slots,left:ManifestRows<V>)
    ->RestoreResult<V,Slots> decreases left.len(){
    if left.len()==0 {Ok(prior)}
    else {
        let (key,unit)=left[0];
        if rows.contains_key(key@) || unit.item("part"@) is None {
            older_addresses(rows,prior,left.drop_first())
        }else{match unit.part_id(){
            None=>Err(V::diagnostic("invalid compiler part"@)),
            Some(n)=>match unit.at("asset"@).as_name(){
                None=>Err(V::diagnostic("invalid asset"@)),
                Some(name)=>older_addresses(rows,prior.insert((n,name@),key@),left.drop_first()),
            }
        }}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    cached_history(units,Map::empty(),items@)==match out {Err(e)=>Err(e),Ok(rows)=>Ok(V::table(&rows))},
))]
fn cached_units<V: HistoryRow>(units: &V, items: &[V]) -> RestoreResult<V, V::Assets> {
    let mut rows = V::new_assets();
    let mut rest = items;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant cached_history(units,Map::empty(),items@)==cached_history(units,V::table(&rows),rest@),
        decreases rest.len(),
    ))]
    while !rest.is_empty() {
        let entry = &rest[0];
        let Some(key) = entry.text_field("id") else { return Err(V::problem("invalid id")) };
        if let Some(unit) = units.pack_module(key) {
            if !V::known(&rows, key) {
                let row = unit.make_unit(key)?;
                V::put_row(&mut rows, key, row.cached_unit("actions-cache", entry));
            }
        }
        rest = &rest[1..];
    }
    Ok(rows)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    older_addresses(V::table(rows),Map::empty(),V::unread(&initial))==match out {
        Err(e)=>Err(e), Ok(slots)=>Ok(V::reserved(&slots)),
    },
))]
fn reserve_units<'a, V: HistoryRow + Selection<'a>>(
    rows: &V::Assets, initial: V::Cursor,
) -> RestoreResult<V, Reservations<'a>> {
    let mut slots = V::reservations();
    let mut it = initial;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant older_addresses(V::table(rows),Map::empty(),V::unread(&initial))
            ==older_addresses(V::table(rows),V::reserved(&slots),V::unread(&it)),
        decreases V::unread(&it).len(),
    ))]
    loop {
        let Some((key, unit)) = V::next_selected(&mut it) else { return Ok(slots) };
        if !V::known(rows, key.as_str()) && unit.has_field("part") {
            let Some(part) = unit.part() else { return Err(V::problem("invalid compiler part")) };
            let Some(name) = unit.text_field("asset") else { return Err(V::problem("invalid asset")) };
            V::reserve(&mut slots, part, name, key);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn reserved_outputs<V:HistoryRow>(
    units:&V,rows:HistoryRows<V>,slots:Slots,tag:PathText,part:u64,
    name:PathText,asset:&V,sha:PathText,start:u64,
)->RestoreResult<V,HistoryRows<V>> decreases part as int-start as int {
    if start>part { Ok(rows) } else{
        let next=if slots.contains_key((start,name)) && !rows.contains_key(slots[(start,name)]) {
            let key=slots[(start,name)];
            match units.at(key).descriptor(key) {
                Err(e)=>Err(e),
                Ok(row)=>Ok(rows.insert(key,row.physical_receipt(tag,sha,asset.at("size"@)))),
            }
        }else{Ok(rows)};
        match next {
            Err(e)=>Err(e),Ok(after)=>if start==part {Ok(after)}
                else{reserved_outputs(units,after,slots,tag,part,name,asset,sha,(start+1) as u64)},
        }
    }
}

spec fn history_part<V:HistoryRow>(
    units:&V,rows:HistoryRows<V>,slots:Slots,tag:PathText,part:u64,name:PathText,asset:&V,
)->RestoreResult<V,HistoryRows<V>>{
    match asset.at("digest"@).as_name(){
        None=>Ok(rows),
        Some(raw)=>{
            let sha=bare_sha::<V>(raw);
            if (asset.at("state"@).as_name() matches Some(s) && s@=="uploaded"@) &&
                asset.number("size"@)>0 && archive_hex(sha) {
                reserved_outputs(units,rows,slots,tag,part,name,asset,sha@,if part<7 {0} else {(part-7) as u64})
            }else{Ok(rows)}
        }
    }
}
spec fn history_assets<V:HistoryRow>(
    units:&V,rows:HistoryRows<V>,slots:Slots,tag:PathText,part:u64,left:UnitItems<V>,
)->RestoreResult<V,HistoryRows<V>> decreases left.len(){
    if left.len()==0 {Ok(rows)} else {
        match history_part(units,rows,slots,tag,part,left[0].0@,left[0].1){
            Err(e)=>Err(e),Ok(next)=>history_assets(units,next,slots,tag,part,left.drop_first()),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    history_part(units,V::table(&rows),V::reserved(slots),tag@,part,name@,asset)==
        match out { Err(e)=>Err(e), Ok(after)=>Ok(V::table(&after)) },
))]
fn recover_reserved<V: HistoryRow>(
    units: &V, rows: V::Assets, slots: &Reservations<'_>, tag: &str, part: u64,
    name: &str, asset: &V,
) -> RestoreResult<V, V::Assets> {
    let Some(raw) = asset.text_field("digest") else { return Ok(rows) };
    let sha = part_digest::<V>(raw);
    if !receipt_metadata(
        matches!(asset.text_field("state"), Some(s) if s == "uploaded"),
        asset.number_field("size"), sha.as_bytes(),
    ) {
        return Ok(rows);
    }
    // Older workers reserved up to seven overflow parts per address.
    let mut output = rows;
    let mut n = part.saturating_sub(7);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant n<=part, history_part(units,V::table(&rows),V::reserved(slots),tag@,part,name@,asset)
            ==reserved_outputs(units,V::table(&output),V::reserved(slots),tag@,part,name@,asset,sha@,n),
        decreases part-n,
    ))]
    loop {
        if let Some(key) = V::reserved_key(slots, n, name) {
            if !V::known(&output, key.as_str()) {
                let row = units.get_field(key.as_str()).make_unit(key.as_str())?;
                V::put_row(&mut output, key.as_str(), row.released_unit(tag, sha, asset.get_field("size")));
            }
        }
        if n == part { return Ok(output) }
        n += 1;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    history_assets(units,V::table(&initial),V::reserved(slots),tag@,part,V::ordered_assets(map))
        ==match out {Err(e)=>Err(e),Ok(rows)=>Ok(V::table(&rows))},
))]
fn recover_history_part<V: HistoryRow>(
    units: &V, initial: V::Assets, slots: &Reservations<'_>, tag: &str, part: u64,
    map: &UnitAssets<'_, V>,
) -> RestoreResult<V, V::Assets> {
    let mut rows = initial;
    let mut it = V::first_asset(map);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant history_assets(units,V::table(&initial),V::reserved(slots),tag@,part,V::ordered_assets(map))
            ==history_assets(units,V::table(&rows),V::reserved(slots),tag@,part,V::pending_assets(&it)),
        decreases V::pending_assets(&it).len(),
    ))]
    loop {
        let Some((name, asset)) = V::take_asset(&mut it) else { return Ok(rows) };
        rows = recover_reserved::<V>(units, rows, slots, tag, part, name, asset)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type HistoryResult<V,I> = (I,RestoreResult<V,HistoryRows<V>>);
spec fn one_history_tag<V:HistoryRow,I:HistorySource<V>>(
    io:I,units:&V,rows:HistoryRows<V>,slots:Slots,tag:PathText,
)->HistoryResult<V,I>{
    match V::suffix_of(tag,"-part-"@){
        None=>(io,Ok(rows)),
        Some(text)=>match V::decimal(text) {
            Err(e)=>(io,Err(e)),
            Ok(part)=>match io.released(tag) {
                (a,Err(e))=>(a,Err(e)),(a,Ok(None))=>(a,Ok(rows)),
                (a,Ok(Some(release)))=>(a,match part_index(&release,tag,"unexpected compiler part"@){
                    Err(e)=>Err(e),Ok(files)=>history_assets(units,rows,slots,tag,part,files),
                }),
            }
        }
    }
}
spec fn history_releases<V:HistoryRow,I:HistorySource<V>>(
    io:I,units:&V,rows:HistoryRows<V>,slots:Slots,left:Seq<String>,
)->HistoryResult<V,I> decreases left.len(){
    if left.len()==0 {(io,Ok(rows))}
    else{match one_history_tag(io,units,rows,slots,left[0]@){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(next))=>history_releases(a,units,next,slots,left.drop_first()),
    }}
}
spec fn history_inputs<'a,V:HistoryRow+Selection<'a>>(units:&'a V,entries:&V)
    ->RestoreResult<V,(HistoryRows<V>,Slots)>{
    match units.selected_rows(){
        None=>Err(V::diagnostic("missing compiler units"@)),
        Some(planned)=>match entries.validated(){
            Err(e)=>Err(e),
            Ok(_)=>match entries.list(){
                None=>Err(V::diagnostic("missing unit inventory"@)),
                Some(items)=>match cached_history(units,Map::empty(),items@){
                    Err(e)=>Err(e),
                    Ok(rows)=>match older_addresses(rows,Map::empty(),planned){
                        Err(e)=>Err(e),Ok(slots)=>Ok((rows,slots)),
                    }
                }
            }
        }
    }
}
spec fn history_result<'a,V:HistoryRow+Selection<'a>,I:HistorySource<V>>(io:I,plan:&'a V,entries:&V)
    ->(I,RestoreResult<V,V>){
    let units=plan.at("compiler_dag"@).at("units"@);
    match history_inputs(units,entries) {
        Err(e)=>(io,Err(e)),
        Ok((rows,slots))=>if slots==Map::empty(){(io,Ok(V::history(rows)))}
            else{match io.history_tags(plan.at("version"@),true,false){
                (a,Err(e))=>(a,Err(e)),
                (a,Ok(tags))=>match history_releases(a,units,rows,slots,tags@) {
                    (b,Err(e))=>(b,Err(e)),(b,Ok(next))=>(b,Ok(V::history(next))),
                }
            }}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    one_history_tag(*old(io),units,V::table(&rows),V::reserved(slots),tag@)
        ==(*final(io),match out {Err(e)=>Err(e),Ok(next)=>Ok(V::table(&next))}),
))]
fn recover_history_tag<V: HistoryRow, I: HistorySource<V>>(
    io: &mut I, units: &V, rows: V::Assets, slots: &Reservations<'_>, tag: &str,
) -> RestoreResult<V, V::Assets> {
    let Some(text) = V::part_suffix(tag, "-part-") else { return Ok(rows) };
    let part = V::parse_part(text)?;
    let Some(release) = io.lookup(tag)? else { return Ok(rows) };
    let map = part_assets(&release, tag, "unexpected compiler part")?;
    recover_history_part(units, rows, slots, tag, part, &map)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    history_releases(*old(io),units,V::table(&initial),V::reserved(slots),tags@)
        ==(*final(io),match out {Err(e)=>Err(e),Ok(next)=>Ok(V::table(&next))}),
))]
fn recover_history<V: HistoryRow, I: HistorySource<V>>(
    io: &mut I, units: &V, initial: V::Assets, slots: &Reservations<'_>, tags: Vec<String>,
) -> RestoreResult<V, V::Assets> {
    let mut rows = initial;
    let mut it = tags.into_iter();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant history_releases(*old(io),units,V::table(&initial),V::reserved(slots),tags@)
            ==history_releases(*io,units,V::table(&rows),V::reserved(slots),it.remaining()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(tag) = it.next() else { return Ok(rows) };
        rows = recover_history_tag(io, units, rows, slots, tag.as_str())?;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==history_result(*old(io),plan,entries),
))]
fn read_historical_units<'a, V: HistoryRow + Selection<'a>, I: HistorySource<V>>(
    io: &mut I, plan: &'a V, entries: &V,
) -> RestoreResult<V, V> {
    let units = plan.get_field("compiler_dag").get_field("units");
    let Some(it) = units.selected_entries() else { return Err(V::problem("missing compiler units")) };
    entries.validate_inventory()?;
    let Some(items) = entries.array() else { return Err(V::problem("missing unit inventory")) };
    let mut rows = cached_units(units, items)?;
    let slots = reserve_units::<V>(&rows, it)?;
    if V::has_parts(&slots) {
        let tags = io.historical_tags(plan.get_field("version"), true, false)?;
        rows = recover_history(io, units, rows, &slots, tags)?;
    }
    Ok(V::finish_rows(rows))
}

// Keep the initial cache decision separate from the physical scan. The
// origin map lives for one scan and is indexed by the unprefixed digest.
struct UnitRecovery<V, P> {
    origins: Materialized<V>,
    claims: P,
}

#[cfg(verus_keep_ghost)]
verus! {
trait CheckpointValue:UnitPart+ManifestValue+PackedValue {
    spec fn scoped(self,source_only:bool)->Self;
    spec fn annotated(self,sha:PathText,bytes:u64,tag:PathText)->Self;
    fn scope_units(&mut self,source_only:bool)
        ensures *final(self)==old(self).scoped(source_only);
    fn annotate(self,sha:&str,bytes:u64,tag:&str)->(v:Self)
        ensures v==self.annotated(sha@,bytes,tag@);
    fn find_origin<'a>(map:&'a Materialized<Self>,sha:&str)->(r:Option<&'a Self>)
        ensures match r{
            None=> !Self::index(map).contains_key(sha@),
            Some(v)=>Self::index(map).contains_key(sha@) && Self::index(map)[sha@]==*v,
        };
    fn keep_origin<'a>(map:&'a mut Materialized<Self>,sha:&str,value:Self)->(v:&'a Self)
        requires !Self::index(old(map)).contains_key(sha@),
        ensures Self::index(final(map))==Self::index(old(map)).insert(sha@,value), *v==value;
}

trait CheckpointSource<V:CheckpointValue>:UnitReleases<V>{
    type Physical;
    type Selected;
    spec fn empty_claims()->Self::Physical;
    spec fn count(selected:&Self::Selected)->nat;
    spec fn selection(self,plan:&V,cache:&UnitInventory,claims:&Self::Physical)
        ->(Self,RestoreResult<V,Self::Selected>);
    spec fn candidates(self,plan:&V,report:bool)->(Self,RestoreResult<V,Vec<String>>);
    spec fn fetched(self,id:u64,size:u64,offset:u64,next:u64)->(Self,RestoreResult<V,V>);
    spec fn added(self,claims:Self::Physical,plan:&V,manifest:&V,name:PathText)
        ->(Self,RestoreResult<V,(Self::Physical,V)>);

    fn physical()->(p:Self::Physical) ensures p==Self::empty_claims();
    fn length_of(selected:&Self::Selected)->(n:usize) ensures n==Self::count(selected);
    fn choose(&mut self,plan:&V,cache:&UnitInventory,claims:&Self::Physical)
        ->(r:RestoreResult<V,Self::Selected>) ensures (*final(self),r)==old(self).selection(plan,cache,claims);
    fn tags(&mut self,plan:&V,report:bool)->(r:RestoreResult<V,Vec<String>>)
        ensures (*final(self),r)==old(self).candidates(plan,report);
    fn fetch_origin(&mut self,id:u64,size:u64,offset:u64,next:u64)->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).fetched(id,size,offset,next);
    fn add(&mut self,claims:Self::Physical,plan:&V,manifest:&V,name:&str)
        ->(r:RestoreResult<V,(Self::Physical,V)>)
        ensures (*final(self),r)==old(self).added(claims,plan,manifest,name@);
}

type ClaimState<V,P> = (Map<PathText,V>,P);
type ScanResult<V,I> = (I,Seq<V>,RestoreResult<V,ClaimState<V,<I as CheckpointSource<V>>::Physical>>);
impl<V:CheckpointValue,P> UnitRecovery<V,P> {
    spec fn state(&self)->ClaimState<V,P>{(V::index(&self.origins),self.claims)}
}
spec fn scan_output<V:CheckpointValue,P>(r:RestoreResult<V,UnitRecovery<V,P>>)
    ->RestoreResult<V,ClaimState<V,P>>{
    match r {Err(e)=>Err(e),Ok(found)=>Ok(found.state())}
}
}

#[cfg(not(verus_keep_ghost))]
trait CheckpointValue: UnitPart + ManifestValue + PackedValue {
    fn scope_units(&mut self, source_only: bool);
    fn annotate(self, sha: &str, bytes: u64, tag: &str) -> Self;
    fn find_origin<'a>(map: &'a Materialized<Self>, sha: &str) -> Option<&'a Self>;
    fn keep_origin<'a>(map: &'a mut Materialized<Self>, sha: &str, value: Self) -> &'a Self;
}

#[cfg(not(verus_keep_ghost))]
trait CheckpointSource<V: CheckpointValue>: UnitReleases<V> {
    type Physical;
    type Selected;
    fn physical() -> Self::Physical;
    fn length_of(selected: &Self::Selected) -> usize;
    fn choose(&mut self, plan: &V, cache: &UnitInventory, claims: &Self::Physical)
        -> RestoreResult<V, Self::Selected>;
    fn tags(&mut self, plan: &V, report: bool) -> RestoreResult<V, Vec<String>>;
    fn fetch_origin(&mut self, id: u64, size: u64, offset: u64, next: u64) -> RestoreResult<V, V>;
    fn add(&mut self, claims: Self::Physical, plan: &V, manifest: &V, name: &str)
        -> RestoreResult<V, (Self::Physical, V)>;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn checkpoint_address<'a,V:CheckpointValue>(name:&str,asset:&'a V)
    ->RestoreResult<V,Option<(&'a str,u64)>>{
    let prefix="compiler-shard-".spec_bytes();
    if name.spec_bytes().len()<prefix.len() || name.spec_bytes().take(prefix.len() as int)!=prefix
        || !(asset.at("state"@).as_name() matches Some(s) && s@=="uploaded"@) {Ok(None)}
    else{ match asset.at("digest"@).as_name(){
        None=>Err(V::diagnostic("invalid digest"@)),
        Some(raw)=>{
            let sha=bare_sha::<V>(raw);
            let size=asset.number("size"@);
            if size>0 && archive_hex(sha){Ok(Some((sha,size)))}
            else{Err(V::diagnostic("invalid physical compiler checkpoint address"@))}
        }
    }}
}

spec fn physical_origin<V:CheckpointValue,I:CheckpointSource<V>>(
    io:I,prior:Map<PathText,V>,asset:&V,sha:PathText,size:u64,
)->(I,RestoreResult<V,V>){
    if prior.contains_key(sha){(io,Ok(prior[sha]))}
    else{
        let id=asset.number("id"@);
        if id==0 {(io,Err(V::diagnostic("invalid GitHub id"@)))}
        else{io.fetched(id,if size>134217728 {134217728} else {size},0,32768)}
    }
}
spec fn checkpoint_asset<V:CheckpointValue,I:CheckpointSource<V>>(
    io:I,plan:&V,parts:Seq<V>,prior:ClaimState<V,I::Physical>,tag:PathText,name:&str,asset:&V,
)->ScanResult<V,I>{
    match checkpoint_address(name,asset){
        Err(e)=>(io,parts,Err(e)), Ok(None)=>(io,parts,Ok(prior)),
        Ok(Some((sha,size)))=>match physical_origin(io,prior.0,asset,sha@,size){
            (a,Err(e))=>(a,parts,Err(e)),
            (a,Ok(manifest))=>match a.added(prior.1,plan,&manifest,name@){
                (b,Err(e))=>(b,parts,Err(e)),
                (b,Ok((claims,row)))=>(b,parts.push(row.annotated(sha@,size,tag)),Ok((prior.0.insert(sha@,manifest),claims))),
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==checkpoint_address(name,asset)))]
fn unit_checkpoint<'a, V: CheckpointValue>(
    name: &str, asset: &'a V,
) -> RestoreResult<V, Option<(&'a str, u64)>> {
    let prefix = "compiler-shard-".as_bytes();
    let bytes = name.as_bytes();
    if bytes.len() < prefix.len() || !equal_bytes(&bytes[..prefix.len()], prefix)
        || !matches!(asset.text_field("state"), Some(s) if s == "uploaded")
    {
        return Ok(None);
    }
    let Some(raw) = asset.text_field("digest") else { return Err(V::problem("invalid digest")) };
    let sha = part_digest::<V>(raw);
    let size = asset.number_field("size");
    if !receipt_metadata(true, size, sha.as_bytes()) {
        return Err(V::problem("invalid physical compiler checkpoint address"));
    }
    Ok(Some((sha, size)))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),final(parts)@,scan_output(out))==checkpoint_asset(
        *old(io),plan,old(parts)@,prior.state(),tag@,name,asset),
))]
fn record_checkpoint<V: CheckpointValue, I: CheckpointSource<V>>(
    io: &mut I, plan: &V, parts: &mut Vec<V>, prior: UnitRecovery<V, I::Physical>,
    tag: &str, name: &str, asset: &V,
) -> RestoreResult<V, UnitRecovery<V, I::Physical>> {
    let Some((sha, size)) = unit_checkpoint(name, asset)? else { return Ok(prior) };
    let UnitRecovery { mut origins, claims } = prior;
    let manifest = match V::find_origin(&origins, sha) {
        Some(value) => {
            #[cfg(verus_keep_ghost)]
            proof! { assert(V::index(&origins).insert(sha@,*value)==V::index(&origins)); }
            value
        }
        None => {
            let Some(id) = github_id(asset.number_field("id")) else {
                return Err(V::problem("invalid GitHub id"));
            };
            let value = io.fetch_origin(id, size.min(LIMIT), 0, 32768)?;
            V::keep_origin(&mut origins, sha, value)
        }
    };
    let (claims, row) = io.add(claims, plan, manifest, name)?;
    parts.push(row.annotate(sha, size, tag));
    Ok(UnitRecovery { origins, claims })
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn checkpoint_assets<V:CheckpointValue,I:CheckpointSource<V>>(
    io:I,plan:&V,parts:Seq<V>,prior:ClaimState<V,I::Physical>,tag:PathText,left:UnitItems<V>,
)->ScanResult<V,I> decreases left.len(){
    if left.len()==0 {(io,parts,Ok(prior))}
    else{match checkpoint_asset(io,plan,parts,prior,tag,left[0].0,left[0].1){
        (a,p,Err(e))=>(a,p,Err(e)),
        (a,p,Ok(next))=>checkpoint_assets(a,plan,p,next,tag,left.drop_first()),
    }}
}
spec fn checkpoint_tag<V:CheckpointValue,I:CheckpointSource<V>>(
    io:I,plan:&V,parts:Seq<V>,prior:ClaimState<V,I::Physical>,tag:PathText,
)->ScanResult<V,I>{
    match io.released(tag){
        (a,Err(e))=>(a,parts,Err(e)), (a,Ok(None))=>(a,parts,Ok(prior)),
        (a,Ok(Some(release)))=>match part_index(&release,tag,"unexpected checkpoint release"@){
            Err(e)=>(a,parts,Err(e)), Ok(files)=>checkpoint_assets(a,plan,parts,prior,tag,files),
        },
    }
}
spec fn checkpoint_tags<V:CheckpointValue,I:CheckpointSource<V>>(
    io:I,plan:&V,parts:Seq<V>,prior:ClaimState<V,I::Physical>,left:Seq<String>,
)->ScanResult<V,I> decreases left.len(){
    if left.len()==0 {(io,parts,Ok(prior))}
    else{match checkpoint_tag(io,plan,parts,prior,left[0]@){
        (a,p,Err(e))=>(a,p,Err(e)),
        (a,p,Ok(next))=>checkpoint_tags(a,plan,p,next,left.drop_first()),
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),final(parts)@,scan_output(out))==checkpoint_tag(
        *old(io),plan,old(parts)@,initial.state(),tag@),
))]
fn scan_checkpoint<V: CheckpointValue, I: CheckpointSource<V>>(
    io: &mut I, plan: &V, parts: &mut Vec<V>, initial: UnitRecovery<V, I::Physical>, tag: &str,
) -> RestoreResult<V, UnitRecovery<V, I::Physical>> {
    let Some(release) = io.lookup(tag)? else { return Ok(initial) };
    let map = part_assets(&release, tag, "unexpected checkpoint release")?;
    let mut it = V::first_asset(&map);
    let mut state = initial;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant checkpoint_tag(*old(io),plan,old(parts)@,initial.state(),tag@)
            ==checkpoint_assets(*io,plan,parts@,state.state(),tag@,V::pending_assets(&it)),
        decreases V::pending_assets(&it).len(),
    ))]
    loop {
        let Some((name, asset)) = V::take_asset(&mut it) else { return Ok(state) };
        state = record_checkpoint(io, plan, parts, state, tag, name, asset)?;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),final(parts)@,scan_output(out))==checkpoint_tags(
        *old(io),plan,old(parts)@,initial.state(),tags@),
))]
fn scan_checkpoints<V: CheckpointValue, I: CheckpointSource<V>>(
    io: &mut I, plan: &V, parts: &mut Vec<V>, initial: UnitRecovery<V, I::Physical>, tags: Vec<String>,
) -> RestoreResult<V, UnitRecovery<V, I::Physical>> {
    let mut state = initial;
    let mut it = tags.into_iter();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant checkpoint_tags(*old(io),plan,old(parts)@,initial.state(),tags@)
            ==checkpoint_tags(*io,plan,parts@,state.state(),it.remaining()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(tag) = it.next() else { return Ok(state) };
        state = scan_checkpoint(io, plan, parts, state, tag.as_str())?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn coherent_result<V:CheckpointValue,I:CheckpointSource<V>>(
    io:I,plan:&V,entries:&V,parts:Seq<V>,
)->(I,Seq<V>,RestoreResult<V,I::Selected>){
    match compiler_count(plan){
        Err(e)=>(io,parts,Err(e)),
        Ok(count)=>match entries.validated(){
            Err(e)=>(io,parts,Err(e)),
            Ok(cache)=>{
                let claims=I::empty_claims();
                match io.selection(plan,&cache,&claims){
                    (a,Err(e))=>(a,parts,Err(e)),
                    (a,Ok(first))=>if I::count(&first)==count {(a,parts,Ok(first))}
                    else{match a.candidates(plan,false){
                        (b,Err(e))=>(b,parts,Err(e)),
                        (b,Ok(tags))=>match checkpoint_tags(b,plan,parts,(Map::empty(),claims),tags@){
                            (c,p,Err(e))=>(c,p,Err(e)),
                            (c,p,Ok((_,found)))=>{
                                let (d,r)=c.selection(plan,&cache,&found);
                                (d,p,r)
                            },
                        }
                    }}
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    *final(plan)==(*old(plan)).scoped(true),
    (*final(io),final(parts)@,out)==coherent_result(*old(io),final(plan),entries,old(parts)@),
))]
fn read_coherent_units<V: CheckpointValue, I: CheckpointSource<V>>(
    io: &mut I, plan: &mut V, entries: &V, parts: &mut Vec<V>,
) -> RestoreResult<V, I::Selected> {
    plan.scope_units(true);
    let count = compiler_unit_count(plan)?;
    let cache = entries.validate_inventory()?;
    let claims = I::physical();
    let first = io.choose(plan, &cache, &claims)?;
    if I::length_of(&first) == count {
        return Ok(first);
    }
    let found = {
        let state = UnitRecovery { origins: V::blank(), claims };
        let tags = io.tags(plan, false)?;
        scan_checkpoints(io, plan, parts, state, tags)?.claims
    };
    io.choose(plan, &cache, &found)
}

// A missing DAG or a DAG object without units means no receipts. Malformed
// values, including explicit null, still go through the existing unit reader.
#[cfg(verus_keep_ghost)]
verus! {
trait ReceiptSource<V:ManifestValue>:Sized {
    type Selected;
    spec fn empty_rows()->V;
    spec fn listed(self,plan:&V)->(Self,RestoreResult<V,V>);
    spec fn chosen(self,plan:V,entries:&V,parts:Seq<V>)->(Self,V,Seq<V>,RestoreResult<V,Self::Selected>);
    spec fn completed(self,plan:&V,selected:&Self::Selected,entries:&V,parts:Seq<V>)
        ->(Self,RestoreResult<V,V>);
    spec fn previous(self,plan:&V,entries:&V)->(Self,RestoreResult<V,V>);
    spec fn verified(self,source:PathText)->(Self,RestoreResult<V,()>);
    spec fn serialized(self,rows:&V)->(Self,RestoreResult<V,Vec<u8>>);

    fn empty()->(v:V) ensures v==Self::empty_rows();
    fn entries(&mut self,plan:&V)->(r:RestoreResult<V,V>) ensures (*final(self),r)==old(self).listed(plan);
    fn select(&mut self,plan:&mut V,entries:&V,parts:&mut Vec<V>)->(r:RestoreResult<V,Self::Selected>)
        ensures (*final(self),*final(plan),final(parts)@,r)==old(self).chosen(*old(plan),entries,old(parts)@);
    fn complete(&mut self,plan:&V,selected:&Self::Selected,entries:&V,parts:&[V])->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).completed(plan,selected,entries,parts@);
    fn historical(&mut self,plan:&V,entries:&V)->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).previous(plan,entries);
    fn checkout(&mut self,source:&str)->(r:RestoreResult<V,()>)
        ensures (*final(self),r)==old(self).verified(source@);
    fn encode(&mut self,rows:&V)->(r:RestoreResult<V,Vec<u8>>)
        ensures (*final(self),r)==old(self).serialized(rows);
}

spec fn receipt_rows<V:ManifestValue,I:ReceiptSource<V>>(io:I,plan:V)->(I,RestoreResult<V,V>){
    let dag=plan.at("compiler_dag"@);
    if plan.item("compiler_dag"@) is None || (dag.object() && dag.item("units"@) is None) {
        (io,Ok(I::empty_rows()))
    }else{
        match io.listed(&plan) {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(entries))=>if dag.at("coherent"@).shape()==JsonShape::Bool(true) {
                match a.chosen(plan,&entries,Seq::empty()) {
                    (b,_,_,Err(e))=>(b,Err(e)),
                    (b,updated,parts,Ok(selected))=>b.completed(&updated,&selected,&entries,parts),
                }
            }else{a.previous(&plan,&entries)}
        }
    }
}

spec fn receipt_result<V:ManifestValue,I:ReceiptSource<V>>(io:I,input:RestoreResult<V,(String,V)>)
    ->(I,RestoreResult<V,Vec<u8>>){
    match input {
        Err(e)=>(io,Err(e)),
        Ok((source,plan))=>match receipt_rows(io,plan) {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(rows))=>match a.verified(source@) {
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(()))=>b.serialized(&rows),
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait ReceiptSource<V: ManifestValue> {
    type Selected;
    fn empty() -> V;
    fn entries(&mut self, plan: &V) -> RestoreResult<V, V>;
    fn select(&mut self, plan: &mut V, entries: &V, parts: &mut Vec<V>) -> RestoreResult<V, Self::Selected>;
    fn complete(&mut self, plan: &V, selected: &Self::Selected, entries: &V, parts: &[V]) -> RestoreResult<V, V>;
    fn historical(&mut self, plan: &V, entries: &V) -> RestoreResult<V, V>;
    fn checkout(&mut self, source: &str) -> RestoreResult<V, ()>;
    fn encode(&mut self, rows: &V) -> RestoreResult<V, Vec<u8>>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==receipt_result(*old(io),input),
))]
fn read_unit_receipts<V: ManifestValue, I: ReceiptSource<V>>(
    io: &mut I, input: RestoreResult<V, (String, V)>,
) -> RestoreResult<V, Vec<u8>> {
    let (source, mut plan) = input?;
    let result = if !plan.has_field("compiler_dag")
        || (plan.get_field("compiler_dag").is_map() && !plan.get_field("compiler_dag").has_field("units"))
    {
        I::empty()
    } else {
        let entries = io.entries(&plan)?;
        if matches!(plan.get_field("compiler_dag").get_field("coherent").json_shape(), JsonShape::Bool(true)) {
            let mut parts = Vec::new();
            let selected = io.select(&mut plan, &entries, &mut parts)?;
            io.complete(&plan, &selected, &entries, &parts)?
        } else {
            io.historical(&plan, &entries)?
        }
    };
    io.checkout(&source)?;
    io.encode(&result)
}

// A successful write_all says nothing about eventual delivery. A failed
// write can already have transferred a prefix of the supplied bytes.
#[cfg(verus_keep_ghost)]
verus! {
trait ReceiptSink<E>:Sized {
    spec fn written(self,data:Seq<u8>)->(Self,Result<(),E>);
    spec fn reported(self,e:E)->Self;
    fn write(&mut self,data:&[u8])->(r:Result<(),E>)
        ensures (*final(self),r)==old(self).written(data@);
    fn error(&mut self,e:E)
        ensures *final(self)==old(self).reported(e);
}
}

#[cfg(not(verus_keep_ghost))]
trait ReceiptSink<E> {
    fn write(&mut self, data: &[u8]) -> Result<(), E>;
    fn error(&mut self, e: E);
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
    (*final(io),code)==match input {
        Err(e)=>(old(io).reported(e),1u8),
        Ok(bytes)=>match old(io).written(bytes@) {
            (a,Ok(()))=>(a,0u8),
            (a,Err(e))=>(a.reported(e),1u8),
        }
    },
))]
fn output_receipts<E, I: ReceiptSink<E>>(io: &mut I, input: Result<Vec<u8>, E>) -> u8 {
    let result = match input {
        Ok(bytes) => io.write(&bytes),
        Err(e) => Err(e),
    };
    match result {
        Ok(()) => 0,
        Err(e) => {
            io.error(e);
            1
        }
    }
}

// Both kinds pass through this reader. It does not perform a compiler
// checkout check or reinterpret the caller's source_only flag.
struct PartialPlan<'a> {
    report: bool,
    tag: &'a str,
    source: &'a str,
    mathlib: &'a str,
}

type ExpectedParts<'a, V> = std::collections::BTreeMap<String, (&'a String, V)>;
type PartialFlags<'a> = std::collections::BTreeSet<&'a String>;
type PartialRows<'a, V> = std::collections::BTreeMap<&'a String, V>;

#[cfg(verus_keep_ghost)]
verus! {
type Expected<'a,V> = Map<PathText,(&'a String,V)>;
type Found<'a,V> = Map<&'a String,V>;

trait PartialRow:UnitPart+OverlayOutput {
    spec fn targets<'a>(map:&ExpectedParts<'a,Self>)->Expected<'a,Self>;
    spec fn renamed(&self,key:PathText,asset:PathText)->Self;
    spec fn received(&self,tag:PathText,size:&Self,digest:PathText)->Self;
    spec fn collision(name:PathText)->Self::Fault;
    spec fn sorted<'a>(rows:Found<'a,Self>)->Seq<&'a String>;
    spec fn json_rows(rows:Found<Self>)->RestoreResult<Self,Self>;

    fn no_parts<'a>()->(m:ExpectedParts<'a,Self>) ensures Self::targets(&m)==Map::empty();
    fn target<'a,'b>(m:&'b ExpectedParts<'a,Self>,asset:&str)->(r:Option<&'b (&'a String,Self)>)
        ensures match r{
            None=>!Self::targets(m).contains_key(asset@),
            Some(t)=>Self::targets(m).contains_key(asset@) && *t==Self::targets(m)[asset@],
        };
    fn expect_part<'a>(m:&mut ExpectedParts<'a,Self>,asset:String,name:&'a String,row:Self)
        ensures Self::targets(final(m))==Self::targets(old(m)).insert(asset@,(name,row));
    fn legacy_part(&self,key:&str,asset:&str)->(row:Self) ensures row==self.renamed(key@,asset@);
    fn receipt(&self,tag:&str,size:&Self,digest:&str)->(row:Self)
        ensures row==self.received(tag@,size,digest@),
            row.at("version"@).as_name() matches Some(s) && s@==tag@,
            row.at("sha256"@).as_name() matches Some(s) && s@==digest@;
    fn first_part<'a,'b>(rows:&'b mut PartialRows<'a,Self>,name:&'a String,candidate:Self)->(row:&'b Self)
        ensures if old(rows)@.contains_key(name){final(rows)@==old(rows)@ && *row==old(rows)@[name]}
            else{final(rows)@==old(rows)@.insert(name,candidate) && *row==candidate};
    fn first_owner<'a,'b>(rows:&'b mut PartialRows<'a,Self>,name:&'a String,candidate:&Self)->(row:&'b Self)
        ensures if old(rows)@.contains_key(name){final(rows)@==old(rows)@ && *row==old(rows)@[name]}
            else{final(rows)@==old(rows)@.insert(name,*candidate) && *row==*candidate};
    fn owns_part<'a>(rows:&PartialRows<'a,Self>,name:&'a String)->(b:bool) ensures b==rows@.contains_key(name);
    fn flag<'a>(flags:&mut PartialFlags<'a>,name:&'a String) ensures final(flags)@==old(flags)@.insert(name);
    fn flagged<'a>(flags:&PartialFlags<'a>,name:&'a String)->(b:bool) ensures b==flags@.contains(name);
    fn part_names<'a>(rows:&PartialRows<'a,Self>)->(names:Vec<&'a String>)
        ensures names@==Self::sorted(rows@), names@.to_set()==rows@.dom(),
            forall|i:int,j:int| 0<=i<j<names.len() ==>
                (#[trigger] names@[i])@!=(#[trigger] names@[j])@ &&
                crate::compiler_keys::runtime::before(names@[i]@,names@[j]@);
    fn conflict(name:&str)->(e:Self::Fault) ensures e==Self::collision(name@);
    fn remove_owner<'a>(rows:&mut PartialRows<'a,Self>,name:&'a String)->(r:Option<Self>)
        ensures final(rows)@==old(rows)@.remove(name),
            r==if old(rows)@.contains_key(name){Some(old(rows)@[name])}else{None};
    fn replace_part<'a>(rows:&mut PartialRows<'a,Self>,name:&'a String,row:Self)
        ensures final(rows)@==old(rows)@.insert(name,row);
    fn finish_parts(rows:PartialRows<Self>)->(r:RestoreResult<Self,Self>) ensures r==Self::json_rows(rows@);
}

spec fn partial_tag(tag:&str,source:&str,report:bool)->bool{
    let t=tag.spec_bytes();
    let s=source.spec_bytes();
    let p="lean-modules-".spec_bytes();
    let tail=if report {"-report".spec_bytes()}else{"".spec_bytes()};
    &&& s.len()==40
    &&& forall|i:int| 0<=i<40 ==> 48<=(#[trigger] s[i])<=57 || 97<=s[i]<=102
    &&& p.len()<=t.len()
    &&& t.subrange(0,p.len() as int)==p
    &&& {
        let rest=t.subrange(p.len() as int,t.len() as int);
        &&& rest.len()==s.len()+tail.len()
        &&& rest.subrange(0,s.len() as int)==s
        &&& rest.subrange(s.len() as int,rest.len() as int)==tail
    }
}

spec fn partial_plan<V:ReleaseRow>(plan:&V)->RestoreResult<V,PartialPlan>{
    match plan.at("kind"@).as_name(){
        None=>Err(V::diagnostic("invalid kind"@)),
        Some(kind)=>if kind@!="compiler"@ && kind@!="report"@{Err(V::diagnostic("invalid publication kind"@))}
        else{match plan.at("version"@).as_name(){
            None=>Err(V::diagnostic("invalid version"@)),
            Some(tag)=>match plan.at("source"@).as_name(){
                None=>Err(V::diagnostic("invalid source"@)),
                Some(source)=>{
                    let report=kind@=="report"@;
                    if (plan.at("schema"@).as_name() matches Some(s) && s@=="lean-module-shards-v1"@)
                        && partial_tag(tag,source,report){
                        match plan.at("mathlib"@).as_name(){
                            None=>Err(V::diagnostic("invalid mathlib"@)),
                            Some(mathlib)=>Ok(PartialPlan{report,tag,source,mathlib}),
                        }
                    }else{Err(V::diagnostic("invalid publication plan"@))}
                }
            }
        }}
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PartialRow: UnitPart + OverlayOutput {
    fn no_parts<'a>() -> ExpectedParts<'a, Self>;
    fn target<'a, 'b>(m: &'b ExpectedParts<'a, Self>, asset: &str) -> Option<&'b (&'a String, Self)>;
    fn expect_part<'a>(m: &mut ExpectedParts<'a, Self>, asset: String, name: &'a String, row: Self);
    fn legacy_part(&self, key: &str, asset: &str) -> Self;
    fn receipt(&self, tag: &str, size: &Self, digest: &str) -> Self;
    fn first_part<'a, 'b>(rows: &'b mut PartialRows<'a, Self>, name: &'a String, candidate: Self) -> &'b Self;
    fn first_owner<'a, 'b>(rows: &'b mut PartialRows<'a, Self>, name: &'a String, candidate: &Self) -> &'b Self;
    fn owns_part<'a>(rows: &PartialRows<'a, Self>, name: &'a String) -> bool;
    fn flag<'a>(flags: &mut PartialFlags<'a>, name: &'a String);
    fn flagged<'a>(flags: &PartialFlags<'a>, name: &'a String) -> bool;
    fn part_names<'a>(rows: &PartialRows<'a, Self>) -> Vec<&'a String>;
    fn conflict(name: &str) -> Self::Fault;
    fn remove_owner<'a>(rows: &mut PartialRows<'a, Self>, name: &'a String) -> Option<Self>;
    fn replace_part<'a>(rows: &mut PartialRows<'a, Self>, name: &'a String, row: Self);
    fn finish_parts(rows: PartialRows<Self>) -> RestoreResult<Self, Self>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==partial_plan(plan)))]
fn read_partial_plan<V: ReleaseRow>(plan: &V) -> RestoreResult<V, PartialPlan<'_>> {
    let Some(kind) = plan.text_field("kind") else { return Err(V::problem("invalid kind")) };
    #[cfg(verus_keep_ghost)]
    proof! { reveal_strlit("compiler"); reveal_strlit("report"); }
    let report = if kind == "compiler" { false } else if kind == "report" { true }
        else { return Err(V::problem("invalid publication kind")) };
    let Some(tag) = plan.text_field("version") else { return Err(V::problem("invalid version")) };
    let Some(source) = plan.text_field("source") else { return Err(V::problem("invalid source")) };
    if !matches!(plan.text_field("schema"), Some(s) if s == "lean-module-shards-v1")
        || !crate::publication_policy::addressed_tag(tag.as_bytes(), source.as_bytes(), report)
    {
        return Err(V::problem("invalid publication plan"));
    }
    let Some(mathlib) = plan.text_field("mathlib") else { return Err(V::problem("invalid mathlib")) };
    Ok(PartialPlan { report, tag, source, mathlib })
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn expected_parts<'a,V:PartialRow>(
    p:PartialPlan,prior:Expected<'a,V>,left:ManifestRows<'a,V>,
)->RestoreResult<V,Expected<'a,V>> decreases left.len() {
    if left.len()==0 {Ok(prior)} else {
        let (key,row)=left[0];
        match row.at("fingerprint"@).as_name(){
            None=>Err(V::diagnostic("invalid fingerprint"@)),
            Some(fp)=>if !archive_hex(fp){Err(V::diagnostic("invalid planned fingerprint"@))}
                else{match row.at("asset"@).as_name(){
                    None=>Err(V::diagnostic("invalid asset"@)),
                    Some(file)=>{
                        let current=prior.insert(file@,(key,*row));
                        let k=p.mathlib@+"-"@+key@;
                        let older=k+".tar.gz"@;
                        let next=if !p.report && row.item("assembly"@) is None && !current.contains_key(older){
                            current.insert(older,(key,row.renamed(k,older)))
                        }else{current};
                        expected_parts(p,next,left.drop_first())
                    },
                }}
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    expected_parts(*p,Map::empty(),V::unread(&initial))==match out {
        Err(e)=>Err(e),Ok(m)=>Ok(V::targets(&m)),
    },
))]
fn expected_shards<'a, V: PartialRow + Selection<'a>>(
    p: &PartialPlan, initial: V::Cursor,
) -> RestoreResult<V, ExpectedParts<'a, V>> {
    let mut expected = V::no_parts();
    let mut it = initial;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant expected_parts(*p,Map::empty(),V::unread(&initial))
            ==expected_parts(*p,V::targets(&expected),V::unread(&it)),
        decreases V::unread(&it).len(),
    ))]
    loop {
        let Some((key, row)) = V::next_selected(&mut it) else { return Ok(expected) };
        let Some(fp) = row.text_field("fingerprint") else { return Err(V::problem("invalid fingerprint")) };
        if !lowercase_hex(fp.as_bytes(), 64) {
            return Err(V::problem("invalid planned fingerprint"));
        }
        let Some(file) = row.text_field("asset") else { return Err(V::problem("invalid asset")) };
        V::expect_part(&mut expected, file.to_string(), key, row.copy_row());
        if !p.report && !row.has_field("assembly") {
            let mut base = p.mathlib.to_string();
            base.push_str("-");
            base.push_str(key.as_str());
            let mut legacy = base.clone();
            legacy.push_str(".tar.gz");
            if V::target(&expected, legacy.as_str()).is_none() {
                let other = row.legacy_part(base.as_str(), legacy.as_str());
                V::expect_part(&mut expected, legacy, key, other);
            }
        }
    }
}

struct Partials<'a, V> {
    receipts: PartialRows<'a, V>,
    owned: PartialRows<'a, V>,
    different: PartialFlags<'a>,
    disputed: PartialFlags<'a>,
}

#[cfg(verus_keep_ghost)]
verus! {
trait PartialRead<V:PartialRow>:UnitReleases<V>{
    spec fn listed(self,plan:&V,report:bool)->(Self,RestoreResult<V,Vec<String>>);
    spec fn checked(self,asset:&V,fp:PathText)->(Self,RestoreResult<V,bool>);
    spec fn reference(self,owner:PathText)->(Self,RestoreResult<V,V>);
    fn tags(&mut self,plan:&V,report:bool)->(r:RestoreResult<V,Vec<String>>)
        ensures (*final(self),r)==old(self).listed(plan,report);
    fn header(&mut self,asset:&V,fp:&str)->(r:RestoreResult<V,bool>)
        ensures (*final(self),r)==old(self).checked(asset,fp@);
    fn tag_ref(&mut self,owner:&str)->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).reference(owner@);
}

struct Observed<'a,V>{
    receipts:Found<'a,V>,
    owned:Found<'a,V>,
    different:Set<&'a String>,
    disputed:Set<&'a String>,
}
impl<'a,V> Partials<'a,V> {
    spec fn view(&self)->Observed<'a,V>{
        Observed{receipts:self.receipts@,owned:self.owned@,different:self.different@,disputed:self.disputed@}
    }
}
spec fn first_seen<'a,V:PartialRow>(
    prior:Found<'a,V>,changed:Set<&'a String>,name:&'a String,row:V,sha:PathText,
)->(Found<'a,V>,Set<&'a String>){
    if prior.contains_key(name) {
        (prior,if prior[name].at("sha256"@).as_name() matches Some(s) && s@==sha {changed}
            else{changed.insert(name)})
    }else{(prior.insert(name,row),changed)}
}

spec fn belongs(p:PartialPlan,owner:PathText)->bool {
    let prefix=vstd::utf8::encode_utf8(p.tag@+"-part-"@);
    p.report && (owner==p.tag@ || prefix.is_prefix_of(vstd::utf8::encode_utf8(owner)))
}

spec fn remember_part<'a,V:PartialRow>(
    prior:Observed<'a,V>,p:PartialPlan,owner:PathText,name:&'a String,row:&V,asset:&V,sha:&str,
)->Observed<'a,V>{
    let candidate=row.received(owner,asset.at("size"@),sha@);
    let (owned,disputed)=if belongs(p,owner){
        first_seen(prior.owned,prior.disputed,name,candidate,sha@)
    }else{(prior.owned,prior.disputed)};
    let (receipts,different)=first_seen(prior.receipts,prior.different,name,candidate,sha@);
    Observed{receipts,owned,different,disputed}
}

spec fn admitted_digest<V:PartialRow>(asset:&V)->Option<&str>{
    match asset.at("digest"@).as_name(){
        None=>None,
        Some(raw)=>{
            let sha=bare_sha::<V>(raw);
            if (asset.at("state"@).as_name() matches Some(s) && s@=="uploaded"@)
                && asset.number("size"@)>0 && archive_hex(sha) {Some(sha)}else{None}
        }
    }
}
type ObservedResult<'a,V,I>=(I,RestoreResult<V,Observed<'a,V>>);
spec fn observe_result<'a,V:PartialRow>(r:RestoreResult<V,Partials<'a,V>>)->RestoreResult<V,Observed<'a,V>>{
    match r{Err(e)=>Err(e),Ok(state)=>Ok(state@)}
}

spec fn observed_part<'a,V:PartialRow,I:PartialRead<V>>(
    io:I,prior:Observed<'a,V>,p:PartialPlan,expected:Expected<'a,V>,owner:PathText,file:PathText,asset:&V,
)->ObservedResult<'a,V,I>{
    if !expected.contains_key(file){(io,Ok(prior))}
    else{match admitted_digest(asset){
        None=>(io,Ok(prior)),
        Some(sha)=>{
            let (name,row)=expected[file];
            match row.at("fingerprint"@).as_name(){
                None=>(io,Err(V::diagnostic("invalid fingerprint"@))),
                Some(fp)=>match io.checked(asset,fp@){
                    (a,Err(e))=>(a,Err(e)),(a,Ok(false))=>(a,Ok(prior)),
                    (a,Ok(true))=>(a,Ok(remember_part(prior,p,owner,name,&row,asset,sha))),
                },
            }
        }
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait PartialRead<V: PartialRow>: UnitReleases<V> {
    fn tags(&mut self, plan: &V, report: bool) -> RestoreResult<V, Vec<String>>;
    fn header(&mut self, asset: &V, fp: &str) -> RestoreResult<V, bool>;
    fn tag_ref(&mut self, owner: &str) -> RestoreResult<V, V>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==admitted_digest(asset)))]
fn partial_digest<V: PartialRow>(asset: &V) -> Option<&str> {
    let raw = asset.text_field("digest")?;
    let digest = part_digest::<V>(raw);
    if receipt_metadata(
        matches!(asset.text_field("state"), Some(s) if s == "uploaded"),
        asset.number_field("size"),
        digest.as_bytes(),
    ) {
        Some(digest)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    requires candidate.at("sha256"@).as_name() matches Some(s) && s@==sha@,
    ensures (final(rows)@,final(changed)@)==first_seen(old(rows)@,old(changed)@,name,candidate,sha@),
))]
fn record_part<'a, V: PartialRow>(
    rows: &mut PartialRows<'a, V>, changed: &mut PartialFlags<'a>, name: &'a String, candidate: V, sha: &str,
) {
    let first = V::first_part(rows, name, candidate);
    if !matches!(first.text_field("sha256"), Some(s) if s == sha) {
        V::flag(changed, name);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires prefix@==p.tag@+"-part-"@,
    ensures (*final(io),observe_result(out))==observed_part(
        *old(io),prior@,*p,V::targets(expected),owner@,file@,asset),
))]
fn observe_partial<'a, V: PartialRow, I: PartialRead<V>>(
    io: &mut I, prior: Partials<'a, V>, p: &PartialPlan, expected: &ExpectedParts<'a, V>,
    owner: &str, prefix: &str, file: &str, asset: &V,
) -> RestoreResult<V, Partials<'a, V>> {
    let mut prior = prior;
    let Some((name, row)) = V::target(expected, file) else { return Ok(prior) };
    let Some(sha) = partial_digest(asset) else { return Ok(prior) };
    let Some(fp) = row.text_field("fingerprint") else { return Err(V::problem("invalid fingerprint")) };
    if !io.header(asset, fp)? {
        return Ok(prior);
    }
    let candidate = row.receipt(owner, asset.get_field("size"), sha);
    let bytes = owner.as_bytes();
    let start = prefix.as_bytes();
    if p.report && (owner == p.tag
        || (bytes.len() >= start.len() && equal_bytes(&bytes[..start.len()], start)))
    {
        let owned = V::first_owner(&mut prior.owned, name, &candidate);
        if !matches!(owned.text_field("sha256"), Some(s) if s == sha) {
            V::flag(&mut prior.disputed, name);
        }
    }
    record_part(&mut prior.receipts, &mut prior.different, name, candidate, sha);
    Ok(prior)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn observed_assets<'a,V:PartialRow,I:PartialRead<V>>(
    io:I,prior:Observed<'a,V>,p:PartialPlan,expected:Expected<'a,V>,owner:PathText,left:UnitItems<V>,
)->ObservedResult<'a,V,I> decreases left.len(){
    if left.len()==0{(io,Ok(prior))}
    else{match observed_part(io,prior,p,expected,owner,left[0].0@,left[0].1){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(next))=>observed_assets(a,next,p,expected,owner,left.drop_first()),
    }}
}
spec fn observed_release<'a,V:PartialRow,I:PartialRead<V>>(
    io:I,prior:Observed<'a,V>,p:PartialPlan,expected:Expected<'a,V>,owner:PathText,
)->ObservedResult<'a,V,I>{
    match io.released(owner){
        (a,Err(e))=>(a,Err(e)),(a,Ok(None))=>(a,Ok(prior)),
        (a,Ok(Some(release)))=>match part_index(&release,owner,"unexpected module release"@){
            Err(e)=>(a,Err(e)),Ok(items)=>observed_assets(a,prior,p,expected,owner,items),
        },
    }
}
spec fn observed_tags_in_order<'a,V:PartialRow,I:PartialRead<V>>(
    io:I,prior:Observed<'a,V>,p:PartialPlan,expected:Expected<'a,V>,left:Seq<String>,
)->ObservedResult<'a,V,I> decreases left.len(){
    if left.len()==0{(io,Ok(prior))}
    else{match observed_release(io,prior,p,expected,left[0]@){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(next))=>observed_tags_in_order(a,next,p,expected,left.drop_first()),
    }}
}
spec fn no_receipts<'a,V>()->Observed<'a,V>{
    Observed{receipts:Map::empty(),owned:Map::empty(),different:Set::empty(),disputed:Set::empty()}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires prefix@==p.tag@+"-part-"@,
    ensures (*final(io),observe_result(out))==observed_release(*old(io),prior@,*p,V::targets(expected),owner@),
))]
fn read_partial_release<'a, V: PartialRow, I: PartialRead<V>>(
    io: &mut I, prior: Partials<'a, V>, p: &PartialPlan, expected: &ExpectedParts<'a, V>,
    owner: &str, prefix: &str,
) -> RestoreResult<V, Partials<'a, V>> {
    let Some(release) = io.lookup(owner)? else { return Ok(prior) };
    let index = part_assets(&release, owner, "unexpected module release")?;
    let mut it = V::first_asset(&index);
    let mut state = prior;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant prefix@==p.tag@+"-part-"@,
            observed_release(*old(io),prior@,*p,V::targets(expected),owner@)
                ==observed_assets(*io,state@,*p,V::targets(expected),owner@,V::pending_assets(&it)),
        decreases V::pending_assets(&it).len(),
    ))]
    loop {
        let Some((name, asset)) = V::take_asset(&mut it) else { return Ok(state) };
        state = observe_partial(io, state, p, expected, owner, prefix, name, asset)?;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),observe_result(out))==observed_tags_in_order(*old(io),no_receipts(),*p,V::targets(expected),tags@),
))]
fn collect_partials<'a, V: PartialRow, I: PartialRead<V>>(
    io: &mut I, p: &PartialPlan, expected: &ExpectedParts<'a, V>, tags: &[String],
) -> RestoreResult<V, Partials<'a, V>> {
    let mut state = Partials {
        receipts: PartialRows::new(),
        owned: PartialRows::new(),
        different: PartialFlags::new(),
        disputed: PartialFlags::new(),
    };
    let mut prefix = p.tag.to_string();
    prefix.push_str("-part-");
    let mut rest = tags;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant prefix@==p.tag@+"-part-"@,
            observed_tags_in_order(*old(io),no_receipts(),*p,V::targets(expected),tags@)
                ==observed_tags_in_order(*io,state@,*p,V::targets(expected),rest@),
        decreases rest.len(),
    ))]
    while !rest.is_empty() {
        state = read_partial_release(io, state, p, expected, rest[0].as_str(), prefix.as_str())?;
        rest = &rest[1..];
    }
    Ok(state)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn owner_verified<V:PartialRow,I:PartialRead<V>>(
    io:I,owner:PathText,source:&str,
)->(I,RestoreResult<V,()>){
    match io.reference(owner){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(value))=>{
            let object=value.at("object"@);
            (a,match object.at("sha"@).as_name(){
                None=>Err(V::diagnostic("invalid sha"@)),
                Some(sha)=>if (object.at("type"@).as_name() matches Some(k) && k@=="commit"@)
                    && source.spec_bytes().len()==40 && sha.spec_bytes()==source.spec_bytes(){
                    Ok(())
                }else{Err(V::diagnostic("module tag differs from its claimed source"@))}
            })
        }
    }
}

type ChosenParts<'a,V> = (Observed<'a,V>,Set<PathText>);
type ChosenResult<'a,V,I> = (I,RestoreResult<V,ChosenParts<'a,V>>);
spec fn select_partial<'a,V:PartialRow,I:PartialRead<V>>(
    io:I,p:PartialPlan,rows:Observed<'a,V>,checked:Set<PathText>,name:&'a String,
)->ChosenResult<'a,V,I>{
    if rows.disputed.contains(name) || (rows.different.contains(name) &&
        (!p.report || !rows.owned.contains_key(name))){
        (io,Err(V::collision(name@)))
    }else if !rows.different.contains(name){(io,Ok((rows,checked)))}
    else{
        let row=rows.owned[name];
        match row.at("version"@).as_name(){
            None=>(io,Err(V::diagnostic("invalid version"@))),
            Some(tag)=>{
                let verify=if checked.contains(tag@){(io,Ok(()))}else{owner_verified(io,tag@,p.source)};
                match verify{
                    (a,Err(e))=>(a,Err(e)),
                    (a,Ok(()))=>(a,Ok((Observed{receipts:rows.receipts.insert(name,row),
                        owned:rows.owned.remove(name),..rows},checked.insert(tag@)))),
                }
            }
        }
    }
}
spec fn choose_partials<'a,V:PartialRow,I:PartialRead<V>>(
    io:I,p:PartialPlan,rows:Observed<'a,V>,checked:Set<PathText>,names:Seq<&'a String>,
)->(I,RestoreResult<V,V>) decreases names.len(){
    if names.len()==0{(io,V::json_rows(rows.receipts))}
    else{match select_partial(io,p,rows,checked,names[0]){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok((next,seen)))=>choose_partials(a,p,next,seen,names.drop_first()),
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==owner_verified(*old(io),owner@,source),
))]
fn check_partial_owner<V: PartialRow, I: PartialRead<V>>(
    io: &mut I, owner: &str, source: &str,
) -> RestoreResult<V, ()> {
    let value = io.tag_ref(owner)?;
    let object = value.get_field("object");
    let commit = matches!(object.text_field("type"), Some(k) if k == "commit");
    let Some(sha) = object.text_field("sha") else { return Err(V::problem("invalid sha")) };
    if !receipt_source(commit, sha.as_bytes(), source.as_bytes()) {
        return Err(V::problem("module tag differs from its claimed source"));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    select_partial(*old(io),*p,old(rows)@,old(checked).deep_view(),name)
        ==(*final(io),match out{Err(e)=>Err(e),Ok(())=>Ok((final(rows)@,final(checked).deep_view()))}),
))]
fn choose_partial<'a, V: PartialRow, I: PartialRead<V>>(
    io: &mut I, p: &PartialPlan, rows: &mut Partials<'a, V>, checked: &mut MemberNames, name: &'a String,
) -> RestoreResult<V, ()> {
    match resolve_receipt(
        p.report,
        V::flagged(&rows.different, name),
        V::owns_part(&rows.owned, name),
        V::flagged(&rows.disputed, name),
    ) {
        Resolution::Keep => (),
        Resolution::Reject => return Err(V::conflict(name.as_str())),
        Resolution::CheckOwner => {
            let Some(candidate) = V::remove_owner(&mut rows.owned, name) else {
                return Err(V::problem("missing owned receipt"));
            };
            let Some(owner) = candidate.text_field("version") else {
                return Err(V::problem("invalid version"));
            };
            if V::remember(checked, owner.to_string()) {
                check_partial_owner(io, owner, p.source)?;
            }
            V::replace_part(&mut rows.receipts, name, candidate);
        }
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==choose_partials(*old(io),*p,initial@,Set::empty(),V::sorted(initial.receipts@)),
))]
fn resolve_partials<'a, V: PartialRow, I: PartialRead<V>>(
    io: &mut I, p: &PartialPlan, initial: Partials<'a, V>,
) -> RestoreResult<V, V> {
    let mut rows = initial;
    let mut checked = MemberNames::new();
    let names = V::part_names(&rows.receipts);
    let mut rest = names.as_slice();
    #[cfg(verus_keep_ghost)]
    proof! { assert(checked.deep_view()==Set::<PathText>::empty()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant choose_partials(*old(io),*p,initial@,Set::empty(),V::sorted(initial.receipts@))
            ==choose_partials(*io,*p,rows@,checked.deep_view(),rest@),
        decreases rest.len(),
    ))]
    while !rest.is_empty() {
        choose_partial(io, p, &mut rows, &mut checked, rest[0])?;
        rest = &rest[1..];
    }
    V::finish_parts(rows.receipts)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn partial_result<'a,V:PartialRow+Selection<'a>,I:PartialRead<V>>(
    io:I,plan:&'a V,
)->(I,RestoreResult<V,V>){
    match partial_plan(plan){
        Err(e)=>(io,Err(e)),
        Ok(p)=>match plan.at("shards"@).selected_rows(){
            None=>(io,Err(V::diagnostic("missing planned shards"@))),
            Some(rows)=>match expected_parts(p,Map::empty(),rows){
                Err(e)=>(io,Err(e)),
                Ok(expected)=>match io.listed(plan,p.report){
                    (a,Err(e))=>(a,Err(e)),
                    (a,Ok(tags))=>match observed_tags_in_order(a,no_receipts(),p,expected,tags@){
                        (b,Err(e))=>(b,Err(e)),
                        (b,Ok(state))=>choose_partials(b,p,state,Set::empty(),V::sorted(state.receipts)),
                    }
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==partial_result(*old(io),plan),
))]
fn recover_partials<'a, V: PartialRow + Selection<'a>, I: PartialRead<V>>(
    io: &mut I, plan: &'a V,
) -> RestoreResult<V, V> {
    let p = read_partial_plan(plan)?;
    let Some(rows) = plan.get_field("shards").selected_entries() else {
        return Err(V::problem("missing planned shards"));
    };
    let expected = expected_shards::<V>(&p, rows)?;
    let tags = io.tags(plan, p.report)?;
    let found = collect_partials(io, &p, &expected, &tags)?;
    resolve_partials(io, &p, found)
}

#[cfg(verus_keep_ghost)]
verus! {
trait PartialCommand<V:ManifestValue>:UnitPlanIo<V>+ReceiptSource<V> {
    type Arg;
    spec fn native(arg:&Self::Arg)->&Self::Path;
    spec fn recovered(self,plan:&V)->(Self,RestoreResult<V,V>);
    fn path(arg:&Self::Arg)->(p:&Self::Path) ensures p==Self::native(arg);
    fn recover(&mut self,plan:&V)->(r:RestoreResult<V,V>)
        ensures (*final(self),r)==old(self).recovered(plan);
}

spec fn recovered_output<V:ManifestValue,I:PartialCommand<V>>(io:I,args:Seq<I::Arg>)
    ->(I,RestoreResult<V,Vec<u8>>){
    if args.len()!=1{(io,Err(V::diagnostic("usage: recover-module-receipts PLAN"@)))}
    else{match io.raw(I::native(&args[0])){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(data))=>match a.decoded(data@){
            (b,Err(e))=>(b,Err(e)),
            (b,Ok(plan))=>match b.recovered(&plan){
                (c,Err(e))=>(c,Err(e)),
                (c,Ok(rows))=>c.serialized(&rows),
            }
        }
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait PartialCommand<V: ManifestValue>: UnitPlanIo<V> + ReceiptSource<V> {
    type Arg;
    fn path(arg: &Self::Arg) -> &Self::Path;
    fn recover(&mut self, plan: &V) -> RestoreResult<V, V>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==recovered_output(*old(io),args@),
))]
fn recovered_bytes<V: ManifestValue, I: PartialCommand<V>>(
    io: &mut I, args: &[I::Arg],
) -> RestoreResult<V, Vec<u8>> {
    if args.len() != 1 {
        return Err(V::problem("usage: recover-module-receipts PLAN"));
    }
    let bytes = io.read(I::path(&args[0]))?;
    let plan = io.decode(&bytes)?;
    let rows = io.recover(&plan)?;
    io.encode(&rows)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (owned && unique)
))]
fn archive_owner(owned: bool, unique: bool) -> bool {
    owned && unique
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (version && source && mathlib && layout)
))]
fn paired_publication(version: bool, source: bool, mathlib: bool, layout: bool) -> bool {
    version && source && mathlib && layout
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (matching || (direct && separate))
))]
fn report_selected(matching: bool, direct: bool, separate: bool) -> bool {
    matching || (direct && separate)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (untyped && inputs && matches && !installed)
))]
fn combined_report(untyped: bool, inputs: bool, matches: bool, installed: bool) -> bool {
    untyped && inputs && matches && !installed
}

enum PublishedChoice {
    Exact,
    Seed,
    Skip,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Exact) == (current@ == previous@),
    (choice is Seed) == (current@ != previous@ && requested && compatible && ordinary),
    (choice is Skip) == (current@ != previous@ && !(requested && compatible && ordinary))
))]
fn published_choice(
    current: &[u8],
    previous: &[u8],
    requested: bool,
    compatible: bool,
    ordinary: bool,
) -> PublishedChoice {
    if equal_bytes(current, previous) {
        PublishedChoice::Exact
    } else if requested && compatible && ordinary {
        PublishedChoice::Seed
    } else {
        PublishedChoice::Skip
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (local && !plugin && !conditional && extra == 0 && shared == 0)
))]
fn seed_layout(local: bool, plugin: bool, conditional: bool, extra: usize, shared: usize) -> bool {
    local && !plugin && !conditional && extra == 0 && shared == 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!seed || (!bitcode && !plugin && !extra))
))]
fn seed_payload(seed: bool, bitcode: bool, plugin: bool, extra: bool) -> bool {
    !seed || (!bitcode && !plugin && !extra)
}

enum RestoreChoice {
    Use,
    Skip,
    Reject,
}

#[cfg_attr(verus_keep_ghost,verus_spec(choice => ensures
    (choice is Use) == complete,
    (choice is Skip) == (!complete && coherent && candidate),
    (choice is Reject) == (!complete && !(coherent && candidate))
))]
fn output_choice(complete: bool, coherent: bool, candidate: bool) -> RestoreChoice {
    if complete {
        RestoreChoice::Use
    } else if coherent && candidate {
        RestoreChoice::Skip
    } else {
        RestoreChoice::Reject
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (values && ((multi && count == 3) || (!multi && count == 1)))
))]
fn trace_libraries(multi: bool, count: usize, values: bool) -> bool {
    values && count == if multi { 3 } else { 1 }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == ((!required || present) && (!present || hash))
))]
fn compiler_output(required: bool, present: bool, hash: bool) -> bool {
    (!required || present) && (!present || hash)
}

#[cfg_attr(verus_keep_ghost,verus_spec(choice => ensures
    (choice is Use) == (build && plugin && (extras || (conditional && plain))),
    (choice is Skip) == (!(choice is Use) && coherent && candidate),
    (choice is Reject) == (!(choice is Use) && !(coherent && candidate))
))]
fn restore_choice(
    build: bool,
    plugin: bool,
    extras: bool,
    conditional: bool,
    plain: bool,
    coherent: bool,
    candidate: bool,
) -> RestoreChoice {
    if build && plugin && (extras || (conditional && plain)) {
        RestoreChoice::Use
    } else if coherent && candidate {
        RestoreChoice::Skip
    } else {
        RestoreChoice::Reject
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (primary || (candidate && fallback))
))]
fn requested_owner(primary: bool, candidate: bool, fallback: bool) -> bool {
    primary || (candidate && fallback)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_publication::runtime::check_publisher;
    use crate::publication_policy::{
        Release, addressed_tag, commit_id, release_matches, verified_index,
    };
    use crate::staged_compiler::confirmation;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsString,
        fs,
        path::PathBuf,
        process::{Command, ExitCode, ExitStatus, Output, Stdio},
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    use crate::publication_policy::{BRANCH, REPO};
    const FINAL: &str = "index.json";
    const CANDIDATE: &str = "candidate-index.json";

    // verus-boundary ed26303a1ee5b7382d9da9b3e0e5634f0e54dbe041067c82261eb80671d7ab5f Format the observed OS exit status and stderr using the original transport diagnostic.
    fn transport_error(out: &Output) -> Box<dyn Error> {
        format!(
            "publication transport {}: {}",
            out.status,
            String::from_utf8_lossy(&out.stderr)
        )
        .into()
    }

    // verus-boundary e79b3bc45707e03ecf2ef6a5f3c74cad0d780ee86d2aac8f96628da7a1dc3fdb Return child stdout for a successful process or expose its OS exit and stderr.
    fn checked(out: Output) -> Result<Vec<u8>> {
        if !out.status.success() {
            return Err(transport_error(&out));
        }
        Ok(out.stdout)
    }

    // verus-boundary 49d15d8403cb564cdd563e611e33068525f1059e38b14ea455c865572a2ab118 Construct the noninteractive GitHub CLI command with the original host.
    pub(crate) fn gh() -> Command {
        let mut command = Command::new("gh");
        command
            .env("GH_HOST", "github.com")
            .env("GH_PROMPT_DISABLED", "1");
        command
    }

    // verus-boundary 887ba5009d2166452460c42b7b5425245d9106cf62a091294c39e70973de1fda Format the endpoint for the installed repository and set the raw gh API arguments.
    pub(crate) fn api(path: &str) -> Command {
        let mut cmd = gh();
        cmd.args([
            "api",
            "--allow-escape-sequences",
            &format!("repos/{REPO}/{path}"),
        ]);
        cmd
    }

    // verus-boundary 885aa50aa1f156031ab56aade8b876590d0a0c6d27cfb67c5628321b4bd1e84e Supply gh exit status, the original stderr marker, serde decoding and transport diagnostics to optional_response.
    pub(crate) fn optional(path: &str) -> Result<Option<Value>> {
        let out = api(path).output()?;
        optional_response(
            out.status.success(),
            || String::from_utf8_lossy(&out.stderr).contains("(HTTP 404)"),
            || Ok(serde_json::from_slice(&out.stdout)?),
            || transport_error(&out),
        )
    }

    // verus-boundary e9d365bfd0890105e05e3eb1039a28b460830354de1bc4cc426f0db62580b162 Translate an absent optional gh response to the original missing-path diagnostic for a required read.
    fn get(path: &str) -> Result<Value> {
        optional(path)?.ok_or_else(|| format!("missing {path}").into())
    }

    // verus-boundary 7294cd33de31fc65c0d62793c963670570d246e0250381cb270c6e1e61322ca8 Decode a required string from a serde_json row, preserving the missing field diagnostic.
    pub(crate) fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("invalid {key}").into())
    }

    // verus-boundary 85820f9e58116709ddf661f1fd5c701d9d0a6f7aada4af2e6b2d48cc07bfbad4 Decode the unsigned GitHub JSON id for github_id and convert None to the original error.
    fn identifier(row: &Value) -> Result<u64> {
        github_id(row["id"].as_u64().unwrap_or(0))
            .ok_or_else(|| "invalid GitHub id".into())
    }

    impl<'a> AssetTable<'a, Value> for BTreeMap<&'a str, &'a Value> {
        type Error = Box<dyn Error>;

        // verus-boundary 72d55af130ee0926f2e7ec65529431ea613ad37bd679b1a97f0549960c18b560 Read the serde asset name and expose the native BTreeMap insertion collision to index_assets.
        fn insert(&mut self, item: &'a Value) -> Result<bool> {
            Ok(BTreeMap::insert(self, field(item, "name")?, item).is_some())
        }

        // verus-boundary 3b5750d7b6f5de8f99fac42248ef35ed919d0604f8cfc291966a01de210e0cef Convert the rejected asset name collision into the original boxed CLI error.
        fn duplicate(&self) -> Self::Error {
            "duplicate release asset".into()
        }
    }

    // verus-boundary ce5e87bed2222decb8f4e7c9b26ce0dba364c7aa033c2d51752cfc06eb1bd739 Borrow the serde assets array and supply its output BTreeMap to index_assets for ordered insertion and duplicate rejection.
    pub(crate) fn assets(release: &Value) -> Result<BTreeMap<&str, &Value>> {
        let mut output = BTreeMap::new();
        let items = release["assets"]
            .as_array()
            .ok_or("missing release assets")?;
        index_assets(items, &mut output)?;
        Ok(output)
    }

    // verus-boundary 429c23397178fa6f42c52587b300d5c093ce00b0bd81389162280810b4b37333 Obtain the SHA-256 digest from sha2 in lowercase hexadecimal.
    fn sha(data: &[u8]) -> String {
        format!("{:x}", Sha256::digest(data))
    }

    // verus-boundary 28360f6d87ad8f270379eb7b4364766d6f4ed795c10465c545ed7f3e49a8d303 Supply the JSON asset name and metadata, gh binary output and sha2 to release_bytes for admission and readback.
    pub(crate) fn read_bytes(asset: &Value) -> Result<Vec<u8>> {
        release_bytes(
            asset["name"].as_str().unwrap_or_default(),
            asset["size"].as_u64().unwrap_or(0),
            asset["state"] == "uploaded",
            asset["id"].as_u64().unwrap_or(0),
            asset["digest"].as_str().unwrap_or_default(),
            |id| {
                checked(
                    api(&format!("releases/assets/{id}"))
                        .args(["-H", "Accept: application/octet-stream"])
                        .output()?,
                )
            },
            |bytes| format!("sha256:{}", sha(bytes)),
            |message| message.into(),
        )
    }

    // verus-boundary 0618b543fd61c0b35c2645b0efa7dc60e01663d457e166fd419f12a7fd7183a3 Project the tag match and optional draft and prerelease booleans for regular_release.
    fn regular(release: &Value, tag: &str) -> bool {
        regular_release(
            release["tag_name"] == tag,
            release["draft"].as_bool(),
            release["prerelease"].as_bool(),
        )
    }

    fn check_shards(
        index: &Value,
        primary: &Value,
        report: bool,
        audit: bool,
    ) -> Result<BTreeMap<u64, Value>> {
        let mut pending = BTreeMap::new();
        let mut groups: BTreeMap<&str, Vec<&Value>> = BTreeMap::new();
        for row in index["shards"]
            .as_object()
            .ok_or("missing index shards")?
            .values()
        {
            let owner = field(row, "version")?;
            if !shard_owner(owner, report) {
                return Err("invalid module cache release tag".into());
            }
            groups.entry(owner).or_default().push(row);
        }
        let mut statuses = Vec::new();
        for (owner, rows) in groups {
            let other;
            let release = if owner == field(index, "version")? {
                primary
            } else {
                other = get(&format!("releases/tags/{owner}"))?;
                if !regular(&other, owner) {
                    return Err("invalid shard owner".into());
                }
                &other
            };
            let catalog = assets(release)?;
            for row in rows {
                let digest = field(row, "sha256")?;
                let size = row["bytes"].as_u64().ok_or("invalid shard size")?;
                let asset = catalog.get(field(row, "asset")?);
                let status = confirmation(
                    asset.is_some(),
                    asset.is_some_and(|a| a["state"] == "uploaded"),
                    asset.is_some_and(|a| a["size"] == size),
                    lowercase_hex(digest.as_bytes(), 64)
                        && asset.is_some_and(|a| a["digest"] == format!("sha256:{digest}")),
                );
                statuses.push(status);
                if !audit && status == 1 {
                    let asset = asset.unwrap();
                    if temporary_label(
                        label(asset).as_bytes(),
                        field(row, "fingerprint")?.as_bytes(),
                        asset["state"] == "uploaded",
                        status == 1,
                    ) {
                        pending.insert(identifier(asset)?, (*asset).clone());
                    }
                }
            }
            if !audit && owner != field(index, "version")? {
                collect_splits(index, release, &mut pending)?;
            }
        }
        if !all_confirmed(&statuses) {
            return Err("staged module index references an unavailable shard".into());
        }
        if !audit {
            collect_splits(index, primary, &mut pending)?;
        }
        Ok(pending)
    }

    // verus-boundary 62a1af9002d67b289e256039035052631956cbefd1a944b13e2bb468ce6f73e6 Read the optional label string from the Release JSON.
    fn label(asset: &Value) -> &str {
        asset["label"].as_str().unwrap_or_default()
    }

    fn collect_splits(
        index: &Value,
        release: &Value,
        pending: &mut BTreeMap<u64, Value>,
    ) -> Result<()> {
        let owner = field(release, "tag_name")?;
        let root = field(index, "version")?;
        let local = owner == root
            || owner
                .strip_prefix(root)
                .is_some_and(|s| s.starts_with("-part-"));
        if !local {
            return Ok(());
        }
        for (name, asset) in assets(release)? {
            let Some(key) = name
                .strip_prefix("split-")
                .and_then(|s| s.strip_suffix(".json"))
            else {
                continue;
            };
            if !temporary_label(
                label(asset).as_bytes(),
                key.as_bytes(),
                asset["state"] == "uploaded",
                asset["size"]
                    .as_u64()
                    .is_some_and(|n| (1..=LIMIT).contains(&n)),
            ) {
                continue;
            }
            let data: Value = serde_json::from_slice(&read_bytes(asset)?)?;
            let Some(layout) = data["layout"].as_object() else {
                continue;
            };
            let matches = !layout.is_empty()
                && layout
                    .iter()
                    .all(|(k, v)| v.is_array() && index["shards"][k]["members"] == *v);
            if !matches {
                continue;
            }
            let mut members = Vec::new();
            for part in layout.values() {
                for name in part.as_array().unwrap() {
                    let name = name.as_str().ok_or("invalid split member")?;
                    members.push((name, field(&index["targets"][name], "key")?));
                }
            }
            members.sort_unstable();
            // A split describes the original group, independent of the report kind.
            let calculated = crate::staged_compiler::runtime::fingerprint(&json!([
                index["schema"],
                index["mathlib"],
                members
            ]))?;
            if split_matches(
                local,
                matches,
                data["fingerprint"].as_str().unwrap_or_default().as_bytes(),
                calculated.as_bytes(),
                key.as_bytes(),
            ) {
                pending.insert(identifier(asset)?, asset.clone());
            }
        }
        Ok(())
    }

    fn clear_labels(pending: BTreeMap<u64, Value>) -> Result<()> {
        for (id, asset) in pending {
            let path = format!("releases/assets/{id}");
            // A different publisher may already have completed or replaced this label.
            let current = get(&path)?;
            let unchanged = |item: &Value| {
                ["id", "name", "size", "digest", "state"]
                    .iter()
                    .all(|key| item[*key] == asset[*key])
            };
            if !unchanged(&current) {
                return Err("release asset changed before label removal".into());
            }
            if current["label"] != asset["label"] {
                continue;
            }
            let updated: Value = serde_json::from_slice(&checked(
                api(&path).args(["-X", "PATCH", "-f", "label="]).output()?,
            )?)?;
            if !cleared(
                identifier(&updated)? == id,
                unchanged(&updated),
                matches!(updated.get("label"), Some(Value::Null)) || updated["label"] == "",
            ) {
                return Err("cleared label response differs from the release asset".into());
            }
        }
        Ok(())
    }

    pub(crate) struct Scratch(pub(crate) PathBuf);
    impl Scratch {
        fn new() -> Result<Self> {
            Self::in_directory(&env::temp_dir())
        }
        fn in_directory(parent: &std::path::Path) -> Result<Self> {
            Self::named(parent, "lean-module-promotion")
        }
        pub(crate) fn named(parent: &std::path::Path, prefix: &str) -> Result<Self> {
            use std::os::unix::fs::DirBuilderExt;
            let path = parent.join(format!("{prefix}-{}", std::process::id()));
            fs::DirBuilder::new().mode(0o700).create(&path)?;
            Ok(Self(path))
        }
        // verus-boundary 802f1fb37226ffdb5043598a4d7c935cb3dae583ae1ae63afbefc463c3052c84 Run Git in the private scratch repository with the supplied arguments and decode stdout.
        fn git(&self, args: &[&str]) -> Result<String> {
            let output = Command::new("git")
                .current_dir(&self.0)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .args(args)
                .output()?;
            Ok(String::from_utf8(checked(output)?)?)
        }
    }
    impl Drop for Scratch {
        // verus-boundary d95ef87b26a3a2c072150e1a4f9996f7c3335e62fce947c0982d0e6598c2d654 Release this operation's private temporary directory when the scratch handle is dropped.
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn published_index_accepted(
        release: &Value,
        tag: &str,
        source: &str,
        report: bool,
    ) -> Result<bool> {
        if release["tag_name"] != tag {
            return Err("release name differs from requested tag".into());
        }
        if !regular(release, tag) {
            return Ok(false);
        }
        let catalog = assets(release)?;
        let Some(index) = catalog.get(FINAL).filter(|a| a["state"] == "uploaded") else {
            return Ok(false);
        };
        let hash = field(index, "digest")?;
        if !hash
            .strip_prefix("sha256:")
            .is_some_and(|s| lowercase_hex(s.as_bytes(), 64))
            || !index["size"]
                .as_u64()
                .is_some_and(|n| (1..=LIMIT).contains(&n))
        {
            return Err("invalid module index metadata".into());
        }
        if compiler_label(!report, index["label"] == "verified-compiler-index") {
            return Ok(true);
        }
        if let Some(marker) = catalog
            .get("published.json")
            .filter(|a| a["state"] == "uploaded")
        {
            let record = serde_json::to_vec(&json!({"index_digest":hash,"version":tag}))?;
            if marker["digest"] != format!("sha256:{}", sha(&record)) {
                return Err("module promotion differs from release index".into());
            }
            return Ok(true);
        }
        if report && index["label"] == "verified-report-index" {
            return Ok(true);
        }
        let marker = if report {
            "heads/lean-modules-published-report"
        } else {
            "heads/lean-modules-published"
        };
        let Some(legacy) = optional(&format!("git/ref/{marker}"))? else {
            return Ok(false);
        };
        let commit = field(&legacy["object"], "sha")?;
        if legacy["ref"] != format!("refs/{marker}") || !commit_id(commit.as_bytes()) {
            return Err("invalid published module cache ref".into());
        }
        Ok(commit == source)
    }

    pub(crate) fn published(source: &str, report: bool) -> Result<Option<Value>> {
        let suffix = if report { "-report" } else { "" };
        let tag = format!("lean-modules-{source}{suffix}");
        let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
            return Ok(None);
        };
        Ok(published_index_accepted(&release, &tag, source, report)?.then_some(release))
    }

    fn previous_publication(report: bool) -> Result<Option<(String, Value)>> {
        let work = Scratch::new()?;
        let endpoint = format!("https://github.com/{REPO}.git");
        let refs = work.git(&[
            "-c",
            "protocol.version=2",
            "ls-remote",
            "--tags",
            &endpoint,
            if report {
                "refs/tags/lean-modules-*-report*"
            } else {
                "refs/tags/lean-modules-*"
            },
        ])?;
        let mut tags = BTreeSet::new();
        for line in refs.lines() {
            let Some((target, reference)) = line.split_once('\t') else {
                continue;
            };
            let Some(tag) = reference.strip_prefix("refs/tags/") else {
                continue;
            };
            let plain = tag.strip_suffix("^{}").unwrap_or(tag);
            if let Some(source) = plain
                .get(13..53)
                .filter(|s| addressed_tag(plain.as_bytes(), s.as_bytes(), report))
            {
                if target != source || tag != plain {
                    return Err("module tag differs from its claimed source".into());
                }
                tags.insert(source);
            }
        }
        if tags.is_empty() {
            return Ok(None);
        }
        let branch = get(&format!("branches/{BRANCH}"))?;
        let tip = field(&branch["commit"], "sha")?;
        if branch["protected"] != true || !commit_id(tip.as_bytes()) {
            return Err(format!("module discovery requires protected {BRANCH}").into());
        }
        work.git(&["init", "--bare", "--quiet"])?;
        let mut depth = 128u64;
        while !tags.is_empty() {
            work.git(&[
                "fetch",
                "--quiet",
                "--no-tags",
                "--filter=tree:0",
                &format!("--depth={depth}"),
                &endpoint,
                tip,
            ])?;
            let parents = work.git(&["rev-list", "--first-parent", tip])?;
            for commit in parents.lines() {
                if tags.remove(commit) {
                    if let Some(release) = published(commit, report)? {
                        return Ok(Some((commit.into(), release)));
                    }
                }
            }
            let shallow = work.0.join("shallow");
            if !shallow.exists()
                || !fs::read_to_string(shallow)?
                    .lines()
                    .any(|s| Some(s) == parents.lines().last())
            {
                break;
            }
            depth = depth.checked_mul(2).ok_or("history depth overflow")?;
        }
        Ok(None)
    }

    pub(crate) fn baseline(args: &[OsString]) -> Result<Option<Vec<u8>>> {
        Ok(published_baseline(args)?.map(|(bytes, _)| bytes))
    }

    fn published_baseline(args: &[OsString]) -> Result<Option<(Vec<u8>, Value)>> {
        let (kind, version) = match args {
            [kind] => (kind, None),
            [kind, version] => (kind, Some(version)),
            _ => return Err("expected compiler|report [VERSION]".into()),
        };
        let kind = kind.to_str().ok_or("invalid module kind")?;
        let report = match kind {
            "compiler" => false,
            "report" => true,
            _ => return Err("invalid module kind".into()),
        };
        let selected = match version {
            Some(version) => {
                let tag = version.to_str().ok_or("invalid module version")?;
                let source = tag
                    .get(13..53)
                    .filter(|s| addressed_tag(tag.as_bytes(), s.as_bytes(), report))
                    .ok_or("invalid module version")?;
                published(source, report)?.map(|release| (source.to_owned(), release))
            }
            None => previous_publication(report)?,
        };
        let Some((source, release)) = selected else {
            return Ok(None);
        };
        let tag = field(&release, "tag_name")?;
        check_source(&release, tag, &source)?;
        let catalog = assets(&release)?;
        let bytes = read_bytes(catalog.get(FINAL).ok_or("missing published index")?)?;
        let index: Value = serde_json::from_slice(&bytes)?;
        check_index_identity(&index, tag, &source, kind)?;
        Ok(Some((bytes, release)))
    }

    fn report_companion(compiler: &Value) -> Result<Option<Value>> {
        validate_base(compiler, "compiler")?;
        let tag = format!("{}-report", field(compiler, "version")?);
        let Some(bytes) = baseline(&["report".into(), tag.into()])? else {
            return Ok(None);
        };
        let report: Value = serde_json::from_slice(&bytes)?;
        validate_base(&report, "report")?;
        // Recover the immutable physical layout from the same planner as the writer.
        // The group map is fixed, so no scheduling or capacity decisions are consumed.
        let mut groups = BTreeMap::<&str, Vec<&str>>::new();
        for (name, row) in report["targets"]
            .as_object()
            .ok_or("missing report targets")?
        {
            groups.entry(field(row, "shard")?).or_default().push(name);
        }
        let bound = crate::shard_plan::runtime::bind_report(json!({
            "source":report["source"],"compiler_index":compiler,"kind":"report",
            "targets":report["targets"],"groups":groups,"mathlib":report["mathlib"],
            "mathlib_version":report["mathlib"],"capacity":u64::MAX,"workers":1
        }))?;
        let rows = report["shards"]
            .as_object()
            .ok_or("missing report shards")?;
        let layout = bound["shards"].as_object().ok_or("missing report layout")?;
        let matches = layout.len() == rows.len()
            && layout.iter().all(|(group, expected)| {
                rows.get(group).is_some_and(|row| {
                    ["key", "asset", "artifact_kind", "members", "fingerprint"]
                        .iter()
                        .all(|k| row[*k] == expected[*k])
                })
            });
        if !paired_publication(
            report["compiler_version"] == compiler["version"],
            report["source"] == compiler["source"],
            report["mathlib"] == compiler["mathlib"],
            matches,
        ) {
            return Err("report publication differs from paired compiler release".into());
        }
        Ok(Some(report))
    }

    pub fn read_report_pair(version: &OsString) -> ExitCode {
        let read = || -> Result<Option<Value>> {
            let Some(bytes) = baseline(&["compiler".into(), version.clone()])? else {
                return Ok(None);
            };
            report_companion(&serde_json::from_slice(&bytes)?)
        };
        match read() {
            Ok(Some(report)) => {
                println!("{report}");
                ExitCode::SUCCESS
            }
            Ok(None) => ExitCode::from(2),
            Err(error) => {
                eprintln!("published report companion: {error}");
                ExitCode::FAILURE
            }
        }
    }

    fn seed_environment(index: &Value, release: &Value, environment: &Value) -> Result<bool> {
        let catalog = assets(release)?;
        let legacy = matches!(
            index.get("compiler_imports_verified"),
            None | Some(Value::Null | Value::Bool(false))
        ) || index["compiler_imports_verified"] == 0;
        let Some(asset) = catalog.get(PLAN_ASSET).or_else(|| {
            if legacy {
                catalog.get("compiler-plan-v1.json")
            } else {
                None
            }
        }) else {
            return Ok(false);
        };
        let plan: Value = serde_json::from_slice(&read_bytes(asset)?)?;
        let mathlib = field(index, "mathlib")?;
        Ok(["schema", "kind", "source", "version", "mathlib"]
            .iter()
            .all(|k| plan[*k] == index[*k])
            && plan["compiler_dag"]["environment"] == *environment
            && environment[1].as_array().is_some_and(|parts| {
                !parts.is_empty()
                    && parts.iter().all(|p| {
                        p.as_str()
                            .and_then(|s| s.split_once('/'))
                            .is_some_and(|(rev, _)| rev == mathlib)
                    })
            }))
    }

    fn ordinary_seed(module: &Value) -> bool {
        seed_layout(
            matches!(module["package"].as_str(), Some("trureturing" | "reg")),
            module["plugin_input"] != false,
            module["conditional_backends"] != false,
            module["extra_builds"]
                .as_array()
                .map_or(usize::MAX, Vec::len),
            module["shared_builds"]
                .as_array()
                .map_or(usize::MAX, Vec::len),
        )
    }

    fn check_selected(index: &Value, assignments: &BTreeMap<&str, &str>) -> Result<()> {
        use crate::shard_plan::runtime::valid_name;
        let mut found = BTreeSet::new();
        let mut addresses = BTreeSet::new();
        let groups: BTreeSet<_> = assignments.values().copied().collect();
        for (group, row) in index["shards"]
            .as_object()
            .ok_or("missing published shards")?
        {
            let selected = groups.contains(group.as_str());
            if selected {
                let owner = field(row, "version")?;
                let asset = field(row, "asset")?;
                if !valid_name(group)
                    || !valid_name(asset)
                    || !asset.ends_with(".tar.gz")
                    || !shard_owner(owner, false)
                    || !addresses.insert((owner, asset))
                    || !lowercase_hex(field(row, "sha256")?.as_bytes(), 64)
                    || row["bytes"].as_u64().unwrap_or(0) == 0
                {
                    return Err("invalid selected shard metadata".into());
                }
            }
            let mut members = BTreeSet::new();
            for member in row["members"].as_array().into_iter().flatten() {
                if selected && !member.is_string() {
                    return Err("malformed selected compiler member".into());
                }
                let Some(name) = member.as_str() else {
                    continue;
                };
                if selected && (!members.insert(name) || index["targets"][name]["shard"] != *group)
                {
                    return Err("inconsistent selected shard members".into());
                }
                if let Some(expected) = assignments.get(name) {
                    if !archive_owner(*expected == group, found.insert(name)) {
                        return Err("conflicting published compiler member".into());
                    }
                }
            }
        }
        if found.len() != assignments.len() {
            return Err("missing published compiler member".into());
        }
        Ok(())
    }

    fn published_selection(args: &[OsString], install: bool) -> Result<Option<Value>> {
        let (args, judge) = match args {
            [prefix @ .., flag, runtime] if install && flag == "--reports" => {
                (prefix, Some(runtime))
            }
            _ => (args, None),
        };
        let (version, roots, seed) = match args {
            [v, r] => (v, r, false),
            [v, r, flag] if flag == "--lake-seed" => (v, r, true),
            _ => {
                return Err(
                    "usage: select-published-compiler VERSION TARGETS_FILE [--lake-seed]".into(),
                );
            }
        };
        let roots: Vec<_> = fs::read_to_string(roots)?
            .split_whitespace()
            .map(OsString::from)
            .collect();
        if roots.is_empty() {
            return Err("missing requested compiler targets".into());
        }
        let Some((bytes, release)) = published_baseline(&["compiler".into(), version.clone()])?
        else {
            return Ok(None);
        };
        let index: Value = serde_json::from_slice(&bytes)?;
        validate_base(&index, "compiler")?;
        let source = install.then(restore_head).transpose()?;
        let checkout = if install {
            crate::compiler_keys::runtime::restore_targets(&roots)?
        } else {
            crate::compiler_keys::runtime::targets(&roots)?
        };
        let compatible = seed
            && seed_environment(&index, &release, &checkout["environment"]).unwrap_or_else(|err| {
                eprintln!("Lake seed environment unavailable: {err}");
                false
            });
        select_checkout(&index, &checkout, source, seed, compatible, judge).map(Some)
    }

    pub(crate) fn restore_head() -> Result<String> {
        let head = crate::git(
            std::path::Path::new("."),
            &["rev-parse", "--verify", "HEAD"],
            &[],
        )
        .map_err(|_| "cannot resolve compiler checkout")?;
        verify_checkout(&head)?;
        Ok(head)
    }

    // Both readers use the original published key, physical shard and
    // installation checks. Exact compiler recovery never requests Lake seeds.
    pub(crate) fn select_checkout(
        index: &Value,
        checkout: &Value,
        source: Option<String>,
        seed: bool,
        compatible: bool,
        judge: Option<&OsString>,
    ) -> Result<Value> {
        let mut selected = BTreeMap::<&str, Vec<&str>>::new();
        let mut assignments = BTreeMap::new();
        let mut exact = Vec::new();
        let mut seeds = Vec::new();
        // The checkout graph is restricted to the roots and their transitive imports.
        for (name, row) in checkout["targets"]
            .as_object()
            .ok_or("missing checkout targets")?
        {
            let Some(previous) = index["targets"].get(name) else {
                continue;
            };
            let key = previous
                .get("compiler_input")
                .unwrap_or(&previous["key"])
                .as_str()
                .filter(|key| lowercase_hex(key.as_bytes(), 64))
                .ok_or("invalid published compiler key")?;
            match published_choice(
                field(row, "key")?.as_bytes(),
                key.as_bytes(),
                seed,
                compatible,
                ordinary_seed(&checkout["modules"][name]),
            ) {
                PublishedChoice::Exact => exact.push(name),
                PublishedChoice::Seed => seeds.push(name),
                PublishedChoice::Skip => continue,
            }
            let group = field(previous, "shard")?;
            selected.entry(group).or_default().push(name);
            assignments.insert(name.as_str(), group);
        }
        check_selected(index, &assignments)?;
        if let Some(head) = source {
            let mut result = install_published(head.clone(), index, checkout, &selected, &seeds)?;
            if let Some(runtime) = judge {
                match restore_reports(&head, index, checkout, runtime) {
                    Ok(reports) => result["reports"] = json!(reports),
                    Err(e) => {
                        eprintln!("Module report restore failed: {e}");
                        result["report_error"] = json!(e.to_string());
                    }
                }
                verify_checkout(&head)?;
            }
            return Ok(result);
        }
        Ok(
            json!({"version":index["version"],"selected":selected,"exact":exact,"seeds":seeds}),
        )
    }

    pub fn select_published(args: &[OsString], install: bool) -> ExitCode {
        match published_selection(args, install) {
            Ok(Some(selection)) => {
                println!("{selection}");
                ExitCode::SUCCESS
            }
            Ok(None) => ExitCode::from(2),
            Err(e) => {
                eprintln!("published compiler selection: {e}");
                ExitCode::FAILURE
            }
        }
    }

    fn restore_reports(
        head: &str,
        compiler: &Value,
        checkout: &Value,
        runtime: &OsString,
    ) -> Result<BTreeSet<String>> {
        let mut installed = BTreeSet::new();
        if !checkout["reports"].is_object() {
            return Ok(installed);
        }
        if let Some(report) = report_companion(compiler)? {
            install_reports(head, &report, checkout, runtime, &mut installed)?;
        }
        if compiler.get("kind").is_none() {
            install_reports(head, compiler, checkout, runtime, &mut installed)?;
        }
        Ok(installed)
    }

    fn install_reports(
        head: &str,
        report: &Value,
        checkout: &Value,
        runtime: &OsString,
        installed: &mut BTreeSet<String>,
    ) -> Result<()> {
        use std::io::{BufRead, BufReader, Write};
        let mixed = report.get("kind").is_none();
        let Some(expected) = checkout["reports"].as_object() else {
            return Ok(());
        };
        let direct = env::var("STRATALINT_SCOPED_REPORT_DRIVER").map_or(true, |v| v == "direct");
        let mut groups = BTreeMap::<&str, BTreeSet<&str>>::new();
        let mut candidates = BTreeSet::new();
        for (name, current) in expected {
            let Some(row) = report["targets"].get(name) else {
                continue;
            };
            let Some(key) = current["key"].as_str().filter(|s| !s.is_empty()) else {
                continue;
            };
            if mixed
                && !combined_report(
                    mixed,
                    row.get("report_inputs").is_some(),
                    row["key"] == key,
                    installed.contains(name),
                )
            {
                continue;
            }
            let equal = key == field(row, "key")?;
            if report_selected(equal, direct, report["kind"] == "report") {
                groups.entry(field(row, "shard")?).or_default().insert(name);
                if !equal {
                    candidates.insert(name.as_str());
                }
            }
        }
        if groups.is_empty() {
            return Ok(());
        }
        if mixed {
            let assignments = groups
                .iter()
                .flat_map(|(&group, names)| names.iter().map(move |&name| (name, group)))
                .collect();
            check_selected(report, &assignments)?;
        }
        let root = env::current_dir()?;
        let lake = root.join(".lake");
        let dest = lake.join("build");
        let mut catalog = Catalogs::default();
        let mut child = Command::new(runtime)
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let outcome = (|| -> Result<()> {
            let mut input = child.stdin.take().ok_or("missing report input")?;
            let mut reader = BufReader::new(child.stdout.take().ok_or("missing report response")?);
            let mut check = |op: &str, args: Value| -> Result<Value> {
                writeln!(input, "{}", json!([op, args]))?;
                input.flush()?;
                let mut line = String::new();
                reader.read_line(&mut line)?;
                let result: Value = serde_json::from_str(&line)?;
                if result.is_null() || result.get("error").is_some() {
                    return Err(format!("report check failed: {op}").into());
                }
                Ok(result)
            };
            for (group, names) in groups {
                let row = &report["shards"][group];
                let size = row["bytes"].as_u64().ok_or("missing report archive size")?;
                let digest = field(row, "sha256")?;
                if !receipt_metadata(true, size, digest.as_bytes())
                    || !fs::symlink_metadata(&lake)?.is_dir()
                {
                    return Err("invalid report download".into());
                }
                let scratch = Scratch::named(&lake, "published-reports")?;
                let archive = scratch.0.join("report");
                let stage = scratch.0.join("verified");
                check_space(&scratch.0, size)?;
                catalog.fetch_shard(row, &archive, !mixed)?;
                if !verified_payload(&archive, size, digest)? {
                    return Err("report archive digest mismatch".into());
                }
                let staged: BTreeSet<_> = names.intersection(&candidates).copied().collect();
                let exact: BTreeSet<_> = names.difference(&candidates).copied().collect();
                let request = json!([
                    archive,
                    size,
                    digest,
                    row["fingerprint"],
                    row["members"],
                    names,
                    stage
                ]);
                let result = if mixed {
                    let plan = ArchivePlan {
                        source: head.to_owned(),
                        rows: json!({(group):row}),
                        dag: Value::Null,
                        owners: Value::Null,
                        fallbacks: Value::Null,
                    };
                    inspect_archive(&plan, group, &archive, None, None, Some((&exact, &stage)))?
                } else if staged.is_empty() {
                    check("report-shard", request)?
                } else {
                    check("report-projection-shard", json!([request, staged]))?
                };
                let files = result["members"]
                    .as_object()
                    .ok_or("missing report files")?;
                if !files.keys().map(String::as_str).eq(exact.iter().copied()) {
                    return Err("report selection differs from request".into());
                }
                if !exact.is_empty() {
                    let traces = check("report-traces", json!([stage, dest, exact, false]))?;
                    let [hashes, local, invalid]: [Value; 3] = serde_json::from_value(traces)?;
                    if !hashes
                        .as_object()
                        .ok_or("missing report hashes")?
                        .keys()
                        .map(String::as_str)
                        .eq(exact.iter().copied())
                    {
                        return Err("incomplete report trace plan".into());
                    }
                    for name in &exact {
                        let module = &checkout["modules"][*name];
                        let zip = stage
                            .join("lean-inspector/modules")
                            .join(format!("{name}.zip"));
                        if check(
                            "report-source",
                            json!([root, zip, name, module["source"], module["report_utility"]]),
                        )? != true
                        {
                            return Err("report source differs from checkout".into());
                        }
                    }
                    let bad = check(
                        "report-hash-stream",
                        json!([root, stage, dest, hashes, local, invalid]),
                    )?;
                    if !bad.is_array() {
                        return Err("invalid report trace findings".into());
                    }
                    verify_checkout(head)?;
                    let restored: Vec<String> = serde_json::from_value(check(
                        "report-install",
                        json!([dest, stage, files, bad]),
                    )?)?;
                    for name in restored {
                        if !exact.contains(name.as_str()) || !installed.insert(name) {
                            return Err("unexpected installed report".into());
                        }
                    }
                }
                let proofs = result["proofs"]
                    .as_object()
                    .ok_or("missing report proofs")?;
                if !staged.is_empty() || !proofs.is_empty() {
                    verify_checkout(head)?;
                    if check("report-projections", json!([stage, dest, staged, proofs]))? != true {
                        return Err("cannot stage report evidence".into());
                    }
                }
            }
            Ok(())
        })();
        let status = child.wait()?;
        outcome?;
        if !status.success() {
            return Err("report checks exited unsuccessfully".into());
        }
        Ok(())
    }

    fn install_published(
        source: String,
        index: &Value,
        checkout: &Value,
        selected: &BTreeMap<&str, Vec<&str>>,
        seeds: &[&String],
    ) -> Result<Value> {
        let mut restored = BTreeSet::new();
        let mut seeded = BTreeSet::new();
        let mut conflicts = BTreeSet::new();
        let lake = env::current_dir()?.join(".lake");
        if !lake.try_exists()? {
            fs::create_dir(&lake)?;
        }
        if !fs::symlink_metadata(&lake)?.is_dir() {
            return Err("unsafe Lake directory".into());
        }
        let build = lake.join("build").into_os_string();
        let mut targets = json!({});
        let mut owners = json!({});
        let mut rows = json!({});
        for (group, names) in selected {
            rows[*group] = index["shards"][*group].clone();
            for name in names {
                targets[*name] = checkout["targets"][*name].clone();
                owners[*name] = json!(group);
            }
        }
        let dag = crate::compiler_workers::runtime::capture(json!({
            "schedule":{"units":{},"coherent":true},
            "plan":{"kind":"compiler","targets":targets},
            "modules":checkout["modules"]
        }))?;
        let plan = ArchivePlan {
            source,
            dag,
            owners,
            rows,
            fallbacks: json!({}),
        };
        let seeds: BTreeSet<_> = seeds.iter().map(|n| n.as_str()).collect();
        for (group, names) in selected {
            let row = &plan.rows[*group];
            let scratch = Scratch::named(&lake, "published-compiler")?;
            check_space(
                &scratch.0,
                row["bytes"].as_u64().ok_or("missing published size")?,
            )?;
            let (_, archive) =
                worker_archive(row, &scratch)?.ok_or("missing published compiler archive")?;
            let request = RestoreRequest {
                members: names.iter().map(|n| n.to_string()).collect(),
                lake_seeds: names
                    .iter()
                    .copied()
                    .filter(|n| seeds.contains(n))
                    .map(str::to_owned)
                    .collect(),
                candidates: false,
                verify_outputs: true,
            };
            let result = read_archive(&plan, group, &archive, Some(request), Some((&build, true)))?;
            conflicts.extend(serde_json::from_value::<Vec<String>>(
                result["conflicts"].clone(),
            )?);
            for name in result["restored"]
                .as_object()
                .ok_or("missing installed compiler members")?
                .keys()
            {
                if seeds.contains(name.as_str()) {
                    seeded.insert(name.clone());
                } else {
                    restored.insert(name.clone());
                }
            }
        }
        verify_checkout(&plan.source)?;
        Ok(
            json!({"version":index["version"],"restored":restored,"seeded":seeded,"conflicts":conflicts}),
        )
    }

    pub(crate) fn check_index_identity(index: &Value, tag: &str, source: &str, kind: &str) -> Result<()> {
        if !baseline_identity(
            index["schema"] == "lean-module-shards-v1",
            index["version"] == tag,
            index["source"] == source,
            index.get("kind").map_or(kind == "compiler", |v| v == kind),
        ) {
            return Err("published index identity differs from version".into());
        }
        Ok(())
    }

    pub(crate) fn validate_base(base: &Value, kind: &str) -> Result<()> {
        if !base.is_null() {
            let source = field(base, "source")?;
            let tag = field(base, "version")?;
            if !addressed_tag(tag.as_bytes(), source.as_bytes(), kind == "report")
                || !base["targets"].is_object()
                || !base["shards"].is_object()
            {
                return Err("invalid publication base".into());
            }
            check_index_identity(base, tag, source, kind)?;
        }
        Ok(())
    }

    fn original_index(tag: &str, kind: &str) -> Result<Value> {
        let source = tag
            .get(13..53)
            .filter(|s| addressed_tag(tag.as_bytes(), s.as_bytes(), kind == "report"))
            .ok_or("invalid original publication version")?;
        let release = get(&format!("releases/tags/{tag}"))?;
        check_source(&release, tag, source)?;
        let catalog = assets(&release)?;
        let asset = catalog
            .get(FINAL)
            .ok_or("missing original module publication base")?;
        let index = serde_json::from_slice(&read_bytes(asset)?)?;
        check_index_identity(&index, tag, source, kind)?;
        validate_base(&index, kind)?;
        Ok(index)
    }

    pub(crate) fn validate_layout(layout: &Value, req: &Value, tag: &str) -> Result<()> {
        use crate::shard_plan::runtime::valid_name;
        use crate::staged_compiler::runtime::fingerprint;
        let targets = req["targets"].as_object().ok_or("missing targets")?;
        let mut positions = BTreeMap::new();
        let mut inputs = Vec::new();
        for (i, (name, row)) in targets.iter().enumerate() {
            positions.insert(name.as_str(), i);
            inputs.push(json!([name, field(row, "key")?]));
        }
        let expected = fingerprint(&json!([
            ["lean-module-shards-v1", req["kind"]],
            req["mathlib"],
            inputs
        ]))?;
        if !layout_matches(
            layout["kind"] == req["kind"],
            layout["version"] == tag,
            field(layout, "mathlib_version")? == field(req, "mathlib_version")?,
            layout["capacity"].as_u64().unwrap_or(0),
            expected.as_bytes(),
            field(layout, "fingerprint")?.as_bytes(),
        ) || !layout["partials"].is_object()
        {
            return Err("module publication layout differs from checkout".into());
        }
        let mut covered = Vec::new();
        for (name, members) in layout["groups"].as_object().ok_or("missing groups")? {
            let group = members.as_array().ok_or("invalid group members")?;
            if !valid_name(name) || group.is_empty() {
                return Err("invalid publication group".into());
            }
            for member in group {
                let key = member.as_str().ok_or("invalid group member")?;
                covered.push(*positions.get(key).ok_or("unknown group member")?);
            }
        }
        covered.sort_unstable();
        if !exact_membership(&covered, targets.len()) {
            return Err("incomplete or overlapping publication groups".into());
        }
        Ok(())
    }

    pub(crate) fn publication_inputs(mut req: Value) -> Result<Value> {
        let mut base = req
            .as_object_mut()
            .ok_or("invalid request")?
            .remove("base")
            .unwrap_or_default();
        let kind = field(&req, "kind")?;
        let suffix = match kind {
            "compiler" => "",
            "report" => "-report",
            _ => return Err("invalid module kind".into()),
        };
        let source = field(&req, "source")?;
        if !commit_id(source.as_bytes()) || !req["capacity"].as_u64().is_some_and(|n| n > 0) {
            return Err("invalid publication inputs".into());
        }
        let targets = req["targets"].as_object().ok_or("missing targets")?;
        field(&req, "mathlib")?;
        field(&req, "mathlib_version")?;
        validate_base(&base, kind)?;
        let tag = format!("lean-modules-{source}{suffix}");
        let same = base["version"] == tag;
        let complete = |index: &Value| {
            index["source"] == source
                && index["targets"]
                    .as_object()
                    .is_some_and(|old| old.keys().eq(targets.keys()))
        };
        let mixed = |index: &Value| {
            kind == "compiler" && index["source"] == source && index.get("kind").is_none()
        };
        let release = if same && (complete(&base) || mixed(&base)) {
            None
        } else {
            optional(&format!("releases/tags/{tag}"))?
        };
        let catalog = if let Some(release) = &release {
            check_source(release, &tag, source)?;
            assets(release)?
        } else {
            BTreeMap::new()
        };
        let uploaded = |name: &str| catalog.get(name).is_some_and(|a| a["state"] == "uploaded");
        let selected = match choose_index(same, uploaded(CANDIDATE), uploaded(FINAL)) {
            IndexChoice::Base => None,
            IndexChoice::Candidate => Some(CANDIDATE),
            IndexChoice::Final => Some(FINAL),
        };
        let mut digest = None;
        if let Some(name) = selected {
            let bytes = read_bytes(catalog[name])?;
            base = serde_json::from_slice(&bytes)?;
            check_index_identity(&base, &tag, source, kind)?;
            validate_base(&base, kind)?;
            digest = Some(sha(&bytes));
        }
        let finished = complete(&base);
        let historical = mixed(&base);
        let mut layout = Value::Null;
        if historical {
            for (name, row) in base["targets"]
                .as_object()
                .ok_or("missing historical targets")?
            {
                let input = row.get("compiler_input").unwrap_or(&row["key"]);
                if input.as_str().is_none() || input != &req["targets"][name]["key"] {
                    return Err(
                        "historical module publication differs from current compiler inputs".into(),
                    );
                }
            }
        } else if let Some(asset) = catalog.get("publication-layout.json").filter(|_| !finished) {
            if !missing_plan(
                true,
                asset["state"] == "starter",
                asset["size"].as_u64().ok_or("invalid layout size")?,
            ) {
                layout = serde_json::from_slice(&read_bytes(asset)?)?;
                validate_layout(&layout, &req, &tag)?;
                let original = layout.get("base_version").ok_or("missing layout base")?;
                if original != &base["version"] {
                    base = if original.is_null() {
                        Value::Null
                    } else {
                        original_index(original.as_str().ok_or("invalid layout base")?, kind)?
                    };
                }
            }
        }
        let settings = if layout.is_null() { &req } else { &layout };
        let value = json!({"base":base,"layout":layout,"finished":finished,"historical_index":historical,
            "capacity":settings["capacity"],"legacy":settings["legacy"]});
        if let (Some(digest), Some(path)) = (
            digest,
            env::var_os("GITHUB_OUTPUT").filter(|p| !p.is_empty()),
        ) {
            use std::io::Write;
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)?;
            writeln!(file, "candidate_sha256={digest}")?;
        }
        Ok(value)
    }

    pub fn recover_layout(request: &std::ffi::OsStr) -> ExitCode {
        match fs::read(request)
            .map_err(Into::into)
            .and_then(|data| publication_inputs(serde_json::from_slice(&data)?))
        {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("publication layout: {e}");
                ExitCode::FAILURE
            }
        }
    }

    pub fn read_baseline(args: &[OsString]) -> ExitCode {
        use std::io::Write;
        match baseline(args) {
            Ok(Some(data)) => match std::io::stdout().lock().write_all(&data) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("published index output: {e}");
                    ExitCode::FAILURE
                }
            },
            Ok(None) => ExitCode::from(2),
            Err(e) => {
                eprintln!("published index: {e}");
                ExitCode::FAILURE
            }
        }
    }

    fn report_history(index: &Value, source: &str) -> Result<()> {
        let matches = index["compiler_version"] == format!("lean-modules-{source}");
        if !history(true, matches, false, false, false) {
            return Err("report index differs from its compiler source".into());
        }
        let Some((current, _)) = previous_publication(true)?.filter(|(c, _)| c != source) else {
            return Ok(());
        };
        let comparison = get(&format!("compare/{current}...{source}?per_page=1"))?;
        let base = field(&comparison["merge_base_commit"], "sha")?;
        if !history(true, matches, true, base == current, base == source) {
            return Err("divergent report publication".into());
        }
        Ok(())
    }

    // verus-boundary dfd5f7e6ced077d7c5a84510c26c8b0307d7fd125b6d51785ba8a0359285e472 Project four final asset JSON fields to the same_asset predicate used by store_index.
    fn matches(asset: &Value, data: &[u8], digest: &str) -> bool {
        same_asset(
            asset["name"] == FINAL,
            asset["state"] == "uploaded",
            asset["size"] == data.len(),
            asset["digest"] == digest,
        )
    }

    // verus-boundary 5bbcb77d1dc8332bd6725dfe53e4bfa1f9c6496a4773e4091970f2b17081f01a Write the scratch payload, invoke gh and supply its status and refreshed Release catalog to uploaded_index.
    fn upload(tag: &str, name: &str, data: &[u8]) -> Result<Value> {
        let dir = Scratch::new()?;
        let file = dir.0.join(name);
        fs::write(&file, data)?;
        let out = gh()
            .args(["release", "upload", tag, "-R", REPO])
            .arg(file)
            .output()?;
        // Another finalizer can win the same write. Always check the stored bytes.
        let refreshed = get(&format!("releases/tags/{tag}"))?;
        uploaded_index(
            regular(&refreshed, tag),
            || Ok(assets(&refreshed)?.get(name).copied().cloned()),
            || checked(out).map(|_| ()),
            |message| message.into(),
        )
    }

    struct ReleaseIndex<'a> {
        tag: &'a str,
        name: &'a str,
        data: &'a [u8],
        digest: &'a str,
    }

    impl ReleaseIndex<'_> {
        // verus-boundary b73caa9ad150cb8c379e5565d2ad81ef15c230b91d4208e8bc5844a748085b02 Project the original serde_json field comparisons for this name, digest and payload length.
        fn observe(&self, item: Value) -> IndexAsset<Value> {
            IndexAsset {
                named: item["name"] == self.name,
                starter: item["state"] == "starter",
                empty: item["size"] == 0,
                uploaded: item["state"] == "uploaded",
                same_size: item["size"] == self.data.len(),
                same_digest: item["digest"] == self.digest,
                item,
            }
        }
    }

    impl IndexStore for ReleaseIndex<'_> {
        type Asset = Value;
        type Error = Box<dyn Error>;

        // verus-boundary 0cd3e42ea2db3d012c8dfde0c32fb5ca24ea9226b47d9325d6dfad4b3b5001e5 Forward the selected upload to the existing GitHub adapter and project its returned JSON.
        fn upload(&mut self) -> Result<IndexAsset<Value>> {
            upload(self.tag, self.name, self.data).map(|item| self.observe(item))
        }

        // verus-boundary bd35c972fdce56d692cb79e8abb88991ad5fd0773cab81a45e2c77199cdfa08a Decode the asset ID and execute the DELETE selected by store_index, propagating the command result.
        fn delete(&mut self, item: &IndexAsset<Value>) -> Result<()> {
            checked(
                api(&format!("releases/assets/{}", identifier(&item.item)?))
                    .args(["-X", "DELETE"])
                    .output()?,
            )?;
            Ok(())
        }

        // verus-boundary 48be10394f36aa11255b358109d5b7f1fd0331865c6cc0dd9b63e9077811c5af Format the original diagnostic with the Release asset name.
        fn conflict(&self) -> Self::Error {
            format!("immutable Release asset conflicts: {}", self.name).into()
        }
    }

    // verus-boundary 91b647fbcbe15240b965139b3e8d90cfaf6e6243a2700861354af8dcb71e00cc Supply the initial JSON catalog entry and return the selected asset to the caller for readback.
    fn store_index(
        release: &Value,
        tag: &str,
        name: &str,
        data: &[u8],
        digest: &str,
    ) -> Result<Value> {
        let mut io = ReleaseIndex { tag, name, data, digest };
        let stored = assets(release)?.get(name).map(|asset| io.observe((*asset).clone()));
        Ok(super::store_index(&mut io, stored)?.item)
    }

    impl FinalIndex for ReleaseIndex<'_> {
        type Asset = Value;
        type Error = Box<dyn Error>;

        // verus-boundary f050cccc2069410a99d60369a79534925305ac6cf1bbc02f90d325932419dc32 Decode the stored id and compare the JSON label with the supplied acceptance label.
        fn current(&self, asset: &Value, label: &str) -> Result<(u64, bool)> {
            Ok((identifier(asset)?, asset["label"] == label))
        }

        // verus-boundary af814778db91bd8a8eb929ac951b0a2191f11ee1213e36202663cc04d8f361b4 Run gh PATCH on the selected id and decode its response without retrying a failed write.
        fn patch(&mut self, id: u64, label: &str) -> Result<Value> {
            Ok(serde_json::from_slice(&checked(
                api(&format!("releases/assets/{id}"))
                    .args(["-X", "PATCH", "-f", &format!("label={label}")])
                    .output()?,
            )?)?)
        }

        // verus-boundary 01269af35d0492db05341043e8f0e987ca90f5f9fb92454a3917bb12bc4fed89 Adapt the returned JSON id, metadata, filename and label to matches and verified_index.
        fn inspect(&self, asset: &Value, report: bool) -> Result<(u64, bool, bool)> {
            Ok((
                identifier(asset)?,
                matches(asset, self.data, self.digest),
                verified_index(
                    field(asset, "name")?.as_bytes(),
                    field(asset, "label")?.as_bytes(),
                    report,
                ),
            ))
        }

        // verus-boundary b024095c53276ff83830ce79771091f3a5f47337d8eb89122dc9436a127f9b3b Box the original CLI diagnostic for std::error::Error.
        fn error(&self, message: &'static str) -> Self::Error {
            message.into()
        }
    }

    // verus-boundary f12263499054813c1264c3c2736bd5822483553620d3b1df9d5c5ee1146b2b84 Supply the stored index and its Release readback to finalize, propagating any transport failure.
    fn finalize(release: &Value, tag: &str, report: bool, data: &[u8], digest: &str) -> Result<()> {
        let final_asset = store_index(release, tag, FINAL, data, digest)?;
        let readback = read_bytes(&final_asset)?;
        let mut io = ReleaseIndex { tag, name: FINAL, data, digest };
        super::finalize(&mut io, final_asset, report, data, &readback)
    }

    fn create_release(tag: &str, source: &str, report: bool) -> Result<Value> {
        let (title, purpose) = if report {
            (
                "Lean module report",
                "Tools use this report to read verification results by module.",
            )
        } else {
            (
                "Lean compilation cache",
                "CI uses this cache to restore compiled Lean modules.",
            )
        };
        let title = format!("{title} · {}", &source[..8]);
        let body = if !report && option_env!("LEAN_CACHE_REPOSITORY").is_some() {
            format!("{purpose} Available after index verification.")
        } else {
            format!("{purpose} Available after index verification. [Download the latest Truth snapshot and DAG](https://github.com/{REPO}/releases/latest)")
        };
        let response = api("releases")
            .args([
                "-X",
                "POST",
                "-f",
                &format!("tag_name={tag}"),
                "-f",
                &format!("target_commitish={source}"),
                "-f",
                &format!("name={title}"),
                "-f",
                &format!("body={body}"),
                "-f",
                "make_latest=false",
            ])
            .output()?;
        if !response.status.success() {
            // A concurrent planner may have created the same addressed release.
            if let Some(found) = optional(&format!("releases/tags/{tag}"))? {
                return Ok(found);
            }
        }
        Ok(serde_json::from_slice(&checked(response)?)?)
    }

    fn cache_candidate(tag: &str, digest: &str, data: &[u8]) -> Result<()> {
        if env::var("LEAN_MODULE_ACTIONS_CACHE").as_deref() != Ok("1") {
            return Ok(());
        }
        let dir = Scratch::new()?;
        let file = dir.0.join(FINAL);
        fs::write(&file, data)?;
        let key = format!(
            "lean-module-index-{}",
            tag.strip_prefix("lean-modules-")
                .ok_or("invalid module tag")?
        );
        cache_module(&key, digest, &file);
        Ok(())
    }

    // verus-boundary f816c1414353754bc89ef82d5bcc82f72d2bb02f7ce215aba42bab1c263a437a Connect the job flag, SDK or process output and stderr warning to module_put_failed and cache_call.
    fn cache_module(key: &str, digest: &str, file: &std::path::Path) {
        let flag = env::var("LEAN_MODULE_ACTIONS_CACHE");
        if module_put_failed(flag.as_deref().ok(), || {
            cache_call(
                BOUND_CACHE,
                || checkpoint_sdk::runtime::module_put(key, digest, file).is_ok(),
                || {
                    Command::new("node")
                        .args([
                            ".github/actions/lean-cache-shards/run.mjs",
                            "module-put",
                            key,
                            digest,
                        ])
                        .arg(file)
                        .stdout(std::process::Stdio::null())
                        .status()
                        .is_ok_and(|s| s.success())
                },
            )
        }) {
            eprintln!("Actions cache put unavailable for {key}");
        }
    }

    struct TagTransport<Q, G> {
        query: Q,
        get: G,
    }

    impl<Q, G> TagSource<Value> for TagTransport<Q, G>
    where
        Q: FnMut(Command) -> Result<Vec<u8>>,
        G: FnMut(&str) -> Result<Value>,
    {
        // verus-boundary 2c685efb3b8a2ec2f21f86129bb2fd0e3cd845c671e0aeae29ed404c6cbc0ad5 Expose the two native slices from the first slash in the repository setting.
        fn project_names(repo: &str) -> Option<(&str, &str)> {
            repo.split_once('/')
        }

        // verus-boundary 728decf4dbfda7fe1a14dd73b60cb99eb00430b1c9e3d719c75129a65ce16ff4 Borrow the suffix from str::strip_prefix for the exact refs/tags/ prefix.
        fn strip_ref(raw: &str) -> Option<&str> {
            raw.strip_prefix("refs/tags/")
        }

        // verus-boundary 376dbe90c2b4b4ee43a21759c97de42f1d2eccffabd81549d6952b97f8f9a9a4 Build the original GraphQL command with the supplied repository and optional cursor, returning the checked JSON or the first transport or decoding error.
        fn page(&mut self, owner: &str, name: &str, cursor: &Option<String>) -> Result<Value> {
            const QUERY: &str = "query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){refs(refPrefix:\"refs/tags/\",query:\"lean-modules-\",first:100,after:$cursor,orderBy:{field:TAG_COMMIT_DATE,direction:DESC}){nodes{name} pageInfo{endCursor hasNextPage}}}}";
            let mut cmd = gh();
            cmd.args(["api", "graphql", "-f", &format!("query={QUERY}")]);
            cmd.args([
                "-f",
                &format!("owner={owner}"),
                "-f",
                &format!("name={name}"),
            ]);
            if let Some(value) = cursor {
                cmd.args(["-f", &format!("cursor={value}")]);
            }
            Ok(serde_json::from_slice(&(self.query)(cmd)?)?)
        }

        // verus-boundary bceab24d1b1d045cc5a26cf4f335a883f163d5ebcbfbe654655f2fb86be7159e Request the matching refs endpoint for the supplied tag prefix through the original transport.
        fn overflow(&mut self, prefix: &str) -> Result<Value> {
            (self.get)(&format!("git/matching-refs/tags/{prefix}"))
        }
    }

    // verus-boundary 77b0558d0b326286d71201779737781238cfc5cbdeb888aa3bc1ee8fbe3441d1 Forward the ordered tag result or first diagnostic to ordinary_tags for the stable catalog filter.
    fn candidate_tags(plan: &Value, report: bool) -> Result<Vec<String>> {
        ordinary_tags(all_candidate_tags(plan, report))
    }

    // verus-boundary 06eda976ab7588ca404136eb2066d4075fb5b68b9edb99995d29cdc1a84d2245 Bind read_release_tags to the configured repository, checked GraphQL command and matching refs reader.
    fn all_candidate_tags(plan: &Value, report: bool) -> Result<Vec<String>> {
        let mut source = TagTransport {
            query: |mut command: Command| checked(command.output()?),
            get,
        };
        read_release_tags(&mut source, REPO, plan, report)
    }

    #[cfg(test)]
    #[derive(Default)]
    struct TagProbe {
        pages: std::collections::VecDeque<Result<Vec<u8>>>,
        requests: Vec<Vec<String>>,
        paths: Vec<String>,
    }

    #[cfg(test)]
    impl TagProbe {
        fn push(&mut self, nodes: Value, info: Value) {
            let refs = json!({"nodes":nodes, "pageInfo":info});
            let page = json!({"data":{"repository":{"refs":refs}}});
            self.pages.push_back(Ok(serde_json::to_vec(&page).unwrap()));
        }

        fn read(
            &mut self,
            plan: &Value,
            report: bool,
            extra: Result<Value>,
        ) -> Result<Vec<String>> {
            self.read_at("org/repo", plan, report, extra)
        }

        fn read_at(
            &mut self,
            repo: &str,
            plan: &Value,
            report: bool,
            extra: Result<Value>,
        ) -> Result<Vec<String>> {
            let mut reply = Some(extra);
            let mut source = TagTransport {
                query: |cmd: Command| {
                    assert_eq!(cmd.get_program(), "gh");
                    let args: Vec<_> = cmd
                        .get_args()
                        .map(|s| s.to_str().unwrap().to_string())
                        .collect();
                    assert_eq!(&args[..3], ["api", "graphql", "-f"]);
                    assert_eq!(
                        args[3],
                        concat!(
                            "query=",
                            "query($owner:String!,$name:String!,$cursor:String){repository(owner:$owner,name:$name){refs(refPrefix:\"refs/tags/\",query:\"lean-modules-\",first:100,after:$cursor,orderBy:{field:TAG_COMMIT_DATE,direction:DESC}){nodes{name} pageInfo{endCursor hasNextPage}}}}"
                        )
                    );
                    assert_eq!(&args[4..8], ["-f", "owner=org", "-f", "name=repo"]);
                    self.requests.push(args[8..].to_vec());
                    self.pages.pop_front().expect("unexpected page")
                },
                get: |path: &str| {
                    self.paths.push(path.to_string());
                    reply.take().expect("duplicate matching-refs")
                },
            };
            read_release_tags(&mut source, repo, plan, report)
        }
    }

    #[test]
    fn worker_archive_tags_order_base_and_overflow() -> Result<()> {
        let root = format!("lean-modules-{}", "a".repeat(40));
        let first = format!("lean-modules-{}", "b".repeat(40));
        let other = format!("lean-modules-{}", "c".repeat(40));
        let second = format!("{root}-part-2");
        let third = format!("{root}-part-3");
        let mut probe = TagProbe::default();
        probe.push(
            json!([{"name":first},{"name":root},{"name":format!("{other}-report")},{"name":second},{"name":first}]),
            json!({"hasNextPage":true,"endCursor":"p=1"}),
        );
        probe.push(
            json!([{"name":first},{"name":other},{"name":"stop"},{}]),
            Value::Null,
        );
        let plan = json!({"version":root,"base_version":"stop","source_only":"true"});
        let refs = json!([
            {"ref":format!("refs/tags/{third}")},{"ref":format!("refs/tags/{second}")},
            {"ref":format!("refs/tags/{other}-part-2")},{"ref":format!("refs/tags/{root}-part-02")},
            {"ref":format!("refs/tags/{third}")},
        ]);
        let names = probe.read(&plan, false, Ok(refs))?;
        assert_eq!(
            names,
            [&root, &first, &second, &other, &third].map(String::as_str)
        );
        assert_eq!(
            probe.requests,
            [Vec::<String>::new(), vec!["-f".into(), "cursor=p=1".into()]]
        );
        assert_eq!(
            probe.paths,
            [format!("git/matching-refs/tags/{root}-part-")]
        );
        Ok(())
    }

    #[test]
    fn worker_archive_tags_source_only_and_report() -> Result<()> {
        let root = format!("lean-modules-{}", "a".repeat(40));
        let report = format!("{root}-report");
        let version = format!("{report}-part-2");
        let mut probe = TagProbe::default();
        let mut plan = json!({"version":report,"source_only":true});
        let refs = json!([{"ref":format!("refs/tags/{version}")}]);
        assert_eq!(
            probe.read_at("unused", &plan, true, Ok(refs))?,
            [report.clone(), version.clone()]
        );
        assert!(probe.requests.is_empty());
        assert_eq!(
            probe.paths,
            [format!("git/matching-refs/tags/{report}-part-")]
        );

        plan["source_only"] = Value::Null;
        let mut probe = TagProbe::default();
        probe.push(
            json!([{"name":root},{"name":version},{"name":report}]),
            json!({"hasNextPage":false,"endCursor":null}),
        );
        assert_eq!(probe.read(&plan, true, Ok(json!([])))?, [report, version]);
        assert_eq!(probe.requests.len(), 1);
        assert_eq!(probe.paths.len(), 1);
        Ok(())
    }

    #[test]
    fn worker_archive_tags_cursor_and_first_error() {
        let plan = json!({"version":"v"});
        let more = |s: &str| json!({"hasNextPage":true,"endCursor":s});
        for (nodes, info, error) in [
            (Value::Null, Value::Null, "invalid release tag page"),
            (json!([{}]), Value::Null, "invalid name"),
            (
                json!([]),
                json!({"hasNextPage":1}),
                "invalid release tag pagination",
            ),
            (json!([]), json!({"hasNextPage":true}), "invalid endCursor"),
            (json!([]), more(""), "invalid release tag cursor"),
        ] {
            let mut p = TagProbe::default();
            p.push(nodes, info);
            assert_eq!(
                p.read(&plan, false, Err("later".into()))
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert_eq!(p.requests.len(), 1);
            assert!(p.paths.is_empty());
        }
        let mut p = TagProbe::default();
        for cursor in ["p1", "p2", "p1"] {
            p.push(json!([]), more(cursor));
        }
        assert_eq!(
            p.read(&plan, false, Ok(json!([]))).unwrap_err().to_string(),
            "invalid release tag cursor"
        );
        assert_eq!(p.requests.len(), 3);
        assert_eq!(p.requests[2], ["-f", "cursor=p2"]);
        assert!(p.paths.is_empty());

        let mut p = TagProbe::default();
        assert_eq!(
            p.read_at("invalid", &json!({}), false, Ok(json!([])))
                .unwrap_err()
                .to_string(),
            "invalid version"
        );
        assert_eq!(
            p.read_at("invalid", &plan, false, Ok(json!([])))
                .unwrap_err()
                .to_string(),
            "invalid publisher repository"
        );
        p.push(json!([]), more("p1"));
        p.pages.push_back(Err("page failed".into()));
        assert_eq!(
            p.read(&plan, false, Ok(json!([]))).unwrap_err().to_string(),
            "page failed"
        );
        assert_eq!(p.requests.len(), 2);
        assert!(p.paths.is_empty());
        let mut p = TagProbe::default();
        p.pages.push_back(Ok(b"{".to_vec()));
        let decode = serde_json::from_slice::<Value>(b"{").unwrap_err();
        assert_eq!(
            p.read(&plan, false, Ok(json!([]))).unwrap_err().to_string(),
            decode.to_string()
        );
        assert!(p.paths.is_empty());
        for (reply, error) in [
            (Err("refs failed".into()), "refs failed"),
            (Ok(Value::Null), "invalid overflow tags"),
            (Ok(json!([{}])), "invalid ref"),
            (Ok(json!([{"ref":"refs/heads/v"},{}])), "invalid tag ref"),
        ] {
            let mut p = TagProbe::default();
            p.push(json!([{"name":"base"},{}]), Value::Null);
            assert_eq!(
                p.read(&json!({"version":"v","base_version":"base"}), false, reply)
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert_eq!(p.paths, ["git/matching-refs/tags/v-part-"]);
        }
    }

    #[test]
    fn worker_archive_tags_catalog_suffix_bytes() {
        let input = [
            "root",
            "a-part-9999999",
            "a-part-10000000",
            "a-part-λ12345",
            "a-part-λ123456",
            "x-part-x-part-1",
            "a-part-",
            "a-part-01234567",
            "a-part-10000000",
            "tail",
        ];
        let tags = input.map(str::to_owned).to_vec();
        assert_eq!(
            ordinary_tags::<()>(Ok(tags)).unwrap(),
            ["root", "a-part-9999999", "a-part-λ12345", "a-part-", "tail"]
        );
        assert_eq!(ordinary_tags(Err("first")), Err("first"));
    }

    struct RecoveryTransport<Q, R, F> {
        tags: Q,
        read: R,
        visit: F,
    }

    impl<Q, R, F> UnitReleases<Value> for RecoveryTransport<Q, R, F>
    where
        R: FnMut(&str) -> Result<Option<Value>>,
    {
        // verus-boundary ecbc6ed57cbb60ccf48a4b467011a5db0c6b53395ee471939aa2238a414629b9 Read the supplied physical tag with the original optional Release endpoint and retain the transport error.
        fn lookup(&mut self, tag: &str) -> Result<Option<Value>> {
            (self.read)(&format!("releases/tags/{tag}"))
        }
    }

    impl<Q, R, F> RecoverySource<Value> for RecoveryTransport<Q, R, F>
    where
        Q: FnMut(&Value, bool) -> Result<Vec<String>>,
        R: FnMut(&str) -> Result<Option<Value>>,
        F: FnMut(&str, &str, &Value) -> Result<()>,
    {
        // verus-boundary db11c762bf97d323d57467c57b42f0d768f0b3d11ba4691c60946e5848b695b4 Serialize exactly the supplied version, base and source-only switch for the ordered tag reader.
        fn candidates(
            &mut self,
            version: &str,
            base: &Value,
            source_only: bool,
            report: bool,
        ) -> Result<Vec<String>> {
            (self.tags)(
                &json!({"version":version,"base_version":base,"source_only":source_only}),
                report,
            )
        }

        // verus-boundary 3551fa6e6830887945aa30dd5bcdfd5fc18bed484ec4c28ba06177a1353e4733 Invoke the recovery callback on the original tag, name and unmodified JSON asset, forwarding its result.
        fn visit(&mut self, tag: &str, name: &str, asset: &Value) -> Result<()> {
            (self.visit)(tag, name, asset)
        }
    }

    // verus-boundary 2b026c915c8259d9f31d250c13ed252b1b1050e7f5147e50a35754ecf4d46d56 Bind visit_compiler_assets to all_candidate_tags, optional and the caller-supplied asset visitor.
    pub(crate) fn compiler_assets(
        plan: &Value,
        visit: impl FnMut(&str, &str, &Value) -> Result<()>,
    ) -> Result<()> {
        let mut io = RecoveryTransport {
            tags: all_candidate_tags,
            read: optional,
            visit,
        };
        visit_compiler_assets(&mut io, plan)
    }

    struct HeaderTransport<F>(F);

    impl<F: FnMut(Command) -> Result<Vec<u8>>> HeaderRange<Value> for HeaderTransport<F> {
        // verus-boundary 29cf9f65aa10ab09801eb20f95bf26d462e594836bf4d3a688cd58e806a50073 Pass the supplied id and range with the binary Accept header to the checked GitHub CLI transport.
        fn download(&mut self, id: u64, range: &str) -> Result<Vec<u8>> {
            let mut cmd = api(&format!("releases/assets/{id}"));
            cmd.args(["-H", "Accept: application/octet-stream", "-H", range]);
            (self.0)(cmd)
        }
    }

    // verus-boundary 706a514042bdc27c6710a82a4f0362ec5fe7540abc49a7c23639ac599be57d56 Bind read_checkpoint_header to the original checked GitHub range reader.
    fn checkpoint_header(asset: &Value, fp: &str) -> Result<bool> {
        let mut io = HeaderTransport(|mut cmd: Command| checked(cmd.output()?));
        read_checkpoint_header(&mut io, asset, fp)
    }

    #[test]
    fn worker_archive_recovery_release_order() -> Result<()> {
        let version = format!("lean-modules-{}", "a".repeat(40));
        let part = format!("{version}-part-10000000");
        let plan = json!({"kind":"compiler","version":version,"source_only":true,"base_version":7});
        let events = std::cell::RefCell::new(Vec::new());
        let mut io = RecoveryTransport {
            tags: |q: &Value, report: bool| {
                assert_eq!(
                    q,
                    &json!({"version":version,"base_version":7,"source_only":false})
                );
                assert!(!report);
                Ok(vec![version.clone(), "absent".into(), part.clone()])
            },
            read: |path: &str| {
                events.borrow_mut().push(path.to_owned());
                let tag = path.strip_prefix("releases/tags/").unwrap();
                if tag == "absent" {
                    return Ok(None);
                }
                Ok(Some(
                    json!({"tag_name":tag,"draft":false,"prerelease":true,"assets":[
                        {"name":"z","state":"uploaded","id":1},
                        {"name":"skip","state":"new"},
                        {"name":"a","state":"uploaded","id":2}
                    ]}),
                ))
            },
            visit: |tag: &str, name: &str, asset: &Value| {
                events
                    .borrow_mut()
                    .push(format!("{tag}:{name}:{}", asset["id"]));
                Ok(())
            },
        };
        visit_compiler_assets(&mut io, &plan)?;
        assert_eq!(
            events.into_inner(),
            [
                format!("releases/tags/{version}"),
                format!("{version}:z:1"),
                format!("{version}:a:2"),
                "releases/tags/absent".into(),
                format!("releases/tags/{part}"),
                format!("{part}:z:1"),
                format!("{part}:a:2"),
            ]
        );
        Ok(())
    }

    #[test]
    fn worker_archive_recovery_version_and_first_error() {
        let version = format!("lean-modules-{}", "b".repeat(40));
        let mut io = RecoveryTransport {
            tags: |_: &Value, _: bool| Err("list failed".into()),
            read: |_: &str| panic!("unexpected release lookup"),
            visit: |_: &str, _: &str, _: &Value| panic!("unexpected asset"),
        };
        let plan = json!({"kind":"compiler","version":version});
        let invalid = "invalid compiler recovery version";
        for (row, error) in [
            (json!({}), "invalid version"),
            (json!({"kind":"compiler","version":0}), "invalid version"),
            (json!({"kind":"report","version":version}), invalid),
            (
                json!({"kind":"compiler","version":version.to_uppercase()}),
                invalid,
            ),
            (
                json!({"kind":"compiler","version":format!("{version}-part-2")}),
                invalid,
            ),
            (
                json!({"kind":"compiler","version":format!("{version}-report")}),
                invalid,
            ),
            (plan.clone(), "list failed"),
        ] {
            assert_eq!(
                visit_compiler_assets(&mut io, &row)
                    .unwrap_err()
                    .to_string(),
                error
            );
        }

        let uploaded = json!({"name":"x","state":"uploaded"});
        let pending = json!({"name":"x"});
        let release = |assets: Value| json!({"tag_name":"first","draft":false,"assets":assets});
        for (entry, visits, error) in [
            (Err("lookup failed".into()), 0, "lookup failed"),
            (
                Ok(json!({"tag_name":"other","draft":false})),
                0,
                "unexpected compiler release",
            ),
            (
                Ok(json!({"tag_name":"first","draft":0})),
                0,
                "unexpected compiler release",
            ),
            (Ok(release(Value::Null)), 0, "missing release assets"),
            (Ok(release(json!([{}]))), 0, "invalid name"),
            (
                Ok(release(json!([pending, uploaded]))),
                0,
                "duplicate release asset",
            ),
            (
                Ok(release(json!([uploaded, pending]))),
                1,
                "duplicate release asset",
            ),
            (Ok(release(json!([uploaded, {}]))), 1, "visit failed"),
        ] {
            let mut response = Some(entry);
            let mut count = 0;
            let mut io = RecoveryTransport {
                tags: |_: &Value, _: bool| Ok(vec!["first".into(), "later".into()]),
                read: |path: &str| {
                    assert_eq!(path, "releases/tags/first");
                    response.take().unwrap().map(Some)
                },
                visit: |tag: &str, name: &str, asset: &Value| {
                    assert_eq!((tag, name, asset), ("first", "x", &uploaded));
                    count += 1;
                    if error == "visit failed" {
                        Err(error.into())
                    } else {
                        Ok(())
                    }
                },
            };
            assert_eq!(
                visit_compiler_assets(&mut io, &plan)
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert!(response.is_none());
            assert_eq!(count, visits);
        }
    }

    #[test]
    fn worker_archive_checkpoint_label_and_size() -> Result<()> {
        let mut io = HeaderTransport(|_: Command| panic!("unexpected range"));
        let fp = "a".repeat(64);
        assert!(read_checkpoint_header(&mut io, &json!({"label":fp}), &fp)?);
        assert!(!read_checkpoint_header(
            &mut io,
            &json!({"label":" ","size":75,"id":1}),
            &fp
        )?);
        for row in [json!({}), json!({"size":"75"}), json!({"size":74,"id":1})] {
            assert!(!read_checkpoint_header(&mut io, &row, &fp)?);
        }
        for id in [json!(0), json!(-1), json!("9"), Value::Null] {
            let row = json!({"label":"","size":75,"id":id});
            assert_eq!(
                read_checkpoint_header(&mut io, &row, &fp)
                    .unwrap_err()
                    .to_string(),
                "invalid GitHub id"
            );
        }
        Ok(())
    }

    #[test]
    fn worker_archive_checkpoint_range_and_bytes() -> Result<()> {
        let fp = "a".repeat(64);
        let mut header = vec![0; 75];
        header[..4].copy_from_slice(&0x1f8b0808u32.to_be_bytes());
        header[9] = 1;
        header[10..74].copy_from_slice(fp.as_bytes());
        let read = |size: u64, reply: Result<Vec<u8>>, name: &str| {
            let mut answer = Some(reply);
            let mut io = HeaderTransport(|cmd: Command| {
                assert_eq!(cmd.get_program(), "gh");
                assert!(cmd.get_args().eq([
                    "api",
                    "--allow-escape-sequences",
                    &format!("repos/{REPO}/releases/assets/17"),
                    "-H",
                    "Accept: application/octet-stream",
                    "-H",
                    "Range: bytes=0-74",
                ]));
                answer.take().expect("second range request")
            });
            let row = json!({"id":17,"size":size,"label":false});
            let result = read_checkpoint_header(&mut io, &row, name);
            assert!(answer.is_none());
            result
        };
        assert!(read(75, Ok(header.clone()), &fp)?);
        assert!(read(u64::MAX, Ok(header.clone()), &fp)?);
        assert!(!read(75, Ok(header.clone()), &fp[1..])?);
        assert!(!read(75, Ok(header[..74].to_vec()), &fp)?);
        for offset in [0, 1, 2, 3, 10, 73, 74] {
            let mut wrong = header.clone();
            wrong[offset] ^= 1;
            assert!(!read(75, Ok(wrong), &fp)?);
        }
        header.push(0);
        assert!(!read(76, Ok(header), &fp)?);
        assert_eq!(
            read(75, Err("download failed".into()), &fp)
                .unwrap_err()
                .to_string(),
            "download failed"
        );
        Ok(())
    }

    impl PartialCommand<Value> for UnitReceipts {
        type Arg = OsString;
        // verus-boundary 9b73f6c0b016d3fae26d4655049179943e454105385ff81d32b718ed4c702556 Borrow the original native argument as OsStr without UTF-8 conversion.
        fn path(arg: &OsString) -> &std::ffi::OsStr {
            arg.as_os_str()
        }
        // verus-boundary 2f0f9652bee038e0436e4d08effdd9f2e3f887fdbcc9c31b7ff3f7c2b9c0a837 Pass the decoded plan unchanged to recover_rows.
        fn recover(&mut self, plan: &Value) -> Result<Value> {
            recover_rows(plan)
        }
    }

    // verus-boundary 94536eac65c3090027858a75aa31d1b04a6d7c6b71a175523a2e58ea85636553 Supply the original argv and native JSON and file readers to recovered_bytes.
    fn recover_bytes(args: &[OsString]) -> Result<Vec<u8>> {
        recovered_bytes(&mut UnitReceipts, args)
    }

    #[derive(Default)]
    pub(crate) struct Catalogs(BTreeMap<String, Option<BTreeMap<String, Value>>>);

    impl OwnerCatalog for Catalogs {
        type Entries = BTreeMap<String, Value>;

        // verus-boundary 2b071f4309f114fcbf7d843ab85f1821536cc31432b70388ea248b151b669c83 Query the native owner map for the presence of a cached entry, including a recorded 404.
        fn known(&self, owner: &str) -> bool {
            self.0.contains_key(owner)
        }

        // verus-boundary 0203c42c0cad5b7bab48e458f4bb26264aad44b869ed868752ab41610d503731 Insert the assets or confirmed absence selected by cache_owner under the exact physical tag.
        fn save(&mut self, owner: &str, records: Option<Self::Entries>) {
            self.0.insert(owner.to_owned(), records);
        }
    }

    struct ReleaseTransfer<'a, R, G> {
        catalogs: &'a mut Catalogs,
        destination: &'a std::path::Path,
        read: R,
        get: G,
    }

    impl<R, G> ShardTransfer for ReleaseTransfer<'_, R, G>
    where
        R: Fn(&str) -> Result<Option<Value>>,
        G: Fn(&str, [&str; 2], fs::File) -> Result<Output>,
    {
        type Entries = BTreeMap<String, Value>;
        type File = fs::File;
        type Error = Box<dyn Error>;

        // verus-boundary 1bc6a257f94b6d766ac17cc6dfd00d3adf49749a30cbdf56ac6dc73fdf1499e5 Box the original diagnostic chosen by fetch_physical.
        fn error(message: &'static str) -> Self::Error {
            message.into()
        }

        // verus-boundary 830ca4a2d14c14d3b814189f6f3bb88f7e9d201301033e9b7bf4d20d857de6e1 Borrow the owner map through the original optional Release transport supplied to lookup_with.
        fn lookup(&mut self, owner: &str) -> Result<Option<&Self::Entries>> {
            self.catalogs.lookup_with(owner, &self.read)
        }

        // verus-boundary 5e28756280be7e2b9d6393b39a2590322cd67c470cd1abd050fab4d5d3857940 Expose the named BTreeMap entry and its borrowed serde fields for shard_metadata and github_id.
        fn asset<'a>(catalog: &'a Self::Entries, name: &str) -> Option<PhysicalAsset<'a>> {
            let asset = catalog.get(name)?;
            Some(PhysicalAsset {
                state: asset["state"].as_str(),
                size: asset["size"].as_u64(),
                digest: asset["digest"].as_str(),
                id: asset["id"].as_u64().unwrap_or(0),
            })
        }

        // verus-boundary 006f1a82f0245fc8c1d1b8e0775c267b67684fdeafa8b98667ca503b2cf24a3f Open the destination with create_new and preserve the operating system error.
        fn create(&mut self) -> Result<fs::File> {
            Ok(fs::File::create_new(self.destination)?)
        }

        // verus-boundary de9e78a41b70fa72078e62ca10560e7a08c493fd9d2767af5c9720a189f6b93c Route the asset ID to the native binary API request and preserve the checked process status and stderr.
        fn download(&mut self, id: u64, file: fs::File) -> Result<()> {
            let out = (self.get)(
                &format!("releases/assets/{id}"),
                ["-H", "Accept: application/octet-stream"],
                file,
            )?;
            checked(out)?;
            Ok(())
        }

        // verus-boundary e910de8d41e7412187e580456c1635b80f2e7fde8c9ceb1d1b93e0a52eb262e6 Return the on-disk length of the selected destination after the child has exited.
        fn length(&mut self) -> Result<u64> {
            Ok(fs::metadata(self.destination)?.len())
        }
    }

    impl Catalogs {
        // verus-boundary d40c10b2fad7c83cc5bc5eb114419bb0dac82bc6359f2e0f473e9327b50650c1 Supply the native optional GitHub request to the cached owner reader.
        fn lookup(&mut self, owner: &str) -> Result<Option<&BTreeMap<String, Value>>> {
            self.lookup_with(owner, optional)
        }

        // verus-boundary e7cbc4c4d25de951decea366a55cd55332418680abc4ed0b01f5f8d34646f560 Wire the tag endpoint, regular_release projection, checked JSON asset map and native borrow to cache_owner.
        fn lookup_with(
            &mut self,
            owner: &str,
            read: impl FnOnce(&str) -> Result<Option<Value>>,
        ) -> Result<Option<&BTreeMap<String, Value>>> {
            cache_owner(
                self,
                owner,
                |tag| read(&format!("releases/tags/{tag}")),
                regular,
                |release| {
                    Ok(assets(release)?
                        .into_iter()
                        .map(|(k, v)| (k.to_owned(), v.clone()))
                        .collect())
                },
                || "invalid receipt owner release".into(),
            )?;
            Ok(self.0[owner].as_ref())
        }

        // verus-boundary 67f878e8a08758cf9efded78022b2a3fed4b5c7c54af8bb149ea4391cd7c6262 Forward the original JSON receipt and destination to the compiler variant of the shard reader.
        pub(crate) fn fetch_compiler(
            &mut self,
            row: &Value,
            destination: &std::path::Path,
        ) -> Result<()> {
            self.fetch_shard(row, destination, false)
        }

        // verus-boundary 506aa0452fa52237b982868aa6fe835be01a4cde7721f500438267971b573ebc Bind the original optional GitHub request and the file-backed binary command to fetch_with.
        fn fetch_shard(
            &mut self,
            row: &Value,
            destination: &std::path::Path,
            report: bool,
        ) -> Result<()> {
            self.fetch_with(row, destination, report, optional, |path, args, file| {
                Ok(api(path).args(args).stdout(file).output()?)
            })
        }

        // verus-boundary 488e6fc0b73cc19b51f6780083bace28a41397136bfdcc411eeb6d0cb0d2a9e9 Supply the native owner map, serde projection, path and process callbacks to fetch_physical.
        fn fetch_with(
            &mut self,
            row: &Value,
            destination: &std::path::Path,
            report: bool,
            read: impl Fn(&str) -> Result<Option<Value>>,
            get: impl Fn(&str, [&str; 2], fs::File) -> Result<Output>,
        ) -> Result<()> {
            let mut io = ReleaseTransfer {
                catalogs: self,
                destination,
                read,
                get,
            };
            fetch_physical(&mut io, &archive_fields(row), report)
        }

        pub(crate) fn confirm(
            &mut self,
            rows: &BTreeMap<String, Value>,
            report: bool,
        ) -> Result<BTreeMap<String, Value>> {
            let mut by_owner: BTreeMap<&str, Vec<(&String, &Value)>> = BTreeMap::new();
            for (name, row) in rows {
                let owner = field(row, "version")?;
                if !shard_owner(owner, report) {
                    return Err("invalid receipt owner".into());
                }
                by_owner.entry(owner).or_default().push((name, row));
            }
            let mut confirmed = BTreeMap::new();
            for (owner, entries) in by_owner {
                let Some(catalog) = self.lookup(owner)? else {
                    continue;
                };
                for (name, row) in entries {
                    let asset = catalog.get(field(row, "asset")?);
                    let digest = field(row, "sha256")?;
                    if confirmation(
                        asset.is_some(),
                        asset.is_some_and(|a| a["state"] == "uploaded"),
                        asset.is_some_and(|a| a["size"] == row["bytes"]),
                        lowercase_hex(digest.as_bytes(), 64)
                            && asset.is_some_and(|a| a["digest"] == format!("sha256:{digest}")),
                    ) == 1
                    {
                        confirmed.insert(name.clone(), row.clone());
                    }
                }
            }
            Ok(confirmed)
        }
    }

    pub(crate) fn confirmed_rows(
        rows: &BTreeMap<String, Value>,
        report: bool,
    ) -> Result<BTreeMap<String, Value>> {
        Catalogs::default().confirm(rows, report)
    }

    impl PartialRow for Value {
        // verus-boundary c979ec1f51028f0ae0d61a4b3befab786484637f532a748655d744913369db81 Create the empty native expected asset map.
        fn no_parts<'a>() -> ExpectedParts<'a, Value> {
            BTreeMap::new()
        }
        // verus-boundary 62520419425d518afbfc8cf15d1fdb3613c637511545166c7cf9e1c2e9556878 Borrow a planned shard and its descriptor by exact asset name.
        fn target<'a, 'b>(
            m: &'b ExpectedParts<'a, Value>,
            asset: &str,
        ) -> Option<&'b (&'a String, Value)> {
            m.get(asset)
        }
        // verus-boundary 9f50f8191c97f53e995f7b5aed8751e01940b50bb89f621978631f908a2ffcdf Insert the supplied native descriptor at the exact asset key.
        fn expect_part<'a>(
            m: &mut ExpectedParts<'a, Value>,
            asset: String,
            name: &'a String,
            row: Value,
        ) {
            m.insert(asset, (name, row));
        }
        // verus-boundary b75bea6dab79f48362612080f48dc644d496b0bb5a0ecff0be8fc62db220a644 Copy the JSON descriptor and assign the supplied legacy asset and key.
        fn legacy_part(&self, key: &str, asset: &str) -> Value {
            let mut legacy = self.clone();
            legacy["asset"] = json!(asset);
            legacy["key"] = json!(key);
            legacy
        }
        // verus-boundary 828522b657b2e4b4af800e4602c77026da8bae38cb54d6e7924d40340eff5c11 Clone the native row and assign the supplied version, bytes and digest in original field order.
        fn receipt(&self, tag: &str, size: &Value, digest: &str) -> Value {
            let mut row = self.clone();
            row["version"] = json!(tag);
            row["bytes"] = size.clone();
            row["sha256"] = json!(digest);
            row
        }
        // verus-boundary 81a57ed5a4586bba4aeead9d33af06d73d148eeae54adcd375f29183b86112bf Use BTreeMap::entry.or_insert and expose the borrowed first candidate.
        fn first_part<'a, 'b>(
            rows: &'b mut PartialRows<'a, Value>,
            name: &'a String,
            candidate: Value,
        ) -> &'b Value {
            rows.entry(name).or_insert(candidate)
        }
        // verus-boundary 4ad428030fce2117e16c53264abcd278ab2b883c995a1215a738946cec407341 Use BTreeMap::entry.or_insert_with to clone only the first owned descriptor.
        fn first_owner<'a, 'b>(
            rows: &'b mut PartialRows<'a, Value>,
            name: &'a String,
            candidate: &Value,
        ) -> &'b Value {
            rows.entry(name).or_insert_with(|| candidate.clone())
        }
        // verus-boundary f3276cfc66756654de75ae1d48ad8bf3ec25690c5dce4c735032ebcd9d55d4d9 Check the native owner map for this shard.
        fn owns_part<'a>(rows: &PartialRows<'a, Value>, name: &'a String) -> bool {
            rows.contains_key(name)
        }
        // verus-boundary e3c8f77d82ab43e13a78aca4b096b84bf728c7bb4c749c3a44ac1d646c6061b8 Insert one borrowed shard key into the native conflict set.
        fn flag<'a>(flags: &mut PartialFlags<'a>, name: &'a String) {
            flags.insert(name);
        }
        // verus-boundary 7fbc2dd65e8df71be8fe6d3e0ca1e788470160aff7115a3099f910073a0054a0 Read membership in the native conflict set.
        fn flagged<'a>(flags: &PartialFlags<'a>, name: &'a String) -> bool {
            flags.contains(name)
        }
        // verus-boundary 8a659f0a7aa2291fc9aa6487342667f1899403b7b5939c7ba156f4e4285bab8d Borrow keys in native BTreeMap order before replacing any disputed values.
        fn part_names<'a>(rows: &PartialRows<'a, Value>) -> Vec<&'a String> {
            rows.keys().copied().collect()
        }
        // verus-boundary 341c31baa628983bf52ff262c389c071c9e645a3f665573b1813b5edb1a2c29e Format the original diagnostic with the conflicting shard name.
        fn conflict(name: &str) -> Box<dyn Error> {
            format!("conflicting partials for module shard: {name}").into()
        }
        // verus-boundary ff901c483f66526cbaa1f0878dca41b5a657c560938235c354a8c1030427069d Remove the native owner entry at the selected name.
        fn remove_owner<'a>(rows: &mut PartialRows<'a, Value>, name: &'a String) -> Option<Value> {
            rows.remove(name)
        }
        // verus-boundary 73aed347ffffe288a09ebf4100f182c94825effccaf755e273779f76776a264d Replace the selected native row with the approved owned descriptor.
        fn replace_part<'a>(rows: &mut PartialRows<'a, Value>, name: &'a String, row: Value) {
            rows.insert(name, row);
        }
        // verus-boundary b168ec9c734a6a63412a27991cbafbb1c5bc01e9e3ec4b41ef693eb8f9e57674 Serialize the resulting ordered map with serde_json::to_value, preserving any encoder error.
        fn finish_parts(rows: PartialRows<Value>) -> Result<Value> {
            Ok(serde_json::to_value(rows)?)
        }
    }

    impl PartialRead<Value> for UnitReceipts {
        // verus-boundary bae3c13a07f37d07df82b83a0257bbe7a0083a390173747e015232bc27e946d4 Forward the unchanged plan and report flag to candidate_tags.
        fn tags(&mut self, plan: &Value, report: bool) -> Result<Vec<String>> {
            candidate_tags(plan, report)
        }
        // verus-boundary 16dcb961ba5310ced4981af483224677d1fb497e4f3309c50415e325c7cb6848 Read the selected physical checkpoint through checkpoint_header.
        fn header(&mut self, asset: &Value, fp: &str) -> Result<bool> {
            checkpoint_header(asset, fp)
        }
        // verus-boundary 1ee04d66458e3a61edb35387c7ceb83f08557538e44018ddbbc90e9e2f719d74 Query the native GitHub ref endpoint for the supplied owner tag.
        fn tag_ref(&mut self, owner: &str) -> Result<Value> {
            get(&format!("git/ref/tags/{owner}"))
        }
    }

    // verus-boundary 171ebff67f7f60c8e3ba3b5199f7a44b064c5858405f19f25c459285a26220a8 Supply the original plan to recover_partials with the native Release readers.
    pub(crate) fn recover_rows(plan: &Value) -> Result<Value> {
        recover_partials(&mut UnitReceipts, plan)
    }

    // verus-boundary d78acec62b89055a046995c39cf74225f38e78a16fca50982b7c401e05166bc2 Forward the original result to output_receipts and map its return to ExitCode.
    pub fn recover(args: &[OsString]) -> ExitCode {
        ExitCode::from(output_receipts(&mut ArchiveStreams, recover_bytes(args)))
    }

    #[cfg(test)]
    #[derive(Default)]
    struct PartialProbe {
        pages: Vec<(String, Result<Option<Value>>)>,
        lookups: Vec<String>,
        headers: Vec<String>,
        refs: Vec<String>,
        reference: Option<Result<Value>>,
        fail: Option<&'static str>,
        queries: Vec<(Value, bool)>,
    }

    #[cfg(test)]
    impl PartialProbe {
        fn plan(report: bool) -> Value {
            let source = "a".repeat(40);
            let tag = format!(
                "lean-modules-{source}{}",
                if report { "-report" } else { "" }
            );
            let row =
                |asset: &str| json!({"fingerprint":"c".repeat(64),"asset":asset,"key":"exact"});
            json!({"kind":if report {"report"} else {"compiler"},"schema":"lean-module-shards-v1",
                "source":source,"mathlib":"m","version":tag,"source_only":true,
                "shards":{"A":row("z"),"B":row("a")}})
        }
        fn asset(name: &str, sha: &str) -> Value {
            json!({"name":name,"state":"uploaded","digest":format!("sha256:{}",sha.repeat(64)),"size":75})
        }
        fn page(&mut self, tag: &str, assets: Value) {
            self.pages.push((
                tag.into(),
                Ok(Some(json!({"tag_name":tag,"draft":false,"assets":assets}))),
            ));
        }
        fn pair(&mut self, tag: &str, sha: &str) {
            self.page(tag, json!([Self::asset("z", sha), Self::asset("a", sha)]));
        }
    }

    #[cfg(test)]
    impl UnitReleases<Value> for PartialProbe {
        fn lookup(&mut self, tag: &str) -> Result<Option<Value>> {
            self.lookups.push(tag.into());
            let (next, result) = self.pages.remove(0);
            assert_eq!(tag, next);
            result
        }
    }

    #[cfg(test)]
    impl PartialRead<Value> for PartialProbe {
        fn tags(&mut self, plan: &Value, report: bool) -> Result<Vec<String>> {
            self.queries.push((plan.clone(), report));
            if self.fail == Some("tags") {
                return Err("tags".into());
            }
            Ok(self.pages.iter().map(|(t, _)| t.clone()).collect())
        }
        fn header(&mut self, asset: &Value, fp: &str) -> Result<bool> {
            assert_eq!(fp, "c".repeat(64));
            let name = field(asset, "name")?;
            self.headers.push(name.into());
            if self.fail == Some(name) {
                return Err("header".into());
            }
            Ok(asset["match"] != false)
        }
        fn tag_ref(&mut self, owner: &str) -> Result<Value> {
            self.refs.push(owner.into());
            self.reference
                .take()
                .unwrap_or_else(|| Ok(json!({"object":{"type":"commit","sha":"a".repeat(40)}})))
        }
    }

    #[test]
    fn worker_archive_partials_plan_and_legacy() -> Result<()> {
        let mut p = PartialProbe::plan(false);
        let mut io = PartialProbe::default();
        for (plan, msg) in [
            (json!({}), "invalid kind"),
            (json!({"kind":"other"}), "invalid publication kind"),
            (json!({"kind":"compiler"}), "invalid version"),
            (json!({"kind":"compiler","version":"v"}), "invalid source"),
            (
                json!({"kind":"compiler","version":"v","source":"a"}),
                "invalid publication plan",
            ),
        ] {
            assert_eq!(
                recover_partials(&mut io, &plan).unwrap_err().to_string(),
                msg
            );
        }
        for (k, v, msg) in [
            ("schema", json!("v1"), "invalid publication plan"),
            (
                "version",
                json!(format!("{}-part-2", field(&p, "version")?)),
                "invalid publication plan",
            ),
            ("source", json!("b".repeat(40)), "invalid publication plan"),
            ("mathlib", Value::Null, "invalid mathlib"),
            ("shards", json!([]), "missing planned shards"),
            ("shards", json!({"A":{}}), "invalid fingerprint"),
            (
                "shards",
                json!({"A":{"fingerprint":"A".repeat(64)}}),
                "invalid planned fingerprint",
            ),
            (
                "shards",
                json!({"A":{"fingerprint":"a".repeat(64)}}),
                "invalid asset",
            ),
        ] {
            let mut invalid = p.clone();
            invalid[k] = v;
            assert_eq!(
                recover_partials(&mut io, &invalid).unwrap_err().to_string(),
                msg
            );
        }
        assert!(io.queries.is_empty());
        let legacy = "m-A.tar.gz";
        let mut lookup = |plan: &Value, name: &str| {
            io.page("first", json!([PartialProbe::asset(name, "a")]));
            recover_partials(&mut io, plan)
        };
        let first = lookup(&p, legacy)?;
        assert_eq!(first["A"]["key"], "m-A");
        assert_eq!(first["A"]["asset"], legacy);
        assert_eq!(lookup(&PartialProbe::plan(true), legacy)?, json!({}));
        p["shards"]["A"]["assembly"] = Value::Null;
        assert_eq!(lookup(&p, legacy)?, json!({}));
        assert_eq!(lookup(&p, "z")?["A"]["key"], "exact");
        p = PartialProbe::plan(false);
        p["shards"]["A"]["asset"] = json!("m-B.tar.gz");
        p["shards"]["B"]["asset"] = json!(legacy);
        assert_eq!(lookup(&p, legacy)?["B"]["key"], "exact");
        assert_eq!(lookup(&p, "m-B.tar.gz")?["A"]["key"], "exact");
        p["shards"]["A"]["asset"] = json!(legacy);
        let last = lookup(&p, legacy)?;
        assert!(last.get("A").is_none());
        assert_eq!(last["B"]["key"], "exact");
        Ok(())
    }

    #[test]
    fn worker_archive_partials_order_and_metadata() -> Result<()> {
        let plan = PartialProbe::plan(false);
        let mut io = PartialProbe::default();
        io.pages.push(("absent".into(), Ok(None)));
        let mut a = PartialProbe::asset("a", "b");
        let mut z = PartialProbe::asset("z", "d");
        z["digest"] = json!("b".repeat(64));
        a["size"] = json!(u64::MAX);
        io.page("old", json!([z,a,{"name":"unrelated"}]));
        io.pair("new", "b");
        let rows = recover_partials(&mut io, &plan)?;
        assert_eq!(io.queries, [(plan.clone(), false)]);
        assert_eq!(io.lookups, ["absent", "old", "new"]);
        assert_eq!(io.headers, ["a", "z", "a", "z"]);
        assert!(io.refs.is_empty());
        assert_eq!(rows["A"]["version"], "old");
        assert_eq!(rows["B"]["bytes"], u64::MAX);
        assert_eq!(rows["B"]["sha256"], "b".repeat(64));
        for (key, value) in [
            ("state", json!("new")),
            ("size", json!(0)),
            ("size", json!("75")),
            ("digest", Value::Null),
            ("digest", json!("A".repeat(64))),
            ("digest", json!("a".repeat(63))),
            ("digest", json!(format!("sha256:sha256:{}", "a".repeat(64)))),
            ("match", json!(false)),
        ] {
            let mut row = PartialProbe::asset("z", "a");
            row[key] = value;
            let mut io = PartialProbe::default();
            io.page("one", json!([row]));
            assert_eq!(recover_partials(&mut io, &plan)?, json!({}));
            assert_eq!(io.headers.len(), usize::from(key == "match"));
        }
        Ok(())
    }

    #[test]
    fn worker_archive_partials_first_error() {
        let plan = PartialProbe::plan(false);
        let read = |io: &mut PartialProbe| recover_partials(io, &plan).unwrap_err().to_string();
        let mut io = PartialProbe {
            fail: Some("tags"),
            ..Default::default()
        };
        assert_eq!(read(&mut io), "tags");
        assert!(io.lookups.is_empty());
        for (release, msg) in [
            (
                json!({"tag_name":"wrong","draft":false}),
                "unexpected module release",
            ),
            (
                json!({"tag_name":"one","draft":true}),
                "unexpected module release",
            ),
            (
                json!({"tag_name":"one","draft":false}),
                "missing release assets",
            ),
            (
                json!({"tag_name":"one","draft":false,"assets":[PartialProbe::asset("a","a"),{"name":"a"}]}),
                "duplicate release asset",
            ),
        ] {
            let mut io = PartialProbe::default();
            io.pages.push(("one".into(), Ok(Some(release))));
            assert_eq!(read(&mut io), msg);
            assert!(io.headers.is_empty());
        }
        let mut io = PartialProbe {
            fail: Some("a"),
            ..Default::default()
        };
        io.pair("old", "a");
        io.pair("other", "b");
        assert_eq!(read(&mut io), "header");
        assert_eq!(io.headers, ["a"]);
        assert_eq!(io.lookups, ["old"]);
        for late in [false, true] {
            let mut io = PartialProbe::default();
            io.pair("old", "a");
            io.pair("other", "b");
            if late {
                io.pages.push(("late".into(), Err("late lookup".into())));
            }
            assert_eq!(
                read(&mut io),
                if late {
                    "late lookup"
                } else {
                    "conflicting partials for module shard: A"
                }
            );
            assert!(io.refs.is_empty());
        }
    }

    #[test]
    fn worker_archive_partials_owner_and_conflicts() -> Result<()> {
        let plan = PartialProbe::plan(true);
        let root = field(&plan, "version")?;
        let part = format!("{root}-part-2");
        let mut io = PartialProbe::default();
        io.pair("foreign", "a");
        io.pair(&part, "b");
        io.pair(root, "b");
        let rows = recover_partials(&mut io, &plan)?;
        assert_eq!(io.queries, [(plan.clone(), true)]);
        assert_eq!(io.refs, [part.as_str()]);
        assert_eq!(rows["A"]["version"], part);
        assert_eq!(rows["B"]["version"], part);
        let mut io = PartialProbe::default();
        io.pair("foreign", "a");
        io.pair(root, "a");
        assert_eq!(recover_partials(&mut io, &plan)?["A"]["version"], "foreign");
        assert!(io.refs.is_empty());
        for second in [&part, &format!("{root}-other")] {
            let mut io = PartialProbe::default();
            io.pair(if second == &part { root } else { "foreign" }, "a");
            io.pair(second, "b");
            assert_eq!(
                recover_partials(&mut io, &plan).unwrap_err().to_string(),
                "conflicting partials for module shard: A"
            );
            assert!(io.refs.is_empty());
        }
        let mut io = PartialProbe::default();
        io.pair("foreign", "a");
        io.page(&part, json!([PartialProbe::asset("z", "b")]));
        io.page(root, json!([PartialProbe::asset("a", "b")]));
        recover_partials(&mut io, &plan)?;
        assert_eq!(io.refs, [part.as_str(), root]);
        for (response, msg) in [
            (Err("ref failed".into()), "ref failed"),
            (Ok(json!({"object":{"type":"tag"}})), "invalid sha"),
            (
                Ok(json!({"object":{"type":"tag","sha":"a".repeat(40)}})),
                "module tag differs from its claimed source",
            ),
            (
                Ok(json!({"object":{"type":"commit","sha":"b".repeat(40)}})),
                "module tag differs from its claimed source",
            ),
        ] {
            let mut io = PartialProbe {
                reference: Some(response),
                ..Default::default()
            };
            io.pair("foreign", "a");
            io.pair(root, "b");
            assert_eq!(
                recover_partials(&mut io, &plan).unwrap_err().to_string(),
                msg
            );
            assert_eq!(io.refs, [root]);
        }
        Ok(())
    }

    #[cfg(test)]
    impl PartialCommand<Value> for ArchiveProbe {
        type Arg = OsString;
        fn path(arg: &OsString) -> &std::ffi::OsStr {
            arg.as_os_str()
        }
        fn recover(&mut self, plan: &Value) -> Result<Value> {
            self.hit("rows")?;
            Ok(plan.clone())
        }
    }

    #[test]
    fn worker_archive_partials_command_bytes_and_errors() -> Result<()> {
        let dir = Scratch::named(&env::temp_dir(), "recover-rows")?;
        let file = dir.0.join("plan").into_os_string();
        let args = std::slice::from_ref(&file);
        for invalid in [vec![], vec![file.clone(), file.clone()]] {
            let mut io = ArchiveProbe::default();
            assert_eq!(
                recovered_bytes(&mut io, &invalid).unwrap_err().to_string(),
                "usage: recover-module-receipts PLAN"
            );
            assert!(io.calls.is_empty());
        }
        let mut io = ArchiveProbe::default();
        let missing = fs::read(&file).unwrap_err().to_string();
        assert_eq!(
            recovered_bytes(&mut io, args).unwrap_err().to_string(),
            missing
        );
        assert_eq!(io.calls, ["read"]);
        fs::write(&file, b"{")?;
        let mut io = ArchiveProbe::default();
        assert_eq!(
            recovered_bytes(&mut io, args).unwrap_err().to_string(),
            serde_json::from_slice::<Value>(b"{")
                .unwrap_err()
                .to_string()
        );
        assert_eq!(io.calls, ["read", "decode"]);
        fs::write(&file, b" { \"kind\": \"report\" }\n")?;
        let calls = ["read", "decode", "rows", "encode"];
        for (i, &step) in calls.iter().enumerate() {
            let mut io = ArchiveProbe {
                fail: Some(step),
                ..Default::default()
            };
            assert_eq!(
                recovered_bytes(&mut io, args).unwrap_err().to_string(),
                step
            );
            assert_eq!(io.calls, calls[..=i]);
        }
        let mut io = ArchiveProbe::default();
        assert_eq!(recovered_bytes(&mut io, args)?, br#"{"kind":"report"}"#);
        assert_eq!(io.calls, calls);
        assert_eq!(
            recover_bytes(args).unwrap_err().to_string(),
            "invalid version"
        );
        Ok(())
    }

    pub(crate) fn load_splits(plan: &Value) -> Result<BTreeMap<String, Value>> {
        use crate::staged_compiler::runtime::fingerprint;
        let mut expected = BTreeMap::new();
        for (name, row) in plan["shards"].as_object().ok_or("missing shards")? {
            let fp = field(row, "fingerprint")?;
            let mut key = json!([name, fp]);
            if let Some(assembly) = row.get("assembly") {
                key.as_array_mut().unwrap().push(assembly.clone());
            } else {
                expected.insert(format!("split-{fp}.json"), (name, false));
            }
            expected.insert(format!("split-{}.json", fingerprint(&key)?), (name, true));
        }
        let mut splits = BTreeMap::new();
        for tag in candidate_tags(plan, false)? {
            let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
                continue;
            };
            if release["tag_name"] != tag || release["draft"] != false {
                return Err("invalid split release".into());
            }
            let catalog = assets(&release)?;
            let mut files: Vec<_> = catalog
                .iter()
                .filter_map(|(k, v)| {
                    expected
                        .get(*k)
                        .map(|(name, qualified)| (*name, *qualified, *v))
                })
                .collect();
            files.sort_by_key(|(_, qualified, _)| !*qualified);
            for (name, qualified, asset) in files {
                if splits.contains_key(name)
                    || asset["state"] != "uploaded"
                    || !asset["size"]
                        .as_u64()
                        .is_some_and(|s| (1..=LIMIT).contains(&s))
                {
                    continue;
                }
                let data: Value = serde_json::from_slice(&read_bytes(asset)?)?;
                let row = &plan["shards"][name];
                let owner = field(&data, "group")?;
                let mut members = Vec::new();
                for list in data["layout"].as_object().ok_or("invalid layout")?.values() {
                    for member in list.as_array().ok_or("invalid children")? {
                        members.push(member.as_str().ok_or("invalid member")?);
                    }
                }
                members.sort_unstable();
                let prefix = format!("{owner}.");
                let equal = !members.is_empty()
                    && members.windows(2).all(|v| v[0] != v[1])
                    && row["members"] == json!(members);
                match split_choice(
                    equal,
                    data["fingerprint"] == row["fingerprint"]
                        && data["assembly"] == row["assembly"],
                    owner == name,
                    qualified,
                    members
                        .iter()
                        .all(|n| *n == owner || n.starts_with(&prefix)),
                ) {
                    SplitChoice::SkipLegacy => continue,
                    SplitChoice::Reject => {
                        return Err(format!("split differs from plan for {name}").into());
                    }
                    SplitChoice::Use => {
                        splits.insert(name.clone(), data["layout"].clone());
                    }
                }
            }
        }
        Ok(splits)
    }

    pub(crate) fn expand(plan: &mut Value, splits: BTreeMap<String, Value>) -> Result<()> {
        use crate::staged_compiler::runtime::fingerprint;
        let version = plan
            .get("mathlib_version")
            .unwrap_or(&plan["mathlib"])
            .as_str()
            .ok_or("missing mathlib version")?
            .to_owned();
        for (group, layout) in splits {
            plan["shards"]
                .as_object_mut()
                .ok_or("invalid shards")?
                .remove(&group)
                .ok_or("missing split group")?;
            for (child, list) in layout.as_object().ok_or("invalid split layout")? {
                let mut names = list
                    .as_array()
                    .ok_or("invalid shard members")?
                    .iter()
                    .map(|n| n.as_str().ok_or("invalid member"))
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                names.sort_unstable();
                let key = format!("{version}-{child}.tar.gz");
                if !child_allowed(
                    !names.is_empty() && !child.is_empty(),
                    names.windows(2).any(|pair| pair[0] == pair[1]),
                    plan["shards"].get(child).is_some(),
                    key.chars().count(),
                ) {
                    return Err(format!("invalid child shard {child}").into());
                }
                let mut inputs = Vec::new();
                for name in &names {
                    let target = &mut plan["targets"][*name];
                    if target["shard"] != group {
                        return Err("split target belongs to another group".into());
                    }
                    inputs.push(json!([name, field(target, "key")?]));
                    target["shard"] = json!(child);
                }
                let fp = fingerprint(&json!([
                    [plan["schema"], "compiler"],
                    plan["mathlib"],
                    inputs
                ]))?;
                plan["shards"][child] = json!({"members":names,"fingerprint":fp,"asset":key,"key":key,"artifact_kind":"compiler"});
            }
        }
        Ok(())
    }

    struct AssetRange {
        id: u64,
        size: u64,
        offset: u64,
        next: u64,
        bytes: std::io::Cursor<Vec<u8>>,
    }

    impl std::io::Read for AssetRange {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            use std::io::Error;
            use std::process::Stdio;
            let n = self.bytes.read(buf)?;
            if n > 0 || buf.is_empty() || self.offset == self.size {
                return Ok(n);
            }
            let length = self.next.min(self.size - self.offset);
            let end = self.offset + length - 1;
            let mut child = api(&format!("releases/assets/{}", self.id))
                .args([
                    "-H",
                    "Accept: application/octet-stream",
                    "-H",
                    &format!("Range: bytes={}-{end}", self.offset),
                ])
                .stdout(Stdio::piped())
                .spawn()?;
            let mut bytes = Vec::new();
            let read = child
                .stdout
                .take()
                .unwrap()
                .take(length + 1)
                .read_to_end(&mut bytes);
            let status = child.wait()?;
            if read? as u64 != length || !status.success() {
                return Err(Error::other("invalid compiler checkpoint range"));
            }
            self.offset += length;
            self.next = (self.next * 2).min(1024 * 1024);
            self.bytes = std::io::Cursor::new(bytes);
            self.bytes.read(buf)
        }
    }

    const BOUND_CACHE: bool = option_env!("LEAN_CACHE_REPOSITORY").is_some();

    // verus-boundary ec6db0dff7d65625c87fca175636078cd6352abba477ae93ea15205b31fa1782 Connect cache_call to the Rust inventory reader and the original process, scratch JSON, and diagnostic streams.
    pub(crate) fn compiler_inventory(kind: &str) -> Result<Value> {
        cache_call(
            BOUND_CACHE,
            || compiler_checkpoint::runtime::compiler_entries(kind),
            || {
                let scratch = Scratch::new()?;
                let file = scratch.0.canonicalize()?.join("entries.json");
                let output = Command::new("node")
                    .args([
                        ".github/actions/lean-cache-shards/run.mjs",
                        "compiler-cache-list",
                        kind,
                    ])
                    .arg(&file)
                    .output()?;
                if !output.stdout.is_empty() {
                    eprint!("{}", String::from_utf8_lossy(&output.stdout));
                }
                checked(output)?;
                Ok(serde_json::from_slice(&fs::read(file)?)?)
            },
        )
    }

    // verus-boundary 2b00af0f51ab5adea170fd26d27908c705aed53b6533a1591a92cf3fe824fcc0 Supply the pinned SDK and original process transports to cache_call with the same key, digest, length and path.
    fn cache_put(
        kind: &str,
        id: &str,
        digest: &str,
        size: u64,
        file: &std::path::Path,
    ) -> Result<()> {
        cache_call(
            BOUND_CACHE,
            || checkpoint_sdk::runtime::put(kind, id, digest, size, file),
            || {
                checked(
                    Command::new("node")
                        .args([
                            ".github/actions/lean-cache-shards/run.mjs",
                            "compiler-cache-put",
                            kind,
                            id,
                            digest,
                            &size.to_string(),
                        ])
                        .arg(file)
                        .output()?,
                )?;
                Ok(())
            },
        )
    }

    // verus-boundary feca500f4c6f8a444a154b819491b53ca944824a6e8da74d748a892d74ab2185 Write the catalog bytes to the scratch file and pass their sha2 digest as both ID and expected digest.
    pub(crate) fn put_catalog(data: &[u8]) -> Result<()> {
        let scratch = Scratch::new()?;
        let file = scratch.0.canonicalize()?.join("catalog.json");
        fs::write(&file, data)?;
        let id = sha(data);
        cache_put("catalog", &id, &id, data.len() as u64, &file)
    }

    // verus-boundary 2171f9cedad7834c7f62049a69205593faad7b7bc62c42692a384e242b8eb65f Poll the OS child against the monotonic deadline, terminating and reaping it on expiration or wait error.
    fn wait_get(cmd: &mut Command, deadline: Instant) -> Result<Option<ExitStatus>> {
        if Instant::now() >= deadline {
            return Ok(None);
        }
        // The action writes its payload to a file, never to the receipt stream.
        let mut child = cmd.stdin(Stdio::null()).stdout(Stdio::null()).spawn()?;
        loop {
            match child.try_wait() {
                Ok(Some(status)) => return Ok(Some(status)),
                Ok(None) => (),
                Err(error) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(error.into());
                }
            }
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                let kill = child.kill();
                child.wait()?;
                kill?;
                return Ok(None);
            }
            std::thread::sleep(remaining.min(Duration::from_millis(20)));
        }
    }

    // verus-boundary f6a6807f0f720e778178bc50d60467acafe73fbc8da276de9279a41b2c240c2d Supply per-attempt scratch paths, clock, child command and filesystem callbacks to run_get.
    fn get_with_retry(
        command: impl FnMut(&Scratch, &std::path::Path, Instant) -> Result<Option<bool>>,
        scratch: &Scratch,
        file: &std::path::Path,
        deadline: Instant,
        per_attempt: Duration,
    ) -> Result<bool> {
        run_get(
            command,
            |mut command, attempt| {
                let dir = scratch.0.join(format!("get-{attempt}"));
                fs::create_dir(&dir)?;
                let stage = Scratch(dir);
                let payload = stage.0.canonicalize()?.join("payload");
                let until = deadline.min(Instant::now() + per_attempt);
                let status = command(&stage, &payload, until)?;
                Ok((command, (stage, payload), status))
            },
            || Instant::now() < deadline,
            || eprintln!("Compiler cache GET timed out, retrying once"),
            |(_, path)| Ok(fs::symlink_metadata(path)?.is_file()),
            |(_, path)| Ok(fs::rename(path, file)?),
            |message| message.into(),
        )
    }

    #[cfg(test)]
    #[test]
    fn cache_get_budget_and_retry() {
        assert_eq!(cache_get_seconds(0), 120);
        assert_eq!(cache_get_seconds(524287), 120);
        assert_eq!(cache_get_seconds(524288), 121);
        assert_eq!(cache_get_seconds(1679 * 524288), 1799);
        assert_eq!(cache_get_seconds(1680 * 524288), 1800);
        assert_eq!(cache_get_seconds(u64::MAX), 1800);
        let scratch = Scratch::new().unwrap();
        let file = scratch.0.join("output");
        for recover in [true, false] {
            let mut calls = 0;
            let result = get_with_retry(
                |_, payload, _| {
                    calls += 1;
                    assert!(!payload.try_exists()?);
                    if recover && calls == 2 {
                        fs::write(payload, b"good")?;
                        Ok(Some(true))
                    } else {
                        fs::write(payload, b"partial")?;
                        Ok(None)
                    }
                },
                &scratch,
                &file,
                Instant::now() + Duration::from_secs(10),
                Duration::from_millis(300),
            );
            assert_eq!(calls, 2);
            for attempt in 0..=1 {
                assert!(!scratch.0.join(format!("get-{attempt}")).exists());
            }
            if recover {
                assert!(result.unwrap());
                assert_eq!(fs::read(&file).unwrap(), b"good");
                fs::remove_file(&file).unwrap();
            } else {
                assert!(result.unwrap_err().to_string().contains("timed out"));
                assert!(!file.exists());
            }
        }
    }

    #[test]
    fn resume_checks_the_original_coordinates() {
        assert_eq!(compiler_release(Err("denied"), true, || Ok(1), || panic!()), Err("denied"));
        assert_eq!(compiler_release(Ok(None), false, || Ok(1), || "missing"), Err("missing"));
        assert_eq!(compiler_release(Ok(None), true, || Ok(1), || "missing"), Ok(1));
        assert_eq!(
            compiler_release(Ok(Some(7)), true, || panic!(), || "missing"),
            Ok(7)
        );
        let absent = prior_coordinates(
            false, None::<u8>, None, |_| panic!(), |_| panic!(), |error| error,
        );
        assert_eq!(absent, Err("missing prior compiler coordinates"));
        let index = prior_coordinates(
            false, Some(2), Some(3),
            |id| {
                assert_eq!(id, 2);
                Err("index differs")
            },
            |_| panic!(),
            |error| error,
        );
        assert_eq!(index, Err("index differs"));
        for (capacity, base) in [(true, true), (false, true), (true, false), (false, false)] {
            let result = prior_coordinates(
                false, None, Some(3), |_| panic!(),
                |id| {
                    assert_eq!(id, 3);
                    Ok((capacity, base))
                },
                |error| error,
            );
            if capacity && base {
                assert_eq!(result, Ok(()));
            } else {
                assert_eq!(result, Err("compiler checkpoint coordinates changed"));
            }
        }
    }

    #[test]
    fn replay_stops_at_first_error() {
        let missing = optional_response::<(), &str, _, _, _>(
            false, || true, || panic!(), || panic!(),
        );
        assert_eq!(missing, Ok(None));
        assert_eq!(
            optional_response(false, || false, || Ok(1), || "denied"),
            Err("denied")
        );
        assert_eq!(
            optional_response(true, || panic!(), || Err::<(), _>("bad JSON"), || panic!()),
            Err("bad JSON")
        );

        let source = "a".repeat(40);
        for (observed, expected) in [
            (Err("read failed"), Err("read failed")),
            (Ok((source.clone(), None)), Ok(3)),
        ] {
            assert_eq!(replay(observed, |_| panic!(), |_| panic!(), |_| panic!()), expected);
        }
        let saved = || {
            Ok((source.clone(), Some(SavedPlan {
                data: b"  {}\n".to_vec(),
                lanes: 2,
                shards: 7,
            })))
        };
        assert_eq!(
            replay(saved(), |_| Err("moved"), |_| panic!(), |_| panic!()),
            Err("moved")
        );
        assert_eq!(
            replay(saved(), |_| Ok(()), |_| Err("stdout"), |_| panic!()),
            Err("stdout")
        );
        let calls = std::cell::RefCell::new(Vec::new());
        let actual = replay(
            saved(),
            |head| {
                assert_eq!(head, &source);
                calls.borrow_mut().push("checkout");
                Ok(())
            },
            |bytes| {
                assert_eq!(bytes, b"  {}\n");
                calls.borrow_mut().push("stdout");
                Ok(())
            },
            |count| {
                assert_eq!(count, 2);
                calls.borrow_mut().push("outputs");
                Err("output file")
            },
        );
        assert_eq!(actual, Err("output file"));
        assert_eq!(calls.into_inner(), ["checkout", "stdout", "outputs"]);
    }

    #[test]
    fn release_and_catalog_readback() {
        // An invalid id distinguishes an admitted size from a size error
        // before the transport can be invoked, without a GiB allocation.
        for (name, size, error) in [
            ("compiler-plan-v2.json", LIMIT + 1, "invalid GitHub id"),
            ("compiler-plan-v2.json", 1_073_741_824, "invalid GitHub id"),
            ("compiler-plan-v2.json", 1_073_741_825, "invalid index size"),
            ("compiler-plan-v1.json", LIMIT + 1, "invalid index size"),
            ("compiler-plan-v2.json.bak", LIMIT + 1, "invalid index size"),
            ("publication-layout.json", LIMIT + 1, "invalid index size"),
            ("index.json", LIMIT + 1, "invalid index size"),
            ("candidate-index.json", LIMIT + 1, "invalid index size"),
            ("compiler-units-abc.json", LIMIT + 1, "invalid index size"),
        ] {
            let asset = json!({"name": name, "state": "uploaded", "size": size, "id": 0});
            assert_eq!(
                read_bytes(&asset).unwrap_err().to_string(),
                error,
                "{name} at {size}"
            );
        }
        let one = json!({"name":"index.json","id":9});
        let other = json!({"name":"candidate-index.json","id":7});
        let release = json!({"assets":[one,other]});
        let indexed = assets(&release).unwrap();
        assert_eq!(indexed["index.json"], &one);
        assert_eq!(indexed["candidate-index.json"], &other);
        for bad in [
            json!({}),
            json!({"assets":[one,one]}),
            json!({"assets":[{}]}),
        ] {
            assert!(assets(&bad).is_err());
        }
        let hash = |b: &Vec<u8>| format!("sha256:{}", sha(b));
        let bytes = b"index".to_vec();
        let expected = hash(&bytes);
        for (size, uploaded, id, msg) in [
            (0, false, 0, "invalid index size"),
            (LIMIT + 1, true, 1, "invalid index size"),
            (1, false, 0, "incomplete release asset"),
            (LIMIT, true, 0, "invalid GitHub id"),
        ] {
            assert_eq!(
                release_bytes(FINAL, size, uploaded, id, &expected, |_| panic!(), hash, |m| m),
                Err(msg)
            );
        }
        let fetch = |id| {
            assert_eq!(id, 9);
            Ok(bytes.clone())
        };
        for size in [LIMIT + 1, 1_073_741_824] {
            assert_eq!(
                release_bytes(PLAN_ASSET, size, true, 9, &expected, fetch, hash, |m| m),
                Err("Release asset readback differs from metadata")
            );
        }
        assert_eq!(
            release_bytes(PLAN_ASSET, 5, true, 9, "wrong", fetch, hash, |m| m),
            Err("Release asset readback differs from metadata")
        );
        assert_eq!(
            release_bytes(FINAL, 5, true, 9, &expected, fetch, hash, |m| m),
            Ok(bytes.clone())
        );
        assert_eq!(
            release_bytes(FINAL, 5, true, 9, &expected, |_| Err("denied"), hash, |m| m),
            Err("denied")
        );
        for (size, digest) in [(4, expected.as_str()), (5, "wrong")] {
            assert_eq!(
                release_bytes(FINAL, size, true, 9, digest, fetch, hash, |m| m),
                Err("Release asset readback differs from metadata")
            );
        }

        let id = sha(&bytes);
        let catalog = |get, size, data: &[u8]| {
            catalog_bytes(
                &id,
                5,
                || get,
                || Ok(size),
                || Ok(data.to_vec()),
                |v| sha(v),
                |m| m,
            )
        };
        assert_eq!(catalog(Ok(true), 5, &bytes), Ok(Some(bytes.clone())));
        assert_eq!(catalog(Ok(false), 0, b""), Ok(None));
        assert_eq!(catalog(Err("denied"), 0, b""), Err("denied"));
        assert_eq!(
            catalog(Ok(true), 4, &bytes),
            Err("compiler catalog length mismatch")
        );
        for altered in [b"index!".as_slice(), b"wrong"] {
            assert_eq!(
                catalog(Ok(true), 5, altered),
                Err("compiler catalog digest mismatch")
            );
        }
        assert_eq!(
            cache_call(true, || Err::<(), _>("sdk"), || panic!()),
            Err("sdk")
        );
        assert_eq!(cache_call(false, || panic!(), || 4), 4);
        assert_eq!(get_exit(Some(0), || "error"), Ok(true));
        assert_eq!(get_exit(Some(4), || "error"), Ok(false));
        for code in [Some(5), Some(1), None] {
            assert_eq!(get_exit(code, || "error"), Err("error"));
        }
        assert!(!module_hit(false, || panic!(), || panic!()));
        assert!(!module_hit(true, || false, || panic!()));
        assert!(!module_hit(true, || true, || false));
        assert!(module_hit(true, || true, || true));
        assert!(!module_put_failed(None, || panic!()));
        assert!(!module_put_failed(Some("true"), || panic!()));
        assert!(!module_put_failed(Some("1"), || true));
        assert!(module_put_failed(Some("1"), || false));
        for status in [Ok(Some(false)), Err("denied"), Ok(None), Ok(Some(true))] {
            let result = run_get(
                (),
                |(), attempt| {
                    assert_eq!(attempt, 0);
                    Ok(((), (), status?))
                },
                || false,
                || panic!("retry without budget"),
                |_| Ok(false),
                |_| panic!("unverified payload"),
                |message| message,
            );
            match status {
                Ok(Some(false)) => assert_eq!(result, Ok(false)),
                Err(e) => assert_eq!(result, Err(e)),
                Ok(None) => assert_eq!(result, Err("compiler cache GET timed out")),
                Ok(Some(true)) => assert_eq!(result, Err("invalid compiler cache payload")),
            }
        }
    }

    // verus-boundary 7a82859b1ba4519419fce977b3f6a51f8019424bcb83d7df301e6d9067dfc341 Adapt the configured deadline, SDK and original child status to cache_call, get_exit and run_get.
    fn cache_get(
        kind: &str,
        id: &str,
        digest: &str,
        size: u64,
        scratch: &Scratch,
        file: &std::path::Path,
    ) -> Result<bool> {
        const TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";
        let configured = env::var_os(TIMEOUT);
        let raw = configured.as_deref().map(std::ffi::OsStr::as_encoded_bytes);
        let seconds = crate::operation_budget::operation_timeout(raw)
            .ok_or_else(|| format!("{TIMEOUT} must be 1..21600"))?;
        get_with_retry(
            |stage, payload, until| {
                cache_call(
                    BOUND_CACHE,
                    || checkpoint_sdk::runtime::get(kind, id, digest, size, payload, until),
                    || {
                        let mut cmd = Command::new("node");
                        cmd.args([
                            ".github/actions/lean-cache-shards/run.mjs",
                            "compiler-cache-get",
                            kind,
                            id,
                            digest,
                            &size.to_string(),
                        ]);
                        cmd.arg(payload);
                        if let Some(temp) = env::var_os("RUNNER_TEMP") {
                            let sdk = PathBuf::from(temp).join("lean-actions-sdk");
                            fs::create_dir_all(&sdk)?;
                            std::os::unix::fs::symlink(
                                sdk.canonicalize()?,
                                stage.0.join("lean-actions-sdk"),
                            )?;
                            cmd.env("RUNNER_TEMP", &stage.0).env("TMPDIR", &stage.0);
                        }
                        wait_get(&mut cmd, until)?
                            .map(|s| {
                                get_exit(s.code(), || {
                                    format!("compiler cache GET failed: {s}").into()
                                })
                            })
                            .transpose()
                    },
                )
            },
            scratch,
            file,
            Instant::now() + Duration::from_secs(seconds.into()),
            Duration::from_secs(cache_get_seconds(size)),
        )
    }

    // verus-boundary b48634dc312c2e6cf6daae28daf2abfca96e9cf07a211810949acf39e1e10f25 Supply the GET transport, file length, byte read and sha2 callbacks to catalog_bytes.
    pub(crate) fn cache_catalog(id: &str, size: u64) -> Result<Option<Vec<u8>>> {
        let scratch = Scratch::new()?;
        let file = scratch.0.canonicalize()?.join("catalog.json");
        catalog_bytes(
            id,
            size,
            || cache_get("catalog", id, id, size, &scratch, &file),
            || Ok(fs::metadata(&file)?.len()),
            || Ok(fs::read(&file)?),
            |bytes| sha(bytes),
            |message| message.into(),
        )
    }

    // verus-boundary 61b662b02ddd6062d9b0d68d30227c831f63a402efcaf31665998db4801c85c8 Supply symlink metadata and stream the file through sha2 for the check_payload length and digest check.
    fn verified_payload(path: &std::path::Path, size: u64, digest: &str) -> Result<bool> {
        let info = fs::symlink_metadata(path)?;
        check_payload(info.is_file(), info.len(), size, digest.as_bytes(), || {
            let mut hasher = Sha256::new();
            let actual = std::io::copy(&mut fs::File::open(path)?, &mut hasher)?;
            Ok((actual, format!("{:x}", hasher.finalize()).into_bytes()))
        })
    }

    // verus-boundary 57f019773b4157e873ce36e57709c494d5997b674fe519464eb4dccf72ceac47 Read exactly 75 bytes from the file and pass the big-endian magic, terminator and name bytes to archive_header.
    fn check_unit_header(path: &std::path::Path, fp: &str) -> Result<()> {
        use std::io::Read;
        let mut header = [0u8; 75];
        fs::File::open(path)?.read_exact(&mut header)?;
        Ok(archive_header(
            u32::from_be_bytes(header[..4].try_into()?),
            header[74],
            &header[10..74],
            fp.as_bytes(),
        )?)
    }

    pub(crate) type ArchivePlan = ResolvedArchive<Value>;

    struct ArchiveSources;
    impl ArchiveReader<Value> for ArchiveSources {
        type Arg = OsString;
        type Request = MemberRequest;
        // verus-boundary 1707ffceab54143debe987ef4b526390736721a5bf1a698e03aa12f3d0f7c7b8 Read and deserialize MemberRequest with its existing serde field rules.
        fn read_request(&mut self, file: &OsString) -> Result<MemberRequest> {
            Ok(serde_json::from_slice(&fs::read(file)?)?)
        }
        // verus-boundary 2054feea5ae9b7f9d58e24245552a157110d749faabeaafab2a6ea7fd049a8e1 Forward the native path to checked_compiler_plan, including its original checkout check.
        fn read_plan(&mut self, path: &OsString) -> Result<(String, Value)> {
            checked_compiler_plan(path)
        }
        // verus-boundary 4dd9851e506ba642115afe4d73043048513fa12faf604f9b3d0200ad68012c66 Read the receipt file into a serde_json value.
        fn read_receipts(&mut self, file: &OsString) -> Result<Value> {
            Ok(serde_json::from_slice(&fs::read(file)?)?)
        }
        // verus-boundary 7000a77d2d6ce9aa7f53b91bbc9a8d38bb34f15b7782fa9369df7da4610f6475 Pass both JSON documents to the compiler_receipts checked reader.
        fn check_rows(&mut self, plan: &Value, receipts: &Value) -> Result<Value> {
            crate::compiler_receipts::runtime::checked(plan, receipts)
        }
        // verus-boundary d52494bea7ec876d08fb4476e18d93171d3544e2c5b990f9b45079587b3e68e0 Pass the checked rows and supplied order to compiler_receipts restore_inputs.
        fn inputs(&mut self, plan: &Value, order: &Value, rows: Value) -> Result<Value> {
            crate::compiler_receipts::runtime::restore_inputs(plan, order, rows)
        }
        // verus-boundary c99055ac6aa52254b0d28a2cb5cda7c178083dcd9978db140b1becb6489b4bc0 Move one serde_json object field, leaving every other key unchanged.
        fn take_field(value: &mut Value, key: &str) -> Value {
            value[key].take()
        }
        // verus-boundary 0f1312bde026ad53bb2ee756f2be58e9900c7cb8f28614f8ae7c10d056a97f8d Forward the compiler DAG to the original compiler_workers snapshot check.
        fn modules(&mut self, dag: &Value) -> Result<Value> {
            crate::compiler_workers::runtime::checked_modules(dag)
        }
        // verus-boundary 31468520de4070cb7069c2a0cced3efb8de66f905efe8370a23fda0a4145e659 Forward the resolved plan, module snapshot and request to apply_restore.
        fn apply(
            &mut self,
            plan: &ArchivePlan,
            modules: &Value,
            req: MemberRequest,
        ) -> Result<Option<Value>> {
            apply_restore(plan, modules, req)
        }
    }
    // verus-boundary 46a7c5573bfa6a850ed49c963c021e3b1990d4b5d15b766dd5a7d0e0d7cf9442 Bind native file paths to load_archive for inventory and download.
    fn archive_plan(path: &OsString, receipts: &OsString) -> Result<ArchivePlan> {
        load_archive(&mut ArchiveSources, path, receipts)
    }

    // verus-boundary d1fde86284e4070c61bb91bc247be324a4f5437fd2828c2c5c2b4efe496e27b6 Project serde_json values into borrowed fields without conflating absent and malformed cache_id values.
    fn archive_fields(row: &Value) -> ArchiveFields<'_> {
        ArchiveFields {
            digest: row["sha256"].as_str(),
            size: row["bytes"].as_u64().unwrap_or(0),
            asset: row["asset"].as_str(),
            fingerprint: row["fingerprint"].as_str(),
            version: row["version"].as_str(),
            cache_id: row.get("cache_id").map(Value::as_str),
            key: row["key"].as_str(),
        }
    }

    // verus-boundary da3a370a1f57ca84df556729657e625aaf352bde484c1e81f9432aa4a5bb3d19 Decode the JSON receipt and box the exact error returned by archive_identity.
    fn archive_unit(row: &Value) -> Result<Option<&str>> {
        Ok(archive_identity(&archive_fields(row))?)
    }

    struct WorkerFiles<'a, A, U, M, R> {
        row: &'a Value,
        scratch: &'a Scratch,
        enabled: A,
        unit: U,
        module: M,
        release: R,
    }

    impl<A, U, M, R> ArchiveIo for WorkerFiles<'_, A, U, M, R>
    where
        A: Fn() -> bool,
        U: Fn(&str, &str, u64, &std::path::Path) -> Result<bool>,
        M: Fn(&str, &str, &std::path::Path) -> bool,
        R: Fn(&Value, &std::path::Path) -> Result<()>,
    {
        type Error = Box<dyn Error>;

        // verus-boundary 1bc6a257f94b6d766ac17cc6dfd00d3adf49749a30cbdf56ac6dc73fdf1499e5 Convert the diagnostic selected by read_worker_archive into the runtime boxed error.
        fn error(message: &'static str) -> Self::Error {
            message.into()
        }

        // verus-boundary 3daf61186bf1ffc7f221240e47ddcd06b7290f8f829f1835fee8da6a72802a28 Join the selected scratch path and invoke the unit GET callback with its original address and size.
        fn get_unit(&mut self, id: &str, digest: &str, size: u64, file: &str) -> Result<bool> {
            (self.unit)(id, digest, size, &self.scratch.0.join(file))
        }

        // verus-boundary 954f889de3007f976a800e662c0f2c242d3509655a33b6a3e466829c1d4d9f0c Supply the environment, optional GET and streaming file verification callbacks to module_hit and optional_payload.
        fn module_hit(&mut self, key: &str, digest: &str, size: u64, file: &str) -> bool {
            let path = self.scratch.0.join(file);
            module_hit(
                (self.enabled)(),
                || (self.module)(key, digest, &path),
                || optional_payload(verified_payload(&path, size, digest)),
            )
        }

        // verus-boundary 38fd34601f972228af2199ce64395335da9ff1385d3bfbf0372d52e5fcace61a Forward the original JSON row and the selected scratch path to the Release transport.
        fn fetch(&mut self, file: &str) -> Result<()> {
            (self.release)(self.row, &self.scratch.0.join(file))
        }

        // verus-boundary d4e7916dff9aea51d061b2e29004a2f700e8fadb39cdc79abf84b8fc58eed02f Resolve the scratch file and invoke verified_payload for its metadata and streamed digest.
        fn verify(&mut self, file: &str, size: u64, digest: &str) -> Result<bool> {
            verified_payload(&self.scratch.0.join(file), size, digest)
        }

        // verus-boundary 27c03868b21241e37222755632f4c37d4b8dedb3f821fef0b223ab57a624eab0 Open the selected scratch file through check_unit_header with the requested fingerprint.
        fn header(&mut self, file: &str, fp: &str) -> Result<()> {
            check_unit_header(&self.scratch.0.join(file), fp)
        }
    }

    // verus-boundary f60c747c9656fa15c54e8c3d1bd1b5473d1ea806cf56fd06e27c346ddeecc40d Adapt serde_json and the native transport callbacks to read_worker_archive and return its selected filesystem path.
    fn worker_archive_with(
        row: &Value,
        scratch: &Scratch,
        enabled: impl Fn() -> bool,
        unit: impl Fn(&str, &str, u64, &std::path::Path) -> Result<bool>,
        module: impl Fn(&str, &str, &std::path::Path) -> bool,
        release: impl Fn(&Value, &std::path::Path) -> Result<()>,
    ) -> Result<Option<(&'static str, PathBuf)>> {
        let mut io = WorkerFiles { row, scratch, enabled, unit, module, release };
        Ok(read_worker_archive(&archive_fields(row), &mut io)?
            .map(|(source, file)| (source, scratch.0.join(file))))
    }

    // verus-boundary 7810cd615698fdaabdeabe63e7391002042436ad165f1c08b229316d9e0b6aeb Wire the process environment, cache_get, SDK or original child exit status and Catalogs to the archive reader.
    fn worker_archive(row: &Value, scratch: &Scratch) -> Result<Option<(&'static str, PathBuf)>> {
        worker_archive_with(
            row,
            scratch,
            || module_cache_enabled(env::var("LEAN_MODULE_ACTIONS_CACHE").ok().as_deref()),
            |id, digest, size, file| cache_get("unit", id, digest, size, scratch, file),
            |key, digest, file| {
                cache_call(
                    BOUND_CACHE,
                    || checkpoint_sdk::runtime::module_get(key, digest, file).is_ok(),
                    || {
                        Command::new("node")
                            .args([
                                ".github/actions/lean-cache-shards/run.mjs",
                                "module-get",
                                key,
                                digest,
                            ])
                            .arg(file)
                            .output()
                            .is_ok_and(|out| out.status.success())
                    },
                )
            },
            |receipt, payload| Catalogs::default().fetch_compiler(receipt, payload),
        )
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_physical_owner_and_inventory() -> Result<()> {
        let root = format!("lean-modules-{}", "a".repeat(40));
        let mut catalogs = Catalogs::default();
        for report in [false, true] {
            let base = if report {
                format!("{root}-report")
            } else {
                root.clone()
            };
            for suffix in ["", "-part-2", "-part-10", "-part-18446744073709551616"] {
                let tag = format!("{base}{suffix}");
                assert!(shard_owner(&tag, report));
                assert!(!shard_owner(&tag, !report));
            }
            for suffix in [
                "-part-",
                "-part-0",
                "-part-1",
                "-part-02",
                "-part-２",
                "-part-2-part-3",
                "-part-+3",
                "-part-2a",
            ] {
                assert!(!shard_owner(&format!("{base}{suffix}"), report));
            }
        }
        let scratch = Scratch::named(&env::temp_dir(), "owner-inventory")?;
        for (tag, report) in [
            (format!("{root}-report"), false),
            (root.clone(), true),
            (format!("lean-modules-{}", "A".repeat(40)), false),
            (format!("lean-modules-{}é", "a".repeat(39)), false),
        ] {
            let error = catalogs
                .fetch_with(
                    &json!({"version":tag}),
                    &scratch.0.join("unused"),
                    report,
                    |_| panic!("invalid owner reached GET"),
                    |_, _, _| panic!(),
                )
                .unwrap_err();
            assert_eq!(error.to_string(), "invalid publication owner");
        }
        let tag = format!("{root}-part-2");
        let get = |reply| {
            let tag = &tag;
            move |path: &str| {
                assert_eq!(path, format!("releases/tags/{tag}"));
                reply
            }
        };
        assert_eq!(
            catalogs
                .lookup_with(&tag, get(Err("denied".into())))
                .unwrap_err()
                .to_string(),
            "denied"
        );
        let release =
            json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[{"name":"X"}]});
        for (field, value, reason) in [
            ("tag_name", json!(root), "invalid receipt owner release"),
            ("draft", json!(true), "invalid receipt owner release"),
            ("prerelease", Value::Null, "invalid receipt owner release"),
            ("assets", Value::Null, "missing release assets"),
            ("assets", json!([{}]), "invalid name"),
            (
                "assets",
                json!([{"name":"X"},{"name":"X"}]),
                "duplicate release asset",
            ),
        ] {
            let mut bad = release.clone();
            bad[field] = value;
            assert_eq!(
                catalogs
                    .lookup_with(&tag, get(Ok(Some(bad))))
                    .unwrap_err()
                    .to_string(),
                reason
            );
            assert!(!catalogs.0.contains_key(&tag));
        }
        let files = catalogs.lookup_with(&tag, get(Ok(Some(release))))?.unwrap();
        assert_eq!(files["X"]["name"], "X");
        assert!(
            catalogs
                .lookup_with(&root, |path| {
                    assert_eq!(path, format!("releases/tags/{root}"));
                    Ok(None)
                })?
                .is_none()
        );
        assert!(
            catalogs
                .lookup_with(&root, |_| panic!("repeat 404"))?
                .is_none()
        );
        assert!(
            catalogs
                .lookup_with(&tag, |_| panic!("re-read valid catalog"))?
                .unwrap()
                .contains_key("X")
        );
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_physical_metadata_order() -> Result<()> {
        let scratch = Scratch::named(&env::temp_dir(), "physical-order")?;
        let file = scratch.0.join("release");
        let tag = format!("lean-modules-{}-part-2", "a".repeat(40));
        let row = json!({"version":tag,"asset":"X","sha256":"abc","bytes":4});
        let asset = json!({"state":"uploaded","name":"X","size":4,"id":0,"digest":"sha256:abc"});
        let fetch = |row: &Value, item: &Value| {
            Catalogs::default().fetch_with(
                row,
                &file,
                false,
                |path| {
                    assert_eq!(path, format!("releases/tags/{tag}"));
                    Ok(Some(
                        json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[item]}),
                    ))
                },
                |_, _, _| panic!("metadata error reached download"),
            )
        };
        let missing = Catalogs::default()
            .fetch_with(
                &json!({"version":tag}),
                &file,
                false,
                |_| Ok(None),
                |_, _, _| panic!(),
            )
            .unwrap_err();
        assert_eq!(missing.to_string(), "missing compiler release");
        for (fields, metadata, message) in [
            (json!({"version":null}), json!({}), "invalid version"),
            (json!({"asset":null,"bytes":0}), json!({}), "invalid asset"),
            (
                json!({"asset":"other","bytes":0}),
                json!({}),
                "missing compiler asset",
            ),
            (
                json!({"bytes":0}),
                json!({"state":"starter"}),
                "invalid compiler size",
            ),
            (json!({"bytes":-1}), json!({}), "invalid compiler size"),
            (
                json!({"sha256":null}),
                json!({"state":"starter"}),
                "versioned compiler metadata differs from index",
            ),
            (
                json!({"sha256":null}),
                json!({"size":3}),
                "versioned compiler metadata differs from index",
            ),
            (json!({"sha256":null}), json!({}), "invalid sha256"),
            (
                json!({}),
                json!({"digest":"abc"}),
                "versioned compiler metadata differs from index",
            ),
            (
                json!({}),
                json!({"digest":"sha256:ABC"}),
                "versioned compiler metadata differs from index",
            ),
        ] {
            let mut input = row.clone();
            let mut actual = asset.clone();
            input
                .as_object_mut()
                .unwrap()
                .extend(fields.as_object().unwrap().clone());
            actual
                .as_object_mut()
                .unwrap()
                .extend(metadata.as_object().unwrap().clone());
            assert_eq!(fetch(&input, &actual).unwrap_err().to_string(), message);
            assert!(!file.try_exists()?);
        }
        assert_eq!(
            fetch(&row, &asset).unwrap_err().to_string(),
            "invalid GitHub id"
        );
        assert_eq!(fs::metadata(&file)?.len(), 0);
        fs::write(&file, b"old")?;
        let conflict = fetch(&row, &asset).unwrap_err();
        assert_eq!(
            conflict.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::AlreadyExists
        );
        assert_eq!(fs::read(&file)?, b"old");
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_physical_download_and_digest() -> Result<()> {
        use std::{cell::RefCell, io::Write, os::unix::process::ExitStatusExt};
        let tag = format!("lean-modules-{}-part-2", "a".repeat(40));
        let digest = sha(b"good");
        let row = json!({"version":tag,"asset":"X","bytes":4,"sha256":digest,"key":"cache-key"});
        let catalogs = RefCell::new(Catalogs::default());
        let events = RefCell::new(Vec::new());
        for (status, data, expected) in [
            (1, "go", "publication transport exit status: 1: denied"),
            (0, "go", "compiler asset length differs"),
            (0, "evil", "invalid compiler release payload"),
            (0, "good", "github-release"),
        ] {
            let scratch = Scratch::named(&env::temp_dir(), "physical-readback")?;
            let result = worker_archive_with(
                &row,
                &scratch,
                || true,
                |_, _, _, _| panic!(),
                |key, hash, file| {
                    events.borrow_mut().push("module-get");
                    assert_eq!((key, hash), ("cache-key", digest.as_str()));
                    fs::write(file, b"good").unwrap();
                    false
                },
                |receipt, file| {
                    assert_eq!(file, scratch.0.join("release"));
                    catalogs.borrow_mut().fetch_with(
                        receipt,
                        file,
                        false,
                        |path| {
                            events.borrow_mut().push("tag");
                            assert_eq!(path, format!("releases/tags/{tag}"));
                            Ok(Some(
                                json!({"tag_name":tag,"draft":false,"prerelease":false,
                                "assets":[{"name":"Y","id":1},{"name":"X","id":7,"size":4,
                                "state":"uploaded","digest":format!("sha256:{digest}")}]}),
                            ))
                        },
                        |path, args, mut out| {
                            events.borrow_mut().push("asset");
                            assert_eq!(path, "releases/assets/7");
                            assert_eq!(args, ["-H", "Accept: application/octet-stream"]);
                            out.write_all(data.as_bytes())?;
                            Ok(Output {
                                status: ExitStatus::from_raw(status << 8),
                                stdout: vec![],
                                stderr: b"denied".to_vec(),
                            })
                        },
                    )
                },
            );
            assert_eq!(fs::read(scratch.0.join("archive"))?, b"good");
            assert_eq!(fs::read(scratch.0.join("release"))?, data.as_bytes());
            if expected == "github-release" {
                assert_eq!(result?, Some((expected, scratch.0.join("release"))));
            } else {
                assert_eq!(result.unwrap_err().to_string(), expected);
            }
        }
        assert_eq!(
            *events.borrow(),
            [
                "module-get",
                "tag",
                "asset",
                "module-get",
                "asset",
                "module-get",
                "asset",
                "module-get",
                "asset"
            ]
        );
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_optional_cache_and_release() -> Result<()> {
        use std::{cell::RefCell, io::Write};
        assert!(module_cache_enabled(Some("1")));
        for flag in [None, Some("true"), Some("1 ")] {
            assert!(!module_cache_enabled(flag));
        }
        let tag = format!("lean-modules-{}-part-2", "a".repeat(40));
        let digest = sha(b"good");
        let row = json!({"version":tag,"asset":"shard.tar.gz","key":"original-key",
            "bytes":4,"sha256":digest});
        assert_eq!(archive_unit(&row)?, None);
        // An unsuccessful GET can leave a partial or even a complete archive.
        // An exit-zero GET can also leave no file, a short file or wrong bytes.
        for (enabled, code, cached, released, expected) in [
            (true, 0, "good", "", "actions-cache"),
            (false, 0, "", "good", "github-release"),
            (true, 4, "go", "good", "github-release"),
            (true, 5, "go", "good", "github-release"),
            (true, 5, "good", "good", "github-release"),
            (true, 0, "", "good", "github-release"),
            (true, 0, "go", "good", "github-release"),
            (true, 0, "evil", "good", "github-release"),
            (true, 5, "good", "evil", "invalid compiler release payload"),
            (true, 4, "good", "go", "invalid compiler release payload"),
            (true, 4, "good", "", "release unavailable"),
        ] {
            let scratch = Scratch::named(&env::temp_dir(), "archive-optional")?;
            let calls = RefCell::new(Vec::new());
            let result = worker_archive_with(
                &row,
                &scratch,
                || enabled,
                |_, _, _, _| panic!("unexpected unit GET"),
                |key, actual, file| {
                    calls.borrow_mut().push("module-get");
                    assert_eq!((key, actual), ("original-key", digest.as_str()));
                    assert_eq!(file, scratch.0.join("archive"));
                    if !cached.is_empty() {
                        fs::write(file, cached).unwrap();
                    }
                    code == 0
                },
                |owner, file| {
                    calls.borrow_mut().push("release");
                    assert_eq!(owner, &row);
                    assert_eq!(owner["version"], tag);
                    assert_eq!(file, scratch.0.join("release"));
                    if released.is_empty() {
                        return Err("release unavailable".into());
                    }
                    fs::File::create_new(file)?.write_all(released.as_bytes())?;
                    Ok(())
                },
            );
            if expected == "actions-cache" {
                assert_eq!(*calls.borrow(), ["module-get"]);
                assert_eq!(result?, Some((expected, scratch.0.join("archive"))));
            } else {
                if enabled {
                    assert_eq!(*calls.borrow(), ["module-get", "release"]);
                } else {
                    assert_eq!(*calls.borrow(), ["release"]);
                }
                if expected == "github-release" {
                    assert_eq!(result?, Some((expected, scratch.0.join("release"))));
                } else {
                    assert_eq!(result.unwrap_err().to_string(), expected);
                }
            }
            if !cached.is_empty() {
                assert_eq!(fs::read(scratch.0.join("archive"))?, cached.as_bytes());
            }
        }
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_unit_and_catalog_status() -> Result<()> {
        let fp = "a".repeat(64);
        let id = "b".repeat(64);
        let mut bytes = [0u8; 75];
        bytes[..4].copy_from_slice(&0x1f8b0808u32.to_be_bytes());
        bytes[10..74].copy_from_slice(fp.as_bytes());
        let digest = sha(&bytes);
        for code in [0, 4, 5] {
            let scratch = Scratch::named(&env::temp_dir(), "archive-status")?;
            let get = |file: &std::path::Path| {
                get_with_retry(
                    |_, payload, _| {
                        fs::write(payload, bytes)?;
                        get_exit(Some(code), || "GET failed: 5".into()).map(Some)
                    },
                    &scratch,
                    file,
                    Instant::now() + Duration::from_secs(60),
                    Duration::from_secs(60),
                )
            };
            let catalog = scratch.0.join("catalog");
            let received = catalog_bytes(
                &digest,
                75,
                || get(&catalog),
                || Ok(fs::metadata(&catalog)?.len()),
                || Ok(fs::read(&catalog)?),
                |data| sha(data),
                |message| message.into(),
            );
            match code {
                0 => assert_eq!(received?, Some(bytes.to_vec())),
                4 => assert_eq!(received?, None),
                _ => assert_eq!(received.unwrap_err().to_string(), "GET failed: 5"),
            }
            assert_eq!(catalog.exists(), code == 0);
            let mut row = json!({"version":"actions-cache","fingerprint":fp,
                "asset":format!("compiler-unit-{fp}.tar.gz"),"bytes":75,"sha256":digest});
            for address in [&fp, &id] {
                if address == &id {
                    row["cache_id"] = json!(id);
                }
                let file = scratch.0.join("archive");
                let result = worker_archive_with(
                    &row,
                    &scratch,
                    || panic!("unexpected module cache lookup"),
                    |actual, hash, size, path| {
                        assert_eq!(
                            (actual, hash, size),
                            (address.as_str(), digest.as_str(), 75)
                        );
                        assert_eq!(path, file);
                        get(path)
                    },
                    |_, _, _| panic!("unexpected module GET"),
                    |_, _| panic!("no Release fallback for units"),
                );
                match code {
                    0 => {
                        assert_eq!(result?, Some(("actions-cache", file.clone())));
                        assert_eq!(fs::read(&file)?, bytes);
                        fs::remove_file(file)?;
                    }
                    4 => assert_eq!(result?, None),
                    _ => assert_eq!(result.unwrap_err().to_string(), "GET failed: 5"),
                }
                assert!(!scratch.0.join("archive").exists());
            }
        }
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_first_error_and_header() -> Result<()> {
        let fp = "a".repeat(64);
        let asset = format!("compiler-unit-{fp}.tar.gz");
        let scratch = Scratch::named(&env::temp_dir(), "archive-header")?;
        let mut row = json!({});
        for (update, message) in [
            (json!({}), "invalid sha256"),
            (
                json!({"sha256":"bad","bytes":75}),
                "invalid compiler download address",
            ),
            (
                json!({"sha256":fp,"bytes":0}),
                "invalid compiler download address",
            ),
            (json!({"bytes":75}), "invalid asset"),
            (json!({"asset":"compiler-unit-错"}), "invalid fingerprint"),
            (json!({"fingerprint":fp}), "invalid compiler unit identity"),
            (json!({"asset":asset}), "invalid version"),
            (json!({"version":"release"}), "invalid key"),
            (
                json!({"version":"actions-cache","asset":"shard"}),
                "missing compiler unit fingerprint",
            ),
            (json!({"asset":asset,"cache_id":null}), "invalid cache_id"),
            (
                json!({"cache_id":"A".repeat(64)}),
                "invalid compiler cache ID",
            ),
        ] {
            row.as_object_mut()
                .unwrap()
                .extend(update.as_object().unwrap().clone());
            let err = worker_archive_with(
                &row,
                &scratch,
                || panic!(),
                |_, _, _, _| panic!(),
                |_, _, _| panic!(),
                |_, _| panic!(),
            )
            .unwrap_err();
            assert_eq!(err.to_string(), message);
        }
        assert_eq!(archive_unit(&row)?, Some(fp.as_str()));
        row.as_object_mut().unwrap().remove("cache_id");
        let mut header = [0u8; 75];
        header[..4].copy_from_slice(&0x1f8b0808u32.to_be_bytes());
        header[10..74].copy_from_slice(fp.as_bytes());
        for offset in [0, 10, 74] {
            let mut bad = header;
            bad[offset] ^= 1;
            for same_digest in [false, true] {
                row["sha256"] = json!(sha(if same_digest { &bad } else { &header }));
                let error = worker_archive_with(
                    &row,
                    &scratch,
                    || panic!(),
                    |_, _, _, path| {
                        fs::write(path, bad)?;
                        Ok(true)
                    },
                    |_, _, _| panic!(),
                    |_, _| panic!(),
                )
                .unwrap_err();
                let expected = if same_digest {
                    "compiler unit header differs from requested inputs"
                } else {
                    "invalid compiler cache payload"
                };
                assert_eq!(error.to_string(), expected);
            }
        }
        // A verified module payload is final. A bad header cannot cause a second GET.
        row["version"] = json!(format!("lean-modules-{}", "a".repeat(40)));
        row["key"] = json!("unit");
        row["bytes"] = json!(74);
        row["sha256"] = json!(sha(&header[..74]));
        for hit in [true, false] {
            let err = worker_archive_with(
                &row,
                &scratch,
                || true,
                |_, _, _, _| panic!(),
                |_, _, file| {
                    if hit {
                        fs::write(file, &header[..74]).unwrap();
                    } else {
                        // The stale cache path has a complete header. Only the Release is short.
                        fs::write(file, header).unwrap();
                    }
                    hit
                },
                |_, file| {
                    assert!(!hit);
                    Ok(fs::write(file, &header[..74])?)
                },
            )
            .unwrap_err();
            assert_eq!(
                err.downcast_ref::<std::io::Error>().unwrap().kind(),
                std::io::ErrorKind::UnexpectedEof
            );
        }
        Ok(())
    }

    impl ArchivePaths for BTreeSet<String> {
        // verus-boundary 388aa366d193e02d2596fef64d544e5fbe3204636b1f616a53320961cd9a39af Construct the native ordered set used by the trace reader and archive installer.
        fn empty() -> Self {
            BTreeSet::new()
        }

        // verus-boundary d9a8c8d15b88477bde37c07ed61c41bd87e231f69e5ea8d1e47d8f5956ed7a57 Insert one generated String with the standard library's ordering and deduplication.
        fn add(&mut self, path: String) {
            self.insert(path);
        }
    }

    // verus-boundary da0331baed730d03ec264de69014f5f527a1268f4d59c6cee9a746af0e9d4eab Supply the native DLL extension and ordered BTreeSet to plugin_inventory.
    pub(crate) fn plugin_paths(name: &str, root: &str, portable: bool) -> BTreeSet<String> {
        plugin_inventory(name, root, portable, env::consts::DLL_EXTENSION)
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_plugin_paths_in_trace_order() {
        let name = "OmegaChecks.InitCompiler";
        let object = "ir/OmegaChecks/InitCompiler.c.o.export";
        let linux = "lib/libtrureturing_OmegaChecks_InitCompiler.so";
        let mac = "lib/libtrureturing_OmegaChecks_InitCompiler.dylib";
        let windows = "lib/trureturing_OmegaChecks_InitCompiler.dll";
        for root in [".", "nested/native"] {
            let prefix = if root == "." { "" } else { "nested/native/" };
            let paths = |files: &[&str]| {
                files.iter().flat_map(|file| {
                    ["", ".hash", ".trace"].map(|suffix| format!("{prefix}{file}{suffix}"))
                }).collect::<Vec<_>>()
            };
            for (host, library) in [("so", linux), ("dylib", mac), ("dll", windows), ("other", "")] {
                let files = if library.is_empty() { vec![object] } else { vec![object, library] };
                let local: BTreeSet<String> = plugin_inventory(name, root, false, host);
                let portable: BTreeSet<String> = plugin_inventory(name, root, true, host);
                if host == env::consts::DLL_EXTENSION {
                    assert_eq!(plugin_paths(name, root, false), local);
                }
                assert_eq!(local.into_iter().collect::<Vec<_>>(), paths(&files));
                assert_eq!(portable.into_iter().collect::<Vec<_>>(),
                    paths(&[object, mac, linux, windows]));
            }
            assert_eq!(plugin_paths(name, root, true).into_iter()
                .filter(|file| file.ends_with(".trace")).collect::<Vec<_>>(),
                [object, mac, linux, windows].map(|file| format!("{prefix}{file}.trace")));
            for portable in [false, true] {
                assert_eq!(plugin_paths("Ω.甲.InitCompiler", root, portable).into_iter()
                    .collect::<Vec<_>>(), paths(&["ir/Ω/甲/InitCompiler.c.o.export"]));
            }
        }
    }

    impl MemberFile for Value {
        // verus-boundary 97f314e11fe25e62dc14a04a0ee6bdbfd2fcfc75fc00cd08f448989ac7b1642a Read a borrowed string from a serde_json entry without accepting other JSON types.
        fn as_text(&self) -> Option<&str> {
            self.as_str()
        }

        // verus-boundary f3630b3fb63ae455b931532dfa6231988c6d6fda9fc4e8d9c50ffbf394bdd47b Construct the original native ordered set containing the primary build root.
        fn roots(primary: &str) -> BuildRoots<'_> {
            BTreeSet::from([primary])
        }

        // verus-boundary aabe7f30764e0927c3ee58f1b8231515a4c976fbba3438e4ce5513e5264290f8 Expose the insertion result of BTreeSet for the duplicate check in collect_builds.
        fn insert_root<'a>(roots: &mut BuildRoots<'a>, root: &'a str) -> bool {
            roots.insert(root)
        }

        // verus-boundary 46c794494f57d8ddde93b969cb8d5bb4b2018792b9d058f3fcd533007ebce100 Collect borrowed build roots in the native BTreeSet iteration order.
        fn ordered_roots(roots: BuildRoots<'_>) -> Vec<&str> {
            roots.into_iter().collect()
        }
    }

    #[cfg(test)]
    fn declared_paths(
        name: &str,
        member: &Value,
        combined: bool,
        portable: bool,
    ) -> Result<BTreeSet<String>> {
        Ok(declared_inventory(
            name,
            &member_fields(member),
            combined,
            portable,
            env::consts::DLL_EXTENSION,
        )?)
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_declared_paths_and_reports() -> Result<()> {
        let name = "OmegaChecks.InitCompiler";
        let mut files = BTreeSet::new();
        for root in ["", "nested/native/"] {
            for (dir, extensions) in [
                (
                    "lib/lean",
                    &[
                        "olean",
                        "olean.server",
                        "olean.private",
                        "ilean",
                        "ir",
                        "ir.sig",
                        "trace",
                    ][..],
                ),
                ("ir", &["c", "bc"][..]),
            ] {
                for extension in extensions {
                    let output = format!("{root}{dir}/OmegaChecks/InitCompiler.{extension}");
                    files.insert(format!("{output}.hash"));
                    files.insert(output);
                }
            }
        }
        let mut member = json!({"build":".","extra_builds":["nested/native"],"plugin_input":true});
        assert_eq!(declared_paths(name, &member, false, false)?, files);
        files.extend(plugin_paths(name, ".", true));
        assert_eq!(declared_paths(name, &member, false, true)?, files);
        assert_eq!(files.len(), 48);
        for suffix in [".zip", ".zip.hash", ".zip.trace"] {
            files.insert(format!("lean-inspector/modules/{name}{suffix}"));
        }
        member["report"] = json!(true);
        let missing = |m: &Value| declared_paths(name, m, true, true).unwrap_err().to_string();
        assert_eq!(missing(&member), "missing report paths");
        let reports: Vec<String> = files
            .iter()
            .filter(|item| {
                item.ends_with(".zip")
                    || item.ends_with(".zip.hash")
                    || item.ends_with(".zip.trace")
            })
            .cloned()
            .collect();
        for i in 0..reports.len() {
            let mut incomplete = reports.clone();
            incomplete.remove(i);
            member["paths"] = json!(incomplete);
            assert_eq!(missing(&member), "incomplete combined report inventory");
        }
        member["paths"] = json!([null, 42, reports[1], reports[0], reports[2]]);
        assert_eq!(declared_paths(name, &member, true, true)?, files);
        let mut single = json!({"build":".","plugin_input":true});
        let mut expected = declared_paths(name, &json!({"build":"."}), false, false)?;
        expected.extend(plugin_paths(name, ".", false));
        assert_eq!(declared_paths(name, &single, false, false)?, expected);
        single["extra_builds"] = json!([]);
        assert_eq!(declared_paths(name, &single, false, false)?, expected);
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_declared_first_error_and_roots() {
        for (member, reason) in [
            (
                json!({"plugin_input":null,"report":true}),
                "invalid compiler archive flag",
            ),
            (
                json!({"report":0,"report_facts":false}),
                "invalid compiler archive flag",
            ),
            (
                json!({"report":true}),
                "unexpected report in compiler shard",
            ),
            (
                json!({"report_facts":null}),
                "unexpected report in compiler shard",
            ),
            (json!({"build":null,"extra_builds":null}), "invalid build"),
            (
                json!({"build":"..","extra_builds":null}),
                "invalid build variants",
            ),
            (
                json!({"build":"..","extra_builds":[false,"."]}),
                "invalid build root",
            ),
            (
                json!({"build":"..","extra_builds":[".",false]}),
                "duplicate compiler build root",
            ),
            (
                json!({"build":"a","extra_builds":["a"]}),
                "duplicate compiler build root",
            ),
            (
                json!({"build":".","extra_builds":["bad//","bad//"]}),
                "duplicate compiler build root",
            ),
            (
                json!({"build":".","extra_builds":["a/b","a/../b"]}),
                "invalid compiler build root",
            ),
        ] {
            assert_eq!(
                declared_paths("X", &member, false, true)
                    .unwrap_err()
                    .to_string(),
                reason
            );
        }
        // Compare the original split predicate across empty, dot, separator,
        // NUL and non-ASCII components, including the special root ".".
        let alphabet = ['.', '/', 'x', '\\', '\0', 'π'];
        for len in 0..=5 {
            for mut i in 0..alphabet.len().pow(len) {
                let mut root = String::new();
                for _ in 0..len {
                    root.push(alphabet[i % alphabet.len()]);
                    i /= alphabet.len();
                }
                let accepted = root == "."
                    || (!root.contains(['\\', '\0'])
                        && !root.split('/').any(|p| matches!(p, "" | "." | "..")));
                assert_eq!(valid_build_root(&root), accepted, "{root:?}");
            }
        }
    }

    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RestoreRequest {
        members: Vec<String>,
        candidates: bool,
        #[serde(skip)]
        lake_seeds: BTreeSet<String>,
        #[serde(default)]
        verify_outputs: bool,
    }

    impl TraceOutputs {
        // verus-boundary fc549076f9632a2f3968c0bda570a9e5b5a7f5c8bc0c09e71c6f6886ea92f1d2 Buffer and decode the native serde_json trace and pass it to the verified description check.
        fn read(reader: impl std::io::Read) -> Option<Self> {
            describe_trace(serde_json::from_reader::<_, Value>(std::io::BufReader::new(reader)).ok())
        }
    }
    impl OutputPaths for BTreeSet<&str> {
        // verus-boundary b1c4c7b5094a1ab610b6322166feef4fd4eefb7fdecfaab14a6034a9dc7a222f Query native BTreeSet for the exact borrowed output path.
        fn has_output(&self, path: &str) -> bool {
            self.contains(path)
        }
    }
    impl TraceIndex for BTreeMap<Vec<u8>, TraceOutputs> {
        // verus-boundary e3c20742e873afebc86a55ab11e0e39fae47054f8d7ad1a05cc88c50bfe7be56 Borrow the decoded trace by its exact UTF-8 byte key.
        fn trace_at(&self, bytes: &[u8]) -> Option<&TraceOutputs> {
            self.get(bytes)
        }
    }

    #[test]
    fn worker_archive_trace_descriptions() {
        let read = |v: Value| TraceOutputs::read(serde_json::to_vec(&v).unwrap().as_slice());
        assert!(TraceOutputs::read(b"{".as_slice()).is_none());
        assert!(
            TraceOutputs::read(br#"{"outputs":{"o":["o"],"i":"i","c":"c"}}x"#.as_slice()).is_none()
        );
        struct FailedRead;
        impl std::io::Read for FailedRead {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::Error::other("unreadable trace"))
            }
        }
        assert!(TraceOutputs::read(FailedRead).is_none());
        for row in [
            Value::Null,
            json!({}),
            json!({"outputs":[]}),
            json!({"outputs":{"o":1}}),
        ] {
            assert!(read(row).is_none());
        }
        let one = json!({"o":["a"],"i":"i","c":"c"});
        for key in ["o", "i", "c"] {
            let mut missing = one.clone();
            missing.as_object_mut().unwrap().remove(key);
            assert!(read(json!({"outputs":missing})).is_none());
            for bad in [Value::Null, json!(""), json!(1), json!([]), json!(false)] {
                let mut invalid = one.clone();
                invalid[key] = bad;
                assert!(read(json!({"outputs":invalid})).is_none());
            }
        }
        for m in [json!(true), json!(false), json!("true"), Value::Null] {
            for n in 0..=4 {
                let row = json!({"outputs":{"m":m,"o":vec![" ";n],"i":"i","c":"c"}});
                let r = read(row);
                assert_eq!(r.is_some(), n == if m == true { 3 } else { 1 });
                if let Some(t) = r {
                    assert_eq!(t.multi, m == true);
                    assert!(!t.ir && !t.signature && !t.bitcode);
                }
            }
        }
        for bad in [json!(""), json!(7), Value::Null] {
            for i in 0..3 {
                let mut libs = json!(["a", "b", "c"]);
                libs[i] = bad.clone();
                assert!(read(json!({"outputs":{"m":true,"o":libs,"i":"i","c":"c"}})).is_none());
            }
        }
        let flags =
            read(json!({"outputs":{"o":["o"],"i":" ","c":"c","r":false,"rs":null,"b":0}})).unwrap();
        assert!(!flags.multi && flags.ir && flags.signature && flags.bitcode);
    }

    #[test]
    fn worker_archive_trace_output_pairs() {
        let outputs = [
            "L.olean",
            "L.ilean",
            "I.c",
            "L.olean.server",
            "L.olean.private",
            "L.ir",
            "L.ir.sig",
            "I.bc",
        ];
        let hashes = outputs.map(|p| format!("{p}.hash"));
        for mask in 0..16 {
            let row = TraceOutputs {
                multi: mask & 1 != 0,
                ir: mask & 2 != 0,
                signature: mask & 4 != 0,
                bitcode: mask & 8 != 0,
            };
            let required = [
                true,
                true,
                true,
                row.multi,
                row.multi,
                row.ir,
                row.signature,
                row.bitcode,
            ];
            let mut paths: BTreeSet<&str> = outputs
                .into_iter()
                .chain(hashes.iter().map(String::as_str))
                .collect();
            assert!(row.complete("L", "I", &paths));
            for (i, file) in outputs.iter().copied().enumerate() {
                let hash = hashes[i].as_str();
                assert!(paths.remove(hash));
                assert!(
                    !row.complete("L", "I", &paths),
                    "{mask} {file} without hash"
                );
                assert!(paths.remove(file));
                assert_eq!(
                    row.complete("L", "I", &paths),
                    !required[i],
                    "{mask} missing {file}"
                );
                paths.insert(hash);
                assert_eq!(
                    row.complete("L", "I", &paths),
                    !required[i],
                    "{mask} only {hash}"
                );
                paths.insert(file);
            }
        }
    }

    #[test]
    fn worker_archive_trace_build_variants() {
        let main = "lib/lean/A/β.trace";
        let extra = "native/lib/lean/A/β.trace";
        let plain = json!({"build":"."});
        let variants = json!({"build":".","extra_builds":["native"]});
        let mut paths = BTreeSet::from([
            main,
            "lib/lean/A/β.olean",
            "lib/lean/A/β.olean.hash",
            "lib/lean/A/β.ilean",
            "lib/lean/A/β.ilean.hash",
            "ir/A/β.c",
            "ir/A/β.c.hash",
        ]);
        let native = paths
            .iter()
            .map(|p| format!("native/{p}"))
            .collect::<Vec<_>>();
        let trace = || {
            TraceOutputs::read(br#"{"outputs":{"o":["a"],"i":"i","c":"c"}}"#.as_slice()).unwrap()
        };
        let mut traces = BTreeMap::from([(main.as_bytes().to_vec(), trace())]);
        assert!(complete_outputs("A.β", &plain, &paths, &traces));
        assert!(!complete_outputs("A.β", &json!({}), &paths, &traces));
        assert!(!complete_outputs("A.β", &variants, &paths, &traces));
        assert!(complete_outputs(
            "A.β",
            &json!({"build":".","extra_builds":false}),
            &paths,
            &traces
        ));
        assert!(!complete_outputs(
            "A.β",
            &json!({"build":".","extra_builds":[false]}),
            &paths,
            &traces
        ));
        paths.extend(native.iter().map(String::as_str));
        assert!(!complete_outputs("A.β", &variants, &paths, &traces));
        traces.insert(extra.as_bytes().to_vec(), trace());
        assert!(complete_outputs("A.β", &variants, &paths, &traces));
        paths.remove(extra);
        assert!(!complete_outputs("A.β", &variants, &paths, &traces));
        paths.insert(extra);
        paths.remove("native/ir/A/β.c.hash");
        assert!(!complete_outputs("A.β", &variants, &paths, &traces));
        assert!(complete_outputs("A.β", &plain, &paths, &traces));
    }

    impl<'a> ArchiveRow<'a> for Value {
        type Inventory = BTreeSet<String>;
        type Files = BTreeSet<&'a str>;
        type Decisions = (BTreeMap<&'a String, Self::Files>, BTreeSet<&'a String>);

        // verus-boundary 9114ae9ceae8eff3a1246e1fca36c52a8bb3bf9b19cf18aa82316407899f0e56 Query the native platform inventory by its borrowed path.
        fn inventory_has(set: &Self::Inventory, path: &str) -> bool {
            set.contains(path)
        }
        // verus-boundary 82d98988d5456e3089c6af320d6ac14bf76de9b25b2f6eec3846e39ece6c2a70 Consume the native plugin BTreeSet in its iteration order.
        fn ordered_plugin(set: Self::Inventory) -> Vec<String> {
            set.into_iter().collect()
        }
        // verus-boundary 6fd17228af362b44787e905cfd3e80a1e950b095f6566c5ae8edab98bc7ec25b Remove one borrowed path from the native BTreeSet and return its membership result.
        fn discard(p: &mut Self::Files, path: &str) -> bool {
            p.remove(path)
        }
        // verus-boundary 4599529cfe03a0f8d424dbe790165be741647260837def6ec96478e4897e034b Query whether the native set of remaining files is empty.
        fn no_files(p: &Self::Files) -> bool {
            p.is_empty()
        }
        // verus-boundary a55b4220a067eafbf39c7273df8b3d43ae5a5325751de186531b98b0ed706009 Create the native empty set for borrowed member files.
        fn paths() -> Self::Files {
            BTreeSet::new()
        }
        // verus-boundary d755dfc922c7967cbc656add2d50b9098110deb9015e6f59e5d014dfa27f348e Insert the borrowed UTF-8 path into the ordered set.
        fn keep(files: &mut Self::Files, path: &'a str) {
            files.insert(path);
        }
        // verus-boundary cb5b6338325c67946e2a2f777d54ca1a574086d316a9039f3a51d48d6440f97e Look up the exact borrowed member in the native manifest map.
        fn find_entry(manifest: &'a Materialized<Self>, name: &String) -> Option<&'a Self> {
            manifest.get(name)
        }
        // verus-boundary a78765cea2583536cbcad355ef0ffaada80c33c4c552c35565e89580e91fac5e Box the formatted member-specific diagnostic with the supplied prefix.
        fn named_error(prefix: &'static str, name: &str) -> Self::Fault {
            format!("{prefix}{name}").into()
        }
        // verus-boundary 61b6e4e084feeccf49ab30367748536c558ddcb1f707745644fe8bc7de8231f2 Create the original empty selected map and skipped set.
        fn no_decisions() -> Self::Decisions {
            (BTreeMap::new(), BTreeSet::new())
        }
        // verus-boundary 0d00e3e5ace12a8ea591a0f68a292a2d6b97ac28020f12f139b4927eb3b89f88 Query the selected map for this borrowed member name.
        fn chosen(d: &Self::Decisions, name: &String) -> bool {
            d.0.contains_key(name)
        }
        // verus-boundary 5c8f9cb1dac4bb9efed8f6595d1d5445c129b44cae11753c4c841e58ca87fb3a Query the skipped set for this borrowed member name.
        fn skipped(d: &Self::Decisions, name: &String) -> bool {
            d.1.contains(name)
        }
        // verus-boundary b2162233cae67a3c529a5e2e4a3bfbc8c1e6434cede66996b56f6289898499c1 Insert one checked path set into the ordered selection map.
        fn accept(d: &mut Self::Decisions, name: &'a String, files: Self::Files) {
            d.0.insert(name, files);
        }
        // verus-boundary 99d1fbb45b32b54da0b80325e2f12f7300bcb9b7a90e49ffa11e93bf64daf4cd Insert one borrowed member name into the ordered skipped set.
        fn skip(d: &mut Self::Decisions, name: &'a String) {
            d.1.insert(name);
        }
        // verus-boundary 4b85278c5962d4c87e15c4ca6f8af10365a523fd6deae4d3148bf9986c28458a Encode the digest, ordered selections and skipped names with serde_json.
        fn serialize_selection((selected, skipped): Self::Decisions, digest: &str) -> Self {
            json!({"sha256":digest,"selected":selected,"skipped":skipped})
        }
    }

    #[cfg(test)]
    struct ArchiveCase {
        names: Vec<String>,
        candidates: bool,
        seeds: BTreeSet<String>,
        verify: bool,
        dag: Value,
        owners: Value,
        fallbacks: Value,
        modules: Value,
        manifest: BTreeMap<String, Value>,
        traces: BTreeMap<Vec<u8>, TraceOutputs>,
    }
    #[cfg(test)]
    impl ArchiveCase {
        fn new() -> Self {
            let module = json!({"build":".","extra_builds":[],"plugin_input":false});
            Self {
                names: vec!["B".into(), "A".into()],
                candidates: false,
                seeds: BTreeSet::new(),
                verify: false,
                dag: json!({"coherent":true}),
                owners: json!({"A":"z","B":"z"}),
                fallbacks: json!({"A":"other"}),
                modules: json!({"A":module,"B":module}),
                manifest: BTreeMap::from([
                    (
                        "A".into(),
                        json!({"build":".","paths":["lib/lean/A.olean","ir/A.c","ir/A.c"]}),
                    ),
                    ("B".into(), json!({"build":".","paths":["ir/B.c"]})),
                ]),
                traces: BTreeMap::new(),
            }
        }
        fn run(&self) -> Result<Value> {
            self.checked(Ok(self.modules.clone()))
        }
        fn checked(&self, modules: Result<Value>) -> Result<Value> {
            choose_archive(
                &ArchiveQuery {
                    candidates: self.candidates,
                    verify: self.verify,
                    seeds: &self.seeds,
                    traces: &self.traces,
                    manifest: &self.manifest,
                    owners: &self.owners,
                    fallbacks: &self.fallbacks,
                    owner: "z",
                    host: env::consts::DLL_EXTENSION,
                },
                modules,
                &self.dag,
                &self.names,
                "digest",
            )
        }
        fn fails(&self, reason: &str) {
            assert_eq!(self.run().unwrap_err().to_string(), reason);
        }
    }

    #[test]
    fn worker_archive_selected_first_error() -> Result<()> {
        let mut q = ArchiveCase::new();
        assert_eq!(
            q.run()?,
            json!({"sha256":"digest","selected":{"A":["ir/A.c","lib/lean/A.olean"],"B":["ir/B.c"]},"skipped":[]})
        );
        q.dag = json!({"coherent":null});
        q.owners = Value::Null;
        q.manifest.clear();
        q.modules = json!({});
        assert_eq!(
            q.checked(Err("snapshot".into())).unwrap_err().to_string(),
            "snapshot"
        );
        q.fails("invalid compiler coherence flag");
        q.dag = json!({});
        q.fails("compiler archive does not own requested member");
        q.owners = json!({"B":"z"});
        q.fails("missing compiler worker module");
        q.modules = json!({"B":null});
        q.fails("requested member missing from archive");
        q.manifest.insert("B".into(), json!({"build":"other"}));
        q.candidates = true;
        q.fails("compiler layout differs for B");
        q.dag = json!({"coherent":true});
        q.names = vec!["B".into(), "B".into(), "A".into()];
        q.fails("repeated restore member");
        q = ArchiveCase::new();
        q.names = vec!["A".into(), "A".into()];
        q.fails("repeated restore member");
        Ok(())
    }

    #[test]
    fn worker_archive_selected_layout_and_seeds() -> Result<()> {
        let mut q = ArchiveCase::new();
        q.names = vec!["A".into()];
        q.owners["A"] = json!("foreign");
        q.fallbacks["A"] = json!("z");
        q.seeds.insert("A".into());
        q.fails("compiler archive does not own requested member");
        q.candidates = true;
        let used = q.run()?;
        assert_eq!(used["selected"]["A"], json!(["ir/A.c", "lib/lean/A.olean"]));
        let skipped = json!({"sha256":"digest","selected":{},"skipped":["A"]});
        q.candidates = false;
        q.owners["A"] = json!("z");
        q.modules["A"]["extra_builds"] = json!(["native"]);
        assert_eq!(q.run()?, skipped);
        q.modules["A"]["conditional_backends"] = json!(true);
        assert_eq!(q.run()?, used);
        q.manifest.get_mut("A").unwrap()["extra_builds"] = json!(null);
        assert_eq!(q.run()?, skipped);
        q.manifest.get_mut("A").unwrap()["extra_builds"] = json!(["native"]);
        assert_eq!(q.run()?, skipped);
        q.seeds.clear();
        assert_eq!(q.run()?, used);
        q.manifest.get_mut("A").unwrap()["extra_builds"] = json!([]);
        q.manifest.get_mut("A").unwrap()["plugin_input"] = json!(1);
        q.fails("invalid compiler archive flag");
        q.modules["A"]["plugin_input"] = Value::Null;
        q.fails("compiler layout differs for A");
        q = ArchiveCase::new();
        q.seeds.insert("A".into());
        q.manifest.get_mut("A").unwrap()["paths"] = json!(["ir/A.bc.hash"]);
        assert_eq!(q.run()?["skipped"], json!([]));
        q.manifest.get_mut("A").unwrap()["paths"] = json!(["ir/A.bc"]);
        assert_eq!(q.run()?["skipped"], json!(["A"]));
        q.manifest.get_mut("A").unwrap()["paths"] = json!(["ir/A.bc", "forbidden"]);
        q.fails("compiler plugin belongs to another platform");
        Ok(())
    }

    #[test]
    fn worker_archive_selected_plugins_and_reports() -> Result<()> {
        let mut q = ArchiveCase::new();
        q.names = vec!["A".into()];
        q.candidates = true;
        for (paths, error) in [
            (Value::Null, "missing archive paths"),
            (json!([false, "bad"]), "invalid archive path"),
            (
                json!(["bad", false]),
                "compiler plugin belongs to another platform",
            ),
        ] {
            q.manifest.get_mut("A").unwrap()["paths"] = paths;
            q.fails(error);
        }
        q.manifest.insert("A".into(),json!({"build":".","report":true,"paths":[
        "lean-inspector/modules/A.zip","lean-inspector/modules/A.zip.hash","lean-inspector/modules/A.zip.trace","ir/A.c"
    ]}));
        assert_eq!(q.run()?["selected"], json!({"A":["ir/A.c"]}));
        q.manifest.get_mut("A").unwrap()["paths"] = json!(["bad"]);
        q.fails("incomplete combined report inventory");
        q.modules["A"]["plugin_input"] = json!(true);
        q.manifest.insert(
            "A".into(),
            json!({"build":".","plugin_input":true,"paths":["ir/A.c"]}),
        );
        assert_eq!(q.run()?["skipped"], json!(["A"]));
        q.dag = json!({});
        assert_eq!(q.run()?["selected"], json!({"A":["ir/A.c"]}));
        q.dag = json!({"coherent":true});
        q.candidates = false;
        assert_eq!(q.run()?["selected"], json!({"A":["ir/A.c"]}));
        q.candidates = true;
        let files = json!([
            "ir/A.c.o.export",
            "ir/A.c.o.export.hash",
            "ir/A.c.o.export.trace"
        ]);
        q.manifest.get_mut("A").unwrap()["paths"] = files.clone();
        assert_eq!(q.run()?["selected"]["A"], files);
        q.seeds.insert("A".into());
        assert_eq!(q.run()?["skipped"], json!(["A"]));
        Ok(())
    }

    #[test]
    fn worker_archive_selected_trace_policy() -> Result<()> {
        let mut q = ArchiveCase::new();
        q.verify = true;
        q.fails("invalid compiler outputs for B");
        q.candidates = true;
        assert_eq!(q.run()?["skipped"], json!(["A", "B"]));
        q.manifest.get_mut("A").unwrap()["paths"] = json!([
            "lib/lean/A.trace",
            "lib/lean/A.olean",
            "lib/lean/A.olean.hash",
            "lib/lean/A.ilean",
            "lib/lean/A.ilean.hash",
            "ir/A.c",
            "ir/A.c.hash"
        ]);
        assert_eq!(q.run()?["skipped"], json!(["A", "B"]));
        q.traces.insert(
            b"lib/lean/A.trace".to_vec(),
            TraceOutputs {
                multi: false,
                ir: false,
                signature: false,
                bitcode: false,
            },
        );
        let result = q.run()?;
        assert_eq!(result["skipped"], json!(["B"]));
        assert_eq!(result["selected"]["A"].as_array().unwrap().len(), 7);
        q.dag = json!({"coherent":false});
        q.fails("invalid compiler outputs for B");
        q.dag = json!({"coherent":true});
        q.candidates = false;
        q.seeds.insert("B".into());
        assert_eq!(q.run()?, result);
        Ok(())
    }

    #[derive(Default)]
    struct BackendChecks {
        hashes: BTreeMap<PathBuf, String>,
        plugins: Vec<PathBuf>,
    }

    impl BackendChecks {
        // verus-boundary 8b77e9783f3dae3d7b7d0994ce26d5cdf2763b1bed1df8fb9e3d652d8fbcebf5 Supply the native stage root, JSON rows and host DLL extension to collect_backend.
        fn collect(
            &mut self,
            root: &std::path::Path,
            name: &str,
            member: &Value,
            conditional: bool,
            paths: &Value,
        ) -> Result<()> {
            collect_backend(self, root, name, member, conditional, paths, env::consts::DLL_EXTENSION)
        }
    }

    #[test]
    fn worker_archive_backend_plugin_order() -> Result<()> {
        let scratch = Scratch::named(&env::temp_dir(), "backend-plugins")?;
        let root = &scratch.0;
        let mut checks = BackendChecks::default();
        checks.collect(root, "Ω", &json!({"extra_builds":[]}), false, &Value::Null)?;
        checks.collect(
            root,
            "Ω",
            &json!({"extra_builds":1,"plugin_input":"true"}),
            false,
            &Value::Null,
        )?;
        for (member, paths, reason) in [
            (json!({}), Value::Null, "invalid build"),
            (json!({"build":"."}), Value::Null, "missing staged paths"),
            (
                json!({"build":".","plugin_input":true}),
                json!(["unknown", 4]),
                "invalid staged path",
            ),
            (
                json!({"build":".","plugin_input":true}),
                json!([]),
                "missing native plugin output ir/Ω.c.o.export",
            ),
        ] {
            assert_eq!(
                checks
                    .collect(root, "Ω", &member, true, &paths)
                    .unwrap_err()
                    .to_string(),
                reason
            );
        }
        let member = json!({"build":"pkg","plugin_input":true});
        let name = "OmegaChecks.InitCompiler";
        let mut paths = plugin_paths(name, "pkg", false);
        let mut traces = Vec::new();
        for path in paths.iter().filter(|p| p.ends_with(".trace")) {
            let file = path.strip_suffix(".trace").unwrap();
            let suffix = if file.ends_with(".c.o.export") {
                "o"
            } else {
                env::consts::DLL_EXTENSION
            };
            fs::create_dir_all(root.join(path).parent().unwrap())?;
            fs::write(
                root.join(path),
                json!({"outputs":format!("fedcba9876543210.{suffix}")}).to_string(),
            )?;
            fs::write(root.join(format!("{file}.hash")), "fedcba9876543210")?;
            traces.push(root.join(path));
        }
        let first = paths.first().unwrap().clone();
        let mut missing = paths.clone();
        missing.remove(&first);
        assert_eq!(
            checks
                .collect(root, name, &member, false, &json!(missing))
                .unwrap_err()
                .to_string(),
            format!("missing native plugin output {first}")
        );
        assert!(checks.hashes.is_empty() && checks.plugins.is_empty());
        paths.insert("extra".into());
        checks.collect(root, name, &member, false, &json!(paths))?;
        assert_eq!(checks.plugins, traces);
        assert_eq!(checks.hashes.len(), traces.len());
        let mut checks = BackendChecks::default();
        fs::write(&traces[0], r#"{"outputs":"bad"}"#)?;
        assert!(
            checks
                .collect(root, name, &member, false, &json!(paths))
                .unwrap_err()
                .to_string()
                .starts_with("invalid Lake output descriptor for ")
        );
        assert!(checks.hashes.is_empty() && checks.plugins.is_empty());
        fs::write(&traces[0], "{")?;
        assert!(
            checks
                .collect(root, name, &member, false, &json!(paths))
                .unwrap_err()
                .downcast_ref::<serde_json::Error>()
                .is_some()
        );
        Ok(())
    }

    #[test]
    fn worker_archive_backend_variants_and_first_error() -> Result<()> {
        let scratch = Scratch::named(&env::temp_dir(), "backend-variants")?;
        let root = &scratch.0;
        let mut paths = Vec::new();
        let mut descriptors = json!({"o":[]});
        let hash = "0123456789abcdef";
        let items = [
            ("o", "olean"),
            ("o", "olean.server"),
            ("o", "olean.private"),
            ("i", "ilean"),
            ("c", "c"),
            ("rs", "ir.sig"),
            ("r", "ir"),
            ("b", "bc"),
        ];
        for (key, suffix) in items {
            let digest = json!(format!("{hash}.{suffix}"));
            if key == "o" {
                descriptors[key].as_array_mut().unwrap().push(digest)
            } else {
                descriptors[key] = digest;
            }
        }
        // The original zip consumes at most three entries, even on an unchecked input.
        descriptors["o"]
            .as_array_mut()
            .unwrap()
            .push(json!("unchecked"));
        for prefix in ["", "nested/"] {
            let trace = format!("{prefix}lib/lean/A/B.trace");
            fs::create_dir_all(root.join(&trace).parent().unwrap())?;
            fs::write(
                root.join(&trace),
                json!({"outputs":descriptors}).to_string(),
            )?;
            paths.push(trace);
            for (_, suffix) in items {
                let dir = if matches!(suffix, "c" | "bc") {
                    "ir"
                } else {
                    "lib/lean"
                };
                let file = format!("{prefix}{dir}/A/B.{suffix}");
                let sidecar = format!("{file}.hash");
                fs::create_dir_all(root.join(&sidecar).parent().unwrap())?;
                fs::write(root.join(&sidecar), hash)?;
                paths.extend([file, sidecar]);
            }
        }
        let both = json!({"build":".","extra_builds":["nested"]});
        let mut checks = BackendChecks::default();
        checks.collect(root, "A.B", &both, false, &json!(paths))?;
        assert_eq!(checks.hashes.len(), 16);
        assert!(checks.plugins.is_empty());
        let plain = json!({"build":"."});
        for i in 0..items.len() {
            for delta in [1, 2] {
                let mut missing = paths.clone();
                missing.remove(2 * i + delta);
                let mut checks = BackendChecks::default();
                let error = checks
                    .collect(root, "A.B", &both, false, &json!(missing))
                    .unwrap_err();
                assert_eq!(
                    error.to_string(),
                    format!("missing staged compiler output {}", paths[2 * i + 1])
                );
                assert_eq!(checks.hashes.len(), i);
            }
        }
        assert_eq!(
            checks
                .collect(root, "A.B", &plain, true, &json!(paths))
                .unwrap_err()
                .to_string(),
            "untraced compiler outputs for A.B"
        );
        let mut primary = paths[1..17].to_vec();
        primary.push(paths[1].clone());
        checks.collect(root, "A.B", &plain, true, &json!(primary))?;
        assert_eq!(
            checks
                .collect(
                    root,
                    "A.B",
                    &json!({"build":".","extra_builds":[false]}),
                    false,
                    &json!(primary)
                )
                .unwrap_err()
                .to_string(),
            "invalid build"
        );
        fs::write(root.join(&paths[0]), r#"{"outputs":{"o":null}}"#)?;
        assert_eq!(
            checks
                .collect(root, "A.B", &plain, true, &json!([]))
                .unwrap_err()
                .to_string(),
            "missing olean outputs"
        );
        descriptors["rs"] = Value::Null;
        fs::write(
            root.join(&paths[0]),
            json!({"outputs":descriptors}).to_string(),
        )?;
        assert_eq!(
            checks
                .collect(root, "A.B", &plain, true, &json!(primary))
                .unwrap_err()
                .to_string(),
            "invalid Lake output descriptor for lib/lean/A/B.ir.sig"
        );
        Ok(())
    }

    impl BackendIo<Value> for BackendChecks {
        type Root = std::path::Path;
        // verus-boundary 38ea0186bdf3decada908185f886fbe5af36866707a3bb4d2310d4d481ab3baa Borrow the UTF-8 prefix returned by the native exact str suffix operation.
        fn strip<'a>(text: &'a str, tail: &str) -> Option<&'a str> {
            text.strip_suffix(tail)
        }
        // verus-boundary 0a60b1ba311f50ad9ee91806c24dee88ba472fb5377aadc9a712d827388084fe Read the supplied sidecar path as raw bytes and preserve filesystem errors.
        fn read_sidecar(&mut self, root: &Self::Root, path: &str) -> Result<Vec<u8>> {
            Ok(fs::read(root.join(path))?)
        }
        // verus-boundary de0d9a0ba61cc383324b960e6628749e079e3b9fa64e10bcf9053ad8b9bde384 Read the named file and deserialize its JSON, preserving filesystem and parser errors.
        fn read_trace(&mut self, root: &Self::Root, path: &str) -> Result<Value> {
            Ok(serde_json::from_slice(&fs::read(root.join(path))?)?)
        }
        // verus-boundary 551dcf45c5170deab7234cb1e111ecaa64e4e7a9150c04b719c2385a5335e018 Append the accepted native path to the plugin trace list.
        fn record_plugin(&mut self, root: &Self::Root, path: &str) {
            self.plugins.push(root.join(path));
        }
        // verus-boundary 573f6f58ef0a8aa85a0a2330ed3a7d7334dce840fb862890f9db8de13e002bc3 Insert or replace the native PathBuf key with the accepted digest.
        fn record_hash(&mut self, root: &Self::Root, path: &str, digest: &str) {
            self.hashes.insert(root.join(path), digest.into());
        }
    }

    struct LakeReadings<'a, F> {
        checks: BackendChecks,
        scratch: &'a std::path::Path,
        reader: F,
    }

    impl<F> LakeBatch for LakeReadings<'_, F>
    where
        F: FnOnce(&std::path::Path, &[&PathBuf], &[&PathBuf]) -> Result<Vec<String>>,
    {
        type Error = Box<dyn Error>;
        type Values = std::collections::btree_map::IntoValues<PathBuf, String>;
        // verus-boundary 63a9f2950b78a0c0305953dcb61f9f2cac0d07bb839d12204eb69539d9d0f398 Query the length of the file map supplied to the Lake reader.
        fn file_count(&self) -> usize {
            self.checks.hashes.len()
        }
        // verus-boundary da768fc73ddb7f5ea39c123e1683c5f9cb83c396011df16a366bccd1781ce758 Query the number of plugin traces in collection order.
        fn trace_count(&self) -> usize {
            self.checks.plugins.len()
        }
        // verus-boundary c7067894f601464737d22c4eac5db91cd0fdcecccefded28566ea9b268ba22d3 Pass native ordered paths to compiler_archive::readings, which enforces the reply length, and retain the matching BTreeMap value iterator.
        fn read(self) -> Result<(Vec<String>, Self::Values)> {
            let files: Vec<_> = self.checks.hashes.keys().collect();
            let traces: Vec<_> = self.checks.plugins.iter().collect();
            let lines = (self.reader)(self.scratch, &files, &traces)?;
            Ok((lines, self.checks.hashes.into_values()))
        }
        // verus-boundary c93895be883b1fe802eea8911f4ccf480ebfa726904684a84fcdf40d5d91f6b2 Take the next digest in the same native map order as the submitted file keys.
        fn next_hash(values: &mut Self::Values) -> Option<String> {
            values.next()
        }
        // verus-boundary dc3e254304b83a17a59a5bb3f6e41be659c9f4b178cc0926a562b5c08ebd3daa Box the original static Lake mismatch diagnostic.
        fn different() -> Self::Error {
            "staged compiler output or plugin trace differs from Lake".into()
        }
    }

    impl BackendChecks {
        // verus-boundary cbbfe2dbfc5b6319517aa11d4b7e48cf7a4756b2ace37c49ef779240db00b5a8 Attach the scratch path and native reader callable to the verified comparison.
        fn verify_with(
            self,
            scratch: &std::path::Path,
            reader: impl FnOnce(&std::path::Path, &[&PathBuf], &[&PathBuf]) -> Result<Vec<String>>,
        ) -> Result<()> {
            verify_backend(LakeReadings {
                checks: self,
                scratch,
                reader,
            })
        }

        // verus-boundary 5bcd186124d496c7012fb2b8c3e7caa4600f2da231b60a487b14167d21eabbf5 Bind the original compiler_archive::readings entry to verify_with.
        fn verify(self, scratch: &std::path::Path) -> Result<()> {
            self.verify_with(scratch, crate::compiler_archive::runtime::readings)
        }
    }

    #[test]
    fn worker_archive_backend_claim_sidecar() -> Result<()> {
        let scratch = Scratch::named(&env::temp_dir(), "backend-claim")?;
        let root = &scratch.0;
        let mut checks = BackendChecks::default();
        let file = "Ω.ir.sig";
        let suffix = "ir.sig";
        let sidecar = root.join("Ω.ir.sig.hash");
        let label = json!("0123456789abcdef.ir.sig");
        for v in [
            Value::Null,
            json!(5),
            json!(""),
            json!("0123456789abcde.ir.sig"),
            json!("0123456789abcdef0.ir.sig"),
            json!("0123456789abcdef.ir"),
            json!("0123456789abcdefXir.sig"),
            json!("0123456789abcdeF.ir.sig"),
            json!("0123456789abcdeg.ir.sig"),
            json!("0123456789abcdef.ir.sig\n"),
            json!("0123456789abcdπ.ir.sig"),
        ] {
            assert_eq!(
                claim_output(&mut checks, root, file, suffix, &v)
                    .unwrap_err()
                    .to_string(),
                "invalid Lake output descriptor for Ω.ir.sig"
            );
        }
        let err = claim_output(&mut checks, root, file, suffix, &label).unwrap_err();
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::NotFound
        );
        for wrong in ["", "0123456789abcdef\n", "0123456789abcde0"] {
            fs::write(&sidecar, wrong)?;
            assert_eq!(
                claim_output(&mut checks, root, file, suffix, &label)
                    .unwrap_err()
                    .to_string(),
                "Lake sidecar differs for Ω.ir.sig"
            );
        }
        assert!(checks.hashes.is_empty());
        fs::write(&sidecar, "0123456789abcdef")?;
        claim_output(&mut checks, root, file, suffix, &label)?;
        let replacement = json!("fedcba9876543210.ir.sig");
        assert!(claim_output(&mut checks, root, file, suffix, &replacement).is_err());
        assert_eq!(checks.hashes[&root.join(file)], "0123456789abcdef");
        fs::write(&sidecar, "fedcba9876543210")?;
        claim_output(&mut checks, root, file, suffix, &replacement)?;
        assert_eq!(
            checks.hashes,
            BTreeMap::from([(root.join(file), "fedcba9876543210".to_string())])
        );
        Ok(())
    }

    #[test]
    fn worker_archive_backend_reader_order() -> Result<()> {
        use std::path::Path;
        let root = Path::new("scratch");
        BackendChecks {
            hashes: BTreeMap::new(),
            plugins: vec!["orphan".into()],
        }
        .verify_with(root, |_, _, _| panic!("empty inventory"))?;
        let make = || BackendChecks {
            hashes: BTreeMap::from([("z".into(), "second".into()), ("a".into(), "first".into())]),
            plugins: vec!["z.trace".into(), "a.trace".into()],
        };
        let mismatch = "staged compiler output or plugin trace differs from Lake";
        for (reply, want) in [
            (Ok(["first", "second", "valid", "valid"]), None),
            (Ok(["second", "first", "valid", "valid"]), Some(mismatch)),
            (Ok(["first", "second", "valid", "invalid"]), Some(mismatch)),
            (Ok(["first", "second", "VALID", "valid"]), Some(mismatch)),
            (
                Err("Lake hash reader failed"),
                Some("Lake hash reader failed"),
            ),
            (
                Err("incomplete Lake readings"),
                Some("incomplete Lake readings"),
            ),
        ] {
            let mut calls = 0;
            let outcome = make().verify_with(root, |scratch, files, traces| {
                calls += 1;
                assert_eq!(scratch, root);
                assert_eq!(files, [&PathBuf::from("a"), &PathBuf::from("z")]);
                assert_eq!(
                    traces,
                    [&PathBuf::from("z.trace"), &PathBuf::from("a.trace")]
                );
                match reply {
                    Ok(lines) => Ok(lines.into_iter().map(str::to_string).collect()),
                    Err(message) => Err(message.into()),
                }
            });
            assert_eq!(calls, 1);
            assert_eq!(outcome.err().map(|e| e.to_string()).as_deref(), want);
        }
        Ok(())
    }

    struct Disk;
    impl DiskErrors for Disk {
        type Error = Box<dyn Error>;
        // verus-boundary 6a38248f4bc90e2f47919e440b2db5850e2da2e3c1de69bb1d1b61a984739647 Read the native environment, distinguishing absent variables from non-Unicode errors.
        fn read(key: &str) -> Result<Option<String>> {
            match env::var(key) {
                Ok(text) => Ok(Some(text)),
                Err(env::VarError::NotPresent) => Ok(None),
                Err(err) => Err(err.into()),
            }
        }
        // verus-boundary 5f5022e0c888faf22707f29df7269d0e0bab103e3d665e944909ed40da678c32 Use the original Rust u64 parser and preserve ParseIntError.
        fn parse(text: &str) -> Result<u64> {
            Ok(text.parse::<u64>()?)
        }
        // verus-boundary f2d21ad3e72f1d88aeb0fb2195673dfb660c575757eb9dce8aab97e5d3ae003f Use std u64::div_ceil with the verified positive filesystem fragment size.
        fn blocks(bytes: u64, block: u64) -> u64 {
            bytes.div_ceil(block)
        }
        // verus-boundary 301debdbc2b3b37bfb037a8a402305515ab0dde2956f99efc64bf27c16fefcfd Box the original static diagnostic chosen by check_capacity.
        fn invalid(message: &'static str) -> Self::Error {
            message.into()
        }
        // verus-boundary cd49d4e54d4eaa580c56a8e32ff8ca0c30d51f2f07e2cdbd13da6dcd51aabeb8 Represent storage exhaustion as the original OS error NOSPC.
        fn full() -> Self::Error {
            std::io::Error::from(rustix::io::Errno::NOSPC).into()
        }
    }

    // verus-boundary 8df1c2f064eb2864e6f645ac8c4838dc0427151718260741df88432480fff039 Pass the statvfs result or original error to require_space for the path being written.
    fn check_space(dir: &std::path::Path, bytes: u64) -> Result<()> {
        let stat = rustix::fs::statvfs(dir)
            .map(|s| (s.f_frsize, s.f_bavail))
            .map_err(Into::into);
        require_space::<Disk>(stat, bytes)
    }

    // verus-boundary 1fed419abde6c335b6992098091e76c2535298b3d1973c3754b2735916263df7 Project fstatvfs fields from the open overlay directory into require_space.
    fn check_allocation(stat: rustix::fs::StatVfs, bytes: u64) -> Result<()> {
        require_space::<Disk>(Ok((stat.f_frsize, stat.f_bavail)), bytes)
    }

    #[test]
    fn worker_archive_allocation_reserve_and_first_error() {
        let run = |setting: Option<&str>, block, free, size| {
            check_capacity::<Disk>(Ok(setting.map(str::to_owned)), block, free, size)
        };
        let full = |e: Box<dyn Error>| {
            assert_eq!(
                e.downcast_ref::<std::io::Error>().unwrap().raw_os_error(),
                Some(rustix::io::Errno::NOSPC.raw_os_error())
            )
        };
        assert!(run(None, 4096, 131073, 4096).is_ok());
        full(run(None, 4096, 131073, 4097).unwrap_err());
        assert!(run(None, 4096, 131072, 0).is_ok());
        full(run(None, 4096, 131071, 0).unwrap_err());
        assert!(run(Some("+0"), u64::MAX, 2, u64::MAX).is_ok());
        full(run(Some("1"), u64::MAX, 2, u64::MAX).unwrap_err());
        full(run(Some("1000000000"), 4096, 131073, 1).unwrap_err());
        for bad in ["-1", "invalid", " 0", "18446744073709551616"] {
            let err = run(Some(bad), 0, 0, 1).unwrap_err();
            assert_eq!(
                err.downcast_ref::<std::num::ParseIntError>(),
                Some(&bad.parse::<u64>().unwrap_err())
            );
        }
        for (setting, block, size, expected) in [
            ("18446744073709551615", 0, 0, "compiler reserve overflow"),
            ("0", 0, 0, "invalid compiler filesystem block size"),
            ("0", 2, u64::MAX, "compiler allocation overflow"),
        ] {
            assert_eq!(
                run(Some(setting), block, u64::MAX, size)
                    .unwrap_err()
                    .to_string(),
                expected
            );
        }
        assert_eq!(
            check_capacity::<Disk>(Err("non-unicode setting".into()), 0, 0, 1)
                .unwrap_err()
                .to_string(),
            "non-unicode setting"
        );
        assert_eq!(
            require_space::<Disk>(Err("stat failed".into()), 1)
                .unwrap_err()
                .to_string(),
            "stat failed"
        );
    }

    #[test]
    fn worker_archive_allocation_whole_blocks() {
        for block in [1, 3, 512, 4096, 65536, u64::MAX] {
            for bytes in [
                0,
                1,
                block - 1,
                block,
                block.saturating_add(1),
                u64::MAX - 1,
                u64::MAX,
            ] {
                for available in [0, 1, 2, 131072, 131073, u64::MAX] {
                    let size = u128::from(bytes);
                    let unit = u128::from(block);
                    let needed = (size + unit - 1) / unit * unit;
                    let free = (u128::from(available) * unit).min(u128::from(u64::MAX));
                    let r = check_capacity::<Disk>(Ok(None), block, available, bytes);
                    assert_eq!(
                        r.is_ok(),
                        needed + 536870912 <= free,
                        "{block} {bytes} {available}"
                    );
                    if needed > u128::from(u64::MAX) {
                        assert_eq!(r.unwrap_err().to_string(), "compiler allocation overflow");
                    } else if let Err(e) = r {
                        assert_eq!(
                            e.downcast_ref::<std::io::Error>().unwrap().raw_os_error(),
                            Some(rustix::io::Errno::NOSPC.raw_os_error())
                        );
                    }
                }
            }
        }
    }

    impl<'a> FileLists<'a> for Value {
        type Values = serde_json::map::Values<'a>;
        // verus-boundary 815a0a4b73f3a4c58ff21908c1785ccf26e572a5d45c8fc420309732f67fa5e7 Borrow the native serde_json object value iterator if the selection is an object.
        fn values(&'a self) -> Option<Self::Values> {
            self.as_object().map(|rows| rows.values())
        }
        // verus-boundary 186d8e0a5b3d87ae790cd9f7c509278bf3e07fe2a6961734ea96e67f93f76122 Expose the next array candidate in serde_json iteration order.
        fn next_files(it: &mut Self::Values) -> Option<&'a Self> {
            it.next()
        }
    }

    type PrivateArchive = flate2::read::GzDecoder<fs::File>;
    type SpaceCheck = fn(&std::path::Path, u64) -> Result<()>;
    struct StageSource<'a> {
        copy: &'a std::path::Path,
        root: &'a std::path::Path,
        archive: &'a mut Option<tar::Archive<PrivateArchive>>,
        check: SpaceCheck,
    }
    struct AtRoot<'a, T> {
        root: &'a std::path::Path,
        item: T,
        check: SpaceCheck,
    }
    impl<'a> Staging<Value> for StageSource<'a> {
        type Reader = AtRoot<'a, tar::Entries<'a, PrivateArchive>>;
        type Entry = AtRoot<'a, tar::Entry<'a, PrivateArchive>>;
        type File = fs::File;
        type Target = PathBuf;
        type Parent = std::path::Path;
        // verus-boundary 889c4e9c4033c65538dd18917a75bc32dc91b07fbd9472ceae5c15770d8d5a4a Observe the native borrowed-path BTreeSet cardinality.
        fn count(pending: &PendingFiles<'_>) -> usize {
            pending.len()
        }
        // verus-boundary ed973bf4218cc97d9ca1fbfe46ac65eaac043c8e9179d83fea34deaa1b1013ee Create the directory with the supplied mode and open a streaming gzip tar iterator on the private copy.
        fn open(self, mode: u32) -> Result<Self::Reader> {
            use std::os::unix::fs::DirBuilderExt;
            fs::DirBuilder::new().mode(mode).create(self.root)?;
            let decoder = flate2::read::GzDecoder::new(fs::File::open(self.copy)?);
            let tar = self.archive.insert(tar::Archive::new(decoder));
            Ok(AtRoot {
                root: self.root,
                item: tar.entries()?,
                check: self.check,
            })
        }
        // verus-boundary a3dbf7e8f5f4ef1d06a671398ce28d6a10e0702137c38604266825d4d2329054 Forward one tar entry or its I/O error, retaining the root and check_space callback.
        fn advance(it: &mut Self::Reader) -> Option<Result<Self::Entry>> {
            it.item.next().map(|entry| {
                Ok(AtRoot {
                    root: it.root,
                    item: entry?,
                    check: it.check,
                })
            })
        }
        // verus-boundary 8cd028d5ef987d46ea34f03967c0ee66872375a461964a8f7cf861c403397c27 Decode the tar path as UTF-8 and take that exact key from the native pending set.
        fn take<'b>(
            entry: &Self::Entry,
            pending: &mut PendingFiles<'b>,
        ) -> Result<Option<&'b str>> {
            let name = entry.item.path_bytes();
            Ok(pending.take(std::str::from_utf8(&name)?))
        }
        // verus-boundary 0dcbe65831012ea3727e3bb1df9a41eece18eb85f8ae97b3e28f592e4ea79a2f Observe the current tar entry size.
        fn length(entry: &Self::Entry) -> u64 {
            entry.item.size()
        }
        // verus-boundary 37587847c682525c943671851c9c2dbf0d61f2681b66f95f953d4e80392ac72b Forward the selected byte count and native output root to check_space.
        fn check(entry: &Self::Entry, bytes: u64) -> Result<()> {
            (entry.check)(entry.root, bytes)
        }
        // verus-boundary 826a1e480a55eabf4c07c57566438e09e77276218e5f31ad002a5d87724dcd70 Join the matched original path to the private output root.
        fn join(entry: &Self::Entry, path: &str) -> PathBuf {
            entry.root.join(path)
        }
        // verus-boundary 0b32497c8d00a2ab6ef4a275bb6e9827062f3658bdb62d4f284ca6e8fdf36a8e Borrow the native path parent or expose its absence.
        fn parent_dir(target: &PathBuf) -> Option<&std::path::Path> {
            target.parent()
        }
        // verus-boundary 8b04db1d11e453fb61b297a5e79ac687545f21643cfb041a8c03125ac907aa4e Create parent directories and open a new output exclusively.
        fn create(target: &PathBuf, parent: &std::path::Path) -> Result<fs::File> {
            fs::create_dir_all(parent)?;
            Ok(fs::File::create_new(target)?)
        }
        // verus-boundary d9d42af56504e0588fc25be31e9730aa549ba769778f3529d961e98b75348a58 Stream std::io::copy from tar into the output and expose the actual byte count.
        fn copy(
            mut entry: Self::Entry,
            mut output: fs::File,
        ) -> Result<(Self::Entry, fs::File, u64)> {
            let count = std::io::copy(&mut entry.item, &mut output)?;
            Ok((entry, output, count))
        }
        // verus-boundary ed8af47cb9f1e653c0797686382d134cf5c65d8db1f3c62e122f7432b16eaa9b Observe the tar header regular-file flag.
        fn is_file(entry: &Self::Entry) -> bool {
            entry.item.header().entry_type().is_file()
        }
        // verus-boundary d7471e91177367c0e2336f76065a6afa5611d527409126659a329c4edcb83a0a Read the native tar permissions or return the header error.
        fn mode(entry: &Self::Entry) -> Result<u32> {
            Ok(entry.item.header().mode()?)
        }
        // verus-boundary 0cc29bc411fbecbc7a68fad3a2933865211aa24f21f4192b1ccb2b967808c420 Apply the mode masked by extract_selected to the open output file.
        fn chmod(output: fs::File, mode: u32) -> Result<()> {
            use std::os::unix::fs::PermissionsExt;
            Ok(output.set_permissions(fs::Permissions::from_mode(mode))?)
        }
    }

    // verus-boundary 0c5a3d92d6c25e0cf04a5bc3c6753a31b1dda7d237d1976f09dbb1a01dbf3d9d Bind the private gzip archive, destination path and check_space to stage_selection.
    fn stage_selected(
        copy: &std::path::Path,
        root: &std::path::Path,
        result: &Value,
        verified: bool,
    ) -> Result<()> {
        stage_selection(
            StageSource {
                copy,
                root,
                archive: &mut None,
                check: check_space,
            },
            result,
            verified,
        )
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_stage_selection_and_first_error() -> Result<()> {
        let temp = Scratch::new()?;
        let copy = temp.0.join("missing");
        let root = temp.0.join("selected");
        for (value, expected) in [
            (Value::Null, "missing compiler selection"),
            (json!({"selected":[]}), "missing compiler selection"),
            (json!({"selected":{"a":1}}), "invalid selected files"),
            (
                json!({"selected":{"a":[null],"b":null}}),
                "invalid selected file",
            ),
            (
                json!({"selected":{"a":["ir/A.c"],"z":[42]}}),
                "invalid selected file",
            ),
        ] {
            assert_eq!(
                stage_selected(&copy, &root, &value, true)
                    .unwrap_err()
                    .to_string(),
                expected
            );
            assert!(!root.try_exists()?);
        }
        let empty = json!({"selected":{}});
        let err = stage_selected(&copy, &root, &empty, true).unwrap_err();
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::NotFound
        );
        assert!(root.is_dir());
        let err = stage_selected(&copy, &root, &empty, true).unwrap_err();
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::AlreadyExists
        );
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_stage_private_copy_and_completion() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let temp = Scratch::new()?;
        let copy = temp.0.join("copy");
        let mut tar = tar::Builder::new(flate2::write::GzEncoder::new(
            fs::File::create_new(&copy)?,
            flate2::Compression::fast(),
        ));
        for (name, data) in [
            ("ignored", "not selected"),
            ("ir/A.c", "first"),
            ("ir/A.c", "second"),
            ("ir/B.c", "other"),
            ("directory", ""),
        ] {
            let mut header = tar::Header::new_gnu();
            header.set_size(data.len() as u64);
            header.set_mode(0o7644);
            if data.is_empty() {
                header.set_entry_type(tar::EntryType::Directory);
            }
            header.set_cksum();
            tar.append_data(&mut header, name, data.as_bytes())?;
        }
        tar.into_inner()?.finish()?;
        let run = |name: &str, selected: Value, verified, check: SpaceCheck| {
            let root = temp.0.join(name);
            let result = stage_selection(
                StageSource {
                    copy: &copy,
                    root: &root,
                    archive: &mut None,
                    check,
                },
                &json!({"selected":selected}),
                verified,
            );
            (root, result)
        };
        let both = json!({"a":["ir/B.c","ir/A.c"],"b":["ir/A.c"]});
        let (dir, r) = run("all", both.clone(), true, |_, n| {
            assert_eq!(n, 5);
            Ok(())
        });
        r?;
        assert_eq!(fs::read(dir.join("ir/A.c"))?, b"first");
        assert_eq!(fs::read(dir.join("ir/B.c"))?, b"other");
        assert!(!dir.join("ignored").try_exists()?);
        assert_eq!(
            fs::metadata(dir.join("ir/A.c"))?.permissions().mode() & 0o7777,
            0o644
        );
        assert_eq!(fs::metadata(&dir)?.permissions().mode() & 0o777, 0o700);
        let (dir, r) = run("deny", both, false, |_, _| Err("no room".into()));
        assert_eq!(r.unwrap_err().to_string(), "no room");
        assert!(!dir.join("ir").try_exists()?);
        for (case, files, verified, written) in [
            ("unchecked", json!({"a":["ir/A.c"]}), false, true),
            ("missing", json!({"a":["missing"]}), true, false),
            ("unchecked-empty", json!({}), false, false),
        ] {
            let (dir, out) = run(case, files, verified, |_, _| Ok(()));
            assert_eq!(
                out.unwrap_err().to_string(),
                "missing or unchecked staged compiler output"
            );
            assert_eq!(dir.join("ir/A.c").try_exists()?, written);
        }
        let (_, r) = run("non-file", json!({"a":["directory"]}), true, |_, _| Ok(()));
        assert_eq!(r.unwrap_err().to_string(), "invalid staged compiler output");
        Ok(())
    }

    struct LocalPaths<'a> {
        dest: &'a std::path::Path,
        stage: &'a std::path::Path,
        relative: &'a std::path::Path,
    }

    impl<'a> LocalOutput<Value> for LocalPaths<'a> {
        type Dir = rustix::fd::OwnedFd;
        type Parts = std::path::Iter<'a>;
        type Part = &'a std::ffi::OsStr;
        type OsError = rustix::io::Errno;
        type Info = rustix::fs::FileType;
        type File = fs::File;
        // verus-boundary 0d41272d4f206d8117ee389b19375afeb5d37ad86e12a915bd29ece5f21955bd Compare the native errno to rustix NOENT for optional_local.
        fn not_found(e: &Self::OsError) -> bool {
            *e == rustix::io::Errno::NOENT
        }
        // verus-boundary e5f8f7af8d8a315efbcd78c0c32587e9f46d8de97baf2e33a5b1651709c22e6d Box the original rustix lookup error.
        fn raise(e: Self::OsError) -> Box<dyn Error> {
            e.into()
        }
        // verus-boundary 06fc68c5c2456cdc7737d68021adc49475252fdfa74f54188322355cf6de7497 Open the local directory with DIRECTORY and NOFOLLOW.
        fn open_root(&self) -> std::result::Result<Self::Dir, Self::OsError> {
            use rustix::fs::{Mode, OFlags, open};
            open(
                self.dest,
                OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::DIRECTORY,
                Mode::empty(),
            )
        }
        // verus-boundary 44de0aafab054378b3580cacd3dbef5ebf174c358152d477fdd50b61a3bdca56 Borrow native parent components from the relative path.
        fn parts(&self) -> Option<Self::Parts> {
            self.relative.parent().map(std::path::Path::iter)
        }
        // verus-boundary 3e7c33ae7a6bb7701fc817e5535430093596e6d5fe6e6ea120e20998e463edcb Return the next borrowed OsStr from the path iterator.
        fn next(it: &mut Self::Parts) -> Option<Self::Part> {
            it.next()
        }
        // verus-boundary e5435110c9edf34533f715bd7260855df628383cd460e03f8a625766cf296c9d Open one child directory relative to its parent descriptor with NOFOLLOW.
        fn open_child(
            dir: &Self::Dir,
            part: Self::Part,
        ) -> std::result::Result<Self::Dir, Self::OsError> {
            use rustix::fs::{Mode, OFlags, openat};
            openat(
                dir,
                part,
                OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::DIRECTORY,
                Mode::empty(),
            )
        }
        // verus-boundary f4d8cc3aad2ae902ae5d06a0b9e550fad4d59e437654aebed3c41701eb49a840 Borrow the native path leaf, preserving an absent name.
        fn basename(&self) -> Option<Self::Part> {
            self.relative.file_name()
        }
        // verus-boundary 74f019d1ea008ed0774286a85854572a72dec60b90f4c4ec9cff56f57ab6f57e Observe the native file type via statat with SYMLINK_NOFOLLOW.
        fn stat(
            dir: &Self::Dir,
            base: &Self::Part,
        ) -> std::result::Result<Self::Info, Self::OsError> {
            use rustix::fs::{AtFlags, FileType, statat};
            Ok(FileType::from_raw_mode(
                statat(dir, *base, AtFlags::SYMLINK_NOFOLLOW)?.st_mode,
            ))
        }
        // verus-boundary ea8e4d14c6eed14b4f39dabc4f31ad0eee601b3d9f360254ec01455f9c8d19e2 Expose rustix FileType::Symlink to compare_existing.
        fn is_link(info: &Self::Info) -> bool {
            *info == rustix::fs::FileType::Symlink
        }
        // verus-boundary 460625017efb67af130f6a1ecdc76bd93882b79b21839fb7903d71fea5eb46e6 Expose rustix FileType::RegularFile to compare_existing.
        fn is_regular(info: &Self::Info) -> bool {
            *info == rustix::fs::FileType::RegularFile
        }
        // verus-boundary 6a3d6d9080d732492a07296f6619a3cd2b142dda918ece2410f4df7d523988ee Reopen the observed leaf with NOFOLLOW and NONBLOCK on the parent descriptor.
        fn open_file(dir: &Self::Dir, base: Self::Part) -> Result<fs::File> {
            Ok(Self::open_leaf(dir, base)?)
        }
        // verus-boundary 61d715b529582611604b2fab1d7f2fad4031a32245d72077973f957d2757a3fc Read the opened file descriptor's native regular-file predicate.
        fn still_regular(file: &fs::File) -> Result<bool> {
            Ok(file.metadata()?.is_file())
        }
        // verus-boundary 45fe30c57ee8f09365b703fa41a203e73c4ecec99a3cb3a74c6c2f6b3605f21d Open the corresponding file in the private staging directory.
        fn open_staged(&self) -> Result<fs::File> {
            Ok(fs::File::open(self.stage.join(self.relative))?)
        }
        // verus-boundary 9a4ad193fdd56b7fadae105c4b5481811ad341f63cf8aeda7ec1d472970c413f Stream a trace through the original buffered serde_json reader.
        fn read_json(file: fs::File) -> Result<Value> {
            Ok(serde_json::from_reader(std::io::BufReader::new(file))?)
        }
        // verus-boundary c257df554d479ca95f8957f742a45d89c13e82520f608c9a6b149b522c1f18a6 Read the opened file's byte length via metadata.
        fn len(file: &fs::File) -> Result<u64> {
            Ok(file.metadata()?.len())
        }
        // verus-boundary bfe51763d30e86ff91b6b38c21c8368a7235741ceecd9478f781b91b03a6e013 Stream the original file into sha2 and expose the 32 digest bytes.
        fn digest(mut file: fs::File) -> Result<[u8; 32]> {
            let mut hash = Sha256::new();
            std::io::copy(&mut file, &mut hash)?;
            Ok(hash.finalize().into())
        }
    }

    // verus-boundary 8d0eebb760ff8f2e5b6e9dd1308bc68a4cf1462a6b8154296d2473eb759d2b91 Bind the existing paths to the verified local lookup and comparison.
    fn local_match(
        dest: &std::path::Path,
        stage: &std::path::Path,
        path: &str,
        trace: bool,
    ) -> Result<Option<bool>> {
        match_selected::<Value, _>(
            &LocalPaths {
                dest,
                stage,
                relative: std::path::Path::new(path),
            },
            trace,
        )
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_local_absence_links_and_bytes() -> Result<()> {
        use std::os::unix::fs::symlink;
        let temp = Scratch::new()?;
        let live = temp.0.join("live");
        let stage = temp.0.join("stage");
        let compare = |name| local_match(&live, &stage, name, false);
        let leaf = "lib/lean/A.olean";
        assert_eq!(compare(leaf)?, None);
        fs::create_dir(&live)?;
        assert_eq!(compare(leaf)?, None);
        assert_eq!(compare("").unwrap_err().to_string(), "missing local parent");
        assert_eq!(compare(".").unwrap_err().to_string(), "invalid local file");
        fs::create_dir_all(live.join("lib/lean"))?;
        assert_eq!(compare(leaf)?, None);
        assert_eq!(compare("lib/lean")?, Some(false));
        symlink("lib", live.join("linked"))?;
        assert!(compare("linked/lean/A.olean").is_err());
        symlink("missing", live.join("lib/lean/link"))?;
        assert_eq!(
            compare("lib/lean/link").unwrap_err().to_string(),
            "unsafe local compiler link"
        );
        fs::write(live.join(leaf), b"local")?;
        let err = compare(leaf).unwrap_err();
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::NotFound
        );
        fs::create_dir_all(stage.join("lib/lean"))?;
        for (bytes, expected) in [("x", false), ("other", false), ("local", true)] {
            fs::write(stage.join(leaf), bytes)?;
            assert_eq!(compare(leaf)?, Some(expected));
        }
        let alias = temp.0.join("alias");
        symlink(&live, &alias)?;
        assert!(local_match(&alias, &stage, leaf, false).is_err());
        assert_eq!(fs::read(live.join(leaf))?, b"local");
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_local_trace_contract() -> Result<()> {
        let temp = Scratch::new()?;
        let live = temp.0.join("local");
        let stage = temp.0.join("stage");
        let name = "A.trace";
        fs::create_dir(&live)?;
        fs::create_dir(&stage)?;
        let compare = || local_match(&live, &stage, name, true);
        fs::write(live.join(name), b"{")?;
        fs::write(stage.join(name), b"?")?;
        assert_eq!(compare()?, Some(false));
        let base = json!({"schemaVersion":1,"depHash":"id","outputs":[1,2],"log":"local"});
        fs::write(live.join(name), serde_json::to_vec(&base)?)?;
        assert!(
            compare()
                .unwrap_err()
                .downcast_ref::<serde_json::Error>()
                .is_some()
        );
        for (field, value, expected) in [
            ("schemaVersion", json!(2), false),
            ("depHash", json!("different"), false),
            ("outputs", json!([2, 1]), false),
            ("log", json!("new"), true),
        ] {
            let mut published = base.clone();
            published[field] = value;
            fs::write(stage.join(name), serde_json::to_vec(&published)?)?;
            assert_eq!(compare()?, Some(expected), "{field}");
        }
        for (value, expected) in [
            (json!({}), false),
            (json!({"depHash":7}), false),
            (json!({"depHash":"id"}), true),
        ] {
            let wire = serde_json::to_vec(&value)?;
            fs::write(live.join(name), &wire)?;
            fs::write(stage.join(name), &wire)?;
            assert_eq!(compare()?, Some(expected));
        }
        fs::write(stage.join(name), br#"{"depHash":"id","outputs":null}"#)?;
        assert_eq!(compare()?, Some(true));
        assert_eq!(local_match(&live, &stage, name, false)?, Some(false));
        Ok(())
    }

    struct OverlayFile<'a> {
        input: fs::File,
        out: fs::File,
        meta: fs::Metadata,
        dir: rustix::fd::OwnedFd,
        name: &'a std::ffi::OsStr,
        temp: String,
    }
    impl OverlayWrite<Value> for OverlayFile<'_> {
        // verus-boundary 66c0a575e8440538397cb8cd4180a745961446ea39b941d2136d7e49376dcc96 Use std::io::copy between the two opened files and return the byte count.
        fn copy(&mut self) -> Result<u64> {
            Ok(std::io::copy(&mut self.input, &mut self.out)?)
        }
        // verus-boundary 3efc9bd013adbff2965bf2580f3df6954cbdca8f6b7d045135038731b1418ca8 Apply the original metadata permissions to the new descriptor.
        fn set_permissions(&mut self) -> Result<()> {
            Ok(self.out.set_permissions(self.meta.permissions())?)
        }
        // verus-boundary ab6f4d29c529a8bc6526112acb4e1c144d3b6202c040f790e3083b6060def2b1 Transfer the access and modification times via native file metadata and FileTimes.
        fn set_times(&mut self) -> Result<()> {
            Ok(self.out.set_times(
                fs::FileTimes::new()
                    .set_accessed(self.meta.accessed()?)
                    .set_modified(self.meta.modified()?),
            )?)
        }
        // verus-boundary ea39138a212ab0abe94f476c0d5e77a024ade3cbd5aa281f3a89b655aae8f614 Rename the temporary file inside the open destination directory.
        fn rename(&mut self) -> Result<()> {
            Ok(rustix::fs::renameat(
                &self.dir,
                self.temp.as_str(),
                &self.dir,
                self.name,
            )?)
        }
        // verus-boundary 41f1baaed8bec1e7078f6b22c0d7df22657f8da696cc788ba8f69fa98d1fc0bb Attempt unlinkat for the temporary name without replacing the original error.
        fn cleanup(&mut self) {
            let _ =
                rustix::fs::unlinkat(&self.dir, self.temp.as_str(), rustix::fs::AtFlags::empty());
        }
    }
    impl<'a> OverlayDir<Value> for LocalPaths<'a> {
        type Metadata = fs::Metadata;
        type Pending = OverlayFile<'a>;
        // verus-boundary cabe7b33c21c8f453694a3e01dab0100500d2c6a840114ff605a7798e2d4c8f4 Call mkdirat for a single component with the original mode.
        fn create(dir: &Self::Dir, part: &Self::Part) -> std::result::Result<(), Self::OsError> {
            rustix::fs::mkdirat(dir, *part, rustix::fs::Mode::from_raw_mode(0o777))
        }
        // verus-boundary 2f3b56c61df5856a9d9279359a5eafffa3658ef809937afd55f75a3109d484d9 Expose the rustix EXIST error code for concurrent directory creation.
        fn exists(e: &Self::OsError) -> bool {
            *e == rustix::io::Errno::EXIST
        }
        // verus-boundary 406610f67ab29c97e5357b286f06e43a559304044fdc9615dd9c45dad644bd9f Repeat the original NOFOLLOW open after mkdirat using the same parent descriptor.
        fn reopen(
            dir: &Self::Dir,
            part: Self::Part,
        ) -> std::result::Result<Self::Dir, Self::OsError> {
            Self::open_child(dir, part)
        }
        // verus-boundary 51876bfd80b5e654922512cd432010f00f76aec91989c155ffdff5ad141cceaa Read one file metadata snapshot with its type and byte length.
        fn metadata(input: &Self::File) -> Result<(fs::Metadata, bool, u64)> {
            let meta = input.metadata()?;
            let regular = meta.is_file();
            let size = meta.len();
            Ok((meta, regular, size))
        }
        // verus-boundary 1b58603159b6de9b5f2e659d2e3ea609b319be9af52cdea4a29a8f77f73bd3ac Pass the destination descriptor's fstatvfs result to check_allocation.
        fn allocate(dir: &Self::Dir, size: u64) -> Result<()> {
            check_allocation(rustix::fs::fstatvfs(dir)?, size)
        }
        // verus-boundary c05c377ac609a766f0018ab00c9da8fb763111ecaa5bdc2eae519a1b63c1220a Create the original process-local temporary name with exclusive openat and retain its handles.
        fn begin(
            dir: Self::Dir,
            name: Self::Part,
            input: Self::File,
            meta: fs::Metadata,
        ) -> Result<Self::Pending> {
            use rustix::fs::{Mode, OFlags, openat};
            let temp = format!(".shared-compiler-{}", std::process::id());
            let out = fs::File::from(openat(
                &dir,
                temp.as_str(),
                OFlags::CREATE | OFlags::EXCL | OFlags::WRONLY | OFlags::CLOEXEC,
                Mode::from_raw_mode(0o600),
            )?);
            Ok(OverlayFile {
                input,
                out,
                meta,
                dir,
                name,
                temp,
            })
        }
    }

    // verus-boundary bb4fd2a9dabc2511d397c4103f532e271b3b2dcdd39cb06b21e743ad47210826 Bind the two native directory and relative path pairs to the verified overlay copy.
    fn copy_overlay(
        source_root: &std::path::Path,
        dest: &std::path::Path,
        source: &std::path::Path,
        target: &std::path::Path,
    ) -> Result<()> {
        copy_checked::<Value, _>(
            &LocalPaths {
                dest: source_root,
                stage: source_root,
                relative: source,
            },
            &LocalPaths {
                dest,
                stage: source_root,
                relative: target,
            },
        )
    }

    #[test]
    fn worker_archive_copy_overlay_paths_and_metadata() -> Result<()> {
        use std::os::unix::fs::{PermissionsExt, symlink};
        use std::path::Path;
        let scratch = Scratch::named(&env::temp_dir(), "overlay-copy")?;
        let src = scratch.0.join("input");
        let dst = scratch.0.join("output");
        fs::create_dir_all(src.join("lib"))?;
        fs::create_dir_all(&dst)?;
        let item = Path::new("lib/Ω.olean");
        let target = Path::new("extra/lib/Ω.olean");
        let copy = |p: &Path, t: &Path| copy_overlay(&src, &dst, p, t);
        assert!(copy(item, target).is_err());
        assert!(!dst.join("extra").exists());
        assert_eq!(
            copy(Path::new("lib"), target).unwrap_err().to_string(),
            "invalid ordinary compiler output"
        );
        assert!(!dst.join("extra").exists());
        fs::write(src.join(item), b"new bytes")?;
        fs::set_permissions(src.join(item), fs::Permissions::from_mode(0o640))?;
        let before = fs::metadata(src.join(item))?;
        copy(item, target)?;
        let after = fs::metadata(dst.join(target))?;
        assert_eq!(after.permissions().mode(), before.permissions().mode());
        assert_eq!(after.modified()?, before.modified()?);
        assert_eq!(after.accessed()?, before.accessed()?);
        assert_eq!(fs::read(dst.join(target))?, b"new bytes");
        let temp = dst
            .join("extra/lib")
            .join(format!(".shared-compiler-{}", std::process::id()));
        fs::write(&temp, b"other")?;
        fs::write(src.join(item), b"replacement")?;
        assert_eq!(
            copy(item, target)
                .unwrap_err()
                .downcast_ref::<rustix::io::Errno>(),
            Some(&rustix::io::Errno::EXIST)
        );
        assert_eq!(fs::read(&temp)?, b"other");
        assert_eq!(fs::read(dst.join(target))?, b"new bytes");
        fs::remove_file(&temp)?;
        copy(item, target)?;
        assert!(!temp.exists());
        assert_eq!(fs::read(dst.join(target))?, b"replacement");
        symlink(src.join(item), dst.join("linked"))?;
        assert_eq!(
            copy(item, Path::new("linked")).unwrap_err().to_string(),
            "unsafe shared compiler output"
        );
        assert_eq!(
            copy(item, Path::new("extra")).unwrap_err().to_string(),
            "unsafe shared compiler output"
        );
        symlink(src.join("lib"), dst.join("alias"))?;
        assert!(copy(item, Path::new("alias/new")).is_err());
        assert!(!src.join("lib/new").exists());
        symlink(src.join(item), src.join("linked"))?;
        assert!(copy(Path::new("linked"), target).is_err());
        assert_eq!(fs::read(dst.join(target))?, b"replacement");
        Ok(())
    }

    #[test]
    fn worker_archive_copy_overlay_cleanup_order() -> Result<()> {
        struct Writer {
            events: Vec<&'static str>,
            fail: usize,
            count: u64,
        }
        impl Writer {
            fn record(&mut self, s: &'static str) -> Result<()> {
                self.events.push(s);
                if self.events.len() == self.fail {
                    Err(s.into())
                } else {
                    Ok(())
                }
            }
        }
        impl OverlayWrite<Value> for Writer {
            fn copy(&mut self) -> Result<u64> {
                self.record("copy")?;
                Ok(self.count)
            }
            fn set_permissions(&mut self) -> Result<()> {
                self.record("mode")
            }
            fn set_times(&mut self) -> Result<()> {
                self.record("time")
            }
            fn rename(&mut self) -> Result<()> {
                self.record("rename")
            }
            fn cleanup(&mut self) {
                self.events.push("unlink");
            }
        }
        let order = ["copy", "mode", "time", "rename"];
        for fail in 0..=order.len() {
            let mut out = Writer {
                events: vec![],
                fail,
                count: 7,
            };
            let r = finish_overlay::<Value, _>(&mut out, 7);
            if fail == 0 {
                r?;
                assert_eq!(out.events, order);
            } else {
                assert_eq!(r.unwrap_err().to_string(), order[fail - 1]);
                let mut prefix = order[..fail].to_vec();
                prefix.push("unlink");
                assert_eq!(out.events, prefix);
            }
        }
        for count in [6, 8] {
            let mut out = Writer {
                events: vec![],
                fail: 0,
                count,
            };
            assert_eq!(
                finish_overlay::<Value, _>(&mut out, 7)
                    .unwrap_err()
                    .to_string(),
                "ordinary compiler output changed"
            );
            assert_eq!(out.events, ["copy", "unlink"]);
        }
        Ok(())
    }

    impl OverlayPaths for Value {
        type Paths = BTreeMap<PathBuf, PathBuf>;
        type Relative = std::path::Path;
        type Target = PathBuf;
        // verus-boundary 6fbcfbfc08b1bd3b53e6e72a92a15e57af4aaf004389acfb3c25d4e66aeb2c8e Use the existing serde_json field decoder for build and its original error.
        fn build_path(&self) -> Result<&str> {
            field(self, "build")
        }
        // verus-boundary 12c208375d83ef56066b3895267a6b19f5486f431846c877acedb90015f2bab8 Compare the supplied build roots using native Path component equality.
        fn same_path(a: &str, b: &str) -> bool {
            std::path::Path::new(a) == std::path::Path::new(b)
        }
        // verus-boundary b4a01d275421099b1211dbbed8e4f1dd35b1063f4f81458a5b885cfd9cad11a4 Borrow the original UTF-8 source as a native Path.
        fn as_path(path: &str) -> &std::path::Path {
            std::path::Path::new(path)
        }
        // verus-boundary 0aa891477cb66cf59f5a52cff73bea632503f642964139b722e278443bd4eda3 Forward Path::strip_prefix with its component-based comparison and exact StripPrefixError.
        fn strip<'a>(path: &'a str, primary: &str) -> Result<&'a std::path::Path> {
            Ok(std::path::Path::new(path).strip_prefix(primary)?)
        }
        // verus-boundary 545ad1adca659d37f787410bf5b8d46462e285a45bf0cbcb7b6a19cd2eabed9d Join the original overlay and chosen relative path using std::path semantics.
        fn join_path(overlay: &str, relative: &std::path::Path) -> PathBuf {
            std::path::Path::new(overlay).join(relative)
        }
        // verus-boundary 931a5a9a09955ac8ffd9d7ac553afc93f4350d4891657329135bb910419d51a7 Compare the joined PathBuf and the original path by native path components.
        fn same_target(target: &PathBuf, path: &str) -> bool {
            target == std::path::Path::new(path)
        }
        // verus-boundary 0928ac57a18397887a866a9af3bd17f248d1c767b1f29ffb2c2983c4532fdca3 Observe the previous entry from BTreeMap::insert after storing the original source path.
        fn replace(paths: &mut Self::Paths, target: PathBuf, path: &str) -> bool {
            paths
                .insert(target, std::path::Path::new(path).to_owned())
                .is_some()
        }
        // verus-boundary 8fbdc6e0dbb5a84656c4cccdc9086c061b51ab392d9be29d9b18b68e982fc36f Read the native ordered map's emptiness predicate.
        fn no_targets(paths: &Self::Paths) -> bool {
            paths.is_empty()
        }
        // verus-boundary d197500fdd8056af6fe135d6fb5112fbf8543da55893b234841da05931430b1c Query the native ordered map using the borrowed Path key.
        fn occupied(paths: &Self::Paths, path: &str) -> bool {
            paths.contains_key(std::path::Path::new(path))
        }
        // verus-boundary d14f4c9f33ab134cc98fc1639e5da5aa4fa209e220b9f583bfbf2f3e6207b026 Borrow the original manifest in BTreeMap key order for both shared-output passes.
        fn manifest_rows(rows: &Materialized<Self>) -> ManifestIter<'_, Self> {
            rows.iter()
        }
        // verus-boundary ab820ede9c9f22f94d15e156cc0054483925500ec284c22db280a8085c7d04b7 Expose the next borrowed name and member from the ordered manifest iterator.
        fn member<'a>(it: &mut ManifestIter<'a, Self>) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
    }

    #[test]
    fn worker_archive_overlay_paths_and_first_error() -> Result<()> {
        let mut rows = BTreeMap::new();
        let regular = json!({"build":"pkg","shared_builds":["shared","copy"]});
        for (module, paths, message) in [
            (json!({}), Value::Null, "invalid build"),
            (json!({"build":"."}), Value::Null, "missing shared builds"),
            (
                json!({"build":".","shared_builds":[null]}),
                json!([]),
                "invalid shared build",
            ),
            (
                json!({"build":"pkg","shared_builds":["pkg/./"]}),
                Value::Null,
                "shared compiler output overlaps ordinary build",
            ),
            (
                json!({"build":"pkg","shared_builds":["."]}),
                json!([null]),
                "shared compiler output overlaps ordinary build",
            ),
            (regular.clone(), Value::Null, "missing staged paths"),
            (regular.clone(), json!([null]), "invalid staged path"),
            (
                json!({"build":".","shared_builds":["shared"]}),
                json!(["/absolute"]),
                "overlapping shared compiler outputs",
            ),
        ] {
            assert_eq!(
                add_overlays(&mut rows, &module, &paths)
                    .unwrap_err()
                    .to_string(),
                message
            );
            assert!(rows.is_empty());
        }
        add_overlays(
            &mut rows,
            &json!({"build":".","shared_builds":[]}),
            &Value::Null,
        )?;
        let err = add_overlays(&mut rows, &regular, &json!(["pkg2/lib/A.olean"])).unwrap_err();
        assert!(err.downcast_ref::<std::path::StripPrefixError>().is_some());
        assert!(rows.is_empty());
        add_overlays(
            &mut rows,
            &regular,
            &json!(["pkg/lib/A.olean", "pkg/ir/A.c"]),
        )?;
        assert_eq!(rows.len(), 4);
        for prefix in ["shared", "copy"] {
            for name in ["lib/A.olean", "ir/A.c"] {
                assert_eq!(
                    rows[&PathBuf::from(prefix).join(name)],
                    PathBuf::from("pkg").join(name)
                );
            }
        }
        // A duplicate replaces the old value before the original error is returned.
        let root = json!({"build":".","shared_builds":["shared","late"]});
        let err = add_overlays(&mut rows, &root, &json!(["lib/A.olean", null])).unwrap_err();
        assert_eq!(err.to_string(), "overlapping shared compiler outputs");
        assert_eq!(
            rows[&PathBuf::from("shared/lib/A.olean")],
            PathBuf::from("lib/A.olean")
        );
        assert_eq!(rows.len(), 4);
        let err = add_overlays(&mut rows, &root, &json!(["other", null])).unwrap_err();
        assert_eq!(err.to_string(), "invalid staged path");
        assert_eq!(rows[&PathBuf::from("shared/other")], PathBuf::from("other"));
        assert!(!rows.contains_key(&PathBuf::from("late/other")));
        Ok(())
    }

    #[test]
    fn worker_archive_overlay_manifest_order() -> Result<()> {
        let mut manifest = BTreeMap::from([("Z".to_owned(), json!({}))]);
        let mut rows = BTreeMap::new();
        check_overlays(&rows, &manifest)?;
        rows.insert(PathBuf::from("shared/lib/A"), PathBuf::from("lib/A"));
        assert_eq!(
            check_overlays(&rows, &manifest).unwrap_err().to_string(),
            "missing compiler paths"
        );
        manifest.insert("A".to_owned(), json!({"paths":[false,"shared/lib/A"]}));
        assert_eq!(
            check_overlays(&rows, &manifest).unwrap_err().to_string(),
            "invalid compiler path"
        );
        manifest.insert("A".to_owned(), json!({"paths":["shared/./lib/A",false]}));
        assert_eq!(
            check_overlays(&rows, &manifest).unwrap_err().to_string(),
            "shared target is an ordinary compiler output"
        );
        manifest.insert("A".to_owned(), json!({"paths":["lib/A"]}));
        manifest.insert("Z".to_owned(), json!({"paths":[]}));
        check_overlays(&rows, &manifest)?;
        assert_eq!(rows.len(), 1);
        Ok(())
    }

    type OverlayPairs = std::collections::btree_map::IntoIter<PathBuf, PathBuf>;
    impl OverlayOutput for Value {
        type Copies = OverlayPairs;
        // verus-boundary 706f29cc212bc9ee11c90d46ae28cdc3466c46fb3d1d9f7409b70c43fa49f78d Create the original empty native shared path map.
        fn empty_paths() -> Self::Paths {
            BTreeMap::new()
        }
        // verus-boundary daa1f037956c2faf376582117da6fcfee6265796d09b9ec093846b161917a977 Consume the BTreeMap in native target path order, preserving each mapped source.
        fn sorted_pairs(paths: Self::Paths) -> OverlayPairs {
            paths.into_iter()
        }
        // verus-boundary 9268eb6a4068ca28f31a4f07a7fddd8467c7ce1cb642a136c73980c1499da595 Expose one target and source from the native BTreeMap iterator.
        fn next_pair(it: &mut OverlayPairs) -> Option<(PathBuf, PathBuf)> {
            it.next()
        }
        // verus-boundary 1504b77a5f3ca623efd90e151ccf605d9f57e92832c82734e80d97ddff125494 Clone an optional serde_json extra_builds value without conflating absent and null.
        fn extra_field(&self) -> Option<Value> {
            self.get("extra_builds").cloned()
        }
        // verus-boundary 1600c17ee298eee498da73b73b61b3222efcad826796752934348dce0962b0bf Construct the empty serde_json array for a missing extra_builds field.
        fn default_extra() -> Value {
            json!([])
        }
        // verus-boundary 47486e1a4ef216a57b5b572454ebdf1e934cde055fe1eda35efd923e291ecd86 Borrow the original manifest entry indexed by a name checked by selected_files.
        fn manifest_entry<'a>(manifest: &'a Materialized<Value>, name: &String) -> &'a Value {
            &manifest[name]
        }
        // verus-boundary d3834fd5277b5816be1dcee5b55a315588f3f39eee8af18c31fe96ed6fcccf8e Move the module's missing names into the native sorted installation set.
        fn include(names: &mut MemberNames, more: MemberNames) {
            names.extend(more);
        }
        // verus-boundary 26c3aabb567550a1ef8ffadcfab1b5bc639bbec4ed5a581e77fd32b911787033 Insert the selected name and its extra_builds into the native receipt map.
        fn record(restored: &mut Materialized<Value>, name: &String, extra: Value) {
            restored.insert(name.clone(), extra);
        }
        // verus-boundary 419ec6b75d1cbc7a2d6ad66c78fbbad979b445e208f17aa6961749e67ade3827 Serialize the computed restored map and conflicts set into the original JSON result.
        fn updated(mut self, restored: Materialized<Value>, conflicts: MemberNames) -> Value {
            self["restored"] = json!(restored);
            self["conflicts"] = json!(conflicts);
            self
        }
    }

    impl<'a> Selection<'a> for Value {
        type Cursor = serde_json::map::Iter<'a>;
        // verus-boundary ec67440b9707e6f8a012b90d8d3fbd6de2657f8fb9f3cc74ee428d15204c8d55 Borrow the serde_json object iterator if the selected entry is an object.
        fn selected_entries(&'a self) -> Option<Self::Cursor> {
            self.as_object().map(|rows| rows.iter())
        }
        // verus-boundary 244a92b3b6948aa9ada2160017bc401569670b4aebc841bd81a6325bb3b314db Read one borrowed name and path list in serde_json iteration order.
        fn next_selected(it: &mut Self::Cursor) -> Option<(&'a String, &'a Value)> {
            it.next()
        }
    }

    struct LocalInstall;
    impl InstallIo<Value> for LocalInstall {
        type Dir = std::path::Path;
        // verus-boundary 2f0974ff988d212e6e8a1926f7814fae27f9a4ebff144b14e0a75e70a10eb77a Forward the exact staged path and trace comparison flag to local_match.
        fn compare(
            &mut self,
            dest: &Self::Dir,
            stage: &Self::Dir,
            path: &str,
            trace: bool,
        ) -> Result<Option<bool>> {
            local_match(dest, stage, path, trace)
        }
        // verus-boundary 042c54f78bcd13a07d1a1761f604964e8cb2010d8348f9a31ac9b4b6726599b8 Invoke the existing source checkout verifier and forward its error.
        fn checkout(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }
        // verus-boundary f7322c1f2dac49217f764506e32de124adfa1d3a4e0012bba7382f85777cb186 Call the original scoped installer with the selected missing files and box its I/O error.
        fn install(
            &mut self,
            dest: &Self::Dir,
            stage: &Self::Dir,
            paths: &MemberNames,
        ) -> Result<()> {
            crate::scoped_install::install(dest, stage, paths)?;
            Ok(())
        }
        // verus-boundary 2a847a61d58a54a16ce39477926c734fbaa4eb2a8422fd3c68fe762808d912c7 Call the original shared output copier with the supplied directories and pair.
        fn copy(
            &mut self,
            from: &Self::Dir,
            dest: &Self::Dir,
            source: &PathBuf,
            target: &PathBuf,
        ) -> Result<()> {
            copy_overlay(from, dest, source, target)
        }
    }

    // verus-boundary 99ec9fc006dd6dc9f27b86ac4476792f50e5d54e92436c5734d6177bdc1f0e3e Bind the snapshot and destination directories to the verified share_files pass.
    pub(crate) fn share_snapshot(
        root: &std::path::Path,
        files: &std::path::Path,
        modules: &Value,
        manifest: &BTreeMap<String, Value>,
    ) -> Result<()> {
        share_files(&mut LocalInstall, root, files, modules, manifest)
    }

    impl Inspection<Value> for LocalInstall {
        type Checks = BackendChecks;
        type Stage = PathBuf;
        // verus-boundary 87a91f2c4edb3a330647fb7e7d6cae59f228136cf9a3dc22b1b43cf4760f3013 Construct the original empty native map and plugin vector.
        fn new_checks() -> BackendChecks {
            BackendChecks::default()
        }
        // verus-boundary 7da84d1cb85c45e1a4dbfb8bdf6379870edc436e627ae08d94958133df8ca34f Borrow the Path view of the allocated stage directory.
        fn root(stage: &PathBuf) -> &std::path::Path {
            stage.as_path()
        }
        // verus-boundary 0f1312bde026ad53bb2ee756f2be58e9900c7cb8f28614f8ae7c10d056a97f8d Fetch the worker snapshot via checked_modules for the supplied DAG.
        fn modules(&mut self, dag: &Value) -> Result<Value> {
            crate::compiler_workers::runtime::checked_modules(dag)
        }
        // verus-boundary e46533e6bd73f6b7892dd269634671c705214580525549079d5d0454ee0553e6 Join the native selected path and forward stage_selected with its verification flag.
        fn extract(
            &mut self,
            copy: &Self::Dir,
            work: &Self::Dir,
            result: &Value,
            verify: bool,
        ) -> Result<PathBuf> {
            let root = work.join("selected");
            stage_selected(copy, &root, result, verify)?;
            Ok(root)
        }
        // verus-boundary 88f9a4608910845082f277cc1c552de63343cec138a96bd70dfcef87b5b47685 Bind the accumulated backend checks to the original scratch directory and Lake reader.
        fn verify(&mut self, work: &Self::Dir, checks: BackendChecks) -> Result<()> {
            checks.verify(work)
        }
        // verus-boundary 9728762cc65dc3f1534d0c5845db9fa3de09b246bdad44ea4559b6ed4624afb0 Invoke the original atomic rename with NOREPLACE and preserve its OS error.
        fn rename(&mut self, root: &Self::Dir, dest: &Self::Dir) -> Result<()> {
            use rustix::fs::{CWD, RenameFlags, renameat_with};
            Ok(renameat_with(CWD, root, CWD, dest, RenameFlags::NOREPLACE)?)
        }
    }

    #[cfg(test)]
    mod install_fixture {
        use super::*;

        #[derive(Default)]
        pub(super) struct InstallLog {
            pub(super) calls: Vec<String>,
            pub(super) fail_at: Option<usize>,
        }
        impl InstallLog {
            fn record(&mut self, event: String) -> Result<()> {
                self.calls.push(event);
                if self.fail_at == Some(self.calls.len()) {
                    return Err(format!("stopped at {}", self.calls.last().unwrap()).into());
                }
                Ok(())
            }
            pub(super) fn run(
                &mut self,
                result: Value,
                manifest: &Materialized<Value>,
                modules: &Value,
            ) -> Result<Value> {
                install_files(self, "live", "stage", result, manifest, modules, "source")
            }
        }
        impl ReportStage<Value> for InstallLog {
            fn stage_reports(
                &mut self,
                copy: &str,
                root: &str,
                selection: &Value,
                verify: bool,
            ) -> Result<()> {
                assert_eq!((copy, root, verify), ("copy", "reports", true));
                self.record(format!("reports {selection}"))
            }
        }
        impl InstallIo<Value> for InstallLog {
            type Dir = str;
            fn compare(
                &mut self,
                dest: &str,
                stage: &str,
                path: &str,
                trace: bool,
            ) -> Result<Option<bool>> {
                assert_eq!((dest, stage), ("live", "stage"));
                self.record(format!("read {path} {trace}"))?;
                Ok(match path {
                    "conflict" => Some(false),
                    "present" => Some(true),
                    _ => None,
                })
            }
            fn checkout(&mut self, source: &str) -> Result<()> {
                self.record(format!("checkout {source}"))
            }
            fn install(&mut self, dest: &str, stage: &str, paths: &MemberNames) -> Result<()> {
                assert_eq!((dest, stage), ("live", "stage"));
                self.record(format!("install {}", serde_json::to_string(paths)?))
            }
            fn copy(
                &mut self,
                from: &str,
                dest: &str,
                source: &PathBuf,
                target: &PathBuf,
            ) -> Result<()> {
                self.record(format!(
                    "copy {from} {dest} {} {}",
                    source.display(),
                    target.display()
                ))
            }
        }

        #[derive(Default)]
        pub(super) struct BackendLog(Vec<String>);
        impl BackendIo<Value> for BackendLog {
            type Root = str;
            fn strip<'a>(text: &'a str, tail: &str) -> Option<&'a str> {
                text.strip_suffix(tail)
            }
            fn read_sidecar(&mut self, root: &str, path: &str) -> Result<Vec<u8>> {
                assert_eq!(root, "stage");
                assert_eq!(
                    path,
                    format!(
                        "{}.hash",
                        ["lib/lean/A.olean", "lib/lean/A.ilean", "ir/A.c"][self.0.len()]
                    )
                );
                Ok(b"0123456789abcdef".to_vec())
            }
            fn record_hash(&mut self, root: &str, path: &str, digest: &str) {
                assert_eq!((root, digest), ("stage", "0123456789abcdef"));
                self.0.push(path.into());
            }
            fn read_trace(&mut self, root: &str, path: &str) -> Result<Value> {
                assert_eq!((root, path), ("stage", "lib/lean/A.trace"));
                Ok(
                    json!({"outputs":{"o":["0123456789abcdef.olean"],"i":"0123456789abcdef.ilean","c":"0123456789abcdef.c"}}),
                )
            }
            fn record_plugin(&mut self, _: &str, _: &str) {
                panic!("unexpected plugin")
            }
        }
        impl Inspection<Value> for InstallLog {
            type Checks = BackendLog;
            type Stage = String;
            fn new_checks() -> BackendLog {
                BackendLog::default()
            }
            fn root(stage: &String) -> &str {
                stage
            }
            fn modules(&mut self, dag: &Value) -> Result<Value> {
                self.record("snapshot".into())?;
                let snapshot = if self.calls.len() == 1 { "first" } else { "second" };
                Ok(dag[snapshot].clone())
            }
            fn extract(
                &mut self,
                copy: &str,
                work: &str,
                result: &Value,
                verify: bool,
            ) -> Result<String> {
                assert_eq!((copy, work, verify), ("copy", "work", true));
                assert_eq!(result["skipped"], json!(["B"]));
                assert_eq!(
                    result["selected"]
                        .as_object()
                        .unwrap()
                        .keys()
                        .collect::<Vec<_>>(),
                    ["A"]
                );
                self.record("stage A".into())?;
                Ok("stage".into())
            }
            fn verify(&mut self, work: &str, checks: BackendLog) -> Result<()> {
                assert_eq!(work, "work");
                assert_eq!(checks.0, ["lib/lean/A.olean", "lib/lean/A.ilean", "ir/A.c"]);
                self.record("Lake".into())
            }
            fn rename(&mut self, root: &str, dest: &str) -> Result<()> {
                assert_eq!((root, dest), ("stage", "live"));
                self.record("rename".into())
            }
        }
    }

    #[cfg(test)]
    impl ArchiveCase {
        fn staged() -> Self {
            let mut case = Self::new();
            case.candidates = true;
            case.manifest.get_mut("A").unwrap()["paths"] = json!([
                "lib/lean/A.trace",
                "lib/lean/A.olean",
                "lib/lean/A.olean.hash",
                "lib/lean/A.ilean",
                "lib/lean/A.ilean.hash",
                "ir/A.c",
                "ir/A.c.hash"
            ]);
            case.traces.insert(
                b"lib/lean/A.trace".to_vec(),
                TraceOutputs {
                    multi: false,
                    ir: false,
                    signature: false,
                    bitcode: false,
                },
            );
            case.dag["first"] = case.modules.clone();
            case.dag["second"] = case.modules.clone();
            case.dag["second"]["A"]["conditional_backends"] = json!(true);
            case.dag["second"]["A"]["shared_builds"] = json!([]);
            case
        }
        fn inspect(
            &self,
            io: &mut install_fixture::InstallLog,
            dest: Option<&str>,
            restore: bool,
        ) -> Result<Value> {
            let verify = inspect_verification::<Value>(dest.is_some(), Some(self.verify))?;
            selected_files(
                io,
                &ArchiveQuery {
                    candidates: self.candidates,
                    verify,
                    seeds: &self.seeds,
                    traces: &self.traces,
                    manifest: &self.manifest,
                    owners: &self.owners,
                    fallbacks: &self.fallbacks,
                    owner: "z",
                    host: env::consts::DLL_EXTENSION,
                },
                &self.dag,
                &self.names,
                "digest",
                "source",
                "copy",
                "work",
                dest,
                restore,
            )
        }
    }

    #[test]
    fn worker_archive_inspection_request_and_snapshot() -> Result<()> {
        use install_fixture::InstallLog;
        assert_eq!(
            inspect_verification::<Value>(true, None)
                .unwrap_err()
                .to_string(),
            "missing stage request"
        );
        assert!(!inspect_verification::<Value>(false, None)?);
        let mut c = ArchiveCase::staged();
        let mut io = InstallLog::default();
        let all = c.inspect(&mut io, None, false)?;
        assert_eq!(all["selected"].as_object().unwrap().len(), 2);
        assert_eq!(io.calls, ["snapshot", "checkout source"]);
        io.calls.clear();
        c.verify = true;
        let checked = c.inspect(&mut io, None, false)?;
        assert_eq!(checked["skipped"], json!(["B"]));
        assert_eq!(io.calls, ["snapshot", "checkout source"]);
        io.calls.clear();
        c.verify = false;
        c.candidates = false;
        assert_eq!(
            c.inspect(&mut io, Some("live"), true)
                .unwrap_err()
                .to_string(),
            "invalid compiler outputs for B"
        );
        assert_eq!(io.calls, ["snapshot"]);
        io.calls.clear();
        c.candidates = true;
        c.manifest.remove("A");
        assert_eq!(
            c.inspect(&mut io, Some("live"), true)
                .unwrap_err()
                .to_string(),
            "requested member missing from archive"
        );
        assert_eq!(io.calls, ["snapshot"]);
        Ok(())
    }

    #[test]
    fn worker_archive_inspection_checkout_and_first_error() -> Result<()> {
        use install_fixture::InstallLog;
        let c = ArchiveCase::staged();
        for restore in [false, true] {
            let mut io = InstallLog::default();
            let result = c.inspect(&mut io, Some("live"), restore)?;
            assert_eq!(result["skipped"], json!(["B"]));
            let mut expected = vec!["snapshot", "stage A", "snapshot", "Lake"];
            if restore {
                assert_eq!(result["restored"], json!({"A":[]}));
                expected.extend([
                    "read ir/A.c false",
                    "read ir/A.c.hash false",
                    "read lib/lean/A.ilean false",
                    "read lib/lean/A.ilean.hash false",
                    "read lib/lean/A.olean false",
                    "read lib/lean/A.olean.hash false",
                    "read lib/lean/A.trace true",
                    "checkout source",
                    r#"install ["ir/A.c","ir/A.c.hash","lib/lean/A.ilean","lib/lean/A.ilean.hash","lib/lean/A.olean","lib/lean/A.olean.hash","lib/lean/A.trace"]"#,
                ]);
            } else {
                assert!(result.get("restored").is_none());
                expected.extend(["checkout source", "rename"]);
            }
            assert_eq!(io.calls, expected);
            for n in 1..=expected.len() {
                let mut io = InstallLog {
                    fail_at: Some(n),
                    ..InstallLog::default()
                };
                let err = c.inspect(&mut io, Some("live"), restore).unwrap_err();
                assert_eq!(err.to_string(), format!("stopped at {}", expected[n - 1]));
                assert_eq!(io.calls, &expected[..n]);
            }
        }
        Ok(())
    }

    #[test]
    fn worker_archive_install_local_selection() -> Result<()> {
        use install_fixture::InstallLog;
        let mut io = InstallLog::default();
        let modules = json!({
            "A":{"build":".","shared_builds":["z","a"]},
            "B":{},
            "C":{"build":".","shared_builds":[],"conditional_backends":true},
            "D":{"build":".","shared_builds":[],"plugin_input":true},
            "E":{"build":".","shared_builds":[],"plugin_input":"true","conditional_backends":1},
        });
        let manifest = BTreeMap::from([
            (
                "A".to_string(),
                json!({"paths":["x.trace","present"],"extra_builds":["more"]}),
            ),
            ("B".to_string(), json!({"paths":["conflict","other"]})),
            ("C".to_string(), json!({"paths":[".trace","短"]})),
            (
                "D".to_string(),
                json!({"paths":["路径.trace","αtrace"],"extra_builds":null}),
            ),
            (
                "E".to_string(),
                json!({"paths":["ordinary.trace"],"extra_builds":[]}),
            ),
        ]);
        let result = json!({"selected":{
        "A":["x.trace","present"],"B":["conflict","other"],
        "C":[".trace","短"],"D":["路径.trace","αtrace"],"E":["ordinary.trace"]},
        "skipped":["unrelated"],"restored":1,"conflicts":2});
        let after = io.run(result.clone(), &manifest, &modules)?;
        assert_eq!(after["selected"], result["selected"]);
        assert_eq!(after["skipped"], result["skipped"]);
        assert_eq!(
            after["restored"],
            json!({"A":["more"],"C":[],"D":null,"E":[]})
        );
        assert_eq!(after["conflicts"], json!(["B"]));
        assert_eq!(
            io.calls,
            [
                "read x.trace true",
                "read present false",
                "read conflict false",
                "read other false",
                "read .trace true",
                "read 短 false",
                "read 路径.trace true",
                "read αtrace false",
                "read ordinary.trace false",
                "checkout source",
                r#"install [".trace","ordinary.trace","x.trace","αtrace","短","路径.trace"]"#,
                "copy live live present a/present",
                "copy live live x.trace a/x.trace",
                "copy live live present z/present",
                "copy live live x.trace z/x.trace",
            ]
        );
        Ok(())
    }

    #[test]
    fn worker_archive_install_first_error() -> Result<()> {
        use install_fixture::InstallLog;
        let modules = json!({"A":{"build":".","shared_builds":["z","a"]},"B":{}});
        let mut manifest = BTreeMap::from([
            ("A".to_string(), json!({"paths":["x"]})),
            ("B".to_string(), json!({"paths":["conflict","other"]})),
        ]);
        let result = json!({"selected":{"A":["x"],"B":["conflict","other"]}});
        let expected = [
            "read x false",
            "read conflict false",
            "read other false",
            "checkout source",
            r#"install ["x"]"#,
            "copy live live x a/x",
            "copy live live x z/x",
        ];
        for n in 1..=expected.len() {
            let mut io = InstallLog {
                fail_at: Some(n),
                ..Default::default()
            };
            let err = io.run(result.clone(), &manifest, &modules).unwrap_err();
            assert_eq!(err.to_string(), format!("stopped at {}", expected[n - 1]));
            assert_eq!(io.calls, &expected[..n]);
        }
        manifest.get_mut("B").unwrap()["paths"] = json!(["a/x"]);
        let mut io = InstallLog::default();
        let err = io.run(result, &manifest, &modules).unwrap_err();
        assert_eq!(
            err.to_string(),
            "shared target is an ordinary compiler output"
        );
        assert_eq!(io.calls, &expected[..3]);
        for (selection, reason, reads) in [
            (Value::Null, "missing staged selection", 0),
            (json!({"A":false}), "missing staged paths", 0),
            (json!({"A":["x",false]}), "invalid staged path", 1),
            (
                json!({"A":["x","x"]}),
                "overlapping shared compiler outputs",
                2,
            ),
        ] {
            let mut io = InstallLog::default();
            let err = io
                .run(json!({"selected":selection}), &manifest, &modules)
                .unwrap_err();
            assert_eq!(err.to_string(), reason);
            assert_eq!(io.calls, vec!["read x false"; reads]);
        }
        let mut io = InstallLog::default();
        let row = io.run(json!({"selected":{}}), &manifest, &modules)?;
        assert_eq!(row, json!({"selected":{},"restored":{},"conflicts":[]}));
        assert_eq!(io.calls, ["checkout source", "install []"]);
        Ok(())
    }

    #[test]
    fn worker_archive_shared_snapshot_copies() -> Result<()> {
        use install_fixture::InstallLog;
        let modules = json!({"A":{"build":"app","shared_builds":["z","a"]},"B":{"build":".","shared_builds":[]}});
        let mut manifest = BTreeMap::from([
            ("A".to_string(), json!({"paths":["app/z","app/b"]})),
            ("B".to_string(), json!({"paths":["keep"]})),
        ]);
        let expected = [
            "copy snapshot root app/b a/b",
            "copy snapshot root app/z a/z",
            "copy snapshot root app/b z/b",
            "copy snapshot root app/z z/z",
        ];
        let mut io = InstallLog::default();
        share_files(&mut io, "root", "snapshot", &modules, &manifest)?;
        assert_eq!(io.calls, expected);
        for n in 1..=expected.len() {
            let mut io = InstallLog {
                fail_at: Some(n),
                ..Default::default()
            };
            let err = share_files(&mut io, "root", "snapshot", &modules, &manifest).unwrap_err();
            assert_eq!(err.to_string(), format!("stopped at {}", expected[n - 1]));
            assert_eq!(io.calls, &expected[..n]);
        }
        let mut io = InstallLog::default();
        manifest.get_mut("B").unwrap()["paths"] = json!(["a/b"]);
        let err = share_files(&mut io, "root", "snapshot", &modules, &manifest).unwrap_err();
        assert_eq!(
            err.to_string(),
            "shared target is an ordinary compiler output"
        );
        assert!(io.calls.is_empty());
        let err = share_files(
            &mut io,
            "root",
            "snapshot",
            &json!({"A":modules["A"]}),
            &manifest,
        )
        .unwrap_err();
        assert_eq!(err.to_string(), "invalid build");
        assert!(io.calls.is_empty());
        Ok(())
    }

    struct Inventory;
    impl InventoryIo<Value> for Inventory {
        type Arg = OsString;
        type Plan = ArchivePlan;
        type Request = RestoreRequest;
        // verus-boundary 3768243d6f2e0e0105f0368dade03d0da25ad95a3ef3b2ee531918724fe21314 Pass native plan and receipt paths to the original archive_plan reader.
        fn plan(&mut self, path: &OsString, receipts: &OsString) -> Result<ArchivePlan> {
            archive_plan(path, receipts)
        }
        // verus-boundary 5f50290bb2213a351251b42c32e6113786fc62df634f2cf7c3eef2f9acd8ef4e Read and deserialize one RestoreRequest, preserving filesystem and JSON errors.
        fn request(&mut self, file: &OsString) -> Result<RestoreRequest> {
            Ok(serde_json::from_slice(&fs::read(file)?)?)
        }
        // verus-boundary e9d98043dcd44d452056e0d758b9a7d4253b97d892611efe0321d3a1d1d99e1f Expose the optional UTF-8 view of the native owner argument.
        fn owner(arg: &OsString) -> Option<&str> {
            arg.to_str()
        }
        // verus-boundary 55d5045ec697e6c32da03fca93bcfa0ea10ff24969efb00807ea67875b4f4f45 Borrow the archive argument as a Path and forward the verified route to read_archive.
        fn inspect(
            &mut self,
            plan: &ArchivePlan,
            owner: &str,
            archive: &OsString,
            request: Option<RestoreRequest>,
            destination: Option<(&OsString, bool)>,
        ) -> Result<Value> {
            read_archive(
                plan,
                owner,
                std::path::Path::new(archive),
                request,
                destination,
            )
        }
    }

    // verus-boundary 681b6530f3b128986ad82e60721be77b8eda6228e1a0c028357ccf99b132f1bb Bind the native command arguments to the verified inventory sequence.
    fn inventory_archive(
        args: &[OsString],
        request: Option<&OsString>,
        destination: Option<(&OsString, bool)>,
    ) -> Result<Value> {
        inspect_inventory(&mut Inventory, args, request, destination)
    }

    #[cfg(test)]
    mod inventory_fixture {
        use super::*;
        #[derive(Default)]
        struct Log(Vec<&'static str>);
        impl InventoryIo<Value> for Log {
            type Arg = OsString;
            type Plan = ();
            type Request = String;
            fn plan(&mut self, path: &OsString, receipts: &OsString) -> Result<()> {
                self.0.push("plan");
                assert_eq!(receipts, "receipts");
                if path == "bad" {
                    return Err("plan error".into());
                }
                assert_eq!(path, "ready");
                Ok(())
            }
            fn request(&mut self, file: &OsString) -> Result<String> {
                self.0.push("request");
                if file == "bad" {
                    return Err("request error".into());
                }
                assert_eq!(file, "request");
                Ok("decoded".into())
            }
            fn owner(arg: &OsString) -> Option<&str> {
                arg.to_str()
            }
            fn inspect(
                &mut self,
                _: &(),
                owner: &str,
                archive: &OsString,
                request: Option<String>,
                destination: Option<(&OsString, bool)>,
            ) -> Result<Value> {
                self.0.push("read");
                if archive == "bad" {
                    return Err("read error".into());
                }
                assert_eq!(archive, "archive");
                if let Some((target, _)) = destination {
                    assert_eq!(target, "target")
                }
                Ok(json!([
                    owner,
                    request,
                    destination.map(|(_, restore)| restore)
                ]))
            }
        }
        pub(super) fn replay() -> Result<()> {
            use std::os::unix::ffi::OsStringExt;
            let bad = OsString::from("bad");
            let mut args = [
                bad.clone(),
                "receipts".into(),
                OsString::from_vec(vec![0xff]),
                "archive".into(),
                "extra".into(),
            ];
            let mut io = Log::default();
            for n in [0, 1, 2, 3, 5] {
                assert_eq!(
                    inspect_inventory(&mut io, &args[..n], Some(&bad), None)
                        .unwrap_err()
                        .to_string(),
                    "usage: compiler-archive-inventory PLAN RECEIPTS OWNER ARCHIVE"
                );
            }
            assert!(io.0.is_empty());
            let args = &mut args[..4];
            let mut fail =
                |args: &[OsString], file: Option<&OsString>, msg: &str, events: &[&str]| {
                    assert_eq!(
                        inspect_inventory(&mut io, args, file, None)
                            .unwrap_err()
                            .to_string(),
                        msg
                    );
                    assert_eq!(io.0, events);
                    io.0.clear();
                };
            fail(args, Some(&bad), "plan error", &["plan"]);
            args[0] = "ready".into();
            fail(args, Some(&bad), "request error", &["plan", "request"]);
            fail(args, None, "invalid owner", &["plan"]);
            args[2] = "Ω".into();
            args[3] = bad.clone();
            fail(args, None, "read error", &["plan", "read"]);
            args[3] = "archive".into();
            assert_eq!(
                inspect_inventory(&mut io, args, None, None)?,
                json!(["Ω", null, null])
            );
            assert_eq!(io.0, ["plan", "read"]);
            let target = OsString::from("target");
            for dest in [None, Some((&target, false)), Some((&target, true))] {
                io.0.clear();
                assert_eq!(
                    inspect_inventory(&mut io, args, Some(&"request".into()), dest)?,
                    json!(["Ω", "decoded", dest.map(|(_, b)| b)])
                );
                assert_eq!(io.0, ["plan", "request", "read"]);
            }
            Ok(())
        }
    }

    #[test]
    fn worker_archive_inventory_route_and_first_error() -> Result<()> {
        inventory_fixture::replay()
    }

    // verus-boundary 6fdbf24531fdee4e36c9ba98a60f264f1b1139c877f54940988c17bcbad2be4b Forward ordinary requests to the original archive inspector with no report extraction.
    fn read_archive(
        resolved: &ArchivePlan,
        key: &str,
        archive: &std::path::Path,
        request: Option<RestoreRequest>,
        destination: Option<(&OsString, bool)>,
    ) -> Result<Value> {
        inspect_archive(resolved, key, archive, request, destination, None)
    }

    impl ManifestValue for Value {
        // verus-boundary 8d105992168a0fe485b068a480c3610654b3f7ed2b6f827d1fb8606b7e241432 Read the serde_json value's object tag.
        fn is_map(&self) -> bool {
            self.is_object()
        }
        // verus-boundary 5660fb57d8a3dccd68bb04f56fc56db5fbba02780fb728d0c5cabf5c83b8be57 Compare the exact serde_json object formed from group and origins using structural equality.
        fn assembly_is(&self, group: &str, origins: &Self) -> bool {
            *self == json!({"group":group,"origins":origins})
        }
        // verus-boundary de8c8ae60b302046cd9ee75200780e20340ea9fe7d5573c5cf0a50bf3c2bb6df Insert the borrowed, byte-exact path into the native BTreeSet and return its insertion flag.
        fn mark<'a>(paths: &mut ArchiveFiles<'a>, key: &'a [u8]) -> bool {
            paths.insert(key)
        }
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_manifest_identity_and_provenance() -> Result<()> {
        let mut row = json!({"members":["B","A"]});
        let mut mf = BTreeMap::from([
            ("A".to_string(), json!({"build":".","paths":["ir/A.c"]})),
            ("B".into(), json!({"build":".","paths":["ir/B.c"]})),
        ]);
        let check = |row: &Value, m: &Materialized<Value>| {
            manifest_files(row, m, false, env::consts::DLL_EXTENSION)
                .map(|s| s.len())
                .map_err(|e| e.to_string())
        };
        assert_eq!(check(&row, &mf), Ok(2));
        for (members, error) in [
            (Value::Null, "missing compiler members"),
            (json!([]), "wrong compiler archive members"),
            (json!(["A", "A", 2]), "invalid member"),
            (json!(["A", "A", "B"]), "wrong compiler archive members"),
            (json!(["A"]), "wrong compiler archive members"),
            (json!(["B", "C"]), "wrong compiler archive members"),
        ] {
            assert_eq!(
                check(&json!({"members":members,"origins":null}), &mf).unwrap_err(),
                error
            );
        }
        row["origins"] = json!([]);
        assert_eq!(check(&row, &mf).unwrap_err(), "invalid group");
        row["group"] = json!("g");
        mf.get_mut("A").unwrap()["compiler_assembly"] = row.clone();
        assert_eq!(
            check(&row, &mf).unwrap_err(),
            "wrong compiler archive provenance"
        );
        row["origins"] = json!({"A":1});
        let assembly = json!({"group":"g","origins":{"A":1}});
        mf.get_mut("B").unwrap()["compiler_assembly"] = assembly.clone();
        assert_eq!(
            check(&row, &mf).unwrap_err(),
            "wrong compiler archive provenance"
        );
        mf.get_mut("A").unwrap()["compiler_assembly"] = assembly;
        mf.get_mut("B").unwrap()["compiler_assembly"] = Value::Null;
        assert_eq!(check(&row, &mf), Ok(2));
        mf.get_mut("A").unwrap()["compiler_assembly"]["other"] = json!(0);
        assert_eq!(
            check(&row, &mf).unwrap_err(),
            "wrong compiler archive provenance"
        );
        Ok(())
    }
    #[cfg(test)]
    #[test]
    fn worker_archive_manifest_file_ownership() -> Result<()> {
        for (name, entry, error) in [
            ("A..B", json!({}), "invalid compiler module name"),
            ("Ω", json!({}), "invalid compiler module name"),
            (
                "A-B._2",
                json!({"paths":[]}),
                "empty compiler file inventory",
            ),
            ("A", json!({"paths":[1]}), "invalid build"),
            (
                "A",
                json!({"build":".","paths":[1]}),
                "invalid compiler path",
            ),
            (
                "A",
                json!({"build":".","paths":["ir/B.c",1]}),
                "unsafe or repeated compiler file",
            ),
            (
                "A",
                json!({"build":".","paths":["ir/A.c","ir/A.c"]}),
                "unsafe or repeated compiler file",
            ),
            (
                "A",
                json!({"build":".","paths":["ir/A.c"],"report":true}),
                "unexpected report in compiler shard",
            ),
        ] {
            let mf = BTreeMap::from([(name.to_string(), entry)]);
            assert_eq!(
                manifest_files(
                    &json!({"members":[name]}),
                    &mf,
                    false,
                    env::consts::DLL_EXTENSION
                )
                .unwrap_err()
                .to_string(),
                error
            );
        }
        let mf = BTreeMap::from([("-a._2".into(), json!({"build":".","paths":["ir/-a/_2.c"]}))]);
        let valid = manifest_files(
            &json!({"members":["-a._2"]}),
            &mf,
            true,
            env::consts::DLL_EXTENSION,
        )?;
        assert_eq!(valid, BTreeSet::from([b"ir/-a/_2.c".as_slice()]));
        Ok(())
    }

    impl<'a, R: std::io::Read> InventoryStream<Value> for tar::Entries<'a, R> {
        type Entry = tar::Entry<'a, R>;
        type Limited = std::io::Take<Self::Entry>;
        type Traces = BTreeMap<Vec<u8>, TraceOutputs>;
        // verus-boundary 154ebcdd348b01b947de2bef8525f84f9b8bcd26dad235eb63890a82f4486afc Advance the tar iterator once and box its I/O error.
        fn next_item(&mut self) -> Option<Result<Self::Entry>> {
            self.next().map(|r| r.map_err(Into::into))
        }
        // verus-boundary 14deea7ce9c813704afcf21ed1bb1b93e81af872c9ebe2aedadb6e76091885c9 Read the tar entry type's native regular-file flag.
        fn regular(e: &Self::Entry) -> bool {
            e.header().entry_type().is_file()
        }
        // verus-boundary 8faf13ee8cac6102962f2aa54b158962bad842b3e80c25703ac497344990282b Compare the raw tar path bytes against the supplied byte string.
        fn named(e: &Self::Entry, name: &[u8]) -> bool {
            e.path_bytes().as_ref() == name
        }
        // verus-boundary cce12f2ff176d921468409a47335c7ccc02cc98b339572b53d36b7bd375b4edc Apply the byte slice suffix operation to the current tar path without decoding text.
        fn ends(e: &Self::Limited, suffix: &[u8]) -> bool {
            e.get_ref().path_bytes().ends_with(suffix)
        }
        // verus-boundary dd3bd1678a01e027e19b5fba07f34e5d629a7ef58cfa4b27f24611f7e1419e19 Read the size recorded by tar for this entry.
        fn size(e: &Self::Entry) -> u64 {
            e.size()
        }
        // verus-boundary a5f0e2f56075a50d6a1c2c0e0e9b74732d5d83e5f06122d653dccc81536f4805 Deserialize the first tar entry with the original serde_json reader.
        fn decode(mut e: Self::Entry) -> Result<Materialized<Value>> {
            Ok(serde_json::from_reader(&mut e)?)
        }
        // verus-boundary 6e5f0db93aef09f75117bb8dbbff935bca130ba883cba50966a0749002902b39 Use the borrowed raw tar path as a BTreeSet removal key.
        fn remove(e: &Self::Entry, paths: &mut ArchiveFiles<'_>) -> bool {
            paths.remove(e.path_bytes().as_ref())
        }
        // verus-boundary b71a526fae057b852925c0a8eb733ee4095f8b0881c318d4a59289ef488c57d1 Expose the empty flag of the native pending file set.
        fn empty(paths: &ArchiveFiles<'_>) -> bool {
            paths.is_empty()
        }
        // verus-boundary fefcbbc9736f6ee6068b5e7f61a1d9fd9885866e1313ab58a5a2a01cc8b5933a Allocate the empty trace output map.
        fn traces() -> Self::Traces {
            BTreeMap::new()
        }
        // verus-boundary c8048db96a25df68b878131ba54dea0c6063c2b29cd8830c6bf8d564dc061f92 Wrap this entry in the standard bounded reader with the supplied limit.
        fn limit(e: Self::Entry, n: u64) -> Self::Limited {
            std::io::Read::take(e, n)
        }
        // verus-boundary d17b52cadd6bc125d463ac0829c099ce19008fd87f9fc112e64d560b21bc77c9 Forward the bounded reader to TraceOutputs::read.
        fn probe(s: &mut Self::Limited) -> Option<TraceOutputs> {
            TraceOutputs::read(s)
        }
        // verus-boundary b4066bcb01382f753b559bf9a469a2811ca58517695405c33a4253c5dfce2d12 Insert the decoded trace under its native tar path bytes.
        fn record(m: &mut Self::Traces, s: &Self::Limited, t: TraceOutputs) {
            m.insert(s.get_ref().path_bytes().into_owned(), t);
        }
        // verus-boundary a6deb9071e491c7be5cc38dab5e9eae8cac93009bb9c13047c8b058b46e346e5 Drain the bounded reader to the sink and expose the remaining byte count.
        fn drain(mut s: Self::Limited) -> Result<u64> {
            std::io::copy(&mut s, &mut std::io::sink())?;
            Ok(s.limit())
        }
    }

    #[cfg(test)]
    fn inventory_tar(rows: &[(&str, &str, bool)]) -> Result<Vec<u8>> {
        let mut builder = tar::Builder::new(Vec::new());
        for &(path, body, file) in rows {
            let mut h = tar::Header::new_gnu();
            h.set_size(body.len() as u64);
            h.set_mode(0o600);
            if !file {
                h.set_entry_type(tar::EntryType::Directory);
            }
            h.set_cksum();
            builder.append_data(&mut h, path, body.as_bytes())?;
        }
        Ok(builder.into_inner()?)
    }
    #[cfg(test)]
    #[test]
    fn worker_archive_tar_first_error() -> Result<()> {
        let json = r#"{"A":{"build":".","paths":["ir/A.c"]}}"#;
        let head = ("shard-members.json", json, true);
        let file = ("ir/A.c", "unit", true);
        let read = |bytes: &[u8], dest, request| -> Result<()> {
            let mut tar = tar::Archive::new(bytes);
            scan_inventory(
                tar.entries()?,
                &json!({"members":["A"]}),
                false,
                env::consts::DLL_EXTENSION,
                dest,
                request,
            )?;
            Ok(())
        };
        for (rows, error) in [
            (vec![], "missing shard manifest"),
            (
                vec![("shard-members.json", "", true)],
                "invalid shard manifest",
            ),
            (
                vec![("shard-members.json", json, false)],
                "invalid shard manifest",
            ),
            (
                vec![("shard-members.jsonx", "{", true)],
                "invalid shard manifest",
            ),
            (vec![head], "missing compiler archive entries"),
            (
                vec![head, ("ir/A.c", "", false)],
                "invalid compiler archive entry",
            ),
            (
                vec![head, ("ir/B.c", "", true)],
                "invalid compiler archive entry",
            ),
            (vec![head, file, file], "invalid compiler archive entry"),
        ] {
            assert_eq!(
                read(&inventory_tar(&rows)?, false, None)
                    .unwrap_err()
                    .to_string(),
                error
            );
        }
        let mut bytes = inventory_tar(&[head, file])?;
        read(&bytes, false, None)?;
        assert_eq!(
            read(&bytes, true, None).unwrap_err().to_string(),
            "missing stage request"
        );
        // The manifest and its padding take two blocks. Keep only one payload byte.
        bytes.truncate(3 * 512 + 1);
        assert_eq!(
            read(&bytes, false, None).unwrap_err().to_string(),
            "truncated compiler archive"
        );
        let bad = inventory_tar(&[("shard-members.json", "{}", true)])?;
        assert_eq!(
            read(&bad, true, None).unwrap_err().to_string(),
            "wrong compiler archive members"
        );
        Ok(())
    }
    #[cfg(test)]
    #[test]
    fn worker_archive_tar_trace_and_drain() -> Result<()> {
        let json = r#"{"A":{"build":".","paths":["lib/lean/A.trace","ir/A.c"]}}"#;
        let data = r#"{"outputs":{"o":["x"],"i":"y","c":"z","r":0}}"#;
        let broken = "!".repeat(32768);
        for (dest, request, trace, want) in [
            (false, None, data, false),
            (false, Some(false), data, false),
            (false, Some(true), data, true),
            (true, Some(false), data, true),
            (true, Some(true), broken.as_str(), false),
        ] {
            let bytes = inventory_tar(&[
                ("shard-members.json", json, true),
                ("lib/lean/A.trace", trace, true),
                ("ir/A.c", data, true),
            ])?;
            let mut tar = tar::Archive::new(bytes.as_slice());
            let (mf, verify, traces) = scan_inventory(
                tar.entries()?,
                &json!({"members":["A"]}),
                true,
                env::consts::DLL_EXTENSION,
                dest,
                request,
            )?;
            assert_eq!(mf["A"]["build"], ".");
            assert_eq!(verify, dest || request == Some(true));
            assert_eq!(traces.len(), usize::from(want));
            assert_eq!(
                traces.get(b"lib/lean/A.trace".as_slice()).map(|t| t.ir),
                want.then_some(true)
            );
        }
        // A valid compressed digest must not mask a malformed gzip trailer.
        use std::io::Write;
        let dir = Scratch::named(&env::temp_dir(), "inventory-gzip")?;
        let archive = dir.0.join("copy");
        let read = |bytes: &[u8]| -> Result<()> {
            fs::write(&archive, bytes)?;
            let rows = json!({"a":{"asset":"ordinary","version":"release","bytes":bytes.len(),
                "sha256":sha(bytes),"members":["A"]}});
            let prepared = prepare_archive(&mut LocalCopy(&archive), &rows, "a", None)?;
            read_private::<Value, LocalCopy<'_>>(&prepared, env::consts::DLL_EXTENSION, None)?;
            Ok(())
        };
        for complete in [true, false] {
            let mut items = vec![("shard-members.json", json, true), ("lib/lean/A.trace", data, true)];
            if complete {
                items.push(("ir/A.c", data, true));
            }
            let mut gzip = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
            gzip.write_all(&inventory_tar(&items)?)?;
            let mut bytes = gzip.finish()?;
            if complete {
                read(&bytes)?;
            }
            let trailer = bytes.len() - 8;
            bytes[trailer] ^= 1;
            let err = read(&bytes).unwrap_err();
            if complete {
                assert!(err.downcast_ref::<std::io::Error>().is_some());
            } else {
                assert_eq!(err.to_string(), "missing compiler archive entries");
            }
        }
        Ok(())
    }

    struct LocalCopy<'a>(&'a std::path::Path);
    impl CopyIo<Value> for LocalCopy<'_> {
        type Arg = OsString;
        type Location = PathBuf;
        type Scratch = Scratch;
        type Parent = std::path::Path;
        // verus-boundary 8bbb3e97835ae20f8f3155eda383741fab12cefa36a952429f4ac0236dbaabee Read symlink_metadata and expose the original regular-file flag and length.
        fn metadata(&mut self) -> Result<(bool, u64)> {
            let info = fs::symlink_metadata(self.0)?;
            Ok((info.is_file(), info.len()))
        }
        // verus-boundary 9006f16148b4dd1c3fc6daad2713f6413696f87afffc87d81724b8cbbbf88862 Apply the host absolute-path operation to the native argument.
        fn resolve(&mut self, path: &OsString) -> Result<PathBuf> {
            Ok(std::path::absolute(path)?)
        }
        // verus-boundary cab3ff5c7776c69de0dad9f1632c3efd10f8068fb1f4c79f8335ba1247a4fdf0 Use Path::try_exists and preserve its I/O error.
        fn present(&mut self, path: &PathBuf) -> Result<bool> {
            Ok(path.try_exists()?)
        }
        // verus-boundary 32c0adaa3c10196462b1a647eb57698510197de6096aa2165b9ce05f815ab666 Borrow the parent directory from the absolute destination path.
        fn parent_dir(path: &PathBuf) -> Option<&std::path::Path> {
            path.parent()
        }
        // verus-boundary 1df03f0c96f96203db39038aaedd19125d37a24478ba664c64064f6bb22d662a Allocate a Scratch directory in the resolved parent.
        fn in_directory(&mut self, parent: &std::path::Path) -> Result<Scratch> {
            Scratch::in_directory(parent)
        }
        // verus-boundary 113294a468b464c538daebae90440816d0b1532ec0834170e7f9a80794fedde0 Allocate a Scratch directory in the default temporary location.
        fn temporary(&mut self) -> Result<Scratch> {
            Scratch::new()
        }
        // verus-boundary 761a0af644a4c8ffee36158025b04260f3d1c5c06c2cad212f1785f611f771a1 Invoke check_space for the supplied scratch directory and byte count.
        fn space(&mut self, stage: &Scratch, size: u64) -> Result<()> {
            check_space(&stage.0, size)
        }
        // verus-boundary f24f33a511f5c27a85b1e4130fce8075baf4050380a176ec02a19edbde978678 Create the private file exclusively, stream the original up to the given bound and close the output.
        fn duplicate(&mut self, stage: &Scratch, limit: u64) -> Result<PathBuf> {
            use std::io::Read;
            let copy = stage.0.join("archive");
            let mut output = fs::File::create_new(&copy)?;
            std::io::copy(&mut fs::File::open(self.0)?.take(limit), &mut output)?;
            drop(output);
            Ok(copy)
        }
        // verus-boundary cad16623655faf4d32b3244d71d900afd088e5380425dfd50d5102a7388e9cfa Verify the private copy with the existing length and SHA-256 reader.
        fn matches(&mut self, copy: &PathBuf, size: u64, digest: &str) -> Result<bool> {
            verified_payload(copy, size, digest)
        }
        // verus-boundary b798bbb5b21ebcbb2abee4485033cf4070cb0394a57f53f38bf9583507c2e786 Delegate the JSON row to archive_unit and its verified identity check.
        fn identity(row: &Value) -> Result<Option<&str>> {
            archive_unit(row)
        }
        // verus-boundary d556831e99aab0fa8e322d8b5a418f02e905d5b6b8fef47f91f03b13c42e5511 Forward the private file and requested fingerprint to check_unit_header.
        fn check_header(&mut self, copy: &PathBuf, fp: &str) -> Result<()> {
            check_unit_header(copy, fp)
        }
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_private_metadata_and_order() -> Result<()> {
        let temp = Scratch::named(&env::temp_dir(), "inventory-meta")?;
        let path = temp.0.join("payload");
        let fail = |rows: &Value, path: &std::path::Path| {
            prepare_archive(&mut LocalCopy(path), rows, "a", None)
                .err()
                .unwrap()
        };
        for (input, err) in [
            (json!({}), "unknown archive owner"),
            (json!({"a":{"bytes":-1}}), "missing archive size"),
            (json!({"a":{"bytes":0,"sha256":1}}), "invalid sha256"),
        ] {
            assert_eq!(fail(&input, &path).to_string(), err);
        }
        let mut rows = json!({"a":{"bytes":1,"sha256":"x","artifact_kind":null}});
        // The symlink_metadata error precedes kind, length and hash rejection.
        assert_eq!(
            fail(&rows, &path)
                .downcast_ref::<std::io::Error>()
                .unwrap()
                .kind(),
            std::io::ErrorKind::NotFound
        );
        fs::write(&path, b"x")?;
        let link = temp.0.join("link");
        std::os::unix::fs::symlink(&path, &link)?;
        for (size, kind, digest) in [
            (1, Value::Null, sha(b"x")),
            (1, json!("other"), sha(b"x")),
            (2, json!("combined"), sha(b"x")),
            (1, json!("compiler"), "A".repeat(64)),
        ] {
            rows = json!({"a":{"bytes":size,"artifact_kind":kind,"sha256":digest}});
            assert_eq!(
                fail(&rows, &path).to_string(),
                "invalid compiler archive metadata"
            );
        }
        rows = json!({"a":{"bytes":fs::symlink_metadata(&link)?.len(),"sha256":sha(b"x")}});
        assert_eq!(
            fail(&rows, &link).to_string(),
            "invalid compiler archive metadata"
        );
        rows = json!({"a":{"bytes":1,"sha256":sha(b"y")}});
        assert_eq!(
            fail(&rows, &path).to_string(),
            "compiler archive digest mismatch"
        );
        rows["a"]["sha256"] = json!(sha(b"x"));
        assert_eq!(fail(&rows, &path).to_string(), "invalid asset");
        rows["a"]["asset"] = json!("regular");
        rows["a"]["version"] = json!("actions-cache");
        assert_eq!(
            fail(&rows, &path).to_string(),
            "missing compiler unit fingerprint"
        );
        Ok(())
    }
    #[cfg(test)]
    #[test]
    fn worker_archive_private_copy_and_header() -> Result<()> {
        let temp = Scratch::named(&env::temp_dir(), "inventory-unit")?;
        let path = temp.0.join("payload");
        let dest = temp.0.join("live");
        fs::create_dir(&dest)?;
        let fp = "b".repeat(64);
        let mut bytes = [0u8; 75];
        bytes[..4].copy_from_slice(&[0x1f, 0x8b, 8, 8]);
        bytes[10..74].copy_from_slice(fp.as_bytes());
        fs::write(&path, bytes)?;
        let mut rows = json!({"a":{"asset":format!("compiler-unit-{fp}.tar.gz"),"fingerprint":fp,"bytes":75,"sha256":sha(&bytes)}});
        let target = dest.clone().into_os_string();
        assert_eq!(
            prepare_archive(&mut LocalCopy(&path), &rows, "a", Some((&target, false)))
                .err()
                .unwrap()
                .to_string(),
            "compiler staging destination exists"
        );
        let prepared = prepare_archive(&mut LocalCopy(&path), &rows, "a", Some((&target, true)))?;
        assert!(prepared.restore && prepared.combined);
        assert_eq!(prepared.destination.as_ref(), Some(&dest));
        assert_eq!(prepared.stage.0.parent(), Some(temp.0.as_path()));
        fs::write(&path, b"changed")?;
        assert_eq!(fs::read(&prepared.copy)?, bytes);
        drop(prepared);
        bytes[10] = b'c';
        fs::write(&path, bytes)?;
        rows["a"]["sha256"] = json!(sha(&bytes));
        assert_eq!(
            prepare_archive(&mut LocalCopy(&path), &rows, "a", None)
                .err()
                .unwrap()
                .to_string(),
            "compiler unit header differs from requested inputs"
        );
        rows["a"] = json!({"asset":"ordinary","version":"release","artifact_kind":"compiler","bytes":75,"sha256":sha(&bytes)});
        let prepared = prepare_archive(&mut LocalCopy(&path), &rows, "a", None)?;
        assert!(!prepared.restore && !prepared.combined && prepared.destination.is_none());
        Ok(())
    }

    impl ReportValue for Value {
        // verus-boundary 41b9c687a7a5771d8ef94213f8b408e1fd7e06ced4e12993180c2e4147807da8 Iterate the requested report names in their original BTreeSet order.
        fn report_names<'a>(names: &'a BuildRoots<'a>) -> ReportIter<'a> {
            names.iter()
        }
        // verus-boundary 766395ffabac9f60c8a2ebec77b5dcfaa5fe22daacc9eef159a31d98df7894c6 Advance the borrowed native set iterator once.
        fn next_name<'a>(it: &mut ReportIter<'a>) -> Option<&'a str> {
            it.next().copied()
        }
        // verus-boundary b6b414dd413954c8575c336c71de7f1604da09bad31986e119763ee8e1bd51ec Borrow a manifest entry by the exact string key from the native map.
        fn lookup_member<'a>(manifest: &'a Materialized<Self>, name: &str) -> Option<&'a Self> {
            manifest.get(name)
        }
        // verus-boundary 03f99a8dbf2c66f0d6826c156d36fbb8b8d01f913565201db3fbbe77a5a40c98 Insert the already constructed report triplet under the borrowed member key.
        fn remember_report<'a>(files: &mut ReportFiles<'a>, name: &'a str, paths: [String; 3]) {
            files.insert(name, paths);
        }
        // verus-boundary 200fa652134bbde15c95e4f17dbb791e01e27ef10ef4b6ac8196b30fe72130a2 Serialize the verified report map under the selected field.
        fn selection(files: &ReportFiles<'_>) -> Self {
            json!({"selected":files})
        }
        // verus-boundary 51db132c84bfa4af16476f898a63ec3d3781594b70f719afd938e4eecd5b617a Serialize the report members with the original empty proofs object.
        fn proof_list(files: &ReportFiles<'_>) -> Self {
            json!({"members":files,"proofs":{}})
        }
        // verus-boundary 7b367aa9e84e77b08d56c8ec15e8b865167af312042174b4e7b23fa3d5249ed2 Serialize the supplied digest and manifest as the original inventory JSON.
        fn inventory(digest: &str, manifest: &Materialized<Self>) -> Self {
            json!({"sha256":digest,"members":manifest})
        }
    }
    impl ReportStage<Value> for LocalInstall {
        // verus-boundary 52e79b4ba0c13de817c5cced9d5f0094db9c8c5da4b118b59e0d41f975375880 Invoke stage_selected at the requested report root with the verified selection.
        fn stage_reports(
            &mut self,
            copy: &Self::Dir,
            root: &Self::Dir,
            selection: &Value,
            verify: bool,
        ) -> Result<()> {
            stage_selected(copy, root, selection, verify)
        }
    }
    #[cfg(test)]
    #[test]
    fn worker_archive_combined_reports_and_checkout() -> Result<()> {
        use install_fixture::InstallLog;
        let a = [
            "lean-inspector/modules/A.zip",
            "lean-inspector/modules/A.zip.hash",
            "lean-inspector/modules/A.zip.trace",
        ];
        let m = BTreeMap::from([
            ("A".to_owned(), json!({"report":true})),
            ("B".into(), json!({"report":"true"})),
        ]);
        let exact = BTreeSet::from(["A"]);
        let mut io = InstallLog::default();
        let run = |io: &mut InstallLog, combined: bool, names: &BTreeSet<&str>| {
            reports_or_members(
                io,
                &m,
                "digest",
                combined,
                "copy",
                "source",
                Some((names, "reports")),
            )
        };
        for (combined, names) in [
            (false, exact.clone()),
            (true, BTreeSet::from(["A", "B"])),
            (true, BTreeSet::from(["unknown"])),
        ] {
            assert_eq!(
                run(&mut io, combined, &names).unwrap_err().to_string(),
                "missing combined report member"
            );
            assert!(io.calls.is_empty());
        }
        let staging = format!("reports {}", json!({"selected":{"A":a}}));
        for (position, first) in [(1, staging.as_str()), (2, "checkout source")] {
            let mut fail = InstallLog {
                fail_at: Some(position),
                ..InstallLog::default()
            };
            assert_eq!(
                run(&mut fail, true, &exact).unwrap_err().to_string(),
                format!("stopped at {first}")
            );
            assert_eq!(
                fail.calls,
                [staging.as_str(), "checkout source"][..position]
            );
        }
        assert_eq!(
            run(&mut io, true, &exact)?,
            json!({"members":{"A":a},"proofs":{}})
        );
        assert_eq!(io.calls, [staging.as_str(), "checkout source"]);
        io.calls.clear();
        assert_eq!(
            run(&mut io, false, &BTreeSet::new())?,
            json!({"members":{},"proofs":{}})
        );
        assert_eq!(io.calls, ["reports {\"selected\":{}}", "checkout source"]);
        io.calls.clear();
        assert_eq!(
            reports_or_members(&mut io, &m, "digest", false, "copy", "source", None)?,
            json!({"sha256":"digest","members":m})
        );
        assert_eq!(io.calls, ["checkout source"]);
        Ok(())
    }

    impl<'a> BorrowEntries<'a, Value> for LocalCopy<'_> {
        type Stream = tar::Entries<'a, PrivateArchive>;
        // verus-boundary 6ea11d941e095f76bd97f4fa3adbb4f4310c49e5032f65c7f56a65a861ae9a74 Borrow the native tar entry iterator from this decoder, preserving its I/O error.
        fn entries(d: &'a mut Self::Decoder) -> Result<Self::Stream> {
            Ok(d.entries()?)
        }
    }

    impl ArchiveInput<Value> for LocalCopy<'_> {
        type Decoder = tar::Archive<PrivateArchive>;
        type Traces = BTreeMap<Vec<u8>, TraceOutputs>;
        // verus-boundary 40fb811a4c1a52dfd254849ffe733494d67c5780db94bf639d61e3b411f4031f Borrow the directory held by the native Scratch handle.
        fn stage_dir(stage: &Scratch) -> &PathBuf {
            &stage.0
        }
        // verus-boundary c09d68830ada97b57b85048954fa7934a86ec57092ff0cb595d3f1c05aee5178 Open the private file and construct the gzip and tar readers.
        fn open_copy(copy: &PathBuf) -> Result<Self::Decoder> {
            Ok(tar::Archive::new(flate2::read::GzDecoder::new(
                fs::File::open(copy)?,
            )))
        }

        // verus-boundary 9d7780cd7888f304e5a2c22ee7a0b63144a7deb704ae48cbf30b7ceedc30fef7 Drain the underlying gzip decoder to the sink, forwarding any trailing read error.
        fn finish(d: Self::Decoder) -> Result<()> {
            std::io::copy(&mut d.into_inner(), &mut std::io::sink())?;
            Ok(())
        }
    }

    // verus-boundary 84e27a95d87a2e2dd4f12994f71dca462bd6305f963acedea8d717b35446c1cb Bind the original JSON plan, borrowed request, native archive path and host DLL extension to inspect_contents.
    fn inspect_archive(
        resolved: &ArchivePlan,
        key: &str,
        archive: &std::path::Path,
        request: Option<RestoreRequest>,
        destination: Option<(&OsString, bool)>,
        reports: Option<(&BTreeSet<&str>, &std::path::Path)>,
    ) -> Result<Value> {
        inspect_contents(
            &mut LocalCopy(archive),
            &mut LocalInstall,
            &InspectionPlan {
                rows: &resolved.rows,
                owner: key,
                source: &resolved.source,
                dag: &resolved.dag,
                owners: &resolved.owners,
                fallbacks: &resolved.fallbacks,
                host: env::consts::DLL_EXTENSION,
            },
            request.as_ref().map(|q| InspectionRequest {
                members: &q.members,
                candidates: q.candidates,
                lake_seeds: &q.lake_seeds,
                verify_outputs: q.verify_outputs,
            }),
            destination,
            reports,
        )
    }

    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct MemberRequest {
        pub(crate) members: Vec<String>,
        pub(crate) installed: Vec<String>,
        #[serde(default)]
        pub(crate) candidates: bool,
        #[serde(default)]
        pub(crate) fallbacks: bool,
    }

    impl ConflictFile<Value> for LocalPaths<'_> {
        // verus-boundary aa1dff825835a070484041b2d302bb5922e24003a61fcef0dabae7f88a310fb7 Duplicate the root file descriptor and forward its I/O error.
        fn copy_root(root: &Self::Dir) -> Result<Self::Dir> {
            Ok(root.try_clone()?)
        }
        // verus-boundary 4ab0b1e03edc02635f000a8ada81ee8ac47158d560f6b2c4c9724f6d13a3363f Unlink this verified leaf relative to its parent with no directory removal flag.
        fn unlink(&mut self, dir: &Self::Dir, base: Self::Part) -> Result<()> {
            Ok(rustix::fs::unlinkat(
                dir,
                base,
                rustix::fs::AtFlags::empty(),
            )?)
        }
    }
    struct LocalConflicts<'a>(&'a std::path::Path);
    impl<'a> ConflictTree<'a, Value> for LocalConflicts<'_> {
        type Root = rustix::fd::OwnedFd;
        // verus-boundary a6d28c70567e4f19b38261b8afe04d08b2e542e42a6213b89fb91c78f35c7c54 Use LocalPaths to open the build root once with DIRECTORY and NOFOLLOW.
        fn open(&mut self) -> Result<Self::Root> {
            Ok(LocalPaths {
                dest: self.0,
                stage: self.0,
                relative: self.0,
            }
            .open_root()?)
        }
        // verus-boundary fe5cf3f0fc7bf63d8510e638bd6aa620a9774c747cb0bc46b24f43eb35d46044 Extend the sorted native set with the declared sibling paths.
        fn extend(files: &mut MemberNames, more: MemberNames) {
            files.extend(more)
        }
        // verus-boundary 91f7fa524888f77d92395e9327573bc00f231184986e85803e063c6575e209b2 Bind the borrowed relative path to clear_path under the already opened root.
        fn visit(&mut self, root: &Self::Root, path: &str, remove: bool) -> Result<()> {
            clear_path::<Value, _>(
                &mut LocalPaths {
                    dest: self.0,
                    stage: self.0,
                    relative: std::path::Path::new(path),
                },
                root,
                remove,
            )
        }
    }
    // verus-boundary a7a1000da0c43f0af9f9c455e1087f45c48df9ce6b31fb47d9c98fb439e3d82f Supply the local build tree and the original target DLL extension to clear_outputs.
    fn clear_conflicts(dest: &std::path::Path, names: &[String], modules: &Value) -> Result<()> {
        clear_outputs(
            &mut LocalConflicts(dest),
            names,
            modules,
            env::consts::DLL_EXTENSION,
        )
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_clear_checks_all_before_removal() -> Result<()> {
        use std::os::unix::fs::symlink;
        let temp = Scratch::named(&env::temp_dir(), "compiler-conflicts")?;
        let root = &temp.0;
        fs::create_dir_all(root.join("ir"))?;
        fs::create_dir_all(root.join("lib/lean"))?;
        let first = root.join("ir/A.c");
        let last = root.join("lib/lean/A.trace");
        let sibling = root.join("lib/lean/C.olean");
        fs::write(&first, b"stale")?;
        fs::write(&sibling, b"sibling")?;
        symlink(&sibling, &last)?;
        let modules = json!({"A":{"build":"."}});
        let names = ["A".to_owned(), "A".to_owned()];
        assert_eq!(
            clear_conflicts(root, &names, &modules)
                .unwrap_err()
                .to_string(),
            "unsafe local compiler artifact"
        );
        assert_eq!(fs::read(&first)?, b"stale");
        assert!(fs::symlink_metadata(&last)?.is_symlink());
        fs::remove_file(&last)?;
        fs::create_dir(&last)?;
        assert_eq!(
            clear_conflicts(root, &names, &modules)
                .unwrap_err()
                .to_string(),
            "unsafe local compiler artifact"
        );
        assert!(first.exists() && last.is_dir());
        fs::remove_dir(&last)?;
        fs::write(&last, b"trace")?;
        clear_conflicts(root, &names, &modules)?;
        assert!(!first.try_exists()? && !last.try_exists()?);
        clear_conflicts(root, &names, &modules)?;
        assert_eq!(fs::read(&sibling)?, b"sibling");
        Ok(())
    }
    #[cfg(test)]
    #[test]
    fn worker_archive_clear_missing_and_parent_errors() -> Result<()> {
        use std::os::unix::fs::symlink;
        let temp = Scratch::named(&env::temp_dir(), "compiler-conflict-tree")?;
        let root = temp.0.join("build");
        let names = ["A".to_owned(), "B".to_owned()];
        let mut modules = json!({"A":{"build":".","extra_builds":["more"]},"B":{"build":false}});
        let first = clear_conflicts(&root, &names, &modules).unwrap_err();
        assert_eq!(
            first.downcast_ref::<rustix::io::Errno>(),
            Some(&rustix::io::Errno::NOENT)
        );
        fs::create_dir_all(root.join("ir"))?;
        fs::create_dir_all(root.join("more/ir"))?;
        fs::create_dir_all(temp.0.join("outside/lean"))?;
        let primary = root.join("ir/A.c.hash");
        let extra = root.join("more/ir/A.c");
        let outside = temp.0.join("outside/lean/B.olean");
        for p in [&primary, &extra, &outside] {
            fs::write(p, b"untouched")?;
        }
        symlink(temp.0.join("outside"), root.join("lib"))?;
        assert_eq!(
            clear_conflicts(&root, &names, &modules)
                .unwrap_err()
                .to_string(),
            "invalid build"
        );
        modules["B"]["build"] = json!(".");
        let err = clear_conflicts(&root, &names, &modules).unwrap_err();
        let os = err.downcast_ref::<rustix::io::Errno>().unwrap();
        assert_ne!(*os, rustix::io::Errno::NOENT);
        assert!(primary.exists() && extra.exists());
        fs::remove_file(root.join("lib"))?;
        clear_conflicts(&root, &names, &modules)?;
        assert!(!primary.try_exists()? && !extra.try_exists()?);
        assert_eq!(fs::read(&outside)?, b"untouched");
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn worker_archive_clear_passes_and_first_error() -> Result<()> {
        #[derive(Default)]
        struct Steps {
            events: Vec<(String, bool)>,
            stop: Option<usize>,
        }
        impl<'a> ConflictTree<'a, Value> for Steps {
            type Root = ();
            fn open(&mut self) -> Result<()> {
                self.events.push(("root".into(), false));
                Ok(())
            }
            fn extend(files: &mut MemberNames, more: MemberNames) {
                files.extend(more)
            }
            fn visit(&mut self, _: &(), path: &str, remove: bool) -> Result<()> {
                self.events.push((path.into(), remove));
                if Some(self.events.len()) == self.stop {
                    return Err(format!("failed {path} {remove}").into());
                }
                Ok(())
            }
        }
        let names = ["B".into(), "A".into(), "A".into()];
        let modules = json!({"B":{"build":"."},"A":{"build":".","extra_builds":["alt"]}});
        let mut expected = vec![("root".to_string(), false)];
        let mut all = declared_paths("A", &modules["A"], false, false)?;
        all.extend(declared_paths("B", &modules["B"], false, false)?);
        for remove in [false, true] {
            for file in &all {
                expected.push((file.clone(), remove));
            }
        }
        let run = |io: &mut Steps| clear_outputs(io, &names, &modules, env::consts::DLL_EXTENSION);
        let mut io = Steps::default();
        run(&mut io)?;
        assert_eq!(io.events, expected);
        for stop in [2, 1 + all.len(), 2 + all.len(), expected.len()] {
            let mut io = Steps {
                stop: Some(stop),
                ..Steps::default()
            };
            let (path, remove) = &expected[stop - 1];
            assert_eq!(
                run(&mut io).unwrap_err().to_string(),
                format!("failed {path} {remove}")
            );
            assert_eq!(io.events, expected[..stop]);
        }
        Ok(())
    }

    // verus-boundary c76451ac2cb3f737f5f7cf836a28f3100d0786cb1daae6bf56a053335367ca92 Bind the original OS arguments to the verified restore_request sequence.
    fn restore_members(args: &[OsString]) -> Result<Option<Value>> {
        restore_request(&mut ArchiveSources, args)
    }

    #[cfg(test)]
    #[derive(Default)]
    struct ArchiveProbe {
        calls: Vec<&'static str>,
        fail: Option<&'static str>,
        result: Option<Value>,
    }
    #[cfg(test)]
    impl ArchiveProbe {
        fn hit(&mut self, step: &'static str) -> Result<()> {
            self.calls.push(step);
            if self.fail == Some(step) {
                return Err(step.into());
            }
            Ok(())
        }
    }
    #[cfg(test)]
    impl ArchiveReader<Value> for ArchiveProbe {
        type Arg = OsString;
        type Request = MemberRequest;
        fn read_request(&mut self, file: &OsString) -> Result<MemberRequest> {
            self.hit("request")?;
            ArchiveSources.read_request(file)
        }
        fn read_plan(&mut self, path: &OsString) -> Result<(String, Value)> {
            self.hit("plan")?;
            assert_eq!(path, "plan");
            Ok((
                "source".into(),
                json!({"compiler_dag":"dag","rows":"wrong"}),
            ))
        }
        fn read_receipts(&mut self, file: &OsString) -> Result<Value> {
            self.hit("receipts")?;
            ArchiveSources.read_receipts(file)
        }
        fn check_rows(&mut self, plan: &Value, receipts: &Value) -> Result<Value> {
            self.hit("checked")?;
            assert_eq!(plan["compiler_dag"], "dag");
            assert_eq!(receipts, &json!({"raw":7}));
            Ok(json!("checked"))
        }
        fn inputs(&mut self, plan: &Value, order: &Value, rows: Value) -> Result<Value> {
            self.hit("inputs")?;
            assert_eq!(plan["compiler_dag"], "dag");
            assert_eq!(order, &json!([]));
            assert_eq!(rows, "checked");
            Ok(
                json!({"rows":"rows","owners":"owners","fallbacks":"fallbacks","compiler_dag":"wrong"}),
            )
        }
        fn take_field(value: &mut Value, key: &str) -> Value {
            ArchiveSources::take_field(value, key)
        }
        fn modules(&mut self, dag: &Value) -> Result<Value> {
            self.hit("modules")?;
            assert_eq!(dag, "dag");
            Ok(json!("modules"))
        }
        fn apply(
            &mut self,
            plan: &ArchivePlan,
            modules: &Value,
            req: MemberRequest,
        ) -> Result<Option<Value>> {
            self.hit("apply")?;
            assert_eq!(plan.source, "source");
            assert_eq!(plan.rows, "rows");
            assert_eq!(plan.dag, "dag");
            assert_eq!(plan.owners, "owners");
            assert_eq!(plan.fallbacks, "fallbacks");
            assert_eq!(modules, "modules");
            assert_eq!(req.members, ["B", "A"]);
            assert_eq!(req.installed, ["C"]);
            assert_eq!((req.candidates, req.fallbacks), (false, true));
            Ok(self.result.take())
        }
    }

    #[test]
    fn worker_archive_reader_plan_and_first_error() -> Result<()> {
        let dir = Scratch::named(&env::temp_dir(), "archive-reader-plan")?;
        let path = OsString::from("plan");
        let file = dir.0.join("receipts").into_os_string();
        let mut io = ArchiveProbe::default();
        fs::write(&file, b"[")?;
        let err = load_archive(&mut io, &path, &file).err().unwrap();
        assert!(err.is::<serde_json::Error>());
        assert_eq!(io.calls, ["plan", "receipts"]);
        fs::write(&file, br#"{"raw":7}"#)?;
        let seq = ["plan", "receipts", "checked", "inputs"];
        for (i, &step) in seq.iter().enumerate() {
            let mut io = ArchiveProbe {
                fail: Some(step),
                ..Default::default()
            };
            let err = load_archive(&mut io, &path, &file).err().unwrap();
            assert_eq!(err.to_string(), step);
            assert_eq!(io.calls, seq[..=i]);
        }
        io.calls.clear();
        let p = load_archive(&mut io, &path, &file)?;
        assert_eq!(io.calls, seq);
        assert_eq!(p.source, "source");
        assert_eq!(p.dag, "dag");
        assert_eq!(p.rows, "rows");
        assert_eq!(p.owners, "owners");
        assert_eq!(p.fallbacks, "fallbacks");
        Ok(())
    }

    #[test]
    fn worker_archive_reader_request_and_restore() -> Result<()> {
        let dir = Scratch::named(&env::temp_dir(), "archive-reader-restore")?;
        let args = [
            OsString::from("plan"),
            dir.0.join("receipts").into_os_string(),
            dir.0.join("request").into_os_string(),
        ];
        let mut io = ArchiveProbe::default();
        for bad in [
            &args[..2],
            &[
                args[0].clone(),
                args[1].clone(),
                args[2].clone(),
                OsString::from("extra"),
            ],
        ] {
            assert_eq!(
                restore_request(&mut io, bad).unwrap_err().to_string(),
                "usage: restore-compiler-members PLAN RECEIPTS REQUEST"
            );
        }
        assert!(io.calls.is_empty());
        fs::write(&args[2], br#"{"members":[],"installed":[],"extra":true}"#)?;
        assert!(
            restore_request(&mut io, &args)
                .unwrap_err()
                .to_string()
                .contains("unknown field")
        );
        assert_eq!(io.calls, ["request"]);
        fs::write(
            &args[2],
            br#"{"members":["B","A"],"installed":["C"],"fallbacks":true}"#,
        )?;
        fs::write(&args[1], br#"{"raw":7}"#)?;
        let seq = [
            "request", "plan", "receipts", "checked", "inputs", "modules", "apply",
        ];
        for (i, &step) in seq.iter().enumerate() {
            let mut io = ArchiveProbe {
                fail: Some(step),
                ..Default::default()
            };
            assert_eq!(
                restore_request(&mut io, &args).unwrap_err().to_string(),
                step
            );
            assert_eq!(io.calls, seq[..=i]);
        }
        for result in [None, Some(json!({"restored":["A"]}))] {
            let mut io = ArchiveProbe {
                result: result.clone(),
                ..Default::default()
            };
            assert_eq!(restore_request(&mut io, &args)?, result);
            assert_eq!(io.calls, seq);
        }
        Ok(())
    }

    impl RestoreJson for Value {
        // verus-boundary 6f7df08b54cdc886e29d4f60d4c22ac1f27e78116512cbb40939da7a24e107fb Format the original dynamic diagnostic for the owner field rejected by group_members.
        fn bad_owner(name: &str) -> Box<dyn Error> {
            format!("invalid {name}").into()
        }
        // verus-boundary 021ff7e69053e04695bcec90ed5780ea305a3b0354a3225931fbd019be5d0cb2 Borrow the JSON unsigned byte count without treating a missing size as zero.
        fn archive_size(&self) -> Option<u64> {
            self["bytes"].as_u64()
        }
        // verus-boundary 3704a336c975c601d11a6fe743539ebf3916ea25e158ba2fa3d8bebfbd6e6653 Return the native BTreeSet insertion status for the uniqueness checks.
        fn remember(names: &mut MemberNames, name: String) -> bool {
            names.insert(name)
        }
        // verus-boundary de93c88c1d31c5dd65043783b3d0d37ae2fba33f52613cdc343930e717c79ae5 Query the installed BTreeSet with a borrowed name.
        fn present(names: &MemberNames, name: &str) -> bool {
            names.contains(name)
        }
        // verus-boundary f0b8119a9b02557f8c4c7bf51497a88f0356c998049ee300766a30dfa33dc0ec Append the string to the native BTreeMap entry in request order.
        fn append<'a>(groups: &mut OwnerGroups<'a>, owner: &'a str, name: String) {
            groups.entry(owner).or_default().push(name);
        }
    }

    type Batches<'a> = std::collections::btree_map::IntoIter<&'a str, Vec<String>>;
    impl<'a> OwnerOrder<'a> for Batches<'a> {
        // verus-boundary 1803a077d82fbff9885ad9adbaac1bfa5824383452d99db0810622e8b3a81835 Consume the ordered BTreeMap as its native ascending iterator.
        fn ordered(groups: OwnerGroups<'a>) -> Self {
            groups.into_iter()
        }
        // verus-boundary 06cb703f13d29cc1b3eb9276fd38da41c4053f37e40683d8fc480fa0af3e3b91 Read one key and its original member vector from the native iterator.
        fn next_owner(&mut self) -> Option<OwnerBatch<'a>> {
            self.next()
        }
    }

    impl RestoreFields for Value {
        // verus-boundary eac5895464fb8a9e249ceaed4cdebecaf54fb050e87cca876b7c692e82393ae2 Move the restored field through serde_json into the original receipt map.
        fn restored(&mut self) -> Result<Materialized<Self>> {
            Ok(serde_json::from_value(self["restored"].take())?)
        }
        // verus-boundary b1713f7e6752a3cbc6f8ddb62a533ef6cbe4af669dff2421ccc289c04feeb47a Move the selected JSON string array into a vector and propagate serde errors.
        fn take_names(&mut self, key: &str) -> Result<Vec<String>> {
            Ok(serde_json::from_value(self[key].take())?)
        }
        // verus-boundary 4e2f466c4da17ee1ca99b6cdf32788c6e2298796f1c944a7a0d4ec573008623e Extend the native receipt map with the decoded rows, replacing equal keys.
        fn merge(rows: &mut Materialized<Self>, extra: Materialized<Self>) {
            rows.extend(extra);
        }
        // verus-boundary 83258999c0615f80f73307778a6fdc128912c9d5a4ca75ab6d066aa72bd34db5 Extend the original sorted set with the supplied names.
        fn extend(names: &mut MemberNames, extra: Vec<String>) {
            names.extend(extra);
        }
        // verus-boundary 8294d1f751485063ddbcf331f23fb04aa806f00ef8b7239c9a982e2447a1f7df Extend the installed BTreeSet with the native restored map keys.
        fn include_keys(names: &mut MemberNames, rows: &Materialized<Self>) {
            names.extend(rows.keys().cloned());
        }
        // verus-boundary 3afd2ba08343e27fa2743a63d6af218b570dc10146c0b02645339da768fd371d Serialize the four completion fields using their original serde_json names.
        fn report(installed: MemberNames, applied: Applied<Self>) -> Self {
            json!({"installed":installed,"restored":applied.restored,
            "skipped":applied.skipped,"rebuild":applied.rebuild})
        }
    }

    struct RestoreDirectory {
        lake: PathBuf,
        build: PathBuf,
        destination: OsString,
    }
    struct CheckoutFiles<'a>(&'a ArchivePlan);
    impl RestoreIo<Value> for CheckoutFiles<'_> {
        type Location = RestoreDirectory;
        type Scratch = Scratch;
        type Archive = PathBuf;
        // verus-boundary ec863b0816d2b412273e574186a8de5bc250ee9f5a2a5b91e9a078534c719d02 Resolve the current directory and the native Lake build destination.
        fn location(&mut self) -> Result<RestoreDirectory> {
            let lake = env::current_dir()?.join(".lake");
            let build = lake.join("build");
            let destination = build.clone().into_os_string();
            Ok(RestoreDirectory {
                lake,
                build,
                destination,
            })
        }
        // verus-boundary 38367398ac14509af05ec0757071d3defd577deb450cec97e54a7fe71405de3f Observe the Lake directory metadata without following symlinks.
        fn is_directory(&mut self, dir: &RestoreDirectory) -> Result<bool> {
            Ok(fs::symlink_metadata(&dir.lake)?.is_dir())
        }
        // verus-boundary ecfd84e1ef15842edb824a82c26f2d60a6d18de07aed9a46d5ad68aa85053f3b Allocate an original Scratch directory under the observed Lake root.
        fn scratch(&mut self, dir: &RestoreDirectory) -> Result<Scratch> {
            Scratch::named(&dir.lake, "lean-compiler-download")
        }
        // verus-boundary e7ed33ed330f216a58e4e1ad02f756ca98930cdfc06179796e65b4e9d6dddaa3 Forward the archive size and native scratch path to check_space.
        fn check_space(&mut self, temp: &Scratch, size: u64) -> Result<()> {
            check_space(&temp.0, size)
        }
        // verus-boundary 6fed39171e47aa71fe59aa46eb64709fa96924f4fc0aa90be475e518e521d6d3 Forward worker_archive and project the private archive path.
        fn download(&mut self, row: &Value, temp: &Scratch) -> Result<Option<PathBuf>> {
            Ok(worker_archive(row, temp)?.map(|(_, archive)| archive))
        }
        // verus-boundary 736a275d3efa6e9988714372b55ac047a6c2f1263b789a6ad10ffdfd7fd1523b Bind read_archive to the plan and destination with the supplied flags and empty Lake seed set.
        fn install(
            &mut self,
            dir: &RestoreDirectory,
            key: &str,
            archive: &PathBuf,
            members: Vec<String>,
            candidates: bool,
            verify_outputs: bool,
            restore: bool,
        ) -> Result<Value> {
            read_archive(
                self.0,
                key,
                archive,
                Some(RestoreRequest {
                    members,
                    candidates,
                    lake_seeds: BTreeSet::new(),
                    verify_outputs,
                }),
                Some((&dir.destination, restore)),
            )
        }
        // verus-boundary 67fe4eb51382fd96281ad0379b03f576f0834d0e87d08137739c4231135106f9 Forward the pinned source to the existing checkout verifier.
        fn verify(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }
        // verus-boundary be5551721d131681c35445d7a8e27c922e5c924b911d403a4876952bd99d51e1 Call the original conflict remover with the native build path and selected names.
        fn clear(
            &mut self,
            dir: &RestoreDirectory,
            names: &[String],
            modules: &Value,
        ) -> Result<()> {
            clear_conflicts(&dir.build, names, modules)
        }
    }

    // verus-boundary 136f76e5d7c5fef6d69fff5a0a0d7b648162aba7b2f68feee3333373419d5f2e Borrow the original JSON fields and bind the ordered BTreeMap iterator to apply_members.
    fn restore_with(
        io: &mut impl RestoreIo<Value>,
        plan: &ArchivePlan,
        modules: &Value,
        req: MemberRequest,
    ) -> Result<Option<Value>> {
        let input = RestoreInputs {
            modules,
            owners: &plan.owners,
            fallbacks: &plan.fallbacks,
            rows: &plan.rows,
            coherent: plan.dag.get("coherent").map(Value::as_bool),
            candidates: req.candidates,
            alternate: req.fallbacks,
        };
        apply_members::<_, _, Batches<'_>>(io, &plan.source, &input, req.installed, req.members)
    }

    // verus-boundary 5ba267ae33a5840da512bb77f183a2799cf52660f1d35e6c3bd0d81eb203429b Bind the original plan and local filesystem operations to restore_with.
    pub(crate) fn apply_restore(
        plan: &ArchivePlan,
        modules: &Value,
        req: MemberRequest,
    ) -> Result<Option<Value>> {
        restore_with(&mut CheckoutFiles(plan), plan, modules, req)
    }

    #[cfg(test)]
    mod restore_fixture {
        use super::*;
        use std::{cell::Cell, collections::VecDeque, rc::Rc};

        pub(super) struct Temp(Rc<Cell<bool>>);
        impl Drop for Temp {
            fn drop(&mut self) {
                assert!(self.0.replace(false));
            }
        }

        #[derive(Default)]
        pub(super) struct Files {
            pub log: Vec<String>,
            pub results: VecDeque<Value>,
            pub fail: Option<&'static str>,
            pub unsafe_dir: bool,
            live: Rc<Cell<bool>>,
        }

        impl Files {
            pub fn run(&mut self, plan: &ArchivePlan, req: Value) -> Result<Option<Value>> {
                let modules = json!({"A":{}, "B":null, "C":{}, "I":{}});
                let out = restore_with(self, plan, &modules, serde_json::from_value(req)?);
                assert!(!self.live.get());
                out
            }
            fn event(&mut self, action: &str) -> Result<()> {
                self.log.push(action.to_owned());
                if self.fail == Some(action) {
                    return Err(format!("failed {action}").into());
                }
                Ok(())
            }
        }

        impl RestoreIo<Value> for Files {
            type Location = ();
            type Scratch = Temp;
            type Archive = String;
            fn location(&mut self) -> Result<()> {
                self.event("cwd")
            }
            fn is_directory(&mut self, _: &()) -> Result<bool> {
                assert!(!self.live.get());
                self.event("metadata")?;
                Ok(!self.unsafe_dir)
            }
            fn scratch(&mut self, _: &()) -> Result<Temp> {
                self.event("scratch")?;
                assert!(!self.live.replace(true));
                Ok(Temp(self.live.clone()))
            }
            fn check_space(&mut self, temp: &Temp, size: u64) -> Result<()> {
                assert!(temp.0.get());
                self.event(&format!("space {size}"))
            }
            fn download(&mut self, row: &Value, temp: &Temp) -> Result<Option<String>> {
                assert!(temp.0.get());
                let file = row["file"].as_str();
                self.event(&format!("get {}", file.unwrap_or("miss")))?;
                Ok(file.map(str::to_owned))
            }
            fn install(
                &mut self,
                _: &(),
                key: &str,
                file: &String,
                members: Vec<String>,
                candidates: bool,
                verify_outputs: bool,
                restore: bool,
            ) -> Result<Value> {
                assert!(self.live.get() && verify_outputs && restore);
                assert_eq!(key, file);
                self.event(&format!("install {key} {} {candidates}", members.join(",")))?;
                Ok(self.results.pop_front().expect("unexpected installation"))
            }
            fn verify(&mut self, source: &str) -> Result<()> {
                assert_eq!(source, "pin");
                self.event("verify")
            }
            fn clear(&mut self, _: &(), names: &[String], modules: &Value) -> Result<()> {
                assert!(self.live.get());
                assert_eq!(modules.get("B"), Some(&Value::Null));
                self.event(&format!("clear {}", names.join(",")))
            }
        }

        pub fn plan(coherent: bool) -> ArchivePlan {
            ArchivePlan {
                source: "pin".into(),
                dag: json!({"coherent":coherent}),
                rows: json!({"a":{"bytes":1,"file":"a"},"z":{"bytes":2,"file":"z"}}),
                owners: json!({"A":"z","B":"a","C":"a","I":"a"}),
                fallbacks: json!({"B":"z","C":"z"}),
            }
        }
        pub fn request(members: &[&str], candidates: bool) -> Value {
            json!({"members":members,"installed":[],"candidates":candidates})
        }
        pub fn result(restored: Value, conflicts: &[&str]) -> Value {
            json!({"restored":restored,"skipped":[],"conflicts":conflicts})
        }
    }

    #[test]
    fn worker_archive_restore_selection_and_first_error() -> Result<()> {
        use restore_fixture::*;
        let mut io = Files::default();
        let mut p = plan(true);
        let fallback = json!({"members":["absent"],"installed":["missing"],"fallbacks":true});
        p.dag = json!({"coherent":null});
        assert_eq!(
            io.run(&p, fallback.clone()).unwrap_err().to_string(),
            "invalid compiler coherence flag"
        );
        p.dag = json!({});
        assert_eq!(
            io.run(&p, fallback).unwrap_err().to_string(),
            "fallback compiler inputs must be candidates"
        );
        for installed in [json!(["missing"]), json!(["B", "B"])] {
            assert_eq!(
                io.run(&p, json!({"members":["absent"],"installed":installed}))
                    .unwrap_err()
                    .to_string(),
                "invalid installed compiler member"
            );
        }
        assert_eq!(
            io.run(&p, request(&["A", "absent"], false))
                .unwrap_err()
                .to_string(),
            "invalid absent"
        );
        p.owners["X"] = json!("z");
        for members in [vec!["X"], vec!["B", "B"]] {
            assert_eq!(
                io.run(&p, request(&members, false))
                    .unwrap_err()
                    .to_string(),
                "invalid requested compiler member"
            );
        }
        p.owners["I"] = json!("unknown");
        assert_eq!(
            io.run(&p, json!({"members":["I"],"installed":["I"]}))
                .unwrap_err()
                .to_string(),
            "invalid requested compiler member"
        );
        assert!(io.log.is_empty());
        assert_eq!(
            io.run(&p, json!({"members":["B"],"installed":["B"]}))?,
            Some(json!({"installed":["B"],"restored":{},"skipped":[],"rebuild":[]}))
        );
        assert_eq!(io.log, ["cwd", "verify"]);

        let mut io = Files::default();
        io.results.push_back(result(json!({"B":2,"C":3}), &[]));
        let receipt = io.run(
            &p,
            json!({"members":["C","B"],"installed":[],"candidates":true,"fallbacks":true}),
        )?;
        assert_eq!(
            io.log,
            [
                "cwd",
                "metadata",
                "scratch",
                "space 2",
                "get z",
                "install z C,B true",
                "verify"
            ]
        );
        assert_eq!(receipt.unwrap()["installed"], json!(["B", "C"]));
        Ok(())
    }

    #[test]
    fn worker_archive_restore_missing_and_receipts() -> Result<()> {
        use restore_fixture::*;
        for (coherent, candidate) in [(true, false), (true, true), (false, true), (false, false)] {
            let mut p = plan(coherent);
            if !coherent {
                p.dag = json!({});
            }
            p.rows["a"] = json!({"bytes":1});
            let mut io = Files::default();
            io.results.push_back(result(json!({"A":42}), &[]));
            let mut req = request(&["A", "B", "I"], candidate);
            req["installed"] = json!(["I"]);
            let receipt = io.run(&p, req)?;
            if coherent && !candidate {
                assert_eq!(receipt, None);
                assert_eq!(
                    io.log,
                    [
                        "cwd", "metadata", "scratch", "space 1", "get miss", "verify"
                    ]
                );
            } else {
                assert_eq!(
                    receipt,
                    Some(json!({"installed":["A","I"],"restored":{"A":42},
                "skipped":if coherent {vec!["B"]}else{vec![]},
                "rebuild":if coherent {vec![]}else{vec!["B"]}}))
                );
                assert_eq!(
                    io.log,
                    [
                        "cwd",
                        "metadata",
                        "scratch",
                        "space 1",
                        "get miss",
                        "metadata",
                        "scratch",
                        "space 2",
                        "get z",
                        if candidate {
                            "install z A true"
                        } else {
                            "install z A false"
                        },
                        "verify"
                    ]
                );
            }
        }
        let mut p = plan(true);
        p.rows["a"]["bytes"] = Value::Null;
        let mut io = Files::default();
        io.unsafe_dir = true;
        assert_eq!(
            io.run(&p, request(&["B"], false)).unwrap_err().to_string(),
            "unsafe Lake directory"
        );
        assert_eq!(io.log, ["cwd", "metadata"]);
        let mut io = Files::default();
        assert_eq!(
            io.run(&p, request(&["B"], false)).unwrap_err().to_string(),
            "missing compiler archive size"
        );
        assert_eq!(io.log, ["cwd", "metadata", "scratch"]);
        p.rows["a"] = json!({"bytes":0});
        let mut io = Files::default();
        io.fail = Some("verify");
        assert_eq!(
            io.run(&p, request(&["B"], false)).unwrap_err().to_string(),
            "failed verify"
        );
        assert_eq!(
            io.log,
            [
                "cwd", "metadata", "scratch", "space 0", "get miss", "verify"
            ]
        );
        Ok(())
    }

    #[test]
    fn worker_archive_restore_conflicts_and_failure_order() -> Result<()> {
        use restore_fixture::*;
        let request = request(&["A", "C", "B"], true);
        let first = json!({"restored":{},"skipped":["C"],"conflicts":["B"]});
        let retry = result(json!({"B":42}), &[]);
        let last = result(json!({"A":42}), &[]);
        let sequence = [
            "cwd",
            "metadata",
            "scratch",
            "space 1",
            "get a",
            "install a C,B true",
            "verify",
            "clear B",
            "install a B true",
            "metadata",
            "scratch",
            "space 2",
            "get z",
            "install z A true",
            "verify",
        ];
        for coherent in [true, false] {
            let mut io = Files::default();
            io.results.push_back(first.clone());
            if coherent {
                io.results.push_back(retry.clone());
            }
            io.results.push_back(last.clone());
            let receipt = io.run(&plan(coherent), request.clone())?;
            let mut expected = sequence.to_vec();
            if !coherent {
                expected.remove(8);
            }
            assert_eq!(io.log, expected);
            assert_eq!(
                receipt,
                Some(if coherent {
                    json!({"installed":["A","B"],"restored":{"A":42,"B":42},"skipped":["C"],"rebuild":[]})
                } else {
                    json!({"installed":["A"],"restored":{"A":42},"skipped":["C"],"rebuild":["B"]})
                })
            );
        }
        for index in 0..=8 {
            let mut io = Files::default();
            io.results.push_back(first.clone());
            io.fail = Some(sequence[index]);
            assert_eq!(
                io.run(&plan(true), request.clone())
                    .unwrap_err()
                    .to_string(),
                format!("failed {}", sequence[index])
            );
            assert_eq!(io.log, sequence[..=index]);
        }
        for bad in [
            json!({"conflicts":["B"],"skipped":[]}),
            json!({"conflicts":[],"skipped":["B"]}),
            json!({"conflicts":[]}),
            json!({"skipped":[]}),
            json!({"conflicts":null,"skipped":[]}),
            json!({"conflicts":[],"skipped":{}}),
        ] {
            let mut io = Files::default();
            io.results.extend([first.clone(), bad]);
            assert_eq!(
                io.run(&plan(true), request.clone())
                    .unwrap_err()
                    .to_string(),
                "failed to restore pinned compiler artifact"
            );
            assert_eq!(io.log, sequence[..=8]);
        }
        for (bad, expected) in [
            (
                json!({"restored":false,"skipped":null,"conflicts":null}),
                serde_json::from_value::<Materialized<Value>>(json!(false)).unwrap_err(),
            ),
            (
                json!({"restored":{},"skipped":false,"conflicts":null}),
                serde_json::from_value::<Vec<String>>(json!(false)).unwrap_err(),
            ),
            (
                json!({"restored":{},"skipped":[],"conflicts":null}),
                serde_json::from_value::<Vec<String>>(Value::Null).unwrap_err(),
            ),
        ] {
            let mut io = Files::default();
            io.results.push_back(bad);
            assert_eq!(
                io.run(&plan(true), request.clone())
                    .unwrap_err()
                    .to_string(),
                expected.to_string()
            );
            assert_eq!(io.log, sequence[..=5]);
        }
        let mut io = Files::default();
        io.fail = Some("verify");
        io.results.push_back(last);
        assert_eq!(
            io.run(&plan(true), restore_fixture::request(&["A"], false))
                .unwrap_err()
                .to_string(),
            "failed verify"
        );
        assert_eq!(
            io.log,
            [
                "cwd",
                "metadata",
                "scratch",
                "space 2",
                "get z",
                "install z A false",
                "verify"
            ]
        );
        Ok(())
    }

    struct Snapshot<'a> {
        input: fs::File,
        root: &'a std::path::Path,
        relative: &'a std::path::Path,
        private: &'a std::path::Path,
        target: PathBuf,
    }
    impl<'a> SnapshotPath<Value> for LocalPaths<'a> {
        type Writer = Snapshot<'a>;
        // verus-boundary 7c68c7cb3f9412112c163bde1e18a7444c202c32e336944afa7ca78384a6a604 Open the leaf with openat NOFOLLOW and NONBLOCK, preserving raw errno for optional_local.
        fn open_leaf(
            dir: &Self::Dir,
            name: Self::Part,
        ) -> std::result::Result<Self::File, Self::OsError> {
            use rustix::fs::{Mode, OFlags, openat};
            let flags = OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK;
            openat(dir, name, flags, Mode::empty()).map(fs::File::from)
        }
        // verus-boundary e3560f010a2af92141aea79036f7c9023c2a9637c60f8ba4c140e74287649839 Bind the opened descriptor and the original source and private paths to the snapshot writer.
        fn writer_for(&self, input: fs::File) -> Snapshot<'a> {
            Snapshot {
                input,
                root: self.dest,
                relative: self.relative,
                private: self.stage,
                target: self.stage.join(self.relative),
            }
        }
    }
    // verus-boundary 478011f98399bbc81fc39a48ca3fa23de529a53353725f499e7521c996e03b39 Project device, inode, byte count and both timestamp pairs from native metadata.
    fn output_stamp(m: &fs::Metadata) -> OutputStamp {
        use std::os::unix::fs::MetadataExt;
        OutputStamp {
            device: m.dev(),
            inode: m.ino(),
            size: m.len(),
            mtime: m.mtime(),
            mtime_ns: m.mtime_nsec(),
            ctime: m.ctime(),
            ctime_ns: m.ctime_nsec(),
        }
    }
    impl SnapshotWrite<Value> for Snapshot<'_> {
        type Mode = fs::Permissions;
        type Output = fs::File;
        // verus-boundary 86c7126173600b7a72f5859eadf408542678e4a89b44d71345c85b9e5a618505 Read the original descriptor metadata, including the permissions to restore.
        fn before(&mut self) -> Result<(bool, OutputStamp, fs::Permissions)> {
            let m = self.input.metadata()?;
            Ok((m.is_file(), output_stamp(&m), m.permissions()))
        }
        // verus-boundary 5c2ba5c022ce76ea6db80f2a75d991cf9e4dbf6ee8ca1651d69f97390a8c0917 Expose Path::parent availability on the private output path.
        fn parent(&self) -> bool {
            self.target.parent().is_some()
        }
        // verus-boundary 32d230dd65eb0a743ed11a4162a38cbc225a8f7ac676f77a13a18bc72f2461f9 Create the checked private parent directory and propagate the filesystem error.
        fn mkdir(&mut self) -> Result<()> {
            Ok(fs::create_dir_all(
                self.target.parent().expect("checked target parent"),
            )?)
        }
        // verus-boundary ebba44ae263a3d6d4941207441347c71f04974d43b4c0856df253a49496461b1 Pass the private directory and original byte count to check_space.
        fn space(&mut self, size: u64) -> Result<()> {
            check_space(self.private, size)
        }
        // verus-boundary b5ed44c284a5753a612a201cf4885ad2d8da8eee0dc417968db4c6e2f7760e86 Create a fresh private file without overwriting an existing snapshot.
        fn create_new(&mut self) -> Result<fs::File> {
            Ok(fs::File::create_new(&self.target)?)
        }
        // verus-boundary 6d09f92f0c7da15264bc0760fddd1ecf760ee49e4fe31b436950f6a677c76295 Stream the opened file and return the original std::io::copy count and handle.
        fn copy_to(&mut self, mut out: fs::File) -> Result<(fs::File, u64)> {
            let bytes = std::io::copy(&mut self.input, &mut out)?;
            Ok((out, bytes))
        }
        // verus-boundary 98b07f636cf7fcac9a34c48d397d77722bd1dacb1bd72eb830d94e59dd58a22a Read the current source path metadata without following a replaced symlink.
        fn after(&mut self) -> Result<(bool, OutputStamp)> {
            let m = fs::symlink_metadata(self.root.join(self.relative))?;
            Ok((m.is_file(), output_stamp(&m)))
        }
        // verus-boundary 116b0db7d12f1da9e5bba1732fd2cbcb9a14a5c3088934412ec2bf69ffe51461 Set the checked output handle's original permissions.
        fn set_mode(&mut self, out: fs::File, mode: fs::Permissions) -> Result<()> {
            Ok(out.set_permissions(mode)?)
        }
    }
    // verus-boundary c2b2653296bdcbb6be04940a6a894f5a493b130e454bb815463f3ad811a071e6 Bind the original local root, private destination and native relative path to snapshot_file.
    fn snapshot_output(
        root: &std::path::Path,
        private: &std::path::Path,
        path: &str,
    ) -> Result<bool> {
        snapshot_file(&LocalPaths {
            dest: root,
            stage: private,
            relative: std::path::Path::new(path),
        })
    }

    #[test]
    fn worker_archive_snapshot_paths_and_copy() -> Result<()> {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let temp = Scratch::named(&env::temp_dir(), "snapshot-paths")?;
        let root = temp.0.join("root");
        let private = temp.0.join("private");
        let copy = |p| snapshot_output(&root, &private, p);
        let key = "lib/路径/A.olean";
        assert_eq!(
            copy(key).unwrap_err().downcast_ref::<rustix::io::Errno>(),
            Some(&rustix::io::Errno::NOENT)
        );
        fs::create_dir(&root)?;
        assert!(!copy(key)?);
        assert_eq!(copy("").unwrap_err().to_string(), "invalid output path");
        assert_eq!(copy(".").unwrap_err().to_string(), "invalid output file");
        fs::create_dir_all(root.join("lib/路径"))?;
        assert!(!copy(key)?);
        assert_eq!(
            copy("lib/路径").unwrap_err().to_string(),
            "invalid local compiler output"
        );
        symlink("lib", root.join("alias"))?;
        assert!(copy("alias/路径/A.olean").is_err());
        symlink("absent", root.join("link"))?;
        assert!(copy("link").is_err());
        symlink(&root, temp.0.join("other"))?;
        assert!(snapshot_output(&temp.0.join("other"), &private, key).is_err());
        assert!(!private.exists());
        fs::write(root.join(key), b"exact\0bytes")?;
        fs::set_permissions(root.join(key), fs::Permissions::from_mode(0o751))?;
        assert!(copy(key)?);
        assert_eq!(fs::read(private.join(key))?, b"exact\0bytes");
        assert_eq!(
            fs::metadata(private.join(key))?.permissions().mode() & 0o777,
            0o751
        );
        fs::write(root.join(key), "changed")?;
        assert_eq!(
            copy(key)
                .unwrap_err()
                .downcast_ref::<std::io::Error>()
                .unwrap()
                .kind(),
            std::io::ErrorKind::AlreadyExists
        );
        assert_eq!(fs::read(private.join(key))?, b"exact\0bytes");
        Ok(())
    }

    #[test]
    fn worker_archive_snapshot_races_and_first_error() -> Result<()> {
        struct Writer {
            calls: Vec<&'static str>,
            fail: &'static str,
            change: &'static str,
        }
        impl Writer {
            fn hit(&mut self, label: &'static str) -> Result<()> {
                self.calls.push(label);
                if self.fail == label {
                    return Err(label.into());
                }
                Ok(())
            }
            fn original() -> OutputStamp {
                OutputStamp {
                    device: 1,
                    inode: 2,
                    size: 3,
                    mtime: 4,
                    mtime_ns: 5,
                    ctime: 6,
                    ctime_ns: 7,
                }
            }
        }
        impl SnapshotWrite<Value> for Writer {
            type Mode = u32;
            type Output = u8;
            fn before(&mut self) -> Result<(bool, OutputStamp, u32)> {
                self.hit("metadata")?;
                Ok((true, Self::original(), 0o751))
            }
            fn parent(&self) -> bool {
                self.change != "parent"
            }
            fn mkdir(&mut self) -> Result<()> {
                self.hit("mkdir")
            }
            fn space(&mut self, size: u64) -> Result<()> {
                assert_eq!(size, 3);
                self.hit("space")
            }
            fn create_new(&mut self) -> Result<u8> {
                self.hit("create")?;
                Ok(8)
            }
            fn copy_to(&mut self, out: u8) -> Result<(u8, u64)> {
                assert_eq!(out, 8);
                self.hit("copy")?;
                Ok((9, if self.change == "short" { 2 } else { 3 }))
            }
            fn after(&mut self) -> Result<(bool, OutputStamp)> {
                self.hit("recheck")?;
                let mut m = Self::original();
                match self.change {
                    "device" => m.device += 1,
                    "inode" => m.inode += 1,
                    "size" => m.size += 1,
                    "mtime" => m.mtime -= 1,
                    "mtime_ns" => m.mtime_ns -= 1,
                    "ctime" => m.ctime -= 1,
                    "ctime_ns" => m.ctime_ns -= 1,
                    _ => {}
                }
                Ok((self.change != "link", m))
            }
            fn set_mode(&mut self, out: u8, mode: u32) -> Result<()> {
                assert_eq!((out, mode), (9, 0o751));
                self.hit("chmod")
            }
        }
        let steps = [
            "metadata", "mkdir", "space", "create", "copy", "recheck", "chmod",
        ];
        for (i, &fail) in steps.iter().enumerate() {
            let mut io = Writer {
                calls: vec![],
                fail,
                change: "",
            };
            assert_eq!(save_snapshot(&mut io).unwrap_err().to_string(), fail);
            assert_eq!(io.calls, steps[..=i]);
        }
        for change in [
            "parent", "short", "link", "device", "inode", "size", "mtime", "mtime_ns", "ctime",
            "ctime_ns",
        ] {
            let mut io = Writer {
                calls: vec![],
                fail: "",
                change,
            };
            let err = save_snapshot(&mut io).unwrap_err();
            if change == "parent" {
                assert_eq!(err.to_string(), "missing temporary directory");
                assert_eq!(io.calls, steps[..1]);
            } else {
                assert_eq!(err.to_string(), "compiler output changed during snapshot");
                assert_eq!(io.calls, steps[..6]);
            }
        }
        let mut io = Writer {
            calls: vec![],
            fail: "",
            change: "",
        };
        save_snapshot(&mut io)?;
        assert_eq!(io.calls, steps);
        Ok(())
    }

    impl PackedValue for Value {
        type Descriptions = BTreeMap<Vec<u8>, TraceOutputs>;
        // verus-boundary 445dc23c079d8e26fb679e32aafba5a3ea8aac163708d84593ce58bbc5721f94 Look up the exact member key in serde_json without conflating absent and null.
        fn pack_module<'a>(&'a self, name: &str) -> Option<&'a Self> {
            self.get(name)
        }
        // verus-boundary f4cd498c80e88fe83ce93d2f96842a278ab91f4723d4cc761416bd3b9f163b2f Serialize the original build field into a fresh JSON object.
        fn for_build(build: &Self) -> Self {
            json!({"build":build})
        }
        // verus-boundary 66169e3a76c8e222f276c701eaaaca2547e6260a2c2445a348df31272a9db79d Set the selected JSON plugin flag to true.
        fn enable_plugin(&mut self) {
            self["plugin_input"] = json!(true);
        }
        // verus-boundary 12035199631b2aaf5607d62d095b314937e9207f8890d10a26eed89aa81fc7db Copy the selected JSON array under extra_builds.
        fn set_variants(&mut self, extra: &Value) {
            self["extra_builds"] = extra.clone();
        }
        // verus-boundary 79a8c8361ad168a5ed7e8b62ca24bbba102ae3a8092200b093a6759fa5a00461 Serialize the captured paths in native BTreeSet order.
        fn set_paths(&mut self, files: MemberNames) {
            self["paths"] = json!(files);
        }
        // verus-boundary 9f737650106b35eee9803a2e308f4ce2e51f785d3c6e7e68404ea950dc7693cd Allocate an empty native manifest map.
        fn blank() -> Materialized<Self> {
            BTreeMap::new()
        }
        // verus-boundary fa929b3394c6f2191d9d703ee2660d143a828ef13a6cd4500d65787abe8a921c Query the native manifest for the supplied member name.
        fn contains(m: &Materialized<Self>, name: &str) -> bool {
            m.contains_key(name)
        }
        // verus-boundary 75a92c997f486b33b6906b5af9d94beff37b0abf5b1b2efd49e1a7369f95bad3 Insert a completed member under the exact UTF-8 key.
        fn add_entry(m: &mut Materialized<Self>, name: &str, entry: Self) {
            m.insert(name.to_string(), entry);
        }
        // verus-boundary e7506f2311710e6146c4c72c0a613e034e616dd12209ced8fdecca8a3969fb86 Allocate the native index of decoded traces.
        fn descriptions() -> Self::Descriptions {
            BTreeMap::new()
        }
        // verus-boundary 41aa14c8ef61d12a49a4945ea97869c72df51e8c1c2e4f9078d9491102635dff Store the supplied trace under the original path bytes.
        fn describe(d: &mut Self::Descriptions, path: &str, t: TraceOutputs) {
            d.insert(path.as_bytes().to_vec(), t);
        }
        // verus-boundary 713013da9113ed348d3c7493915e43f407dae3a7283a09cf1ae23287e6c55866 Borrow the native set of captured paths for the verified complete_outputs.
        fn complete(
            name: &str,
            entry: &Value,
            files: &MemberNames,
            traces: &Self::Descriptions,
        ) -> bool {
            complete_outputs(
                name,
                entry,
                &files.iter().map(String::as_str).collect::<BTreeSet<_>>(),
                traces,
            )
        }
    }

    struct Packing<'a> {
        root: &'a std::path::Path,
        private: PathBuf,
        scratch: &'a Scratch,
        checks: BackendChecks,
    }
    impl PackIo<Value> for Packing<'_> {
        // verus-boundary cd597ceeb72b5063a0922dac1e5a269a5dd66cbe23948115f4965e9b37b8f4ee Create the fresh private files directory in the original scratch tree.
        fn create(&mut self) -> Result<()> {
            Ok(fs::create_dir(&self.private)?)
        }
        // verus-boundary 3e0a237e79708af36ffaff91a9c471af501ef20b3ca415f1070994a24c66e208 Pass the two roots and unmodified relative path to snapshot_output.
        fn capture(&mut self, path: &str) -> Result<bool> {
            snapshot_output(self.root, &self.private, path)
        }
        // verus-boundary afe5556cd7b572f3b2fab47d614c23b9f8934f0dcefe8da3bfce0dce58ae4d54 Open the private file and decode it through the existing TraceOutputs reader.
        fn trace(&mut self, path: &str) -> Result<Option<TraceOutputs>> {
            Ok(TraceOutputs::read(fs::File::open(self.private.join(path))?))
        }
        // verus-boundary 4ac20da6136194398b56e6f552b4db32ed2bc27f198b9488fc02faed1c74c711 Bind the private root and JSON fields to BackendChecks::collect.
        fn collect(
            &mut self,
            name: &str,
            entry: &Value,
            conditional: bool,
            paths: &Value,
        ) -> Result<()> {
            self.checks
                .collect(&self.private, name, entry, conditional, paths)
        }
        // verus-boundary 0d4f6dd28aaa0c31b6b1a8a69ee277afeb0dbe0d7cb51a2c80cf25a4ed122e0f Move the accumulated checks into BackendChecks::verify with the original scratch root.
        fn finish(&mut self) -> Result<()> {
            std::mem::take(&mut self.checks).verify(&self.scratch.0)
        }
    }

    // verus-boundary a838c6b7b84e83ceaa78718fd03343be8df10638ec0130c01d41ef015d379f08 Bind native paths, the host library extension and backend checks to make_manifest.
    fn pack_manifest(
        root: &std::path::Path,
        scratch: &Scratch,
        modules: &Value,
        members: &[Value],
    ) -> Result<BTreeMap<String, Value>> {
        let mut io = Packing {
            root,
            private: scratch.0.join("files"),
            scratch,
            checks: BackendChecks::default(),
        };
        make_manifest(&mut io, modules, members, env::consts::DLL_EXTENSION)
    }

    #[cfg(test)]
    #[derive(Default)]
    struct PackingProbe {
        calls: Vec<String>,
        fail: Option<usize>,
        unavailable: Option<&'static str>,
        malformed: bool,
    }
    #[cfg(test)]
    impl PackingProbe {
        fn call(&mut self, label: String) -> Result<()> {
            self.calls.push(label.clone());
            if self.fail == Some(self.calls.len()) {
                return Err(label.into());
            }
            Ok(())
        }
    }
    #[cfg(test)]
    impl PackIo<Value> for PackingProbe {
        fn create(&mut self) -> Result<()> {
            self.call("create".into())
        }
        fn capture(&mut self, path: &str) -> Result<bool> {
            self.call(format!("copy {path}"))?;
            Ok(self.unavailable != Some(path))
        }
        fn trace(&mut self, path: &str) -> Result<Option<TraceOutputs>> {
            self.call(format!("read {path}"))?;
            let body: &[u8] = if self.malformed {
                b"["
            } else {
                br#"{"outputs":{"o":["a"],"i":"b","c":"c"}}"#
            };
            Ok(TraceOutputs::read(body))
        }
        fn collect(
            &mut self,
            name: &str,
            entry: &Value,
            conditional: bool,
            paths: &Value,
        ) -> Result<()> {
            assert!(conditional);
            assert_eq!(paths, &entry["paths"]);
            self.call(format!("collect {name}"))
        }
        fn finish(&mut self) -> Result<()> {
            self.call("verify".into())
        }
    }

    #[test]
    fn worker_archive_packing_members_and_order() -> Result<()> {
        let modules = json!({
            "B":{"build":".","plugin_input":true,"extra_builds":["native"],"report":true},
            "A-1._2":{"build":".","plugin_input":1,"extra_builds":false},
            "C":{"build":".","extra_builds":[]}
        });
        let mut io = PackingProbe {
            unavailable: Some("ir/B.bc"),
            ..Default::default()
        };
        let rows = make_manifest(
            &mut io,
            &modules,
            &[json!("B"), json!("A-1._2"), json!("C")],
            "so",
        )?;
        assert_eq!(rows.keys().collect::<Vec<_>>(), ["A-1._2", "B", "C"]);
        let b = &rows["B"];
        assert_eq!(b["plugin_input"], true);
        assert_eq!(b["extra_builds"], json!(["native"]));
        assert!(b.get("report").is_none());
        for name in ["A-1._2", "C"] {
            assert!(
                rows[name].get("extra_builds").is_none()
                    && rows[name].get("plugin_input").is_none()
            );
        }
        let mut expected = vec!["create".to_owned()];
        for name in ["B", "A-1._2", "C"] {
            let paths = declared_inventory::<BTreeSet<String>, Value>(
                name,
                &member_fields(&rows[name]),
                false,
                false,
                "so",
            )?;
            let mut copied = Vec::new();
            for p in paths {
                expected.push(format!("copy {p}"));
                if p == "ir/B.bc" {
                    continue;
                }
                if p.ends_with(".trace") {
                    expected.push(format!("read {p}"));
                }
                copied.push(p);
            }
            assert_eq!(rows[name]["paths"], json!(copied));
            expected.push(format!("collect {name}"));
        }
        expected.push("verify".to_string());
        assert_eq!(io.calls, expected);
        Ok(())
    }

    #[test]
    fn worker_archive_packing_first_error() -> Result<()> {
        let modules = json!({"A":{"build":"."},"Z":null});
        let mut io = PackingProbe::default();
        make_manifest(&mut io, &modules, &[json!("A")], "so")?;
        for (i, label) in io.calls.iter().enumerate() {
            let mut failed = PackingProbe {
                fail: Some(i + 1),
                ..Default::default()
            };
            let err = make_manifest(&mut failed, &modules, &[json!("A")], "so").unwrap_err();
            assert_eq!(err.to_string(), *label);
            assert_eq!(failed.calls, io.calls[..=i]);
        }
        for (members, expected) in [
            (vec![], "empty compiler archive"),
            (vec![json!(1)], "invalid unit member"),
            (vec![json!("A..B")], "invalid or repeated compiler module"),
            (vec![json!("Ω")], "invalid or repeated compiler module"),
            (vec![json!("missing")], "missing compiler module"),
            (vec![json!("Z")], "invalid build"),
            (
                vec![json!("A"), json!("A")],
                "invalid or repeated compiler module",
            ),
        ] {
            let mut failed = PackingProbe::default();
            assert_eq!(
                make_manifest(&mut failed, &modules, &members, "so")
                    .unwrap_err()
                    .to_string(),
                expected
            );
            if members.len() == 2 {
                assert_eq!(failed.calls, io.calls[..io.calls.len() - 1]);
            } else {
                assert_eq!(failed.calls, ["create"]);
            }
        }
        Ok(())
    }

    #[test]
    fn worker_archive_packing_trace_and_completeness() -> Result<()> {
        let mut io = PackingProbe {
            unavailable: Some("x.trace"),
            ..Default::default()
        };
        let (files, traces) = capture_files(
            &mut io,
            vec![
                ".trace".into(),
                "x.trace".into(),
                "Ω.trace".into(),
                "Ω.trace.hash".into(),
                "x".into(),
            ],
        )?;
        assert_eq!(files.len(), 4);
        assert_eq!(traces.len(), 2);
        assert_eq!(
            io.calls,
            [
                "copy .trace",
                "read .trace",
                "copy x.trace",
                "copy Ω.trace",
                "read Ω.trace",
                "copy Ω.trace.hash",
                "copy x"
            ]
        );
        for (unavailable, malformed) in [
            (Some("lib/lean/A.trace"), false),
            (Some("ir/A.c.hash"), false),
            (None, true),
        ] {
            let mut failed = PackingProbe {
                unavailable,
                malformed,
                ..Default::default()
            };
            let err = make_manifest(
                &mut failed,
                &json!({"A":{"build":"."}}),
                &[json!("A"), json!("unknown")],
                "so",
            )
            .unwrap_err();
            assert_eq!(err.to_string(), "incomplete compiler outputs for A");
            assert_eq!(failed.calls.last().unwrap(), "copy lib/lean/A.trace.hash");
        }
        Ok(())
    }

    struct CompilerTar<'a> {
        scratch: &'a Scratch,
        tar: tar::Builder<flate2::write::GzEncoder<fs::File>>,
    }
    // verus-boundary d06e56f7ca39157c65f2dbfa2dfe264152d15ed597915d5feaecc0376a233767 Initialize the native GNU tar header with the supplied size and mode and zero mtime.
    fn output_header(size: u64, mode: u32) -> tar::Header {
        let mut h = tar::Header::new_gnu();
        h.set_mode(mode);
        h.set_size(size);
        h.set_mtime(0);
        h
    }
    impl<'a> ArchiveSink<Value> for CompilerTar<'a> {
        type File = fs::File;
        type Encoder = flate2::write::GzEncoder<fs::File>;
        type Sizes = &'a mut BTreeMap<String, u64>;
        // verus-boundary cd06c682d6d984d30dbdc2c91182d9c7c5b82455b21c9f1533ba327b0e8afaf6 Serialize the original ordered manifest through serde_json.
        fn encode(manifest: &Materialized<Value>) -> Result<Vec<u8>> {
            Ok(serde_json::to_vec(manifest)?)
        }
        // verus-boundary 0623ea5128ade4901f790fa15ffa1fe6b5ca6dd531b3bed8c5abb8f113c760ec Append the supplied manifest bytes to the native tar writer.
        fn manifest(&mut self, name: &str, mode: u32, bytes: &[u8]) -> Result<()> {
            Ok(self
                .tar
                .append_data(&mut output_header(bytes.len() as u64, mode), name, bytes)?)
        }
        // verus-boundary ff1415797983cb46545829941a7c892f6a29be29765a926938b18762d412ec1e Open the private snapshot and read the file size and Unix mode.
        fn open(&mut self, name: &str) -> Result<(fs::File, u64, u32)> {
            use std::os::unix::fs::PermissionsExt;
            let file = fs::File::open(self.scratch.0.join("files").join(name))?;
            let info = file.metadata()?;
            Ok((file, info.len(), info.permissions().mode()))
        }
        // verus-boundary 5cb5ee2a112c9bfacdb0b017f0792955af519bff896ff4aeda5d89c94041ef7e Append the opened file to the native tar writer with the selected size and mode.
        fn append(&mut self, name: &str, file: fs::File, len: u64, mode: u32) -> Result<()> {
            Ok(self
                .tar
                .append_data(&mut output_header(len, mode), name, file)?)
        }
        // verus-boundary 0bdcf9bb9d8704701159fbf3853ec321fb5f3aa6e4084fcb5dd38c1a50c04ac1 Flush the native gzip stream before measuring it.
        fn flush(&mut self) -> Result<()> {
            use std::io::Write;
            Ok(self.tar.get_mut().flush()?)
        }
        // verus-boundary e326615e13cd7584b7e4d4f8c6f27ecfcb301222990fda97f3f00ee24495f646 Read the current length of the compressed output file.
        fn bytes(&mut self) -> Result<u64> {
            Ok(self.tar.get_mut().get_ref().metadata()?.len())
        }
        // verus-boundary 27ca5b6f58a12d7aa0a6624ae535fe28792b2cfe0fd577271076addd3b036bb2 Insert the measured byte delta under the original module key.
        fn charge(s: &mut Self::Sizes, name: &String, bytes: u64) {
            s.insert(name.clone(), bytes);
        }
        // verus-boundary 044a9c4e695d09386cbd3c84866aee72fc5121047b3636c08695a98a1bc08f5e Close the native tar stream and return its gzip encoder.
        fn close(self) -> Result<Self::Encoder> {
            Ok(self.tar.into_inner()?)
        }
        // verus-boundary 2fbc60a95d33f8aae858f1c758c52d6fce492f6c50e8dbad1848ae54b170b36e Finish the native gzip stream and propagate the trailer write error.
        fn finish(encoder: Self::Encoder) -> Result<()> {
            encoder.finish()?;
            Ok(())
        }
    }
    // verus-boundary a57119b5c5d618030fee4b86486c1760ba01290bef8ccda289b2e2526aba950b Open outputs.gz exclusively with the original filename, zero mtime and fast compression, then bind the optional size map to emit_archive.
    fn write_compiler_archive(
        scratch: &Scratch,
        manifest: &BTreeMap<String, Value>,
        key: &str,
        mut sizes: Option<&mut BTreeMap<String, u64>>,
    ) -> Result<PathBuf> {
        let path = scratch.0.join("outputs.gz");
        let writer = flate2::GzBuilder::new()
            .filename(key)
            .mtime(0)
            .write(fs::File::create_new(&path)?, flate2::Compression::fast());
        let target = CompilerTar {
            scratch,
            tar: tar::Builder::new(writer),
        };
        emit_archive(target, manifest, &mut sizes.as_deref_mut())?;
        Ok(path)
    }

    #[test]
    fn worker_archive_writer_format_and_sizes() -> Result<()> {
        use std::io::Read;
        use std::os::unix::fs::PermissionsExt;
        let manifest = BTreeMap::from([
            ("Z".into(), json!({"paths":["z"]})),
            ("A".into(), json!({"paths":["b","a"]})),
        ]);
        for measure in [false, true] {
            let dir = Scratch::named(&env::temp_dir(), "writer-format")?;
            let files = dir.0.join("files");
            fs::create_dir(&files)?;
            for name in ["z", "a", "b"] {
                fs::write(files.join(name), name)?;
                fs::set_permissions(files.join(name), fs::Permissions::from_mode(0o1750))?;
            }
            let mut sizes = BTreeMap::from([("keep".to_string(), 7)]);
            let path =
                write_compiler_archive(&dir, &manifest, "key", measure.then_some(&mut sizes))?;
            assert_eq!(path, dir.0.join("outputs.gz"));
            assert_eq!(sizes["keep"], 7);
            if measure {
                assert_eq!(sizes.len(), 3);
                assert!(sizes["A"] > 0 && sizes["Z"] > 0);
                assert!(sizes["A"] + sizes["Z"] < fs::metadata(&path)?.len());
            } else {
                assert_eq!(sizes.len(), 1);
            }
            let raw = fs::read(&path)?;
            let decoder = flate2::read::GzDecoder::new(raw.as_slice());
            let header = decoder.header().unwrap();
            assert_eq!(header.filename(), Some(b"key".as_slice()));
            assert_eq!(header.mtime(), 0);
            let mut tar = tar::Archive::new(decoder);
            let mut rows = Vec::new();
            for item in tar.entries()? {
                let mut e = item?;
                let name = e.path()?.into_owned();
                assert_eq!(e.header().mtime()?, 0);
                assert_eq!(
                    e.header().mode()?,
                    if rows.is_empty() { 0o644 } else { 0o750 }
                );
                let mut bytes = Vec::new();
                e.read_to_end(&mut bytes)?;
                assert_eq!(bytes.len() as u64, e.header().size()?);
                rows.push((name, bytes));
            }
            assert_eq!(
                rows,
                vec![
                    (
                        PathBuf::from("shard-members.json"),
                        serde_json::to_vec(&manifest)?
                    ),
                    ("b".into(), vec![b'b']),
                    ("a".into(), vec![b'a']),
                    ("z".into(), vec![b'z'])
                ]
            );
            assert_eq!(
                write_compiler_archive(&dir, &manifest, "key", None)
                    .unwrap_err()
                    .downcast_ref::<std::io::Error>()
                    .unwrap()
                    .kind(),
                std::io::ErrorKind::AlreadyExists
            );
            assert_eq!(fs::read(&path)?, raw);
        }
        Ok(())
    }

    #[test]
    fn worker_archive_writer_partial_sizes_and_paths() -> Result<()> {
        for (bad, reason) in [
            (json!({}), "missing paths"),
            (json!({"paths":[false]}), "invalid file name"),
            (json!({"paths":["missing",false]}), "missing"),
        ] {
            let scratch = Scratch::named(&env::temp_dir(), "writer-partial")?;
            let manifest = BTreeMap::from([
                ("A".to_string(), json!({"paths":[]})),
                ("B".to_string(), bad),
                ("C".to_string(), json!({"paths":[]})),
            ]);
            let mut sizes = BTreeMap::new();
            let err =
                write_compiler_archive(&scratch, &manifest, "key", Some(&mut sizes)).unwrap_err();
            if reason == "missing" {
                assert_eq!(
                    err.downcast_ref::<std::io::Error>().unwrap().kind(),
                    std::io::ErrorKind::NotFound
                );
            } else {
                assert_eq!(err.to_string(), reason);
            }
            assert_eq!(sizes.keys().collect::<Vec<_>>(), ["A"]);
            assert!(scratch.0.join("outputs.gz").is_file());
        }
        Ok(())
    }

    #[test]
    fn worker_archive_writer_first_error_and_measurement() -> Result<()> {
        use std::collections::VecDeque;
        struct Sink<'a> {
            calls: &'a mut Vec<&'static str>,
            fail: usize,
            counts: VecDeque<u64>,
        }
        impl Sink<'_> {
            fn log(&mut self, step: &'static str) -> Result<()> {
                self.calls.push(step);
                if self.calls.len() == self.fail {
                    return Err(step.into());
                }
                Ok(())
            }
        }
        impl ArchiveSink<Value> for Sink<'_> {
            type File = String;
            type Encoder = Self;
            type Sizes = BTreeMap<String, u64>;
            fn encode(m: &Materialized<Value>) -> Result<Vec<u8>> {
                if m.is_empty() {
                    Ok(vec![])
                } else {
                    Ok(vec![5])
                }
            }
            fn manifest(&mut self, name: &str, mode: u32, bytes: &[u8]) -> Result<()> {
                assert_eq!(
                    (name, mode, bytes),
                    ("shard-members.json", 0o644, [5].as_slice())
                );
                self.log("header")
            }
            fn open(&mut self, name: &str) -> Result<(String, u64, u32)> {
                self.log("open")?;
                Ok((name.to_owned(), 84, 0o100754))
            }
            fn append(&mut self, name: &str, file: String, len: u64, mode: u32) -> Result<()> {
                assert_eq!(name, file);
                assert_eq!((len, mode), (84, 0o754));
                self.log("append")
            }
            fn flush(&mut self) -> Result<()> {
                self.log("flush")
            }
            fn bytes(&mut self) -> Result<u64> {
                self.log("bytes")?;
                Ok(self.counts.pop_front().unwrap())
            }
            fn charge(s: &mut Self::Sizes, name: &String, bytes: u64) {
                s.insert(name.clone(), bytes);
            }
            fn close(mut self) -> Result<Self> {
                self.log("tar")?;
                Ok(self)
            }
            fn finish(mut encoder: Self) -> Result<()> {
                encoder.log("finish")
            }
        }
        let rows = BTreeMap::from([
            ("A".into(), json!({"paths":["a"]})),
            ("B".into(), json!({"paths":[]})),
        ]);
        let expected = [
            "header", "flush", "bytes", "open", "append", "flush", "bytes", "flush", "bytes",
            "tar", "finish",
        ];
        for fail in 1..=expected.len() + 1 {
            let mut calls = Vec::new();
            let mut sizes = Some(BTreeMap::new());
            let sink = Sink {
                calls: &mut calls,
                fail,
                counts: VecDeque::from([17, 40, 40]),
            };
            let result = emit_archive(sink, &rows, &mut sizes);
            if fail <= expected.len() {
                assert_eq!(result.unwrap_err().to_string(), expected[fail - 1]);
                assert_eq!(calls, expected[..fail]);
            } else {
                result?;
                assert_eq!(calls, expected);
            }
            let table = sizes.unwrap();
            assert_eq!(table.get("A").copied(), (fail > 7).then_some(23));
            assert_eq!(table.get("B").copied(), (fail > 9).then_some(0));
        }
        let mut calls = Vec::new();
        let mut sizes = Some(BTreeMap::new());
        let sink = Sink {
            calls: &mut calls,
            fail: 0,
            counts: VecDeque::from([17, 40, 39]),
        };
        assert_eq!(
            emit_archive(sink, &rows, &mut sizes)
                .unwrap_err()
                .to_string(),
            "compiler archive shrank"
        );
        assert_eq!(calls, expected[..9]);
        assert_eq!(sizes.unwrap(), BTreeMap::from([("A".into(), 23)]));
        calls.clear();
        let sink = Sink {
            calls: &mut calls,
            fail: 0,
            counts: VecDeque::new(),
        };
        emit_archive(sink, &rows, &mut None)?;
        assert_eq!(calls, ["header", "open", "append", "tar", "finish"]);
        calls.clear();
        let sink = Sink {
            calls: &mut calls,
            fail: 0,
            counts: VecDeque::new(),
        };
        assert_eq!(
            emit_archive(sink, &BTreeMap::new(), &mut None)
                .unwrap_err()
                .to_string(),
            "compiler manifest exceeds limit"
        );
        assert!(calls.is_empty());
        Ok(())
    }

    impl UnitRoute<Value> for ArchiveSources {
        type Dest = PathBuf;
        // verus-boundary 0f6fbf0f4c4607aa25d3ff56c1fb2fecf50b195cb31b272b221f06e6c40e76e8 Run the existing compiler worker authorization at the selected publication entry.
        fn worker(&mut self) -> Result<()> {
            crate::module_publication::runtime::check_compiler_worker()
        }
        // verus-boundary d1611163d1cd2a881d9970fbf8f2c8e13ff4e5fd25dfd5ccf86c38d33896fe97 Resolve the local destination with the native path implementation.
        fn absolute(&mut self, arg: &OsString) -> Result<PathBuf> {
            Ok(std::path::absolute(arg)?)
        }
        // verus-boundary f943b553d19feceecb70ac8282423f24b68daffddc184908a6732b3e61843d05 Borrow the unit key only when the OS string is UTF-8.
        fn key(arg: &OsString) -> Option<&str> {
            arg.to_str()
        }
        // verus-boundary 0d70f61eadfa974a8a4029ee5c05ce3b240a20dc86d0abdd244230d7b1fbef54 Call pending_unit with the supplied plan, raw receipts and key.
        fn pending(&mut self, plan: &Value, receipts: &Value, key: &str) -> Result<Value> {
            crate::compiler_receipts::runtime::pending_unit(plan, receipts, key)
        }
        // verus-boundary 82363a5c8fd4be410219a830887012a054e0202170101b5fd2c976947699cc28 Bind the CLI's original no-op callback to save_unit with the resolved inputs.
        fn pack(
            &mut self,
            source: &str,
            plan: &Value,
            modules: &Value,
            row: Value,
            key: &str,
            dest: Option<PathBuf>,
        ) -> Result<Value> {
            save_unit(source, plan, modules, row, key, dest, |_, _, _| Ok(()))
        }
    }
    // verus-boundary 5e78cdf29045ce25dd449b0940fe2ebc9ead7f7d776667c24827b057d1bf7970 Forward the CLI arguments and publication flag to route_unit.
    fn pack_unit(args: &[OsString], publish: bool) -> Result<Value> {
        route_unit(&mut ArchiveSources, args, publish)
    }

    #[cfg(test)]
    impl UnitRoute<Value> for ArchiveProbe {
        type Dest = PathBuf;
        fn worker(&mut self) -> Result<()> {
            self.hit("worker")
        }
        fn absolute(&mut self, arg: &OsString) -> Result<PathBuf> {
            self.hit("absolute")?;
            assert_eq!(arg, "dest");
            Ok("/dest".into())
        }
        fn key(arg: &OsString) -> Option<&str> {
            ArchiveSources::key(arg)
        }
        fn pending(&mut self, plan: &Value, receipts: &Value, key: &str) -> Result<Value> {
            self.hit("pending")?;
            assert_eq!(plan["compiler_dag"], "dag");
            assert_eq!(receipts, &json!({"raw":7}));
            assert_eq!(key, "key");
            Ok(json!("pending row"))
        }
        fn pack(
            &mut self,
            source: &str,
            plan: &Value,
            modules: &Value,
            row: Value,
            key: &str,
            dest: Option<PathBuf>,
        ) -> Result<Value> {
            self.hit("save")?;
            assert_eq!(source, "source");
            assert_eq!(plan["compiler_dag"], "dag");
            assert_eq!(modules, "modules");
            assert_eq!(row, "pending row");
            assert_eq!(key, "key");
            Ok(json!({"dest":dest}))
        }
    }
    #[test]
    fn worker_archive_unit_route_and_first_error() -> Result<()> {
        use std::os::unix::ffi::OsStringExt;
        let dir = Scratch::named(&env::temp_dir(), "archive-unit-route")?;
        let mut args = [
            OsString::from("plan"),
            dir.0.join("r").into_os_string(),
            OsString::from("key"),
            OsString::from("dest"),
        ];
        fs::write(&args[1], br#"{"raw":7}"#)?;
        for publish in [true, false] {
            let len = if publish { 3 } else { 4 };
            let first = if publish { "worker" } else { "absolute" };
            let seq = [first, "plan", "receipts", "pending", "modules", "save"];
            for bad in [0, 2, 7 - len] {
                let mut io = ArchiveProbe::default();
                assert_eq!(
                    route_unit(&mut io, &args[..bad], publish)
                        .unwrap_err()
                        .to_string(),
                    "expected pack-compiler-unit PLAN RECEIPTS UNIT DESTINATION or publish-compiler-unit PLAN RECEIPTS UNIT"
                );
                assert!(io.calls.is_empty());
            }
            args[2] = OsString::from_vec(vec![0xff]);
            let mut io = ArchiveProbe::default();
            assert_eq!(
                route_unit(&mut io, &args[..len], publish)
                    .unwrap_err()
                    .to_string(),
                "invalid compiler unit"
            );
            assert_eq!(io.calls, [first, "plan"]);
            args[2] = OsString::from("key");
            for (i, &step) in seq.iter().enumerate() {
                let mut io = ArchiveProbe {
                    fail: Some(step),
                    ..Default::default()
                };
                assert_eq!(
                    route_unit(&mut io, &args[..len], publish)
                        .unwrap_err()
                        .to_string(),
                    step
                );
                assert_eq!(io.calls, seq[..=i]);
            }
            let mut io = ArchiveProbe::default();
            assert_eq!(
                route_unit(&mut io, &args[..len], publish)?,
                if publish {
                    json!({"dest":null})
                } else {
                    json!({"dest":"/dest"})
                }
            );
            assert_eq!(io.calls, seq);
        }
        Ok(())
    }

    struct UnitFiles;
    impl<F> UnitStore<Value, F> for UnitFiles
    where
        F: FnOnce(&std::path::Path, &std::path::Path, &BTreeMap<String, Value>) -> Result<()>,
    {
        type Path = PathBuf;
        type Scratch = Scratch;
        // verus-boundary 133eece30aedfcf05c82e29faeaed41ada771e1fdff6c1d6736a6369f00a281e Query the local destination using try_exists and preserve its IO error.
        fn exists(&mut self, dest: &PathBuf) -> Result<bool> {
            Ok(dest.try_exists()?)
        }
        // verus-boundary c69a3acabf17039a1ab6fa4f750cadfd1ece8d86fcf8fe097b0979ae1f45ed5c Read the .lake directory flag without following a symlink.
        fn lake(&mut self) -> Result<bool> {
            Ok(fs::symlink_metadata(".lake")?.is_dir())
        }
        // verus-boundary 080b05f29c81e4742ba405046f469c48778dcbe92a160524deabb3589849118a Borrow and own the optional native destination parent.
        fn parent(path: &PathBuf) -> Option<PathBuf> {
            path.parent().map(std::path::Path::to_path_buf)
        }
        // verus-boundary 98201a53d900a4f2f365f96a958e7e30c4901aeed7820fe82aed56e7f802e33e Join .lake under the process working directory.
        fn default_parent(&mut self) -> Result<PathBuf> {
            Ok(env::current_dir()?.join(".lake"))
        }
        // verus-boundary edc22703c3a16e03be75d1036b30fe916e1314c8fa1e794d29c183587715c0df Create the original private packing scratch in the selected directory.
        fn scratch(&mut self, parent: &PathBuf) -> Result<Scratch> {
            Scratch::named(parent, "lean-compiler-pack")
        }
        // verus-boundary 79ded2a5f6e3e65a2b4c5138c4a093bd68ef82f12c2c92c85f57726a063d569b Resolve the original .lake/build path at the point of capture.
        fn root(&mut self) -> Result<PathBuf> {
            Ok(env::current_dir()?.join(".lake/build"))
        }
        // verus-boundary 564bc09ba2a2450b9442b9c9f25ad98e416646478bce338721139691326eee1d Pass the checked member slice and snapshot locations to pack_manifest.
        fn manifest(
            &mut self,
            root: &PathBuf,
            temp: &Scratch,
            modules: &Value,
            members: &[Value],
        ) -> Result<Materialized<Value>> {
            pack_manifest(root, temp, modules, members)
        }
        // verus-boundary 1b4c146e69ed1eaa50ddafe31b24756ec3cd43dffe8c6e5733995442dd10aa5d Bind the unit key and manifest to write_compiler_archive without module measurements.
        fn archive(
            &mut self,
            temp: &Scratch,
            rows: &Materialized<Value>,
            key: &str,
        ) -> Result<PathBuf> {
            write_compiler_archive(temp, rows, key, None)
        }
        // verus-boundary 231730146131ea22362390d47414c417ac06210c55e5a0c8e9efe0f607434a03 Stream the file into SHA-256 and return the physical byte count and lowercase digest.
        fn hash(&mut self, file: &PathBuf) -> Result<(u64, String)> {
            let mut digest = Sha256::new();
            let bytes = std::io::copy(&mut fs::File::open(file)?, &mut digest)?;
            Ok((bytes, format!("{:x}", digest.finalize())))
        }
        // verus-boundary 8cbab3d006ffbf1195f819d41697c8ca6770f2356e4a7688cac7167da333341c Assign the original JSON bytes, sha256 and version fields without modifying cache_id.
        fn describe(row: &mut Value, bytes: u64, digest: String, version: &Value) {
            row["bytes"] = json!(bytes);
            row["sha256"] = json!(digest);
            row["version"] = version.clone();
        }
        // verus-boundary 042c54f78bcd13a07d1a1761f604964e8cb2010d8348f9a31ac9b4b6726599b8 Check the original source against the checkout through verify_checkout.
        fn checkout(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }
        // verus-boundary bd9a21afa778a3fcdc962aeff87bc094162e971a1577da7093cb9b27200a5c35 Invoke the supplied FnOnce on the build root, private files directory and exact manifest.
        fn before(
            &mut self,
            hook: F,
            root: &PathBuf,
            temp: &Scratch,
            rows: &Materialized<Value>,
        ) -> Result<()> {
            hook(root, &temp.0.join("files"), rows)
        }
        // verus-boundary fe450c2be6357951cb737bb782e6e183944fe4c82f0827c0956d68bd5044e0d9 Create the native hard link and propagate its error.
        fn link(&mut self, file: &PathBuf, dest: &PathBuf) -> Result<()> {
            Ok(fs::hard_link(file, dest)?)
        }
        // verus-boundary 714bf4016ab3e75e8efb449b999b793880c46d6330a00ede66aebb3e14567269 Read the required sha256 string using the existing field diagnostic.
        fn checksum(row: &Value) -> Result<&str> {
            field(row, "sha256")
        }
        // verus-boundary 93c104217858723e965729a3a083319104442f2f283f8c6feb9bb905f9cc522d Forward the chosen unit cache address and the measured artifact to cache_put.
        fn put(
            &mut self,
            kind: &str,
            id: &str,
            digest: &str,
            bytes: u64,
            file: &PathBuf,
        ) -> Result<()> {
            cache_put(kind, id, digest, bytes, file)
        }
        // verus-boundary 34cf46a6fb5847e7676160a2cbb213105e56ba1b692ef39e287d095cc389d33a Write the supplied version into the JSON receipt.
        fn version(row: &mut Value, value: &str) {
            row["version"] = json!(value);
        }
    }
    // verus-boundary b2f4f1334c3a23282522d49186ede7139fc6a0ecec0f7b63b83d4db3450cc335 Bind the original paths, row, key and FnOnce hook to store_unit.
    pub(crate) fn save_unit(
        source: &str,
        plan: &Value,
        modules: &Value,
        row: Value,
        key: &str,
        dest: Option<PathBuf>,
        before_save: impl FnOnce(
            &std::path::Path,
            &std::path::Path,
            &BTreeMap<String, Value>,
        ) -> Result<()>,
    ) -> Result<Value> {
        store_unit(
            &mut UnitFiles,
            source,
            plan,
            modules,
            row,
            key,
            dest,
            before_save,
        )
    }

    #[cfg(test)]
    struct SaveProbe<'a> {
        base: &'a std::path::Path,
        calls: Vec<&'static str>,
        fail: Option<&'static str>,
        invalid_lake: bool,
        cached: Option<String>,
    }
    #[cfg(test)]
    impl<'a> SaveProbe<'a> {
        fn new(base: &'a std::path::Path) -> Self {
            Self {
                base,
                calls: vec![],
                fail: None,
                invalid_lake: false,
                cached: None,
            }
        }
        fn hit(&mut self, label: &'static str) -> Result<()> {
            self.calls.push(label);
            if self.fail == Some(label) {
                return Err(label.into());
            }
            Ok(())
        }
        fn save(&mut self, row: Value, dest: Option<PathBuf>, deny: bool) -> Result<Value> {
            let expected = self.base.join("build");
            store_unit(
                self,
                "source",
                &json!({"version":"tag"}),
                &json!("modules"),
                row,
                "key",
                dest,
                move |root: &std::path::Path,
                      files: &std::path::Path,
                      manifest: &Materialized<Value>| {
                    assert_eq!(root, expected);
                    drop(expected);
                    assert!(files.is_dir());
                    assert_eq!(files.file_name().unwrap(), "files");
                    assert_eq!(manifest["A"], "entry");
                    if deny {
                        return Err("trace changed".into());
                    }
                    Ok(())
                },
            )
        }
    }

    #[cfg(test)]
    impl<F> UnitStore<Value, F> for SaveProbe<'_>
    where
        F: FnOnce(&std::path::Path, &std::path::Path, &Materialized<Value>) -> Result<()>,
    {
        type Path = PathBuf;
        type Scratch = Scratch;
        fn exists(&mut self, dest: &PathBuf) -> Result<bool> {
            self.hit("exists")?;
            <UnitFiles as UnitStore<Value, F>>::exists(&mut UnitFiles, dest)
        }
        fn lake(&mut self) -> Result<bool> {
            self.hit("lake")?;
            Ok(!self.invalid_lake)
        }
        fn parent(p: &PathBuf) -> Option<PathBuf> {
            <UnitFiles as UnitStore<Value, F>>::parent(p)
        }
        fn default_parent(&mut self) -> Result<PathBuf> {
            self.hit("parent")?;
            Ok(self.base.to_path_buf())
        }
        fn scratch(&mut self, parent: &PathBuf) -> Result<Scratch> {
            self.hit("scratch")?;
            assert_eq!(parent, self.base);
            <UnitFiles as UnitStore<Value, F>>::scratch(&mut UnitFiles, parent)
        }
        fn root(&mut self) -> Result<PathBuf> {
            self.hit("root")?;
            Ok(self.base.join("build"))
        }
        fn manifest(
            &mut self,
            root: &PathBuf,
            temp: &Scratch,
            modules: &Value,
            members: &[Value],
        ) -> Result<Materialized<Value>> {
            self.hit("manifest")?;
            assert_eq!(*root, self.base.join("build"));
            assert_eq!(modules, "modules");
            assert_eq!(members, &[json!("A")]);
            fs::create_dir(temp.0.join("files"))?;
            Ok(BTreeMap::from([("A".into(), json!("entry"))]))
        }
        fn archive(
            &mut self,
            temp: &Scratch,
            rows: &Materialized<Value>,
            key: &str,
        ) -> Result<PathBuf> {
            self.hit("archive")?;
            assert_eq!(rows["A"], "entry");
            assert_eq!(key, "key");
            let file = temp.0.join("outputs.gz");
            fs::write(&file, b"archive")?;
            Ok(file)
        }
        fn hash(&mut self, file: &PathBuf) -> Result<(u64, String)> {
            self.hit("hash")?;
            <UnitFiles as UnitStore<Value, F>>::hash(&mut UnitFiles, file)
        }
        fn describe(row: &mut Value, bytes: u64, digest: String, version: &Value) {
            <UnitFiles as UnitStore<Value, F>>::describe(row, bytes, digest, version)
        }
        fn checkout(&mut self, source: &str) -> Result<()> {
            assert_eq!(source, "source");
            self.hit("checkout")
        }
        fn before(
            &mut self,
            hook: F,
            root: &PathBuf,
            temp: &Scratch,
            rows: &Materialized<Value>,
        ) -> Result<()> {
            self.hit("hook")?;
            UnitFiles.before(hook, root, temp, rows)
        }
        fn link(&mut self, file: &PathBuf, dest: &PathBuf) -> Result<()> {
            self.hit("link")?;
            <UnitFiles as UnitStore<Value, F>>::link(&mut UnitFiles, file, dest)
        }
        fn checksum(row: &Value) -> Result<&str> {
            <UnitFiles as UnitStore<Value, F>>::checksum(row)
        }
        fn put(
            &mut self,
            kind: &str,
            id: &str,
            digest: &str,
            bytes: u64,
            file: &PathBuf,
        ) -> Result<()> {
            self.hit("put")?;
            assert_eq!(kind, "unit");
            assert_eq!(bytes, 7);
            assert_eq!(digest, format!("{:x}", Sha256::digest(b"archive")));
            assert_eq!(fs::read(file)?, b"archive");
            self.cached = Some(id.to_string());
            Ok(())
        }
        fn version(row: &mut Value, value: &str) {
            <UnitFiles as UnitStore<Value, F>>::version(row, value)
        }
    }

    #[test]
    fn worker_archive_unit_save_destinations() -> Result<()> {
        let temp = Scratch::named(&env::temp_dir(), "save-targets")?;
        let dest = temp.0.join("unit.gz");
        for (id, expected) in [
            (json!(null), "key"),
            (json!(7), "key"),
            (json!(""), ""),
            (json!("v3"), "v3"),
        ] {
            let mut io = SaveProbe::new(&temp.0);
            let row = io.save(json!({"members":["A"],"cache_id":id}), None, false)?;
            assert_eq!(io.cached.as_deref(), Some(expected));
            assert_eq!(
                row,
                json!({"members":["A"],"cache_id":id,"version":"actions-cache","bytes":7,"sha256":format!("{:x}",Sha256::digest(b"archive"))})
            );
        }
        let mut io = SaveProbe::new(&temp.0);
        let row = io.save(json!({"members":["A"]}), Some(dest.clone()), false)?;
        assert_eq!(row["version"], "tag");
        assert_eq!(row["bytes"], 7);
        let bytes = fs::read(&dest)?;
        assert_eq!(bytes, b"archive");
        assert_eq!(row["sha256"], format!("{:x}", Sha256::digest(&bytes)));
        assert_eq!(io.cached, None);
        io.calls.clear();
        let err = io.save(json!({}), Some(dest.clone()), false).unwrap_err();
        assert_eq!(
            err.to_string(),
            "occupied destination or invalid Lake directory"
        );
        assert_eq!(io.calls, ["exists"]);
        assert_eq!(fs::read(&dest)?, bytes);
        io.calls.clear();
        io.invalid_lake = true;
        assert_eq!(
            io.save(json!({}), None, false).unwrap_err().to_string(),
            "occupied destination or invalid Lake directory"
        );
        assert_eq!(io.calls, ["lake"]);
        io.calls.clear();
        io.invalid_lake = false;
        assert_eq!(
            io.save(json!({}), None, false).unwrap_err().to_string(),
            "missing unit members"
        );
        assert_eq!(io.calls, ["lake", "parent", "scratch", "root"]);
        Ok(())
    }

    #[test]
    fn worker_archive_unit_save_hook_and_first_error() -> Result<()> {
        let temp = Scratch::named(&env::temp_dir(), "save-hook")?;
        let target = temp.0.join("unit.gz");
        for dest in [None, Some(target.clone())] {
            let steps = if dest.is_some() {
                [
                    "exists", "lake", "scratch", "root", "manifest", "archive", "hash", "checkout",
                    "hook", "link",
                ]
            } else {
                [
                    "lake", "parent", "scratch", "root", "manifest", "archive", "hash", "checkout",
                    "hook", "put",
                ]
            };
            for (i, &fail) in steps.iter().enumerate() {
                let mut io = SaveProbe::new(&temp.0);
                io.fail = Some(fail);
                assert_eq!(
                    io.save(json!({"members":["A"]}), dest.clone(), false)
                        .unwrap_err()
                        .to_string(),
                    fail
                );
                assert_eq!(io.calls, steps[..=i]);
                assert!(io.cached.is_none());
                assert!(!target.exists());
            }
            let mut io = SaveProbe::new(&temp.0);
            assert_eq!(
                io.save(json!({"members":["A"]}), dest, true)
                    .unwrap_err()
                    .to_string(),
                "trace changed"
            );
            assert_eq!(io.calls, steps[..9]);
            assert!(io.cached.is_none());
            assert!(!target.exists());
        }
        Ok(())
    }

    struct ShardPublisher {
        source: String,
        version: String,
        lane: usize,
        count: usize,
        stager: PathBuf,
    }

    impl ShardPublisher {
        fn new(plan: &Value, group: &str, lane: &OsString) -> Result<Self> {
            crate::module_publication::runtime::check_compiler_worker()?;
            let lane = lane.to_str().ok_or("invalid lane")?.parse::<usize>()?;
            let lanes = plan["lanes"].as_array().ok_or("missing compiler lanes")?;
            let mut owners = Vec::new();
            for (index, names) in lanes.iter().enumerate() {
                for name in names.as_array().ok_or("invalid lane")? {
                    if name == group {
                        owners.push(index);
                    }
                }
            }
            if !owns_shard(lane, lanes.len(), owners.contains(&lane), owners.len() == 1) {
                return Err("compiler shard not assigned to this lane".into());
            }
            let stager = PathBuf::from(
                env::var_os("TRURETURING_COMPILER_SHARD_STAGER")
                    .ok_or("missing protected shard stager")?,
            );
            if !stager.is_absolute() || !stager.is_file() {
                return Err("invalid compiler shard stager".into());
            }
            Ok(Self {
                source: field(plan, "source")?.into(),
                version: field(plan, "version")?.into(),
                lane,
                count: lanes.len(),
                stager,
            })
        }

        fn stage(
            &self,
            name: &str,
            path: &std::path::Path,
            digest: &str,
            bytes: u64,
        ) -> Result<String> {
            if !verified_payload(path, bytes, digest)? {
                return Err("local compiler asset changed".into());
            }
            let matches = |v: &Value| {
                v["name"] == name
                    && identifier(v).is_ok()
                    && v["state"] == "uploaded"
                    && v["size"] == bytes
                    && v["digest"] == format!("sha256:{digest}")
            };
            // The planner owns part one. Each lane can create only its own overflow parts.
            let extra = (2 + self.lane..10_000_000).step_by(self.count).take(9998);
            for part in std::iter::once(1).chain(extra) {
                let tag = if part == 1 {
                    self.version.clone()
                } else {
                    format!("{}-part-{part}", self.version)
                };
                let endpoint = format!("releases/tags/{tag}");
                let release = match optional(&endpoint)? {
                    Some(r) => r,
                    None if part == 1 => return Err("missing planner release".into()),
                    None => create_release(&tag, &self.source, false)?,
                };
                check_source(&release, &tag, &self.source)?;
                let catalog = assets(&release)?;
                let existing = catalog.get(name);
                if occupied_part(
                    existing.is_some(),
                    existing.is_some_and(|v| v["state"] == "starter"),
                    catalog.len(),
                ) {
                    continue;
                }
                if let Some(row) = existing {
                    if matches(row) {
                        return Ok(tag);
                    }
                    return Err(format!("immutable compiler asset conflict: {name}").into());
                }
                let id = identifier(&release)?;
                let out = Command::new(&self.stager)
                    .args(["stage-release-asset", REPO, &id.to_string(), name, digest])
                    .arg(path)
                    .output()?;
                if out.status.success() {
                    if matches(&serde_json::from_slice(&out.stdout)?) {
                        return Ok(tag);
                    }
                    return Err("unexpected compiler asset receipt".into());
                }
                // A concurrent worker may have filled the last slot during this upload.
                let refreshed = get(&endpoint)?;
                if !regular(&refreshed, &tag) || identifier(&refreshed)? != id {
                    return Err("compiler release changed during upload".into());
                }
                let catalog = assets(&refreshed)?;
                let current = catalog.get(name);
                if current.is_some_and(|v| matches(v)) {
                    return Ok(tag);
                }
                if !occupied_part(
                    current.is_some(),
                    current.is_some_and(|v| v["state"] == "starter"),
                    catalog.len(),
                ) {
                    checked(out)?;
                    return Err("unconfirmed compiler upload".into());
                }
            }
            Err("compiler release capacity exhausted".into())
        }

        fn publish(
            &self,
            group: &str,
            parent: &Value,
            dir: &std::path::Path,
            rows: &mut BTreeMap<String, Value>,
        ) -> Result<()> {
            use crate::staged_compiler::runtime::{fingerprint, wire_json};
            if rows.len() > 1 {
                let fp = field(parent, "fingerprint")?;
                let assembly = field(parent, "assembly")?;
                let layout = rows
                    .iter()
                    .map(|(name, row)| (name, &row["members"]))
                    .collect::<BTreeMap<_, _>>();
                let data = wire_json(
                    &json!({"group":group,"fingerprint":fp,"assembly":assembly,"layout":layout}),
                )?;
                if data.len() as u64 > LIMIT {
                    return Err("oversized compiler split".into());
                }
                let name = format!("split-{}.json", fingerprint(&json!([group, fp, assembly]))?);
                let path = dir.join(&name);
                fs::write(&path, &data)?;
                self.stage(&name, &path, &sha(data.as_bytes()), data.len() as u64)?;
            }
            for (name, row) in rows {
                let path = dir.join(format!("{name}.tar.gz"));
                let digest = field(row, "sha256")?;
                let bytes = row["bytes"].as_u64().ok_or("missing compiler shard size")?;
                let tag = self.stage(field(row, "asset")?, &path, digest, bytes)?;
                cache_module(field(row, "key")?, digest, &path);
                row["version"] = json!(tag);
                row.as_object_mut()
                    .ok_or("invalid shard row")?
                    .remove("split_required");
            }
            Ok(())
        }
    }

    fn pack_physical(args: &[OsString]) -> Result<Value> {
        let [command, path, receipts, group, destination] = args else {
            return Err("expected shard command PLAN RECEIPTS GROUP DESTINATION or publish-compiler-shards PLAN RECEIPTS GROUP LANE".into());
        };
        let group = group.to_str().ok_or("invalid compiler group")?;
        let (source, plan) = checked_compiler_plan(path)?;
        let received = crate::compiler_receipts::runtime::checked(
            &plan,
            &serde_json::from_slice(&fs::read(receipts)?)?,
        )?;
        let modules = crate::compiler_workers::runtime::checked_modules(&plan["compiler_dag"])?;
        let publisher = if command == "publish-compiler-shards" {
            Some(ShardPublisher::new(&plan, group, destination)?)
        } else {
            None
        };
        let dest = if publisher.is_some() {
            env::current_dir()?.join(".lake")
        } else {
            std::path::absolute(destination)?
        };
        pack_group(
            &source,
            plan,
            &received,
            &modules,
            group,
            dest,
            command != "pack-compiler-shard",
            publisher,
        )
    }

    pub(crate) fn publish_group(
        plan: &Value,
        received: &Value,
        modules: &Value,
        group: &str,
        lane: &OsString,
    ) -> Result<Value> {
        let publisher = ShardPublisher::new(plan, group, lane)?;
        pack_group(
            field(plan, "source")?,
            plan.clone(),
            received,
            modules,
            group,
            env::current_dir()?.join(".lake"),
            true,
            Some(publisher),
        )
    }

    fn pack_group(
        source: &str,
        mut plan: Value,
        received: &Value,
        modules: &Value,
        group: &str,
        dest: PathBuf,
        measure: bool,
        publisher: Option<ShardPublisher>,
    ) -> Result<Value> {
        use crate::compiler_receipts::runtime::{
            Physical, Selected, assembly_rows, origin, physical_row,
        };
        let capacity = plan["capacity"]
            .as_u64()
            .filter(|n| *n > 0)
            .ok_or("invalid compiler capacity")?;
        if plan["compiler_dag"]["coherent"] != true
            || plan["inherited"].get(group).is_some()
            || (publisher.is_none() && dest.try_exists()?)
            || !fs::symlink_metadata(".lake")?.is_dir()
        {
            return Err("expected new coherent compiler shard and vacant destination".into());
        }
        let row = plan["shards"]
            .get(group)
            .ok_or("unknown compiler group")?
            .clone();
        let members = row["members"]
            .as_array()
            .ok_or("missing compiler members")?;
        let mut selected = Selected::new();
        let mut owners = BTreeMap::new();
        let names = members
            .iter()
            .map(|v| v.as_str().ok_or("invalid member"))
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        if names.len() != members.len() || names.is_empty() || row["artifact_kind"] != "compiler" {
            return Err("invalid physical compiler members".into());
        }
        for (key, unit) in plan["compiler_dag"]["units"]
            .as_object()
            .ok_or("missing compiler units")?
        {
            let unit_members = unit["members"].as_array().ok_or("missing unit members")?;
            if !unit_members
                .iter()
                .any(|name| name.as_str().is_some_and(|n| names.contains(n)))
            {
                continue;
            }
            let receipt = &received[key];
            let id = field(receipt, "cache_id")?;
            let sha = field(receipt, "sha256")?;
            selected.insert(key.clone(), (id.to_owned(), sha.to_owned()));
            for name in unit_members {
                owners.insert(
                    name.as_str().ok_or("invalid compiler member")?.to_owned(),
                    key.clone(),
                );
            }
        }
        let planned = physical_row(&plan, group, &row["members"])?;
        if planned["fingerprint"] != row["fingerprint"] || planned["key"] != row["key"] {
            return Err("compiler shard differs from planned input keys".into());
        }
        let mut reserved = plan["shards"]
            .as_object()
            .ok_or("missing shards")?
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>();
        reserved.remove(group);
        let parent = if publisher.is_some() {
            dest.as_path()
        } else {
            dest.parent().ok_or("missing shard parent")?
        };
        let scratch = Scratch::named(parent, "lean-compiler-shard")?;
        let root = env::current_dir()?.join(".lake/build");
        // Reuse one validated snapshot even when a child overflows again.
        let snapshot = pack_manifest(&root, &scratch, &modules, members)?;
        let staging = scratch.0.join("archives");
        fs::create_dir(&staging)?;
        let mut outputs = BTreeMap::new();
        let mut original = None;
        let mut pending = vec![(group.to_owned(), row)];
        while let Some((name, shard)) = pending.pop() {
            if plan["inherited"].get(&name).is_some() || reserved.contains(&name) {
                return Err("colliding measured compiler shard".into());
            }
            let mut origins = BTreeMap::new();
            let mut manifest = BTreeMap::new();
            for member in shard["members"].as_array().ok_or("missing members")? {
                let module = member.as_str().ok_or("invalid compiler member")?;
                manifest.insert(
                    module.to_owned(),
                    snapshot
                        .get(module)
                        .ok_or("unknown measured member")?
                        .clone(),
                );
                if let Some(unit) = owners.get(module) {
                    let receipt = &received[unit];
                    origins.insert(
                        unit,
                        json!([receipt["cache_id"], receipt["sha256"], receipt["bytes"]]),
                    );
                }
            }
            let assembly = json!({"group":name,"origins":origins});
            manifest.first_entry().ok_or("empty shard")?.get_mut()["compiler_assembly"] =
                assembly.clone();
            let mut expected = assembly;
            expected["members"] = shard["members"].clone();
            plan["shards"] = json!({(name.clone()):shard});
            let rows = assembly_rows(&plan, &selected, false)?;
            let mut output = rows[&name].clone();
            if original.is_none() {
                if shard.get("assembly").is_some()
                    && (shard["assembly"] != output["assembly"]
                        || shard["asset"] != output["asset"])
                {
                    return Err("compiler shard assembly differs from selected outputs".into());
                }
                original = Some(output.clone());
            }
            let fp = field(&output, "fingerprint")?;
            let mut sizes = BTreeMap::new();
            let archive = write_compiler_archive(&scratch, &manifest, fp, Some(&mut sizes))?;
            let observed = origin(fs::File::open(&archive)?)?;
            if observed != expected {
                return Err("physical compiler origins changed during packing".into());
            }
            Physical::default().add(&plan, &observed, field(&output, "asset")?)?;
            let bytes = fs::metadata(&archive)?.len();
            let split = crate::shard_plan::split_required(manifest.len(), bytes, capacity);
            if split && measure {
                fs::remove_file(archive)?;
                for (child, members) in
                    crate::shard_plan::runtime::measured_children(&name, sizes, capacity)?
                {
                    let child_row = physical_row(&plan, &child, &json!(members))?;
                    pending.push((child, child_row));
                }
                continue;
            }
            let mut digest = Sha256::new();
            if std::io::copy(&mut fs::File::open(&archive)?, &mut digest)? != bytes {
                return Err("compiler archive changed during packing".into());
            }
            output["bytes"] = json!(bytes);
            output["sha256"] = json!(format!("{:x}", digest.finalize()));
            output["module_sizes"] = json!(sizes);
            output["split_required"] = json!(split);
            if !measure {
                verify_checkout(&source)?;
                fs::hard_link(archive, dest)?;
                return Ok(output);
            }
            reserved.insert(name.clone());
            fs::hard_link(&archive, staging.join(format!("{name}.tar.gz")))?;
            fs::remove_file(archive)?;
            outputs.insert(name, output);
        }
        use rustix::fs::{CWD, RenameFlags, renameat_with};
        verify_checkout(&source)?;
        if let Some(publisher) = publisher {
            publisher.publish(
                group,
                &original.ok_or("missing planned group")?,
                &staging,
                &mut outputs,
            )?;
            return Ok(json!(outputs));
        }
        renameat_with(CWD, &staging, CWD, dest, RenameFlags::NOREPLACE)?;
        Ok(json!(outputs))
    }

    pub fn pack_shard_command(args: &[OsString]) -> ExitCode {
        match pack_physical(args) {
            Ok(row) => {
                println!("{row}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    struct ArchiveStreams;

    impl ArchiveConsole<Value, Box<dyn Error>> for ArchiveStreams {
        // verus-boundary 224b966c2f6c7702608cfba4c59b9445c36bde6a9d020c68b71466ca3ce7d431 Print the supplied JSON value to native stdout with the original newline.
        fn stdout(&mut self, value: Value) {
            println!("{value}");
        }
        // verus-boundary 9021a98bbbcf03bf3fc06e6ad04e8fffdd162f06c25566d43c03d1e24f62189f Print the unmodified error to native stderr with the original newline.
        fn stderr(&mut self, error: Box<dyn Error>) {
            eprintln!("{error}");
        }
    }

    // verus-boundary 5d88164cab0c51726a62d83fa3e1c423fafa782f98bed75cb29391dce2f9b845 Pass the native arguments and publication flag to pack_unit and convert the verified archive_line status to ExitCode.
    pub fn pack_unit_command(args: &[OsString], publish: bool) -> ExitCode {
        ExitCode::from(archive_line(&mut ArchiveStreams, pack_unit(args, publish)))
    }

    // verus-boundary 7b749b650ba9de50b453029cc6e78e3db05d80128e2089a224a937d233fb0d1b Pass the native arguments to restore_members and convert the verified restore_line status to ExitCode.
    pub fn restore_command(args: &[OsString]) -> ExitCode {
        ExitCode::from(restore_line(&mut ArchiveStreams, restore_members(args)))
    }

    // verus-boundary d8b73323a144d3fceeea7db8bbebc70be2ff687377e9513cdeea849a8fbffe14 Forward the files, optional request and destination to inventory_archive and convert the verified archive_line status to ExitCode.
    pub fn inventory_command(
        args: &[OsString],
        request: Option<&OsString>,
        destination: Option<(&OsString, bool)>,
    ) -> ExitCode {
        ExitCode::from(archive_line(
            &mut ArchiveStreams,
            inventory_archive(args, request, destination),
        ))
    }

    #[cfg(test)]
    #[derive(Default)]
    struct ArchiveLines(Vec<std::result::Result<Value, String>>);

    #[cfg(test)]
    impl ArchiveConsole<Value, Box<dyn Error>> for ArchiveLines {
        fn stdout(&mut self, value: Value) {
            self.0.push(Ok(value));
        }
        fn stderr(&mut self, error: Box<dyn Error>) {
            self.0.push(Err(error.to_string()));
        }
    }

    #[test]
    fn worker_archive_command_value_and_error() {
        let mut io = ArchiveLines::default();
        let row = json!({"members":["A"],"bytes":17});
        assert_eq!(archive_line(&mut io, Ok(row.clone())), 0);
        assert_eq!(io.0, [Ok(row.clone())]);
        let err = "compiler archive shrank";
        assert_eq!(archive_line(&mut io, Err(err.into())), 1);
        assert_eq!(io.0, [Ok(row), Err(err.into())]);
    }

    #[test]
    fn worker_archive_command_restore_missing_and_null() {
        let mut io = ArchiveLines::default();
        assert_eq!(restore_line(&mut io, Ok(None)), 4);
        assert!(io.0.is_empty());
        assert_eq!(restore_line(&mut io, Ok(Some(Value::Null))), 0);
        assert_eq!(io.0, [Ok(Value::Null)]);
        let message = "missing unit members";
        assert_eq!(restore_line(&mut io, Err(message.into())), 1);
        assert_eq!(restore_line(&mut io, Ok(None)), 4);
        assert_eq!(io.0, [Ok(Value::Null), Err(message.into())]);
    }

    struct FetchFiles;

    impl ArchiveFetch<Value> for FetchFiles {
        type Arg = OsString;
        type Path = PathBuf;
        type Parent = std::path::Path;
        type Temp = Scratch;
        // verus-boundary aa3cc520f1192f08c80d532057c8f34809b0e2b46e77914b559acbfd06027f63 Read the original plan and receipts through archive_plan.
        fn resolve(&mut self, path: &OsString, receipts: &OsString) -> Result<ArchivePlan> {
            archive_plan(path, receipts)
        }
        // verus-boundary e9d98043dcd44d452056e0d758b9a7d4253b97d892611efe0321d3a1d1d99e1f Borrow the native owner argument as UTF-8 when possible.
        fn owner(arg: &OsString) -> Option<&str> {
            arg.to_str()
        }
        // verus-boundary 7b5cd358b318d8dd9d60f8f30abbc138beb238c53a3c33bbc7ce3a315caa1bc1 Borrow the exact JSON owner entry, distinguishing null from an absent key.
        fn row<'a>(rows: &'a Value, key: &str) -> Option<&'a Value> {
            rows.get(key)
        }
        // verus-boundary 5474a790ba2b4b261ae6388d9fc833e7278211a0e6538555a0c634468059a7d8 Resolve the native destination argument to an absolute path.
        fn destination(&mut self, path: &OsString) -> Result<PathBuf> {
            Ok(std::path::absolute(path)?)
        }
        // verus-boundary 412509aadcce0553b598daf94c70841e4fabaaefab3ec927015176c89bc97190 Report native path existence or the original filesystem error.
        fn exists(&mut self, path: &PathBuf) -> Result<bool> {
            Ok(path.try_exists()?)
        }
        // verus-boundary a80db434cd4b0d8c9d9bf399932c919de308f5cce6e857352bb103912d70d3ff Borrow the directory containing the destination, when present.
        fn parent(path: &PathBuf) -> Option<&std::path::Path> {
            path.parent()
        }
        // verus-boundary 41f25eff8ad0f5b0e93971aa68ad7bbe66532c416a5edaa27bb8efb1a06e1fb8 Create the existing private Scratch directory in the supplied parent.
        fn scratch(&mut self, parent: &std::path::Path) -> Result<Scratch> {
            Scratch::in_directory(parent)
        }
        // verus-boundary 1547fdafd698ae13c1105e2882341062ac76c5ab3f83095a49f7d4625ac76d60 Use worker_archive to obtain a verified payload and its transport or a cache miss.
        fn transfer(
            &mut self,
            row: &Value,
            temp: &Scratch,
        ) -> Result<Option<(&'static str, PathBuf)>> {
            worker_archive(row, temp)
        }
        // verus-boundary 042c54f78bcd13a07d1a1761f604964e8cb2010d8348f9a31ac9b4b6726599b8 Run the existing checkout verification against the plan source.
        fn checkout(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }
        // verus-boundary 4c1c4e6d68f9bf80514817dbd1675a77b6d547610621a550fd09098df79b621d Create the destination hard link without replacing a concurrent writer.
        fn link(&mut self, payload: PathBuf, dest: PathBuf) -> Result<()> {
            Ok(fs::hard_link(payload, dest)?)
        }
        // verus-boundary 70c0e98e8c6905d38096ed4d88fdcf6993e0ec5b8e6ebf2335af7973000c3ed4 Print the supplied transport, SHA-256 and byte count as the original JSON line.
        fn receipt(&mut self, transport: &str, digest: &Value, size: &Value) {
            println!(
                "{}",
                json!({"source":transport,"sha256":digest,"bytes":size})
            );
        }
    }

    // verus-boundary af1b560ac3ec2f893578d1f704e325422e3da707ed4777ba4a5d2dc2e921ced9 Bind the OS arguments and filesystem operations to fetch_archive and convert its byte to ExitCode.
    fn download(args: &[OsString]) -> Result<ExitCode> {
        fetch_archive(&mut FetchFiles, args).map(ExitCode::from)
    }

    // verus-boundary 7435c9e82c6b3c1cccd8e1062d6d7df0268e5795480953681f7edec39c3c3299 Forward the download result and native failure code to fetch_status with the existing diagnostic stream.
    pub fn fetch_command(args: &[OsString]) -> ExitCode {
        fetch_status(&mut ArchiveStreams, download(args), ExitCode::FAILURE)
    }

    #[cfg(test)]
    #[derive(Default)]
    struct FetchProbe {
        log: ArchiveProbe,
        source: Option<&'static str>,
        race: Option<PathBuf>,
    }

    #[cfg(test)]
    impl ArchiveFetch<Value> for FetchProbe {
        type Arg = OsString;
        type Path = PathBuf;
        type Parent = std::path::Path;
        type Temp = Scratch;
        fn resolve(&mut self, path: &OsString, receipts: &OsString) -> Result<ArchivePlan> {
            self.log.hit("plan")?;
            assert_eq!(path, "plan");
            assert_eq!(receipts, "receipts");
            Ok(ArchivePlan {
                source: "checkout".into(),
                rows: json!({"owner":{"sha256":"digest","bytes":5},"null":null}),
                dag: Value::Null,
                owners: Value::Null,
                fallbacks: Value::Null,
            })
        }
        fn owner(arg: &OsString) -> Option<&str> {
            FetchFiles::owner(arg)
        }
        fn row<'a>(rows: &'a Value, key: &str) -> Option<&'a Value> {
            FetchFiles::row(rows, key)
        }
        fn destination(&mut self, path: &OsString) -> Result<PathBuf> {
            self.log.hit("absolute")?;
            FetchFiles.destination(path)
        }
        fn exists(&mut self, path: &PathBuf) -> Result<bool> {
            self.log.hit("exists")?;
            FetchFiles.exists(path)
        }
        fn parent(path: &PathBuf) -> Option<&std::path::Path> {
            FetchFiles::parent(path)
        }
        fn scratch(&mut self, parent: &std::path::Path) -> Result<Scratch> {
            self.log.hit("scratch")?;
            FetchFiles.scratch(parent)
        }
        fn transfer(
            &mut self,
            row: &Value,
            temp: &Scratch,
        ) -> Result<Option<(&'static str, PathBuf)>> {
            self.log.hit("transfer")?;
            if row.is_null() {
                return Err("invalid row".into());
            }
            assert_eq!(row, &json!({"sha256":"digest","bytes":5}));
            let path = temp.0.join("archive");
            fs::write(&path, b"bytes")?;
            Ok(self.source.map(|name| (name, path)))
        }
        fn checkout(&mut self, source: &str) -> Result<()> {
            self.log.hit("checkout")?;
            assert_eq!(source, "checkout");
            if let Some(path) = &self.race {
                fs::write(path, b"concurrent")?;
            }
            Ok(())
        }
        fn link(&mut self, payload: PathBuf, dest: PathBuf) -> Result<()> {
            self.log.hit("link")?;
            FetchFiles.link(payload, dest)
        }
        fn receipt(&mut self, transport: &str, digest: &Value, size: &Value) {
            self.log.calls.push("receipt");
            self.log.result = Some(json!([transport, digest, size]));
        }
    }

    #[test]
    fn worker_archive_fetch_first_error_and_owner() -> Result<()> {
        use std::os::unix::ffi::OsStringExt;
        let root = Scratch::named(&env::temp_dir(), "fetch-errors")?;
        let dest = root.0.join("dest");
        let mut args = [
            "plan".into(),
            "receipts".into(),
            OsString::from_vec(vec![0xff]),
            dest.clone().into_os_string(),
            "extra".into(),
        ];
        let mut io = FetchProbe::default();
        for n in [0, 1, 2, 3, 5] {
            assert_eq!(
                fetch_archive(&mut io, &args[..n]).unwrap_err().to_string(),
                "usage: fetch-compiler-archive PLAN RECEIPTS OWNER DESTINATION"
            );
        }
        assert!(io.log.calls.is_empty());
        for (fail, expected) in [(Some("plan"), "plan"), (None, "invalid archive owner")] {
            io.log.calls.clear();
            io.log.fail = fail;
            assert_eq!(
                fetch_archive(&mut io, &args[..4]).unwrap_err().to_string(),
                expected
            );
            assert_eq!(io.log.calls, ["plan"]);
        }
        let steps = [
            "plan", "absolute", "exists", "scratch", "transfer", "checkout", "link",
        ];
        for (name, count, message) in [
            ("missing", 1, "unknown archive owner"),
            ("null", 5, "invalid row"),
        ] {
            io.log.calls.clear();
            args[2] = name.into();
            assert_eq!(
                fetch_archive(&mut io, &args[..4]).unwrap_err().to_string(),
                message
            );
            assert_eq!(io.log.calls, steps[..count]);
        }
        args[2] = "owner".into();
        io.source = Some("actions-cache");
        for (i, &fail) in steps.iter().enumerate() {
            io.log.calls.clear();
            io.log.fail = Some(fail);
            let err = fetch_archive(&mut io, &args[..4]).unwrap_err();
            assert_eq!(err.to_string(), fail);
            assert_eq!(io.log.calls, steps[..=i]);
            assert!(io.log.result.is_none());
            assert!(fs::read_dir(&root.0)?.next().is_none());
        }
        Ok(())
    }

    #[test]
    fn worker_archive_fetch_checkout_and_collision() -> Result<()> {
        let root = Scratch::named(&env::temp_dir(), "fetch-checkout")?;
        let dest = root.0.join("dest");
        let args = [
            "plan".into(),
            "receipts".into(),
            "owner".into(),
            dest.clone().into_os_string(),
        ];
        for fail in [None, Some("checkout")] {
            let mut io = FetchProbe::default();
            io.log.fail = fail;
            let mut messages = ArchiveLines::default();
            let result = fetch_archive(&mut io, &args);
            let code = fetch_status(&mut messages, result, 1);
            assert_eq!(
                io.log.calls,
                [
                    "plan", "absolute", "exists", "scratch", "transfer", "checkout"
                ]
            );
            assert!(io.log.result.is_none());
            assert!(fs::read_dir(&root.0)?.next().is_none());
            if let Some(error) = fail {
                assert_eq!(code, 1);
                assert_eq!(messages.0, [Err(error.into())]);
            } else {
                assert_eq!(code, 4);
                assert!(messages.0.is_empty());
            }
        }
        let mut io = FetchProbe {
            source: Some("actions-cache"),
            race: Some(dest.clone()),
            ..FetchProbe::default()
        };
        let err = fetch_archive(&mut io, &args).unwrap_err();
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::AlreadyExists
        );
        assert_eq!(io.log.calls.last(), Some(&"link"));
        io.log.calls.clear();
        assert_eq!(
            fetch_archive(&mut io, &args).unwrap_err().to_string(),
            "compiler archive destination exists"
        );
        assert_eq!(io.log.calls, ["plan", "absolute", "exists"]);
        assert!(io.log.result.is_none());
        assert_eq!(fs::read(dest)?, b"concurrent");
        Ok(())
    }

    #[test]
    fn worker_archive_fetch_link_before_receipt() -> Result<()> {
        let root = Scratch::named(&env::temp_dir(), "fetch-success")?;
        for source in ["github-release", "actions-cache"] {
            let dest = root.0.join(source);
            let args = [
                "plan".into(),
                "receipts".into(),
                "owner".into(),
                dest.clone().into_os_string(),
            ];
            let mut io = FetchProbe {
                source: Some(source),
                ..FetchProbe::default()
            };
            let mut messages = ArchiveLines::default();
            assert_eq!(
                fetch_status(&mut messages, fetch_archive(&mut io, &args), 1),
                0
            );
            assert!(messages.0.is_empty());
            assert_eq!(
                io.log.calls,
                [
                    "plan", "absolute", "exists", "scratch", "transfer", "checkout", "link",
                    "receipt"
                ]
            );
            assert_eq!(io.log.result, Some(json!([source, "digest", 5])));
            assert_eq!(fs::read(dest)?, b"bytes");
        }
        assert_eq!(fs::read_dir(&root.0)?.count(), 2);
        Ok(())
    }

    impl CheckpointValue for Value {
        // verus-boundary b2bf927558595e95e90fc9c86e5dbbfa4f645d78eb5032b14ee03d119f573f1d Set the JSON source_only flag to the value supplied by read_coherent_units.
        fn scope_units(&mut self, source_only: bool) {
            self["source_only"] = json!(source_only);
        }
        // verus-boundary 76ae0cd2a809ec739f56d498cedcd6c885f9979364d8847004070557001cc07f Copy the supplied digest, untruncated byte count and tag into the native physical descriptor.
        fn annotate(mut self, sha: &str, bytes: u64, tag: &str) -> Value {
            self["sha256"] = json!(sha);
            self["bytes"] = json!(bytes);
            self["version"] = json!(tag);
            self
        }
        // verus-boundary e808debc564425546efe0833180f7e54b7e180f78e4c2d9c85ebb93bc81e24a4 Read one native BTreeMap entry by the borrowed digest.
        fn find_origin<'a>(map: &'a Materialized<Self>, sha: &str) -> Option<&'a Value> {
            map.get(sha)
        }
        // verus-boundary 7a5674a1075aac832f5a1610f5d379b99dcf01e1a41502a13dd577903d976858 Insert the first manifest under the previously absent digest and borrow it from the map.
        fn keep_origin<'a>(map: &'a mut Materialized<Self>, sha: &str, value: Value) -> &'a Value {
            map.entry(sha.to_owned()).or_insert(value)
        }
    }

    impl CheckpointSource<Value> for UnitReceipts {
        type Physical = crate::compiler_receipts::runtime::Physical;
        type Selected = crate::compiler_receipts::runtime::Selected;
        // verus-boundary fef7183f71a04d4ad0a7ce2f356f91a228c600874d9ac5e03dd89894c9322c93 Construct the original empty compiler_receipts::Physical accumulator.
        fn physical() -> Self::Physical {
            Self::Physical::default()
        }
        // verus-boundary 97a64318761ead8b08adc4a1773f33b57552e2dda5ba7ecbd377d928cae3d4db Read the native selected receipt count.
        fn length_of(selected: &Self::Selected) -> usize {
            selected.len()
        }
        // verus-boundary ddd8eccb38f347aba5f3c719658625cfc0bac2877fb12684ccb70b192dc6dbfa Forward the scoped plan, cache inventory and physical claims to compiler_receipts::select.
        fn choose(
            &mut self,
            plan: &Value,
            cache: &UnitInventory,
            claims: &Self::Physical,
        ) -> Result<Self::Selected> {
            crate::compiler_receipts::runtime::select(plan, cache, claims)
        }
        // verus-boundary bae3c13a07f37d07df82b83a0257bbe7a0083a390173747e015232bc27e946d4 Use the original candidate_tags transport with the supplied plan and report flag.
        fn tags(&mut self, plan: &Value, report: bool) -> Result<Vec<String>> {
            candidate_tags(plan, report)
        }
        // verus-boundary dd88291a54d9507878afa998bcbb3c6e26789f850c39b3a66b2704252d4ab1d4 Give compiler_receipts::origin a fresh native cursor and the range selected by record_checkpoint.
        fn fetch_origin(&mut self, id: u64, size: u64, offset: u64, next: u64) -> Result<Value> {
            crate::compiler_receipts::runtime::origin(AssetRange {
                id,
                size,
                offset,
                next,
                bytes: std::io::Cursor::default(),
            })
        }
        // verus-boundary 56bf6a3e1d40f5048101b56d1d9355af13a8b20470cbd57b41b124af308d37eb Expose the claims and row returned by the native Physical::add call, preserving its first error.
        fn add(
            &mut self,
            mut claims: Self::Physical,
            plan: &Value,
            manifest: &Value,
            name: &str,
        ) -> Result<(Self::Physical, Value)> {
            let row = claims.add(plan, manifest, name)?;
            Ok((claims, row))
        }
    }

    // verus-boundary f29cdadda558008d5504c7136f6e706b5cc59194268928a50cee81db0f92df3c Pass the caller's mutable plan and parts and the original inventory to read_coherent_units.
    pub(crate) fn coherent_units(
        plan: &mut Value,
        entries: &Value,
        parts: &mut Vec<Value>,
    ) -> Result<crate::compiler_receipts::runtime::Selected> {
        read_coherent_units(&mut UnitReceipts, plan, entries, parts)
    }

    #[cfg(test)]
    impl CheckpointSource<Value> for PartProbe {
        type Physical = Vec<String>;
        type Selected = Vec<String>;
        fn physical() -> Self::Physical {
            Vec::new()
        }
        fn length_of(selected: &Self::Selected) -> usize {
            selected.len()
        }
        fn choose(
            &mut self,
            plan: &Value,
            cache: &UnitInventory,
            claims: &Self::Physical,
        ) -> Result<Self::Selected> {
            assert_eq!(plan["source_only"], true);
            let step = if self.calls.is_empty() {
                "initial"
            } else {
                "again"
            };
            self.calls.push(step.into());
            if self.fail.as_deref() == Some(step) {
                return Err(step.into());
            }
            let mut selected: Vec<_> = cache.values().cloned().collect();
            selected.extend_from_slice(claims);
            Ok(selected)
        }
        fn tags(&mut self, plan: &Value, report: bool) -> Result<Vec<String>> {
            assert_eq!(plan["source_only"], true);
            assert!(!report);
            self.calls.push("tags".into());
            if self.fail.as_deref() == Some("tags") {
                return Err("tags".into());
            }
            Ok(std::mem::take(&mut self.tags))
        }
        fn fetch_origin(&mut self, id: u64, size: u64, offset: u64, next: u64) -> Result<Value> {
            assert_eq!((offset, next), (0, 32768));
            self.calls.push(format!("read {id} {size}"));
            if self.fail.as_deref() == Some("read") {
                return Err("read".into());
            }
            Ok(json!({"origin":id}))
        }
        fn add(
            &mut self,
            mut claims: Self::Physical,
            plan: &Value,
            manifest: &Value,
            name: &str,
        ) -> Result<(Self::Physical, Value)> {
            assert_eq!(plan["source_only"], true);
            self.calls.push(name.into());
            if self.fail.as_deref() == Some(name) {
                return Err("add".into());
            }
            claims.push(name.into());
            Ok((claims, json!({"origin":manifest["origin"],"asset":name})))
        }
    }

    #[test]
    fn worker_archive_coherent_cache_and_reselection() -> Result<()> {
        let mut plan = json!({"source_only":false,"compiler_dag":{"units":{"a":{}}}});
        let mut io = PartProbe::default();
        let mut parts = vec![json!("prior")];
        let entries = json!([
            {"id":"1".repeat(64),"sha256":"a".repeat(64),"bytes":1},
            {"id":"1".repeat(64),"sha256":"b".repeat(64),"bytes":1}
        ]);
        assert_eq!(
            read_coherent_units(&mut io, &mut plan, &entries, &mut parts)?,
            ["a".repeat(64)]
        );
        assert_eq!(io.calls, ["initial"]);
        assert_eq!(plan["source_only"], true);
        assert_eq!(parts, [json!("prior")]);

        // Both missing and excess selections take the same second pass.
        for units in [json!({}), json!({"a":{},"b":{}})] {
            let mut io = PartProbe::default();
            io.tags.push("absent".into());
            plan["compiler_dag"]["units"] = units;
            let result = read_coherent_units(&mut io, &mut plan, &entries, &mut parts)?;
            assert_eq!(result, ["a".repeat(64)]);
            assert_eq!(io.calls, ["initial", "tags", "absent", "again"]);
            assert_eq!(parts, [json!("prior")]);
        }
        for (units, error) in [
            (Value::Null, "missing compiler units"),
            (json!({}), "invalid compiler cache inventory"),
        ] {
            let mut plan = json!({"compiler_dag":{"units":units}});
            let mut io = PartProbe::default();
            assert_eq!(
                read_coherent_units(&mut io, &mut plan, &Value::Null, &mut parts)
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert_eq!(plan["source_only"], true);
            assert!(io.calls.is_empty());
        }
        Ok(())
    }

    #[test]
    fn worker_archive_coherent_origins_and_part_order() -> Result<()> {
        let mut io = PartProbe::default();
        let mut plan = json!({"compiler_dag":{"units":{"a":{},"b":{}}}});
        let digest = "f".repeat(64);
        let file = json!({"name":"compiler-shard-a","state":"uploaded","id":3,"size":134217729_u64,"digest":format!("sha256:{digest}")});
        let reused =
            json!({"name":"compiler-shard-b","state":"uploaded","id":0,"size":31,"digest":digest});
        io.append("r1", json!([reused,file,{"name":"compiler-shard","state":"uploaded"},{"name":"compiler-shard-x","state":"pending"}]));
        io.tags.push("absent".into());
        io.append("r2",json!([reused,{"name":"compiler-shard-λ","state":"uploaded","id":7,"size":5,"digest":"b".repeat(64)}]));
        let mut parts = vec![json!("prior")];
        let selected = read_coherent_units(&mut io, &mut plan, &json!([]), &mut parts)?;
        assert_eq!(
            io.calls,
            [
                "initial",
                "tags",
                "r1",
                "read 3 134217728",
                "compiler-shard-a",
                "compiler-shard-b",
                "absent",
                "r2",
                "compiler-shard-b",
                "read 7 5",
                "compiler-shard-λ",
                "again"
            ]
        );
        assert_eq!(
            selected,
            [
                "compiler-shard-a",
                "compiler-shard-b",
                "compiler-shard-b",
                "compiler-shard-λ"
            ]
        );
        assert_eq!(
            parts,
            [
                json!("prior"),
                json!({"asset":"compiler-shard-a","origin":3,"version":"r1","bytes":134217729_u64,"sha256":digest}),
                json!({"asset":"compiler-shard-b","origin":3,"version":"r1","bytes":31,"sha256":digest}),
                json!({"asset":"compiler-shard-b","origin":3,"version":"r2","bytes":31,"sha256":digest}),
                json!({"asset":"compiler-shard-λ","origin":7,"version":"r2","bytes":5,"sha256":"b".repeat(64)}),
            ]
        );
        Ok(())
    }

    #[test]
    fn worker_archive_coherent_first_error_keeps_parts() {
        let mut plan = json!({"compiler_dag":{"units":{"a":{}}}});
        let first = json!({"name":"compiler-shard-a","state":"uploaded","size":5,"digest":"a".repeat(64),"id":1});
        let second = json!({"name":"compiler-shard-b","state":"uploaded","size":7,"digest":"b".repeat(64),"id":2});
        let trace = [
            "initial",
            "tags",
            "r1",
            "read 1 5",
            "compiler-shard-a",
            "read 2 7",
            "compiler-shard-b",
            "r2",
            "again",
        ];
        for (fail, n, retained, error) in [
            ("initial", 1, 0, "initial"),
            ("tags", 2, 0, "tags"),
            ("r1", 3, 0, "lookup failed"),
            ("read", 4, 0, "read"),
            ("compiler-shard-a", 5, 0, "add"),
            ("compiler-shard-b", 7, 1, "add"),
            ("r2", 8, 2, "lookup failed"),
            ("again", 9, 2, "again"),
        ] {
            let mut io = PartProbe {
                fail: Some(fail.into()),
                ..PartProbe::default()
            };
            io.append("r1", json!([second, first]));
            io.tags.push("r2".into());
            let mut parts = vec![json!("prior")];
            assert_eq!(
                read_coherent_units(&mut io, &mut plan, &json!([]), &mut parts)
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert_eq!(io.calls, trace[..n]);
            assert_eq!(parts.len(), retained + 1);
            assert_eq!(parts[0], "prior");
            if retained > 0 {
                assert_eq!(parts[1]["asset"], "compiler-shard-a");
            }
        }
        for (key, bad, error) in [
            ("digest", Value::Null, "invalid digest"),
            (
                "digest",
                json!("A".repeat(64)),
                "invalid physical compiler checkpoint address",
            ),
            (
                "size",
                json!(0),
                "invalid physical compiler checkpoint address",
            ),
            ("id", json!(0), "invalid GitHub id"),
        ] {
            let mut io = PartProbe::default();
            let mut bad_file = first.clone();
            bad_file[key] = bad;
            io.append("r1", json!([bad_file]));
            let mut parts = vec![];
            assert_eq!(
                read_coherent_units(&mut io, &mut plan, &json!([]), &mut parts)
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert_eq!(io.calls, trace[..3]);
            assert!(parts.is_empty());
        }
        let mut io = PartProbe::default();
        io.append("r1", Value::Null);
        io.releases.get_mut("r1").unwrap()["draft"] = json!(true);
        assert_eq!(
            read_coherent_units(&mut io, &mut plan, &json!([]), &mut vec![])
                .unwrap_err()
                .to_string(),
            "unexpected checkpoint release"
        );
        assert_eq!(io.calls, trace[..3]);
    }

    // verus-boundary 7cbbdfe6f16c8dc7e6b6360df83f8cc2fe94bd111b70ed3d15159a632f9da638 Supply the plan and native unit inventory to read_unit_entries.
    pub(crate) fn unit_entries(plan: &Value) -> Result<Value> {
        read_unit_entries(&mut UnitReceipts, plan)
    }

    impl UnitPart for Value {
        // verus-boundary 5ccf59bdd4798443969f8eecc613618c28c8657e062571b31e874bd2dce5089a Delegate full ordered cache validation to compiler_receipts::inventory.
        fn validate_inventory(&self) -> Result<UnitInventory> {
            crate::compiler_receipts::runtime::inventory(self)
        }
        // verus-boundary 72a507e7806c2baee255e8df77364c249c677f9ef84e5c88bb8f136dde8ee6f4 Borrow the name-sorted BTreeMap produced by assets, retaining its original duplicate error.
        fn unit_assets(&self) -> Result<UnitAssets<'_, Self>> {
            assets(self)
        }
        // verus-boundary 0ea311d6c9ed698e2d5bf372a986d02ab4a1efbbf4f86f5000ae4b0988204fed Open the native BTreeMap iterator in asset name order.
        fn first_asset<'a, 'b>(map: &'b UnitAssets<'a, Self>) -> AssetIter<'a, 'b, Self> {
            map.iter()
        }
        // verus-boundary 2baf9f262e27b260f6cff4969bd5f992e9696bea060500a5a8a87f3f618ee145 Advance once and copy only the two borrowed references.
        fn take_asset<'a>(it: &mut AssetIter<'a, '_, Self>) -> Option<(&'a str, &'a Self)> {
            it.next().map(|(&name, &asset)| (name, asset))
        }
        // verus-boundary 437ff4d91b2f86df31ca5f352b8acc90054861ad53c2f95f960c0a9b1d11be4e Expose the optional slice returned by str::strip_prefix for the literal sha256: prefix.
        fn sha_suffix(raw: &str) -> Option<&str> {
            raw.strip_prefix("sha256:")
        }
    }

    impl UnitReleases<Value> for UnitReceipts {
        // verus-boundary 2d6ea6b72cc44b22293663eae86a3badd6ca6cb2bc1063e52800bec8e2dc8986 Read the optional release by tag through the original transport.
        fn lookup(&mut self, tag: &str) -> Result<Option<Value>> {
            optional(&format!("releases/tags/{tag}"))
        }
    }

    impl HistorySource<Value> for UnitReceipts {
        // verus-boundary 412eac66bf457d9e0b640dce0a0b494f9f5f5e3283e3d70db6ba1caa391a4027 Encode the supplied tag query and forward it to all_candidate_tags in its original order.
        fn historical_tags(
            &mut self,
            version: &Value,
            source_only: bool,
            report: bool,
        ) -> Result<Vec<String>> {
            all_candidate_tags(
                &json!({"version":version,"source_only":source_only}),
                report,
            )
        }
    }

    impl HistoryRow for Value {
        // verus-boundary 3bc361246dec932a93c124c69fcd65c4dcbf884cb127455a202620c7fb5e44dc Use compiler_receipts::unit_row for the member description and its original errors.
        fn make_unit(&self, key: &str) -> Result<Value> {
            crate::compiler_receipts::runtime::unit_row(key, self)
        }
        // verus-boundary 9f2811af48ec6215ccf076e03524a200c7a569368bec0d05eeee200af2df068f Copy the supplied version and the original cache digest and byte count into the JSON descriptor.
        fn cached_unit(mut self, version: &str, entry: &Value) -> Value {
            self["version"] = json!(version);
            self["sha256"] = entry["sha256"].clone();
            self["bytes"] = entry["bytes"].clone();
            self
        }
        // verus-boundary af8e3c5969671ecf05c7403bb6a146d23937c5e8b0bd138a048fabd477c2c138 Encode the supplied physical version, unprefixed digest and asset size in the JSON row.
        fn released_unit(mut self, tag: &str, sha: &str, size: &Value) -> Value {
            self["version"] = json!(tag);
            self["sha256"] = json!(sha);
            self["bytes"] = size.clone();
            self
        }
        // verus-boundary 48087c74c9b5350049cc4c136283756081d4c28f0446cedbb8835e0845a9d724 Wrap the native receipt map as a JSON object without copying it.
        fn finish_rows(rows: Self::Assets) -> Value {
            Value::Object(rows)
        }
        // verus-boundary 0d699122c251186aa44a08e02aacc6fb0a9fbebe963449e62e50c3239eb68cee Read native JSON map membership for the exact key.
        fn known(rows: &Self::Assets, key: &str) -> bool {
            rows.contains_key(key)
        }
        // verus-boundary 143cb4d2435ab1df4c38b3476a62b720fe24c82133ae18c110f7552fd2a4a521 Move one owned descriptor into the native JSON map.
        fn put_row(rows: &mut Self::Assets, key: &str, v: Value) {
            rows.insert(key.into(), v);
        }
        // verus-boundary 8b7855a71c10f42da6a9f2b0fb9b98dd58413be48c86af4383f2572e18e5606c Allocate an empty native BTreeMap of borrowed reservation addresses.
        fn reservations<'a>() -> Reservations<'a> {
            BTreeMap::new()
        }
        // verus-boundary e0125d49cf0e2e1b192d738488753f11a0fd038d917b48448beb4b5eddf7761f Insert one borrowed key at the exact native pair, replacing any previous value.
        fn reserve<'a>(slots: &mut Reservations<'a>, n: u64, name: &'a str, key: &'a String) {
            slots.insert((n, name), key);
        }
        // verus-boundary 2520c52a6f19582389d2e662cd4a03623657fc2f05c556904b597c6de678d3f1 Read native BTreeMap nonemptiness.
        fn has_parts(slots: &Reservations<'_>) -> bool {
            !slots.is_empty()
        }
        // verus-boundary c2787642c9d1248984b39ce6d66060226acd7bdf757f067d18513d7c294fd4ef Read one borrowed key at the exact part number and asset name.
        fn reserved_key<'a>(slots: &Reservations<'a>, n: u64, name: &str) -> Option<&'a String> {
            slots.get(&(n, name)).copied()
        }
        // verus-boundary 69c6841cfcad1c89a3557eec2880aceba6b0f1c8968d06d2bd1fae989185f5d9 Read the optional unsigned serde_json part number including zero.
        fn part(&self) -> Option<u64> {
            self["part"].as_u64()
        }
        // verus-boundary 41958c92dd1ac1d1a7157f0a4cbd83e6b32f6aced573ce893d9742765beb03ae Borrow the suffix from the first native str::split_once at the supplied marker.
        fn part_suffix<'a>(tag: &'a str, marker: &str) -> Option<&'a str> {
            tag.split_once(marker).map(|(_, suffix)| suffix)
        }
        // verus-boundary 60ea2becf129e55220696e19c2c7f135907811d84d2ce36e39e4214f492be7ff Preserve the native u64 parser result and its original decimal or overflow error.
        fn parse_part(s: &str) -> Result<u64> {
            Ok(s.parse()?)
        }
    }

    // verus-boundary 6fc52269553a383651ccc31e7eaa4096321f3666126855df95fb2c692e696f43 Lend the original inventory and release transport to read_historical_units.
    fn historical_units(plan: &Value, entries: &Value) -> Result<Value> {
        read_historical_units(&mut UnitReceipts, plan, entries)
    }
    #[cfg(test)]
    #[derive(Default)]
    struct PartProbe {
        tags: Vec<String>,
        releases: BTreeMap<String, Value>,
        fail: Option<String>,
        calls: Vec<String>,
    }

    #[cfg(test)]
    impl UnitReleases<Value> for PartProbe {
        fn lookup(&mut self, tag: &str) -> Result<Option<Value>> {
            self.calls.push(tag.to_owned());
            if self.fail.as_deref() == Some(tag) {
                return Err("lookup failed".into());
            }
            Ok(self.releases.remove(tag))
        }
    }

    #[cfg(test)]
    impl HistorySource<Value> for PartProbe {
        fn historical_tags(
            &mut self,
            version: &Value,
            source_only: bool,
            report: bool,
        ) -> Result<Vec<String>> {
            assert_eq!(version, "root");
            assert!(source_only && !report);
            self.calls.push("tags".into());
            Ok(std::mem::take(&mut self.tags))
        }
    }

    #[cfg(test)]
    impl PartProbe {
        fn append(&mut self, tag: &str, files: Value) {
            self.tags.push(tag.to_owned());
            self.releases.insert(
                tag.to_owned(),
                json!({"tag_name":tag,"draft":false,"prerelease":true,"assets":files}),
            );
        }
    }

    #[test]
    fn worker_archive_historical_inventory_before_rows() -> Result<()> {
        let key = "a".repeat(64);
        let mut plan = json!({"version":"root","compiler_dag":{"units":{
            &key:{"members":["Z","A"],"part":null}
        }}});
        let mut io = PartProbe::default();
        let first = json!({"id":key,"sha256":"1".repeat(64),"bytes":3});
        let next = json!({"id":key,"sha256":"2".repeat(64),"bytes":9});
        let unknown = json!({"id":"b".repeat(64),"sha256":"3".repeat(64),"bytes":7});
        let rows = read_historical_units(&mut io, &plan, &json!([unknown, first, next]))?;
        assert_eq!(rows.as_object().unwrap().len(), 1);
        assert_eq!(rows[&key]["version"], "actions-cache");
        assert_eq!(rows[&key]["sha256"], first["sha256"]);
        assert_eq!(rows[&key]["bytes"], 3);
        assert_eq!(rows[&key]["members"], json!(["A", "Z"]));

        plan["compiler_dag"]["units"][&key]["members"] = Value::Null;
        for (entries, error) in [
            (Value::Null, "invalid compiler cache inventory"),
            (json!([first, {"id":key}]), "invalid compiler sha256"),
            (json!([first]), "missing compiler members"),
            (json!([]), "invalid compiler part"),
        ] {
            assert_eq!(
                read_historical_units(&mut io, &plan, &entries)
                    .unwrap_err()
                    .to_string(),
                error
            );
        }
        plan["compiler_dag"]["units"][&key]["part"] = json!(0);
        assert_eq!(
            read_historical_units(&mut io, &plan, &json!([]))
                .unwrap_err()
                .to_string(),
            "invalid asset"
        );
        assert_eq!(
            read_historical_units(&mut io, &json!({}), &Value::Null)
                .unwrap_err()
                .to_string(),
            "missing compiler units"
        );
        assert!(io.calls.is_empty());
        Ok(())
    }

    #[test]
    fn worker_archive_historical_reservations_and_first_match() -> Result<()> {
        let mut io = PartProbe {
            tags: vec!["root".into(), "root-part-1".into()],
            ..PartProbe::default()
        };
        let sha = "e".repeat(64);
        let file =
            json!({"name":"unit","state":"uploaded","digest":format!("sha256:{sha}"),"size":5});
        io.append("root-part-10", json!([file]));
        let mut second = file.clone();
        second["size"] = json!(11);
        io.append("root-part-11", json!([second]));
        let plan = json!({"version":"root","compiler_dag":{"units":{
            "before":{"members":["B"],"part":2,"asset":"unit"},
            "first":{"part":3,"asset":"unit"},
            "last":{"members":["L"],"part":3,"asset":"unit"},
            "same":{"members":["S"],"part":10,"asset":"unit"},
            "other":{"members":["O"],"part":10,"asset":"different"},
            "unused":{}
        }}});
        let rows = read_historical_units(&mut io, &plan, &json!([]))?;
        assert_eq!(
            io.calls,
            ["tags", "root-part-1", "root-part-10", "root-part-11"]
        );
        assert_eq!(rows.as_object().unwrap().len(), 2);
        for key in ["last", "same"] {
            assert_eq!(rows[key]["version"], "root-part-10");
            assert_eq!(rows[key]["sha256"], sha);
            assert_eq!(rows[key]["bytes"], 5);
            assert_eq!(rows[key]["fingerprint"], key);
        }
        let mut io = PartProbe::default();
        io.append("root-part-10", json!([file]));
        io.tags.push("root-part-11".into());
        io.fail = Some("root-part-11".into());
        assert_eq!(
            read_historical_units(&mut io, &plan, &json!([]))
                .unwrap_err()
                .to_string(),
            "lookup failed"
        );
        assert_eq!(io.calls, ["tags", "root-part-10", "root-part-11"]);
        Ok(())
    }

    #[test]
    fn worker_archive_historical_metadata_and_part_edges() -> Result<()> {
        let mk = |part| {
            json!({"version":"root","compiler_dag":{"units":{
                "key":{"members":["M"],"part":part,"asset":"unit"}
            }}})
        };
        let sha = "a".repeat(64);
        let file = json!({"name":"unit","state":"uploaded","size":9,"digest":sha});
        for (part, suffix) in [
            (0, "0"),
            (7, "7"),
            (u64::MAX, "18446744073709551615"),
            (2, "+2"),
        ] {
            let tag = format!("root-part-{suffix}");
            let mut io = PartProbe::default();
            io.append(&tag, json!([file]));
            let rows = read_historical_units(&mut io, &mk(part), &json!([]))?;
            assert_eq!(rows["key"]["version"], tag);
            assert_eq!(rows["key"]["sha256"], sha);
        }
        for (field, value) in [
            ("state", json!("pending")),
            ("size", json!(0)),
            ("size", json!(-1)),
            ("digest", Value::Null),
            ("digest", json!("A".repeat(64))),
            ("digest", json!(format!("sha256:sha256:{sha}"))),
        ] {
            let mut io = PartProbe::default();
            let mut bad = file.clone();
            bad[field] = value;
            io.append("root-part-2", json!([bad]));
            assert_eq!(
                read_historical_units(&mut io, &mk(2), &json!([]))?,
                json!({})
            );
        }
        for (field, value, error) in [
            ("tag_name", json!("other"), "unexpected compiler part"),
            ("draft", Value::Null, "unexpected compiler part"),
            ("draft", json!(true), "unexpected compiler part"),
            ("assets", json!([file, file]), "duplicate release asset"),
        ] {
            let mut io = PartProbe::default();
            io.append("root-part-2", Value::Null);
            io.releases.get_mut("root-part-2").unwrap()[field] = value;
            io.tags.push("root-part-3".into());
            assert_eq!(
                read_historical_units(&mut io, &mk(2), &json!([]))
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert_eq!(io.calls, ["tags", "root-part-2"]);
        }
        for s in ["", "2-part-3", "18446744073709551616"] {
            let mut io = PartProbe::default();
            io.tags.push(format!("root-part-{s}"));
            let error = read_historical_units(&mut io, &mk(2), &json!([])).unwrap_err();
            assert_eq!(error.to_string(), s.parse::<u64>().unwrap_err().to_string());
            assert_eq!(io.calls, ["tags"]);
        }
        Ok(())
    }

    impl UnitPlanIo<Value> for UnitReceipts {
        type Path = std::ffi::OsStr;
        // verus-boundary 1673bc86eeac210b35e54c82bed9441c8459ca5daaad04e0d4ee86f2382b7db5 Read the native file without changing its bytes or I/O error.
        fn read(&mut self, path: &Self::Path) -> Result<Vec<u8>> {
            Ok(fs::read(path)?)
        }
        // verus-boundary c16d0ccda56fa2442bd31030065dbdc4679e5bf6618b8b7b9ca54c05409d3153 Decode a serde_json value and preserve the first parser error.
        fn decode(&mut self, bytes: &[u8]) -> Result<Value> {
            Ok(serde_json::from_slice(bytes)?)
        }
        // verus-boundary 4bffc5911a2cf0e8d3bd930acc0456fc3e0074faab0f598ebe740d1eee19f5ef Forward the validated source to verify_checkout.
        fn check_source(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }
        // verus-boundary 466644f1ddc95c5d410693d7df3639aa6203684c119ecab04bb24b731365dcb6 Call the existing compiler_inventory transport and keep its row order.
        fn list(&mut self, kind: &str) -> Result<Value> {
            compiler_inventory(kind)
        }
    }

    // verus-boundary cddac94b330fdc5121e3c55591936101b07580528a5e8c1d00ffa95e43ca0ec8 Forward the original OS path to read_receipt_plan with native file, JSON and checkout operations.
    pub(crate) fn checked_compiler_plan(path: &std::ffi::OsStr) -> Result<(String, Value)> {
        read_receipt_plan(&mut UnitReceipts, path)
    }

    struct UnitReceipts;

    #[cfg(test)]
    impl UnitPlanIo<Value> for ArchiveProbe {
        type Path = std::ffi::OsStr;
        fn read(&mut self, path: &Self::Path) -> Result<Vec<u8>> {
            self.hit("read")?;
            UnitReceipts.read(path)
        }
        fn decode(&mut self, bytes: &[u8]) -> Result<Value> {
            self.hit("decode")?;
            UnitReceipts.decode(bytes)
        }
        fn check_source(&mut self, source: &str) -> Result<()> {
            self.hit("verify")?;
            self.result = Some(json!(source));
            Ok(())
        }
        fn list(&mut self, kind: &str) -> Result<Value> {
            assert_eq!(kind, "unit");
            self.hit("inventory")?;
            Ok(json!(["last", "first", "last"]))
        }
    }

    #[test]
    fn worker_archive_plan_read_and_first_error() -> Result<()> {
        let dir = Scratch::named(&env::temp_dir(), "receipt-plan-errors")?;
        let path = dir.0.join("plan");
        let mut io = ArchiveProbe::default();
        let error = read_receipt_plan(&mut io, path.as_os_str()).unwrap_err();
        assert_eq!(
            error.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::NotFound
        );
        assert_eq!(io.calls, ["read"]);

        fs::write(&path, b"{")?;
        io.calls.clear();
        let error = read_receipt_plan(&mut io, path.as_os_str()).unwrap_err();
        assert!(error.downcast_ref::<serde_json::Error>().unwrap().is_eof());
        assert_eq!(io.calls, ["read", "decode"]);
        for plan in [json!({}), json!({"source":null}), json!({"source":true,"kind":"report"})] {
            fs::write(&path, serde_json::to_vec(&plan)?)?;
            io.calls.clear();
            assert_eq!(
                read_receipt_plan(&mut io, path.as_os_str()).unwrap_err().to_string(),
                "invalid source"
            );
            assert_eq!(io.calls, ["read", "decode"]);
        }
        Ok(())
    }

    #[test]
    fn worker_archive_plan_identity_before_checkout() -> Result<()> {
        let dir = Scratch::named(&env::temp_dir(), "receipt-plan-identity")?;
        let path = dir.0.join("plan");
        let source = "0123456789abcdef0123456789abcdef01234567";
        let valid = json!({
            "source":source, "kind":"compiler", "schema":"lean-module-shards-v1",
            "version":format!("lean-modules-{source}"), "opaque":[true, null],
        });
        for (key, value) in [
            ("source", json!("a".repeat(39))),
            ("source", json!("f".repeat(41))),
            ("source", json!(source.to_uppercase())),
            ("source", json!("g".repeat(40))),
            ("source", json!("é".repeat(20))),
            ("kind", json!("report")),
            ("kind", Value::Null),
            ("schema", json!("lean-module-shards-v2")),
            ("schema", json!(1)),
            ("version", json!(format!("lean-modules-{source}-report"))),
            ("version", json!(format!("lean-modules-{}", "b".repeat(40)))),
            ("version", Value::Null),
        ] {
            let mut plan = valid.clone();
            if key == "source" {
                plan["version"] = json!(format!("lean-modules-{}", value.as_str().unwrap()));
            }
            plan[key] = value;
            fs::write(&path, serde_json::to_vec(&plan)?)?;
            let mut io = ArchiveProbe::default();
            assert_eq!(
                read_receipt_plan(&mut io, path.as_os_str()).unwrap_err().to_string(),
                "invalid compiler receipt plan",
                "{plan}"
            );
            assert_eq!(io.calls, ["read", "decode"]);
        }
        fs::write(&path, format!("{valid}\n"))?;
        let mut io = ArchiveProbe { fail: Some("verify"), ..ArchiveProbe::default() };
        assert_eq!(
            read_receipt_plan(&mut io, path.as_os_str()).unwrap_err().to_string(),
            "verify"
        );
        assert_eq!(io.calls, ["read", "decode", "verify"]);
        let mut io = ArchiveProbe::default();
        assert_eq!(read_receipt_plan(&mut io, path.as_os_str())?, (source.into(), valid));
        assert_eq!(io.calls, ["read", "decode", "verify"]);
        assert_eq!(io.result, Some(json!(source)));
        Ok(())
    }

    #[test]
    fn worker_archive_unit_entries_inventory_order() -> Result<()> {
        let mut io = ArchiveProbe { fail: Some("inventory"), ..ArchiveProbe::default() };
        for dag in [
            Value::Null, json!({}), json!({"units":null}), json!({"units":[]}),
            json!({"units":""}), json!({"units":1}), json!({"units":[{}]}),
        ] {
            let plan = json!({"compiler_dag":dag});
            assert_eq!(
                read_unit_entries(&mut io, &plan).unwrap_err().to_string(),
                "missing compiler units"
            );
        }
        let mut plan = json!({"compiler_dag":{"units":{}}});
        assert_eq!(read_unit_entries(&mut io, &plan)?, json!([]));
        assert!(io.calls.is_empty());
        plan["compiler_dag"]["units"] = json!({"a":null, "b":{}});
        assert_eq!(compiler_unit_count(&plan)?, 2);
        assert_eq!(read_unit_entries(&mut io, &plan).unwrap_err().to_string(), "inventory");
        assert_eq!(io.calls, ["inventory"]);
        let mut io = ArchiveProbe::default();
        assert_eq!(read_unit_entries(&mut io, &plan)?, json!(["last", "first", "last"]));
        assert_eq!(io.calls, ["inventory"]);
        Ok(())
    }

    impl ReceiptSource<Value> for UnitReceipts {
        type Selected = crate::compiler_receipts::runtime::Selected;
        // verus-boundary cc18f6585a7b8167b360cee2479c05b0d8976e85a505c88f519e0e12f3a09079 Construct the original empty JSON object for plans without compiler units.
        fn empty() -> Value {
            json!({})
        }
        // verus-boundary 2b66df12e19500297176aa119213f21eefa9b5863725f8e01ebafe0f2acc0f14 Use unit_entries with the unchanged plan and preserve its first diagnostic.
        fn entries(&mut self, plan: &Value) -> Result<Value> {
            unit_entries(plan)
        }
        // verus-boundary 7b7295a22c09938926ce70da0bfc26ee4863bb459fc82cfb8f580eed6ceee4a6 Pass the mutable plan and parts to coherent_units with the original inventory.
        fn select(
            &mut self,
            plan: &mut Value,
            entries: &Value,
            parts: &mut Vec<Value>,
        ) -> Result<Self::Selected> {
            coherent_units(plan, entries, parts)
        }
        // verus-boundary 1f8a79470cad0931fc239a2622a99c0fad4e34bf49bf4b500c4b6a934ba9a43f Supply the selected rows, updated plan, original inventory and ordered parts to complete_rows.
        fn complete(
            &mut self,
            plan: &Value,
            selected: &Self::Selected,
            entries: &Value,
            parts: &[Value],
        ) -> Result<Value> {
            crate::compiler_receipts::runtime::complete_rows(plan, selected, entries, parts)
        }
        // verus-boundary 27b182346a3359f12ba8a108504579173b7006d1d1026b2a8e52a09f820c4910 Invoke historical_units with the original plan and inventory.
        fn historical(&mut self, plan: &Value, entries: &Value) -> Result<Value> {
            historical_units(plan, entries)
        }
        // verus-boundary 042c54f78bcd13a07d1a1761f604964e8cb2010d8348f9a31ac9b4b6726599b8 Recheck the source commit through verify_checkout before serialization.
        fn checkout(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }
        // verus-boundary 6b7ce995101a78ebb8947f0954f2b37da90a2c316576c3e7722dbc9d7f9bae6c Serialize the supplied JSON object to compact bytes with serde_json.
        fn encode(&mut self, rows: &Value) -> Result<Vec<u8>> {
            Ok(serde_json::to_vec(rows)?)
        }
    }

    impl ReceiptSink<Box<dyn Error>> for ArchiveStreams {
        // verus-boundary 67122b327ca81faca2f41ea6abefb61f5151d00f3cd7571b002e2bb0838ec8be Write the exact bytes to locked stdout without an added newline, returning the native write_all result.
        fn write(&mut self, data: &[u8]) -> Result<()> {
            use std::io::Write;
            Ok(std::io::stdout().lock().write_all(data)?)
        }
        // verus-boundary f3aee46e8052a8916e8db80926678afb4bb8bc2df70d2b48f7846c2147de116c Forward the original error to the native stderr line printer.
        fn error(&mut self, e: Box<dyn Error>) {
            self.stderr(e);
        }
    }

    // verus-boundary d8d19b22cd59b94b7f8ae3185d1b6bcf2479f068cdde4b2b4b349482b3c021ea Pass the checked_compiler_plan result and existing unit readers to read_unit_receipts.
    fn receipt_bytes(path: &std::ffi::OsStr) -> Result<Vec<u8>> {
        read_unit_receipts(&mut UnitReceipts, checked_compiler_plan(path))
    }

    // verus-boundary 8657dd00334345308eb9abb74a05d931b92a56e9eae9d90994fd371e38cb6916 Bind the receipt result and native streams to output_receipts and convert the returned status to ExitCode.
    pub fn receipt_command(path: &std::ffi::OsStr) -> ExitCode {
        ExitCode::from(output_receipts(&mut ArchiveStreams, receipt_bytes(path)))
    }

    #[cfg(test)]
    impl ReceiptSource<Value> for ArchiveProbe {
        type Selected = &'static str;
        fn empty() -> Value {
            UnitReceipts::empty()
        }
        fn entries(&mut self, plan: &Value) -> Result<Value> {
            self.hit("entries")?;
            let rows = plan["compiler_dag"]["units"]
                .as_object()
                .ok_or("missing compiler units")?;
            assert!(rows.is_empty());
            Ok(json!(["inventory"]))
        }
        fn select(
            &mut self,
            plan: &mut Value,
            entries: &Value,
            parts: &mut Vec<Value>,
        ) -> Result<Self::Selected> {
            self.hit("select")?;
            assert_eq!(entries, &json!(["inventory"]));
            assert!(parts.is_empty());
            plan["source_only"] = json!(true);
            parts.extend([json!("first"), json!("second")]);
            Ok("selected")
        }
        fn complete(
            &mut self,
            plan: &Value,
            selected: &Self::Selected,
            entries: &Value,
            parts: &[Value],
        ) -> Result<Value> {
            self.hit("complete")?;
            assert_eq!(plan["source_only"], true);
            assert_eq!(*selected, "selected");
            assert_eq!(entries, &json!(["inventory"]));
            assert_eq!(parts, &[json!("first"), json!("second")]);
            Ok(json!({"complete":true}))
        }
        fn historical(&mut self, plan: &Value, entries: &Value) -> Result<Value> {
            self.hit("historical")?;
            assert!(plan.get("source_only").is_none());
            assert_eq!(entries, &json!(["inventory"]));
            Ok(json!({"history":true}))
        }
        fn checkout(&mut self, source: &str) -> Result<()> {
            self.hit("checkout")?;
            assert_eq!(source, "source");
            Ok(())
        }
        fn encode(&mut self, rows: &Value) -> Result<Vec<u8>> {
            self.hit("encode")?;
            UnitReceipts.encode(rows)
        }
    }

    #[test]
    fn worker_archive_receipts_dag_and_coherence() -> Result<()> {
        let read =
            |io: &mut ArchiveProbe, plan| read_unit_receipts(io, Ok(("source".into(), plan)));
        for plan in [json!({}), json!({"compiler_dag":{"coherent":true}})] {
            let mut io = ArchiveProbe::default();
            assert_eq!(read(&mut io, plan)?, b"{}");
            assert_eq!(io.calls, ["checkout", "encode"]);
        }
        for dag in [
            Value::Null,
            json!([]),
            json!(false),
            json!({"units":null}),
            json!({"units":[],"coherent":true}),
        ] {
            let mut io = ArchiveProbe::default();
            assert_eq!(
                read(&mut io, json!({"compiler_dag":dag}))
                    .unwrap_err()
                    .to_string(),
                "missing compiler units"
            );
            assert_eq!(io.calls, ["entries"]);
        }
        for flag in [
            Value::Null,
            json!(false),
            json!("true"),
            json!(1),
            json!([true]),
        ] {
            let mut io = ArchiveProbe::default();
            let plan = json!({"compiler_dag":{"units":{},"coherent":flag}});
            assert_eq!(read(&mut io, plan)?, br#"{"history":true}"#);
            assert_eq!(io.calls, ["entries", "historical", "checkout", "encode"]);
        }
        let mut io = ArchiveProbe::default();
        let plan = json!({"compiler_dag":{"units":{},"coherent":true}});
        assert_eq!(read(&mut io, plan)?, br#"{"complete":true}"#);
        assert_eq!(
            io.calls,
            ["entries", "select", "complete", "checkout", "encode"]
        );
        Ok(())
    }

    #[test]
    fn worker_archive_receipts_first_error() {
        let mut io = ArchiveProbe::default();
        assert_eq!(
            read_unit_receipts(&mut io, Err("plan".into()))
                .unwrap_err()
                .to_string(),
            "plan"
        );
        assert!(io.calls.is_empty());
        for (plan, steps) in [
            (json!({}), &["checkout", "encode"][..]),
            (
                json!({"compiler_dag":{"units":{}}}),
                &["entries", "historical", "checkout", "encode"][..],
            ),
            (
                json!({"compiler_dag":{"units":{},"coherent":true}}),
                &["entries", "select", "complete", "checkout", "encode"][..],
            ),
        ] {
            for (i, &step) in steps.iter().enumerate() {
                io.calls.clear();
                io.fail = Some(step);
                let result = read_unit_receipts(&mut io, Ok(("source".into(), plan.clone())));
                assert_eq!(result.unwrap_err().to_string(), step);
                assert_eq!(io.calls, steps[..=i]);
            }
        }
    }

    #[test]
    fn worker_archive_receipts_raw_write_and_error() {
        #[derive(Default)]
        struct Sink {
            writes: Vec<Vec<u8>>,
            errors: Vec<String>,
            prefix: Vec<u8>,
            fail: bool,
        }
        impl ReceiptSink<Box<dyn Error>> for Sink {
            fn write(&mut self, data: &[u8]) -> Result<()> {
                self.writes.push(data.to_vec());
                if self.fail {
                    self.prefix.extend_from_slice(&data[..2]);
                    return Err("write error".into());
                }
                Ok(())
            }
            fn error(&mut self, e: Box<dyn Error>) {
                self.errors.push(format!("{e}\n"));
            }
        }
        let mut io = Sink::default();
        let data = br#"{"receipts":[]}"#.to_vec();
        assert_eq!(output_receipts(&mut io, Err("decode error".into())), 1);
        assert_eq!(io.errors, ["decode error\n"]);
        assert!(io.writes.is_empty());
        assert_eq!(output_receipts(&mut io, Ok(data.clone())), 0);
        assert_eq!(io.writes, [data.clone()]);
        assert_eq!(io.errors, ["decode error\n"]);
        io.fail = true;
        assert_eq!(output_receipts(&mut io, Ok(data.clone())), 1);
        assert_eq!(io.prefix, data[..2]);
        assert_eq!(io.writes, [data.clone(), data]);
        assert_eq!(io.errors, ["decode error\n", "write error\n"]);
    }

    fn coherent_layout(plan: &mut Value) -> Result<()> {
        use crate::compiler_receipts::runtime::assembled;
        let entries = unit_entries(plan)?;
        let selected = coherent_units(plan, &entries, &mut Vec::new())?;

        // Split records are addressed by the pre-split assembly. Child shards
        // need fresh identities over their own selected members.
        let prepared = assembled(plan, &selected)?;
        let original = plan["shards"].take();
        plan["shards"] = prepared;
        if plan["shards"]
            .as_object()
            .is_some_and(|rows| !rows.is_empty())
        {
            let splits = load_splits(plan)?;
            if !splits.is_empty() {
                plan["shards"] = original;
                expand(plan, splits)?;
                plan["shards"] = assembled(plan, &selected)?;
            }
        }
        Ok(())
    }

    fn resolve_index(mut plan: Value, report: bool) -> Result<Vec<u8>> {
        use crate::staged_compiler::runtime::{assemble, matches_plan};
        if plan["historical_index"] == true {
            return Err("historical compiler index unavailable".into());
        }
        let inherited = plan["inherited"]
            .as_object()
            .ok_or("missing inherited receipts")?;
        if plan["compiler_dag"]["coherent"] == true {
            if report {
                return Err("unexpected compiler dependencies in report plan".into());
            }
            coherent_layout(&mut plan)?;
        } else if !report
            && plan["shards"]
                .as_object()
                .ok_or("invalid planned shards")?
                .keys()
                .any(|k| !inherited.contains_key(k))
        {
            let splits = load_splits(&plan)?;
            expand(&mut plan, splits)?;
        }
        let mut lookup = plan.clone();
        lookup["shards"]
            .as_object_mut()
            .ok_or("invalid planned shards")?
            .retain(|name, shard| {
                !plan["inherited"]
                    .get(name)
                    .is_some_and(|row| matches_plan(row, shard, report))
            });
        let rows = if lookup["shards"].as_object().unwrap().is_empty() {
            json!({})
        } else {
            recover_rows(&lookup)?
        };
        assemble(&plan, &rows)
    }

    // verus-boundary f9abfc39ef95b6a5c33478ede6b2248489f7d23b3ccda8bff6e6a1698520267e Read Git input status and HEAD and translate the clean_checkout result into the original CLI error.
    pub(crate) fn verify_checkout(source: &str) -> Result<()> {
        let root = std::path::Path::new(".");
        let status =
            crate::input_status(root, crate::git).map_err(|_| "cannot inspect compiler inputs")?;
        let head = crate::git(root, &["rev-parse", "--verify", "HEAD"], &[])
            .map_err(|_| "cannot resolve compiler checkout")?;
        crate::publication_policy::clean_checkout(
            source.as_bytes(),
            head.as_bytes(),
            status.as_bytes(),
        )
        .then_some(())
        .ok_or_else(|| "compiler inputs differ from the checked-out commit".into())
    }

    pub(crate) use super::SavedPlan;

    // Only a definitive absence may authorize a new checkout plan.
    // verus-boundary c3d9ed3190fdc7ca45194d0eed894e13a695f9d541bd756e9ea3735420cba20c Connect publisher admission, environment, Git HEAD and the addressed Release and ref API to lookup_saved_plan.
    pub(crate) fn saved_compiler_plan() -> Result<(String, Option<SavedPlan>)> {
        crate::module_publication::runtime::admit_compiler_plan()?;
        lookup_saved_plan(
            env::var("GITHUB_REPOSITORY").map_err(Into::into),
            REPO,
            || {
                let head = String::from_utf8(checked(
                    Command::new("git").args(["rev-parse", "HEAD"]).output()?,
                )?)?;
                Ok(head.trim().to_owned())
            },
            |source| verify_checkout(source),
            |source| {
                let tag = format!("lean-modules-{source}");
                Ok(optional(&format!("releases/tags/{tag}"))?.map(|release| (tag, release)))
            },
            |source, (tag, release)| {
                check_source(&release, &tag, source)?;
                saved_asset(source, &tag, &release)
            },
            |message| message.into(),
        )
    }

    // verus-boundary 569b503aeb7380c0efa3c15bf6b29e52746da6ffeaf207f54fc5b5004dd30f87 Project the v2 Release row and decoded JSON header and counts for read_saved_plan without reserializing the downloaded bytes.
    fn saved_asset(source: &str, tag: &str, release: &Value) -> Result<Option<SavedPlan>> {
        let asset = assets(release).map(|catalog| {
            catalog
                .get(PLAN_ASSET)
                .map(|&a| (a, a["state"] == "starter", a["size"].as_u64()))
        });
        read_saved_plan(
            source.as_bytes(),
            asset,
            |asset| {
                let data = read_bytes(asset)?;
                let mut plan: Value = serde_json::from_slice(&data)?;
                let Some(Value::String(sha)) = plan.get_mut("source").map(Value::take) else {
                    return Err("invalid source".into());
                };
                Ok(PlanFields {
                    data,
                    compiler: plan["kind"] == "compiler",
                    schema: plan["schema"] == "lean-module-shards-v1",
                    version: plan["version"] == tag,
                    source: sha.into_bytes(),
                    lanes: plan["lanes"].as_array().map(Vec::len),
                    shards: plan["shards"].as_object().map(|rows| rows.len()),
                })
            },
            |message| message.into(),
        )
    }

    // verus-boundary 3e67c057ddef39e85d8e1a152cbaf0621edd39d469e9904e822164fab87d96d5 Append the original matrix and nonempty lane flag to the optional Actions output file.
    pub(crate) fn compiler_outputs(lanes: usize) -> Result<()> {
        use std::io::Write;
        if let Some(output) = env::var_os("GITHUB_OUTPUT").filter(|s| !s.is_empty()) {
            let mut file = fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(output)?;
            writeln!(file, "matrix={{\"lane\": []}}\nhas_work={}", lanes > 0)?;
        }
        Ok(())
    }

    // verus-boundary 48844c1d5099f05e792aa11cdf163a734d7b07483a16d33c04ed4833fe7d17b8 Wire replay to checkout, raw stdout and Actions outputs, reporting errors on stderr and returning the process exit code.
    pub fn replay_compiler_plan() -> ExitCode {
        use std::io::Write;
        replay(
            saved_compiler_plan(),
            |source| verify_checkout(source),
            |bytes| Ok(std::io::stdout().lock().write_all(bytes)?),
            compiler_outputs,
        )
        .map(ExitCode::from)
        .unwrap_or_else(|err| {
            eprintln!("{err}");
            ExitCode::FAILURE
        })
    }

    pub(crate) fn report_source() -> Result<String> {
        publication_source(true)
    }

    pub(crate) fn publication_source(report: bool) -> Result<String> {
        if !writer(
            env::var("GITHUB_REPOSITORY")?.as_bytes(),
            REPO.as_bytes(),
            check_publisher(report).is_ok(),
        ) {
            return Err("unexpected module publisher".into());
        }
        let head = String::from_utf8(checked(
            Command::new("git")
                .args(["rev-parse", "--verify", "HEAD"])
                .output()?,
        )?)?;
        let source = head.trim_end();
        verify_checkout(source)?;
        Ok(source.to_owned())
    }

    struct CompilerMetadata<'a> {
        tag: &'a str,
        source: &'a str,
        release: &'a Value,
    }

    impl MetadataStore for CompilerMetadata<'_> {
        type Error = Box<dyn Error>;

        // verus-boundary ca84aa316c6a70d835be169b26153e6ac1c8ecfb6eaca69dc2d6bf27654a6c42 Forward the pinned source to the Git checkout observer.
        fn checkout(&mut self) -> Result<()> {
            verify_checkout(self.source)
        }

        // verus-boundary 060b41ba19a9b4fbb03ea10ccdde6075b5ed35f29780c481159947a95199691e Format sha2, call the immutable Release store and return the readback of that asset to store_metadata_asset.
        fn store(&mut self, name: &str, bytes: &[u8]) -> Result<Vec<u8>> {
            let digest = format!("sha256:{}", sha(bytes));
            let stored = store_index(self.release, self.tag, name, bytes, &digest)?;
            read_bytes(&stored)
        }

        // verus-boundary 79a07a7814852debed5fd050953944bf77d8e2458bf953d26b572e7980f727af Query the Release reference for the original tag and source.
        fn tag(&mut self) -> Result<()> {
            check_source(self.release, self.tag, self.source)
        }

        // verus-boundary 2db48acdc79afe72918d5dd6085cd06ae455bc2028c6709282788d1cefa1edb6 Box the original readback mismatch diagnostic.
        fn mismatch(&self) -> Self::Error {
            "stored compiler metadata differs from plan".into()
        }
    }

    // verus-boundary 735d74e5bd3e1eb6dfbb91600a35878885439372db73f2081334a974dc0486a9 Supply the original Git observations, Release catalog and serde coordinates to compiler_release, prior_coordinates and store_metadata.
    pub(crate) fn store_compiler_metadata(
        plan: &Value,
        layout: Option<&[u8]>,
        data: &[u8],
    ) -> Result<()> {
        let tag = field(plan, "version")?;
        let source = field(plan, "source")?;
        verify_checkout(source)?;
        let release = compiler_release(
            optional(&format!("releases/tags/{tag}")),
            layout.is_some(),
            || create_release(tag, source, false),
            || "missing compiler publication".into(),
        )?;
        check_source(&release, tag, source)?;
        let catalog = assets(&release)?;
        prior_coordinates(
            layout.is_some(),
            catalog.get(FINAL).copied().filter(|a| a["state"] == "uploaded"),
            catalog.get("publication-layout.json").copied(),
            |index| {
                let saved: Value = serde_json::from_slice(&read_bytes(index)?)?;
                check_index_identity(&saved, tag, source, "compiler")
            },
            |asset| {
                let saved: Value = serde_json::from_slice(&read_bytes(asset)?)?;
                validate_layout(&saved, plan, tag)?;
                Ok((
                    saved["capacity"] == plan["capacity"],
                    saved["base_version"] == plan["base_version"],
                ))
            },
            |message| message.into(),
        )?;
        let mut io = CompilerMetadata { tag, source, release: &release };
        store_metadata(&mut io, layout, data)
    }

    pub(crate) fn publish_report_layout(plan: &Value, layout: &Value) -> Result<()> {
        let tag = field(plan, "version")?;
        let source = field(plan, "source")?;
        let protected = writer(
            env::var("GITHUB_REPOSITORY")?.as_bytes(),
            REPO.as_bytes(),
            check_publisher(true).is_ok(),
        );
        let head = String::from_utf8(checked(
            Command::new("git")
                .args(["rev-parse", "--verify", "HEAD"])
                .output()?,
        )?)?;
        let authorized = stage_allowed(
            protected,
            addressed_tag(tag.as_bytes(), source.as_bytes(), true),
            head.trim_end().as_bytes(),
            source.as_bytes(),
        );
        if !report_plan_allowed(
            authorized,
            plan["kind"] == "report" && plan["schema"] == "lean-module-shards-v1",
            plan["source_only"] == true,
            plan["compiler_version"] == format!("lean-modules-{source}"),
            layout.is_null()
                || (layout["base_version"] == plan["base_version"]
                    && layout["capacity"] == plan["capacity"]
                    && validate_layout(layout, plan, tag).is_ok()),
        ) {
            return Err("invalid report publisher, checkout or layout".into());
        }
        // Finished publications and validated checkpoints already own their coordinates.
        if layout.is_null() {
            return Ok(());
        }
        let data = crate::staged_compiler::runtime::wire_json(layout)?.into_bytes();
        if data.len() as u64 > LIMIT {
            return Err("invalid report layout size".into());
        }
        let release = match optional(&format!("releases/tags/{tag}"))? {
            Some(release) => release,
            None => create_release(tag, source, true)?,
        };
        check_source(&release, tag, source)?;
        let digest = format!("sha256:{}", sha(&data));
        let stored = store_index(&release, tag, "publication-layout.json", &data, &digest)?;
        if !equal_bytes(&read_bytes(&stored)?, &data) {
            return Err("stored report layout differs from plan".into());
        }
        check_source(&release, tag, source)
    }

    fn stage_bytes(args: &[OsString]) -> Result<Vec<u8>> {
        use crate::staged_compiler::runtime::{assemble, check_plan};
        use std::io::Write;
        let (plan_path, partials) = match args {
            [path] => (path, None),
            [path, receipts] => (path, Some(receipts)),
            _ => return Err("usage: stage-module-index PLAN [PARTIALS]".into()),
        };
        let plan: Value = serde_json::from_slice(&fs::read(plan_path)?)?;
        let report = match field(&plan, "kind")? {
            "compiler" => false,
            "report" => true,
            _ => return Err("invalid publication kind".into()),
        };
        let tag = field(&plan, "version")?;
        let source = field(&plan, "source")?;
        let protected = writer(
            env::var("GITHUB_REPOSITORY")?.as_bytes(),
            REPO.as_bytes(),
            check_publisher(report).is_ok(),
        );
        let head = String::from_utf8(checked(
            Command::new("git").args(["rev-parse", "HEAD"]).output()?,
        )?)?;
        if plan["schema"] != "lean-module-shards-v1"
            || !stage_allowed(
                protected,
                addressed_tag(tag.as_bytes(), source.as_bytes(), report),
                head.trim_end().as_bytes(),
                source.as_bytes(),
            )
        {
            return Err("invalid publisher or checkout for staging".into());
        }
        let prior = optional(&format!("releases/tags/{tag}"))?;
        if let Some(r) = &prior {
            check_source(r, tag, source)?;
        }
        let existing = match &prior {
            None => None,
            Some(r) => {
                let catalog = assets(r)?;
                [CANDIDATE, FINAL]
                    .into_iter()
                    .filter_map(|n| catalog.get(n))
                    .find(|v| v["state"] == "uploaded")
                    .copied()
            }
        };
        let bytes = match existing {
            Some(asset) => read_bytes(asset)?,
            None => match partials {
                Some(file) => assemble(&plan, &serde_json::from_slice(&fs::read(file)?)?)?,
                None => resolve_index(plan.clone(), report)?,
            },
        };
        if bytes.len() as u64 > LIMIT {
            return Err("invalid candidate index size".into());
        }
        let index: Value = serde_json::from_slice(&bytes)?;
        if existing.is_some() {
            check_plan(&plan, &index)?;
        }
        let empty = json!({"assets":[]});
        check_shards(&index, prior.as_ref().unwrap_or(&empty), report, true)?;
        let created;
        let release = match prior.as_ref() {
            Some(r) => r,
            None => {
                created = create_release(tag, source, report)?;
                check_source(&created, tag, source)?;
                &created
            }
        };
        let digest = sha(&bytes);
        let stored = store_index(release, tag, CANDIDATE, &bytes, &format!("sha256:{digest}"))?;
        let body = read_bytes(&stored)?;
        if !equal_bytes(&bytes, &body) {
            return Err("staged candidate readback differs".into());
        }
        cache_candidate(tag, &digest, &body)?;
        if let Some(path) = env::var_os("GITHUB_OUTPUT").filter(|p| !p.is_empty()) {
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)?;
            if existing.is_some() {
                writeln!(file, "candidate_sha256={digest}")?;
            }
            if report {
                writeln!(file, "report_sha256={digest}")?;
            }
        }
        Ok(body)
    }

    pub fn stage(args: &[OsString]) -> ExitCode {
        use std::io::Write;
        match stage_bytes(args).and_then(|data| Ok(std::io::stdout().lock().write_all(&data)?)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    fn execute(args: &[OsString]) -> Result<Value> {
        let (kind, version, audit) = match args {
            [kind, version] => (kind, version, false),
            [opt, kind, version] if opt == "--check-published" => (kind, version, true),
            _ => return Err("expected [--check-published] compiler|report VERSION".into()),
        };
        let kind = kind.to_str().ok_or("invalid publication kind")?;
        let report = match kind {
            "report" => true,
            "compiler" => false,
            _ => return Err("invalid publication kind".into()),
        };
        if !audit
            && !writer(
                env::var("GITHUB_REPOSITORY")?.as_bytes(),
                REPO.as_bytes(),
                check_publisher(report).is_ok(),
            )
        {
            return Err(
                "only the protected generation publisher can promote a module index".into(),
            );
        }
        let tag = version.to_str().ok_or("invalid module version")?;
        let source = tag
            .get(13..53)
            .filter(|s| addressed_tag(tag.as_bytes(), s.as_bytes(), report))
            .ok_or("invalid staged module version")?;
        let expected = env::var(format!(
            "LEAN_{}_VERIFIED_INDEX_SHA256",
            kind.to_ascii_uppercase()
        ))?;
        if !lowercase_hex(expected.as_bytes(), 64) {
            return Err("invalid verified index digest".into());
        }
        let release = get(&format!("releases/tags/{tag}"))?;
        check_source(&release, tag, source)?;
        promote(&release, tag, source, kind, report, audit, &expected)
    }

    // verus-boundary a085266a811029e77d85b8c72efb75810ecda4678e9b5c14eb0001ab4b92e4f8 Read the addressed ref and decode Release and tag metadata for release_matches, converting failure to the CLI diagnostic.
    pub(crate) fn check_source(release: &Value, tag: &str, source: &str) -> Result<()> {
        let reference = get(&format!("git/ref/tags/{tag}"))?;
        let identity = Release {
            tag: field(release, "tag_name")?.as_bytes(),
            draft: release["draft"].as_bool().ok_or("missing draft flag")?,
            prerelease: release["prerelease"]
                .as_bool()
                .ok_or("missing prerelease flag")?,
            reference: field(&reference, "ref")?.as_bytes(),
            object_type: field(&reference["object"], "type")?.as_bytes(),
            object_sha: field(&reference["object"], "sha")?.as_bytes(),
        };
        release_matches(tag.as_bytes(), source.as_bytes(), &identity)
            .then_some(())
            .ok_or_else(|| "module tag differs from its claimed source".into())
    }

    fn promote(
        release: &Value,
        tag: &str,
        source: &str,
        kind: &str,
        report: bool,
        audit: bool,
        expected: &str,
    ) -> Result<Value> {
        let catalog = assets(release)?;
        let candidate = [CANDIDATE, FINAL]
            .into_iter()
            .filter_map(|name| catalog.get(name))
            .find(|a| a["state"] == "uploaded")
            .ok_or("complete staged module index unavailable")?;
        let data = read_bytes(candidate)?;
        let hash = sha(&data);
        let advertised = field(candidate, "digest")?
            .strip_prefix("sha256:")
            .ok_or("missing asset digest")?;
        if !verified_digest(expected.as_bytes(), hash.as_bytes(), advertised.as_bytes()) {
            return Err(format!("{kind} publication requires the verified index digest").into());
        }
        let index: Value = serde_json::from_slice(&data)?;
        if index["schema"] != "lean-module-shards-v1"
            || index["version"] != tag
            || index["source"] != source
            || index.get("kind").map_or(report, |k| k != kind)
            || !index["targets"].is_object()
        {
            return Err("module index identity differs from its version".into());
        }
        if report {
            report_history(&index, source)?;
        }
        let pending = check_shards(&index, release, report, audit)?;
        let digest = format!("sha256:{expected}");
        let status = if audit {
            let asset = catalog.get(FINAL).ok_or("missing final index")?;
            let body = read_bytes(asset)?;
            if !accepted(
                &body,
                &data,
                matches(asset, &data, &digest),
                verified_index(
                    field(asset, "name")?.as_bytes(),
                    field(asset, "label")?.as_bytes(),
                    report,
                ),
            ) {
                return Err("published index does not match verified bytes and label".into());
            }
            "verified"
        } else {
            if let Some(item) = catalog.get(FINAL) {
                if !matches!(
                    transfer(
                        true,
                        true,
                        item["state"] == "starter",
                        item["size"] == 0,
                        false,
                        item["state"] == "uploaded",
                        matches(item, &data, &digest)
                    ),
                    Transfer::ReadBack | Transfer::Recover
                ) {
                    return Err("immutable Release asset conflicts: index.json".into());
                }
            }
            if let Some((title, body)) =
                crate::module_page::runtime::update(&index, release, report)?
            {
                let id = identifier(release)?;
                let updated: Value = serde_json::from_slice(&checked(
                    api(&format!("releases/{id}"))
                        .args([
                            "-X",
                            "PATCH",
                            "-f",
                            &format!("name={title}"),
                            "-f",
                            &format!("body={body}"),
                        ])
                        .output()?,
                )?)?;
                if identifier(&updated)? != id
                    || updated["tag_name"] != tag
                    || updated["name"] != title
                    || updated["body"] != body
                {
                    return Err("module release page update did not persist".into());
                }
            }
            clear_labels(pending)?;
            // Replace a temporary index fingerprint directly with the acceptance label after readback.
            finalize(release, tag, report, &data, &digest)?;
            "published"
        };
        Ok(json!({"version":tag,"status":status}))
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match execute(args) {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("module promotion: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
