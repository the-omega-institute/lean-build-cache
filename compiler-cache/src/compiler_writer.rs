//! Persist a compiler plan only for the protected publisher and its clean checkout.
use crate::publication_policy::{PLAN_ASSET, addressed_tag, release_metadata_size};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg(verus_keep_ghost)]
verus! {
spec fn compiler_address(tag: Seq<u8>, source: Seq<u8>) -> bool {
    let prefix = "lean-modules-".spec_bytes();
    tag.len() == 53 && source.len() == 40 && tag == prefix + source &&
        forall|i: int| 0 <= i < 40 ==> ('0' as u8) <= (#[trigger] source[i]) <= ('9' as u8)
            || ('a' as u8) <= source[i] <= ('f' as u8)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (protected && compiler && coherent && compiler_address(tag@, source@))
))]
fn allowed(protected: bool, compiler: bool, coherent: bool, tag: &[u8], source: &[u8]) -> bool {
    let ok = protected
        && compiler
        && coherent
        && tag.len() == 53
        && source.len() == 40
        && addressed_tag(tag, source, false);
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("lean-modules-");
        reveal_strlit("");
        vstd::string::is_ascii_spec_bytes("lean-modules-");
        vstd::string::is_ascii_spec_bytes("");
        let prefix = "lean-modules-".spec_bytes();
        if ok {
            vstd::assert_seqs_equal!(tag@.subrange(13, 53).subrange(0, 40), tag@.subrange(13, 53));
            vstd::assert_seqs_equal!(tag@, prefix + source@);
        } else if compiler_address(tag@, source@) {
            vstd::assert_seqs_equal!(tag@.subrange(0, 13), prefix);
            vstd::assert_seqs_equal!(tag@.subrange(13, 53).subrange(0, 40), source@);
            vstd::assert_seqs_equal!(tag@.subrange(13, 53).subrange(40, 40), "".spec_bytes());
        }
    }
    ok
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (0 < size <= 134217728)
))]
fn metadata_size(size: usize) -> bool {
    size > 0 && size <= 134217728
}

// The size applies to the encoded asset. The checkout's LF is not on the wire.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.is_ok() == crate::publication_policy::metadata_fits(name, data.len() as u64),
    out.is_ok() ==> out->Ok_0 == data,
    out.is_err() ==> out == Err::<Vec<u8>,&str>("invalid compiler metadata size"),
))]
fn encode(name: &str, data: Vec<u8>) -> Result<Vec<u8>, &'static str> {
    if !release_metadata_size(name, data.len() as u64) {
        return Err("invalid compiler metadata size");
    }
    Ok(data)
}

#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_plan_limit_does_not_expand_layout_or_catalog() {
    const OLD: usize = 134_217_728;
    const MAX: u64 = 1_073_741_824;
    assert_eq!(PLAN_ASSET, "compiler-plan-v2.json");
    for n in [0, 1, OLD as u64, OLD as u64 + 1, MAX, MAX + 1, u64::MAX] {
        assert_eq!(release_metadata_size(PLAN_ASSET, n), (1..=MAX).contains(&n));
        for name in [
            "publication-layout.json",
            "compiler-plan-v1.json",
            "compiler-plan-v2.json.tmp",
        ] {
            assert_eq!(
                release_metadata_size(name, n),
                (1..=OLD as u64).contains(&n)
            );
        }
    }
    assert!(metadata_size(OLD));
    assert!(!metadata_size(OLD + 1));
    assert!(encode(PLAN_ASSET, Vec::new()).is_err());
    let payload = b" { } ";
    assert_eq!(encode(PLAN_ASSET, payload.to_vec()).unwrap(), payload);
}

#[cfg_attr(verus_keep_ghost,verus_spec(write => ensures
    write == (!finished && !resumed)
))]
fn write_layout(finished: bool, resumed: bool) -> bool {
    !finished && !resumed
}

// A catalog-only publication still has to recheck the source after a PUT.
// For a full publication the Release receives the exact bytes checked here.
struct Header<'a> {
    source: &'a str,
    tag: &'a str,
    repository: bool,
    compiler: bool,
    schema: bool,
    coherent: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
enum Step<'a, E> {
    Header(Result<Header<'a>, E>),
    Checkout(Seq<char>, Result<(), E>),
    Encode(Result<Vec<u8>, E>),
    Catalog(bool, Result<Option<Vec<u8>>, E>),
    Put(Seq<u8>, Result<(), E>),
    Store(Option<Seq<u8>>, Seq<u8>, Result<(), E>),
}

spec fn contents(layout: Option<&[u8]>) -> Option<Seq<u8>> {
    match layout { Some(v) => Some(v@), None => None }
}

trait Writer<'a> {
    type Error;
    spec fn log(&self) -> Seq<Step<'a, Self::Error>>;
    fn header(&mut self) -> (r: Result<Header<'a>, Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Header(r));
    fn verify(&mut self, source: &str) -> (r: Result<(), Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Checkout(source@, r));
    fn serialize(&mut self) -> (r: Result<Vec<u8>, Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Encode(r));
    fn catalog(&mut self, full: bool) -> (r: Result<Option<Vec<u8>>, Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Catalog(full, r));
    fn put(&mut self, data: &[u8]) -> (r: Result<(), Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Put(data@, r));
    fn store(&mut self, layout: Option<&[u8]>, plan: &[u8]) -> (r: Result<(), Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Store(contents(layout), plan@, r));
    fn error(&self, message: &'static str) -> Self::Error;
}

spec fn released<E>(log: Seq<Step<E>>, i: int, layout: Option<&[u8]>, plan: Option<Vec<u8>>,
    out: Result<Option<Vec<u8>>, E>) -> bool {
    match plan {
        None => log.len() == i && out == Ok(None),
        Some(bytes) => log.len() == i + 1 && match log[i] {
            Step::Store(l, p, result) => l == contents(layout) && p == bytes@ &&
                match result { Err(e) => out == Err(e), Ok(()) => out == Ok(plan) },
            _ => false,
        },
    }
}

spec fn catalogued<E>(log: Seq<Step<E>>, i: int, source: &str, layout: Option<&[u8]>,
    plan: Option<Vec<u8>>, out: Result<Option<Vec<u8>>, E>) -> bool {
    let n = log.len() - i;
    n > 0 && match log[i] {
        Step::Catalog(full, Err(e)) => full == plan.is_some() && n == 1 && out == Err(e),
        Step::Catalog(full, Ok(None)) => full == plan.is_some() && released(log, i+1, layout, plan, out),
        Step::Catalog(full, Ok(Some(data))) => full == plan.is_some() &&
            if !(0 < data.len() <= 134217728) { n == 1 && out is Err }
            else { n >= 2 && match log[i+1] {
                Step::Put(p, r) => p == data@ && match r {
                    Err(e) => n == 2 && out == Err(e),
                    Ok(()) => n >= 3 && match log[i+2] {
                        Step::Checkout(s, check) => s == source@ && match check {
                            Err(e) => n == 3 && out == Err(e),
                            Ok(()) => released(log, i+3, layout, plan, out),
                        },
                        _ => false,
                    },
                },
                _ => false,
            }},
        _ => false,
    }
}

spec fn persisted<E>(log: Seq<Step<E>>, i: int, admission: Result<(), E>, layout: Option<&[u8]>,
    full: bool, out: Result<Option<Vec<u8>>, E>) -> bool {
    let n = log.len() - i;
    match admission {
        Err(e) => n == 0 && out == Err(e),
        Ok(()) => n > 0 && match log[i] {
            Step::Header(Err(e)) => n == 1 && out == Err(e),
            Step::Header(Ok(h)) => if !(h.repository && h.compiler && h.schema && h.coherent
                    && compiler_address(h.tag.spec_bytes(), h.source.spec_bytes())) {
                n == 1 && out is Err
            } else { n >= 2 && match log[i+1] {
                Step::Checkout(s, r) => s == h.source@ && match r {
                    Err(e) => n == 2 && out == Err(e),
                    Ok(()) => if !full { catalogued(log, i+2, h.source, layout, None, out) }
                        else { n >= 3 && match log[i+2] {
                            Step::Encode(Err(e)) => n == 3 && out == Err(e),
                            Step::Encode(Ok(bytes)) => if 0 < bytes.len() <= 1_073_741_824 {
                                catalogued(log, i+3, h.source, layout, Some(bytes), out)
                            } else { n == 3 && out is Err },
                            _ => false,
                        }},
                },
                _ => false,
            }},
            _ => false,
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Writer<'a> {
    type Error;
    fn header(&mut self) -> Result<Header<'a>, Self::Error>;
    fn verify(&mut self, source: &str) -> Result<(), Self::Error>;
    fn serialize(&mut self) -> Result<Vec<u8>, Self::Error>;
    fn catalog(&mut self, full: bool) -> Result<Option<Vec<u8>>, Self::Error>;
    fn put(&mut self, data: &[u8]) -> Result<(), Self::Error>;
    fn store(&mut self, layout: Option<&[u8]>, plan: &[u8]) -> Result<(), Self::Error>;
    fn error(&self, message: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    catalogued(final(io).log(), old(io).log().len() as int, source, layout, plan, out),
    final(io).log().take(old(io).log().len() as int) == old(io).log(),
    out is Ok ==> out == Ok::<Option<Vec<u8>>, I::Error>(plan),
))]
fn publish_catalog<'a, I: Writer<'a>>(
    io: &mut I,
    source: &str,
    layout: Option<&[u8]>,
    plan: Option<Vec<u8>>,
) -> Result<Option<Vec<u8>>, I::Error> {
    if let Some(data) = io.catalog(plan.is_some())? {
        if !metadata_size(data.len()) {
            return Err(io.error("invalid compiler catalog size"));
        }
        io.put(data.as_slice())?;
        io.verify(source)?;
    }
    if let Some(data) = &plan {
        io.store(layout, data.as_slice())?;
    }
    Ok(plan)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    persisted(final(io).log(), old(io).log().len() as int, admission, layout, full, out),
    out is Ok ==> out->Ok_0.is_some() == full,
))]
fn persist_plan<'a, I: Writer<'a>>(
    io: &mut I,
    admission: Result<(), I::Error>,
    layout: Option<&[u8]>,
    full: bool,
) -> Result<Option<Vec<u8>>, I::Error> {
    admission?;
    let h = io.header()?;
    if !allowed(
        h.repository,
        h.compiler && h.schema,
        h.coherent,
        h.tag.as_bytes(),
        h.source.as_bytes(),
    ) {
        return Err(io.error("unexpected compiler publisher or plan"));
    }
    io.verify(h.source)?;
    #[cfg(verus_keep_ghost)]
    proof! { crate::publication_policy::compiler_plan_limit(); }
    let plan = if full {
        match encode(PLAN_ASSET, io.serialize()?) {
            Ok(bytes) => Some(bytes),
            Err(e) => return Err(io.error(e)),
        }
    } else {
        None
    };
    #[cfg(verus_keep_ghost)]
    let prefix: Ghost<Seq<Step<'a, I::Error>>> = verus_exec_expr!(Ghost(io.log()));
    let out = publish_catalog(io, h.source, layout, plan);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < prefix@.len() implies #[trigger] io.log()[j] == prefix@[j] by {
            assert(io.log().take(prefix@.len() as int)[j] == io.log()[j]);
        }
    }
    out
}

use crate::compiler_recovery::{Catalog, CatalogIter, units};
use crate::staged_compiler::{JsonShape, ReleaseRow};

type Seen<'a> = std::collections::BTreeSet<&'a str>;
type Built<V, T> = Result<T, <V as Catalog>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
type Key = Seq<char>;
type Items<'a,V> = Seq<(&'a String,&'a V)>;
type Table<V> = Map<Key,V>;

trait Manifest:Catalog+ReleaseRow {
    spec fn names(seen:&Seen)->Set<Key>;
    spec fn owner_error(name:Key)-><Self as Catalog>::Fault;
    fn unowned(name:&str)->(e:<Self as Catalog>::Fault) ensures e==Self::owner_error(name@);
    fn assigned(seen:&Seen,name:&str)->(ok:bool) ensures ok==Self::names(seen).contains(name@);
    spec fn encoded(inputs:Table<Self>,context:&Self,deps:&Self)->Self;
    spec fn document(mathlib:Key,rows:Table<Self>)->Self;
    spec fn accepted(rows:Table<Self>)->Built<Self,()>;
    spec fn wire(&self)->Built<Self,Vec<u8>>;
    fn member<'a>(&'a self,name:&str)->(item:Option<&'a Self>) ensures item==self.item(name@);
    fn start<'a>()->(seen:Seen<'a>) ensures Self::names(&seen)==Set::<Key>::empty();
    fn record<'a>(seen:&mut Seen<'a>,member:&'a str)->(fresh:bool)
        ensures fresh==!Self::names(old(seen)).contains(member@),
            Self::names(final(seen))==Self::names(old(seen)).insert(member@);
    fn entry(inputs:Self::Assets,context:&Self,deps:&Self)->(row:Self)
        ensures row==Self::encoded(Self::table(&inputs),context,deps);
    fn envelope(mathlib:&str,rows:Self::Table)->(catalog:Self)
        ensures catalog==Self::document(mathlib@,Self::view_map(&rows));
    fn validate(rows:Self::Table)->(r:Built<Self,()>)
        ensures r==Self::accepted(Self::view_map(&rows));
    fn wire_bytes(&self)->(out:Built<Self,Vec<u8>>) ensures out==self.wire();
}

spec fn collected<V:Manifest>(members:Seq<V>,targets:&V,seen:Set<Key>,inputs:Table<V>)
    ->(Set<Key>,Built<V,Table<V>>) decreases members.len() {
    if members.len()==0 {(seen,Ok(inputs))}
    else {match members[0].text() {
        None=>(seen,Err(V::message("invalid compiler member"@))),
        Some(name)=>{
            let next=seen.insert(name@);
            if seen.contains(name@) {(next,Err(V::message("repeated compiler member"@)))}
            else {match targets.item(name@) {
                None=>(next,Err(V::message("unknown compiler member"@))),
                Some(target)=>{
                    let key=target.field("key"@);
                    if key.text().is_none() {(next,Err(V::message("missing compiler input"@)))}
                    else {collected(members.drop_first(),targets,next,inputs.insert(name@,*key))}
                }
            }}
        }
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Manifest: Catalog + ReleaseRow {
    fn unowned(name: &str) -> <Self as Catalog>::Fault;
    fn assigned(seen: &Seen, name: &str) -> bool;
    fn member<'a>(&'a self, name: &str) -> Option<&'a Self>;
    fn start<'a>() -> Seen<'a>;
    fn record<'a>(seen: &mut Seen<'a>, member: &'a str) -> bool;
    fn entry(inputs: Self::Assets, context: &Self, deps: &Self) -> Self;
    fn envelope(mathlib: &str, rows: Self::Table) -> Self;
    fn validate(rows: Self::Table) -> Built<Self, ()>;
    fn wire_bytes(&self) -> Built<Self, Vec<u8>>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (V::names(final(seen)),match out {Err(e)=>Err(e),Ok(rows)=>Ok(V::table(&rows))})==
        collected(members@,targets,V::names(old(seen)),Map::empty()),
))]
fn collect_inputs<'a, V: Manifest>(
    members: &'a [V], targets: &V, seen: &mut Seen<'a>,
) -> Built<V, V::Assets> {
    let mut inputs = V::new_assets();
    let mut left = members;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant collected(left@,targets,V::names(seen),V::table(&inputs))==
            collected(members@,targets,V::names(old(seen)),Map::empty()),
        decreases left.len(),
    ))]
    loop {
        let Some((member, rest)) = left.split_first() else { return Ok(inputs); };
        let Some(name) = member.string() else {
            return Err(V::error("invalid compiler member"));
        };
        if !V::record(seen, name) {
            return Err(V::error("repeated compiler member"));
        }
        let Some(target) = targets.member(name) else {
            return Err(V::error("unknown compiler member"));
        };
        let key = Catalog::get_field(target, "key");
        if key.string().is_none() {
            return Err(V::error("missing compiler input"));
        }
        V::register(&mut inputs, name, key);
        left = rest;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn seed_available<V:Manifest>(seeds:&V,name:Key)->bool {
    match seeds.field("owners"@).field(name).text() {
        None=>false,
        Some(key)=>match seeds.field("rows"@).field(key@).field("sha256"@).text() {
            None=>false,
            Some(sha)=>{
                let b=sha.spec_bytes();
                b.len()==64 && forall|i:int| 0<=i<64 ==>
                    (48 <= (#[trigger] b[i]) <= 57 || 97 <= b[i] <= 102)
            },
        },
    }
}

spec fn inherited_matches<V:Manifest>(receipt:&V,shard:&V)->bool {
    receipt.at("members"@).equal_json(shard.at("members"@)) &&
    receipt.at("fingerprint"@).equal_json(shard.at("fingerprint"@)) &&
    (shard.item("assembly"@).is_none() ||
        receipt.at("assembly"@).equal_json(shard.at("assembly"@)))
}

spec fn inherited_groups<V:Manifest>(rows:Items<V>,shards:&V,groups:Set<Key>)->Set<Key>
    decreases rows.len(),
{
    if rows.len()==0 { groups }
    else {
        let (group,receipt)=rows[0];
        let next=match shards.item(group@) {
            Some(shard) if inherited_matches(receipt,shard)=>groups.insert(group@),
            _=>groups,
        };
        inherited_groups(rows.drop_first(),shards,next)
    }
}

spec fn matched<'a,V:Manifest+CatalogIter<'a>>(inherited:&'a V,shards:&V)->Set<Key> {
    match inherited.entries() {
        None=>Set::empty(),
        Some(rows)=>inherited_groups(rows,shards,Set::empty()),
    }
}

spec fn supplied<V:Manifest>(item:(&String,&V),seen:Set<Key>,kept:Set<Key>,seeds:&V)->bool {
    let (name,target)=item;
    let inherited=match target.field("shard"@).text() {
        None=>false,
        Some(group)=>kept.contains(group@),
    };
    seen.contains(name@) || inherited || seed_available(seeds,name@)
}

spec fn uncovered<'a,V:Manifest+CatalogIter<'a>>(
    items:Items<'a,V>,seen:Set<Key>,kept:Set<Key>,seeds:&V,
)->Option<&'a String> decreases items.len() {
    if items.len()==0 { None }
    else if supplied(items[0],seen,kept,seeds) {
        uncovered(items.drop_first(),seen,kept,seeds)
    } else { Some(items[0].0) }
}

proof fn coverage_iff<'a,V:Manifest+CatalogIter<'a>>(
    items:Items<'a,V>,seen:Set<Key>,kept:Set<Key>,seeds:&V,
)
    ensures uncovered(items,seen,kept,seeds).is_none() ==
        (forall|i:int| 0<=i<items.len() ==> supplied(#[trigger] items[i],seen,kept,seeds)),
    decreases items.len(),
{
    if items.len()>0 {
        if supplied(items[0],seen,kept,seeds) {
            let tail=items.drop_first();
            coverage_iff(tail,seen,kept,seeds);
            if uncovered(tail,seen,kept,seeds).is_none() {
                assert forall|i:int| 0<=i<items.len() implies
                    supplied(#[trigger] items[i],seen,kept,seeds) by {
                    if i>0 { assert(tail[i-1]==items[i]); }
                }
            } else {
                assert forall|i:int| 0<=i<tail.len() implies
                    #[trigger] tail[i]==items[i+1] by {}
            }
        }
    }
}
}
// Check each inherited group once. The publication layout already establishes
// that the members of each shard belong to that shard's targets.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    V::names(&out)==matched(inherited,shards),
))]
fn matching_inherited<'a,V: Manifest + CatalogIter<'a>>(
    inherited: &'a V, shards: &V,
) -> Seen<'a> {
    let mut groups = V::start();
    let Some(mut rows) = inherited.iter_rows() else { return groups; };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant inherited_groups(V::remaining(&rows),shards,V::names(&groups))==
            matched(inherited,shards),
        decreases V::remaining(&rows).len(),
    ))]
    loop {
        let Some((group, receipt)) = V::next(&mut rows) else { return groups; };
        if let Some(shard) = shards.member(group.as_str()) {
            if crate::staged_compiler::matches_plan(receipt, shard, false) {
                V::record(&mut groups, group.as_str());
            }
        }
    }
}


// This is the same owner -> row -> canonical digest projection as assembly_digest.
// Selection and recovery are still responsible for the archive and its provenance.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==seed_available(seeds,name@)))]
fn usable_seed<V: Manifest>(seeds: &V, name: &str) -> bool {
    let Some(key) = Catalog::get_field(Catalog::get_field(seeds, "owners"), name).string() else {
        return false;
    };
    let row = Catalog::get_field(Catalog::get_field(seeds, "rows"), key);
    let Some(sha) = Catalog::get_field(row, "sha256").string() else {
        return false;
    };
    crate::publication_policy::lowercase_hex(sha.as_bytes(), 64)
}

// compose already checked the physical partition and shard owners. An inherited
// group supplies its members together. A seed may coexist with a scheduled unit.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==uncovered(V::remaining(&targets),V::names(seen),V::names(kept),seeds),
    out.is_none() == (forall|i:int| 0<=i<V::remaining(&targets).len() ==>
        supplied(#[trigger] V::remaining(&targets)[i],V::names(seen),V::names(kept),seeds)),
))]
fn first_unowned<'a, V: Manifest + CatalogIter<'a>>(
    targets: V::Iter, seen: &Seen, kept: &Seen, seeds: &V,
) -> Option<&'a String> {
    #[cfg(verus_keep_ghost)]
    proof! { coverage_iff(V::remaining(&targets),V::names(seen),V::names(kept),seeds); }
    let mut left = targets;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            uncovered(V::remaining(&targets),V::names(seen),V::names(kept),seeds).is_none() ==
                (forall|i:int| 0<=i<V::remaining(&targets).len() ==>
                    supplied(#[trigger] V::remaining(&targets)[i],V::names(seen),V::names(kept),seeds)),
            uncovered(V::remaining(&left),V::names(seen),V::names(kept),seeds)==
            uncovered(V::remaining(&targets),V::names(seen),V::names(kept),seeds),
        decreases V::remaining(&left).len(),
    ))]
    loop {
        let Some((name, target)) = V::next(&mut left) else { return None; };
        if V::assigned(seen, name.as_str()) {
            continue;
        }
        if let Some(group) = Catalog::get_field(target, "shard").string() {
            if V::assigned(kept, group) {
                continue;
            }
        }
        if !usable_seed(seeds, name.as_str()) {
            return Some(name);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn catalog_rows<V:Manifest>(items:Items<V>,targets:&V,seen:Set<Key>,rows:Table<V>)
    ->Built<V,(Table<V>,Set<Key>)> decreases items.len() {
    if items.len()==0 {Ok((rows,seen))}
    else {
        let (id,unit)=items[0];
        match unit.field("members"@).list(){
            None=>Err(V::message("missing compiler members"@)),
            Some(names)=>if names.len()==0 {Err(V::message("empty compiler unit"@))}
                else {match collected(names@,targets,seen,Map::empty()) {
                    (_,Err(e))=>Err(e),
                    (next,Ok(inputs))=>{
                        let row=V::encoded(inputs,unit.field("context"@),unit.field("deps"@));
                        catalog_rows(items.drop_first(),targets,next,rows.insert(id@,row))
                    }
                }},
        }
    }
}

spec fn document_for<'a,V:Manifest+CatalogIter<'a>>(plan:&'a V,full:bool)->Built<V,(Option<V>,Option<&'a String>)>{
    let targets=plan.field("targets"@);
    match plan.field("mathlib"@).text() {
        None=>Err(V::message("missing compiler mathlib"@)),
        Some(tag)=>if targets.entries().is_none() { Err(V::message("missing compiler targets"@)) }
            else { match plan.field("compiler_dag"@).field("units"@).entries() {
                None=>Err(V::message("missing compiler units"@)),
                Some(items)=>match catalog_rows(items,targets,Set::empty(),Map::empty()) {
                    Err(e)=>Err(e),
                    Ok((rows,seen))=>Ok((if rows.dom().is_empty(){None}else{Some(V::document(tag@,rows))},
                        if full {uncovered(targets.entries().unwrap(),seen,
                            matched(plan.field("inherited"@),plan.field("shards"@)),
                            plan.field("compiler_dag"@).field("seeds"@))}else{None})),
                },
            }},
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==document_for(plan,full)))]
fn build_catalog<'a, V: Manifest + CatalogIter<'a>>(plan: &'a V, full: bool)
    -> Built<V, (Option<V>, Option<&'a String>)> {
    let Some(tag) = Catalog::get_field(plan, "mathlib").string() else {
        return Err(V::error("missing compiler mathlib"));
    };
    let targets = Catalog::get_field(plan, "targets");
    let Some(names) = targets.iter_rows() else {
        return Err(V::error("missing compiler targets"));
    };
    let dag = Catalog::get_field(plan, "compiler_dag");
    let Some(mut it) = Catalog::get_field(dag, "units").iter_rows() else {
        return Err(V::error("missing compiler units"));
    };
    let mut rows = V::new_rows();
    let mut seen = V::start();
    let mut any = false;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            targets.entries()==Some(V::remaining(&names)), dag==plan.field("compiler_dag"@),
            any == !V::view_map(&rows).dom().is_empty(),
            document_for(plan,full)==match catalog_rows(V::remaining(&it),targets,V::names(&seen),V::view_map(&rows)) {
                Err(e)=>Err(e),
                Ok((table,all))=>Ok((if table.dom().is_empty(){None}else{Some(V::document(tag@,table))},
                    if full {uncovered(V::remaining(&names),all,matched(plan.field("inherited"@),plan.field("shards"@)),dag.field("seeds"@))}else{None})),
            },
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((key, unit)) = V::next(&mut it) else {
            let missing = if full {
                let kept = matching_inherited(Catalog::get_field(plan, "inherited"), Catalog::get_field(plan, "shards"));
                first_unowned(names, &seen, &kept, Catalog::get_field(dag, "seeds"))
            } else {
                None
            };
            return Ok((if any { Some(V::envelope(tag, rows)) } else { None }, missing));
        };
        let Some(names) = Catalog::get_field(unit, "members").array() else {
            return Err(V::error("missing compiler members"));
        };
        if names.is_empty() {
            return Err(V::error("empty compiler unit"));
        }
        let inputs = collect_inputs(names, targets, &mut seen)?;
        let row = V::entry(inputs, Catalog::get_field(unit, "context"), Catalog::get_field(unit, "deps"));
        V::write(&mut rows, key, row);
        any = true;
        #[cfg(verus_keep_ghost)]
        proof! { assert(V::view_map(&rows).dom().contains(key@)); }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn checked_bytes<'a,V:Manifest+CatalogIter<'a>>(catalog:&'a V)->Built<V,Vec<u8>>{
    match catalog.field("units"@).entries(){
        None=>Err(V::message("invalid checkpoint units"@)),
        Some(items)=>match crate::compiler_recovery::normalize(catalog.field("mathlib"@),items,true,Map::empty()) {
            Err(e)=>Err(e),
            Ok(rows)=>match V::accepted(rows) {
                Err(e)=>Err(e),
                Ok(())=>catalog.wire(),
            },
        },
    }
}
}

// The reader recomputes content addresses. Check dependencies against an empty cache
// before writing any bytes, even when another run has already populated the cache.
// Report coverage after the original catalog checks, including the encoded
// size, but before the caller can put a catalog or store an empty-unit plan.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==match document_for(plan,full){
        Err(e)=>Err(e),
        Ok((doc,missing))=>match (match doc {
            None=>Ok(None),
            Some(d)=>match checked_bytes(&d){Err(e)=>Err(e),Ok(b)=>Ok(Some(b))},
        }) {
            Err(e)=>Err(e),
            Ok(bytes)=>match missing {
                None=>Ok(bytes),
                Some(name)=>if bytes matches Some(b) && !(0<b.len()<=134217728) {
                    Err(V::message("invalid compiler catalog size"@))
                } else { Err(V::owner_error(name@)) },
            },
        },
    },
))]
fn catalog<V: Manifest + for<'a> CatalogIter<'a>>(plan: &V, full: bool) -> Built<V, Option<Vec<u8>>> {
    let (doc, missing) = build_catalog(plan, full)?;
    let bytes = if let Some(doc) = doc {
        let rows = units(&doc, true)?;
        V::validate(rows)?;
        Some(doc.wire_bytes()?)
    } else {
        None
    };
    if let Some(name) = missing {
        if let Some(data) = &bytes {
            if !metadata_size(data.len()) {
                return Err(V::error("invalid compiler catalog size"));
            }
        }
        return Err(V::unowned(name.as_str()));
    }
    Ok(bytes)
}

type Work = Vec<(u64, String)>;

struct Groups<V: ReleaseRow> {
    groups: V::Assets,
    partials: V::Assets,
    missing: Work,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Shard:Manifest {
    spec fn count(&self)->Option<u64>;
    fn size(&self)->(n:Option<u64>) ensures n==self.count();
    fn identical(&self,row:&Self)->(yes:bool) ensures yes==self.equal_json(row);
}

spec fn weight_of<V:Shard>(members:Seq<V>,name:Key,targets:&V,sizes:&V,total:u64)->Built<V,u64>
    decreases members.len()
{
    if members.len()==0 {Ok(total)}
    else {match members[0].text(){
        None=>Err(V::message("invalid shard member"@)),
        Some(member)=>{
            let owner=targets.field(member@).field("shard"@).text();
            if !(owner matches Some(s) && s@==name) {Err(V::message("wrong compiler shard owner"@))}
            else {match sizes.field(member@).count(){
                None=>Err(V::message("missing compiler size"@)),
                Some(bytes)=>if total+bytes>u64::MAX {Err(V::message("compiler weight overflow"@))}
                    else{weight_of(members.drop_first(),name,targets,sizes,(total+bytes) as u64)},
            }}
        }
    }}
}

spec fn accounted<V:Shard>(rows:Items<V>,shards:&V)->bool decreases rows.len(){
    rows.len()==0 || (shards.item(rows[0].0@).is_some() && accounted(rows.drop_first(),shards))
}
}

#[cfg(not(verus_keep_ghost))]
trait Shard: Manifest {
    fn size(&self) -> Option<u64>;
    fn identical(&self, row: &Self) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==weight_of(members@,name@,targets,sizes,0)))]
fn weight<V: Shard>(members: &[V], name: &str, targets: &V, sizes: &V) -> Built<V, u64> {
    let mut total = 0u64;
    let mut rest = members;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant weight_of(rest@,name@,targets,sizes,total)==weight_of(members@,name@,targets,sizes,0),
        decreases rest.len(),
    ))]
    loop {
        let Some((value, more)) = rest.split_first() else { return Ok(total); };
        let Some(member) = value.string() else {
            return Err(V::error("invalid shard member"));
        };
        let target = Catalog::get_field(targets, member);
        if Catalog::get_field(target, "shard").string() != Some(name) {
            return Err(V::error("wrong compiler shard owner"));
        }
        let Some(size) = Catalog::get_field(sizes, member).size() else {
            return Err(V::error("missing compiler size"));
        };
        let Some(next) = total.checked_add(size) else {
            return Err(V::error("compiler weight overflow"));
        };
        total = next;
        rest = more;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==match existing.entries(){
        None=>Err(V::message("missing compiler receipts"@)),
        Some(rows)=>if accounted(rows,shards){Ok(())}else{Err(V::message("unknown inherited group"@))},
    },
))]
fn known_groups<'a, V: Shard + CatalogIter<'a>>(existing: &'a V, shards: &V) -> Built<V, ()> {
    let Some(mut it) = existing.iter_rows() else {
        return Err(V::error("missing compiler receipts"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant existing.entries() is Some,
            accounted(existing.entries().unwrap(),shards)==accounted(V::remaining(&it),shards),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((name, _)) = V::next(&mut it) else { return Ok(()); };
        if !shards.has_field(name.as_str()) {
            return Err(V::error("unknown inherited group"));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Assigned<V> = (Table<V>,Table<V>,Seq<(u64,String)>);

spec fn group_rows<V:Shard>(
    rows:Items<V>,targets:&V,sizes:&V,base:&V,existing:&V,state:Assigned<V>,
)->Built<V,Assigned<V>> decreases rows.len(){
    if rows.len()==0 {Ok(state)}
    else {
        let (name,row)=rows[0];
        let members=row.field("members"@);
        match members.list(){
            None=>Err(V::message("missing shard members"@)),
            Some(list)=>match weight_of(list@,name@,targets,sizes,0){
                Err(e)=>Err(e),
                Ok(size)=>{
                    let (all,partial,missing)=state;
                    let (more,waiting)=match existing.item(name@){
                        None=>(partial,missing.push((size,*name))),
                        Some(receipt)=>if base.field(name@).equal_json(receipt) {(partial,missing)}
                            else{(partial.insert(name@,*receipt),missing)},
                    };
                    group_rows(rows.drop_first(),targets,sizes,base,existing,
                        (all.insert(name@,*members),more,waiting))
                },
            },
        }
    }
}

spec fn grouped<'a,V:Shard+CatalogIter<'a>>(
    shards:&'a V,existing:&'a V,targets:&V,sizes:&V,base:&V,
)->Built<V,Assigned<V>> {
    match shards.entries(){
        None=>Err(V::message("missing compiler shards"@)),
        Some(rows)=>match existing.entries(){
            None=>Err(V::message("missing compiler receipts"@)),
            Some(prior)=>if !accounted(prior,shards){Err(V::message("unknown inherited group"@))}
                else{group_rows(rows,targets,sizes,base,existing,(Map::empty(),Map::empty(),Seq::empty()))},
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    grouped(shards,existing,targets,sizes,base)==match out {
        Err(e)=>Err(e),Ok(g)=>Ok((V::table(&g.groups),V::table(&g.partials),g.missing@)),
    },
))]
fn collect_groups<'a, V: Shard + CatalogIter<'a>>(
    shards: &'a V, existing: &'a V, targets: &V, sizes: &V, base: &V,
) -> Built<V, Groups<V>> {
    let Some(mut it) = shards.iter_rows() else {
        return Err(V::error("missing compiler shards"));
    };
    known_groups(existing, shards)?;
    let mut groups = V::new_assets();
    let mut partials = V::new_assets();
    let mut missing = Vec::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant grouped(shards,existing,targets,sizes,base)==group_rows(
            V::remaining(&it),targets,sizes,base,existing,(V::table(&groups),V::table(&partials),missing@)),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((name, shard)) = V::next(&mut it) else {
            return Ok(Groups { groups, partials, missing });
        };
        let members = Catalog::get_field(shard, "members");
        let Some(list) = members.array() else {
            return Err(V::error("missing shard members"));
        };
        let size = weight(list, name.as_str(), targets, sizes)?;
        V::register(&mut groups, name.as_str(), members);
        if let Some(receipt) = existing.member(name.as_str()) {
            if !Catalog::get_field(base, name.as_str()).identical(receipt) {
                V::register(&mut partials, name.as_str(), receipt);
            }
        } else {
            missing.push((size, name.clone()));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn freshness<V:Shard>(req:&V,plan:&V)->Built<V,bool> {
    match req.field("finished"@).shape(){
        JsonShape::Bool(finished)=>match req.field("resumed"@).shape(){
            JsonShape::Bool(resumed)=>{
                let source_only=finished||resumed;
                if plan.field("source_only"@).shape()!=JsonShape::Bool(source_only) ||
                    !req.field("base"@).field("version"@).equal_json(plan.field("base_version"@)){
                    Err(V::message("inconsistent compiler base or publication state"@))
                } else {Ok(!source_only)}
            },
            _=>Err(V::message("missing checkpoint state"@)),
        },
        _=>Err(V::message("missing publication state"@)),
    }
}

spec fn same_keys<V>(targets:Items<V>,modules:Items<V>)->bool decreases targets.len(){
    if targets.len()==0 {modules.len()==0}
    else {modules.len()>0 && targets[0].0@==modules[0].0@ &&
        same_keys(targets.drop_first(),modules.drop_first())}
}

spec fn snapshot<'a,V:Shard+CatalogIter<'a>>(targets:&'a V,dag:&'a V)->Built<V,()> {
    if dag.entries().is_none() {Err(V::message("missing compiler schedule"@))}
    else {match targets.entries(){
        None=>Err(V::message("missing compiler targets"@)),
        Some(names)=>match dag.field("modules"@).entries(){
            None=>Err(V::message("missing worker metadata"@)),
            Some(rows)=>if same_keys(names,rows) && dag.field("files"@).entries().is_some() &&
                dag.field("environment"@).list().is_some() && dag.field("seeds"@).entries().is_some(){
                Ok(())
            } else {Err(V::message("incomplete compiler worker snapshot"@))},
        },
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==freshness(req,plan)))]
fn fresh_plan<V: Shard>(req: &V, plan: &V) -> Built<V, bool> {
    let JsonShape::Bool(finished) = Catalog::get_field(req, "finished").json_shape() else {
        return Err(V::error("missing publication state"));
    };
    let JsonShape::Bool(resumed) = Catalog::get_field(req, "resumed").json_shape() else {
        return Err(V::error("missing checkpoint state"));
    };
    let fresh = write_layout(finished, resumed);
    let version = Catalog::get_field(Catalog::get_field(req, "base"), "version");
    if !matches!(Catalog::get_field(plan, "source_only").json_shape(), JsonShape::Bool(b) if b != fresh)
        || !version.identical(Catalog::get_field(plan, "base_version"))
    {
        return Err(V::error("inconsistent compiler base or publication state"));
    }
    Ok(fresh)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == same_keys::<V>(V::remaining(&targets),V::remaining(&modules)),
))]
fn matching_keys<'a, V: CatalogIter<'a>>(targets: V::Iter, modules: V::Iter) -> bool {
    let mut left = targets;
    let mut right = modules;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant same_keys::<V>(V::remaining(&left),V::remaining(&right))==
            same_keys::<V>(V::remaining(&targets),V::remaining(&modules)),
        decreases V::remaining(&left).len(),
    ))]
    loop {
        let Some((name, _)) = V::next(&mut left) else {
            return V::next(&mut right).is_none();
        };
        let Some((module, _)) = V::next(&mut right) else {
            return false;
        };
        if name != module {
            return false;
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==snapshot(targets,dag)))]
fn check_snapshot<'a, V: Shard + CatalogIter<'a>>(targets: &'a V, dag: &'a V) -> Built<V, ()> {
    if dag.iter_rows().is_none() {
        return Err(V::error("missing compiler schedule"));
    }
    let Some(names) = targets.iter_rows() else {
        return Err(V::error("missing compiler targets"));
    };
    let Some(modules) = Catalog::get_field(dag, "modules").iter_rows() else {
        return Err(V::error("missing worker metadata"));
    };
    if !matching_keys::<V>(names, modules)
        || Catalog::get_field(dag, "files").iter_rows().is_none()
        || Catalog::get_field(dag, "environment").array().is_none()
        || Catalog::get_field(dag, "seeds").iter_rows().is_none()
    {
        return Err(V::error("incomplete compiler worker snapshot"));
    }
    Ok(())
}

type Lanes = Vec<Vec<String>>;
type Output<V> = Built<V, (V, Option<Vec<u8>>)>;

#[cfg(verus_keep_ghost)]
verus! {
trait Publish:Shard {
    spec fn stripped(&self)->Self;
    spec fn jobs(work:Seq<(u64,String)>,workers:u64)->Built<Self,Lanes>;
    spec fn converted(workers:u64)->Built<Self,usize>;
    spec fn designed(&self,groups:Table<Self>,partials:Table<Self>)->Built<Self,Self>;
    spec fn attached(&self,legacy:&Self)->Self;
    spec fn validated(&self,plan:&Self,tag:Key)->Built<Self,()>;
    spec fn combined(self,lanes:Lanes,dag:Self)->Self;
    fn remove_catalog(&mut self)
        ensures *final(self)==old(self).stripped();
    fn convert(n:u64)->(r:Built<Self,usize>) ensures r==Self::converted(n), (r is Ok)==(n<=usize::MAX), r matches Ok(count) ==> count as u64==n;
    fn distribute(work:Work,workers:usize)->(r:Built<Self,Lanes>)
        ensures r==Self::jobs(work@,workers as u64);
    fn design(&self,groups:Self::Assets,partials:Self::Assets)->(r:Built<Self,Self>)
        ensures r==self.designed(Self::table(&groups),Self::table(&partials));
    fn attach(&mut self,legacy:&Self)
        ensures *final(self)==old(self).attached(legacy);
    fn check(&self,plan:&Self,tag:&str)->(r:Built<Self,()>)
        ensures r==self.validated(plan,tag@);
    fn combine(self,lanes:Lanes,dag:Self)->(r:Self)
        ensures r==self.combined(lanes,dag);
}

spec fn layout_bytes<V:Publish>(layout:&V,fresh:bool)->Built<V,Option<Vec<u8>>> {
    if !fresh {Ok(None)}
    else {match layout.wire(){
        Err(e)=>Err(e),
        Ok(bytes)=>if crate::publication_policy::metadata_fits("publication-layout.json",bytes.len() as u64) {
            Ok(Some(bytes))
        } else {Err(V::message("invalid compiler metadata size"@))},
    }}
}

spec fn completed<'a,V:Publish+CatalogIter<'a>>(
    plan:V,layout:V,legacy:&'a V,lanes:Lanes,dag:V,fresh:bool,
)->Output<V> {
    let keep=lanes.len()>0 && (legacy.entries() matches Some(rows) && rows.len()>0);
    let p=if keep {plan.attached(legacy)}else{plan};
    let l=if keep {layout.attached(legacy)}else{layout};
    match p.field("version"@).text(){
        None=>Err(V::message("missing compiler tag"@)),
        Some(tag)=>match l.validated(&p,tag@){
            Err(e)=>Err(e),
            Ok(())=>match layout_bytes(&l,fresh){
                Err(e)=>Err(e),
                Ok(bytes)=>Ok((p.combined(lanes,dag),bytes)),
            },
        }
    }
}

spec fn arranged<V:Publish+for<'a> CatalogIter<'a>>(
    req:&V,plan:V,dag:V,fresh:bool,workers:usize,
)->Output<V> {
    match grouped(plan.field("shards"@),plan.field("inherited"@),plan.field("targets"@),
        req.field("sizes"@),req.field("base"@).field("shards"@)){
        Err(e)=>Err(e),
        Ok((groups,partials,work))=>match V::jobs(work,workers as u64) {
            Err(e)=>Err(e),
            Ok(lanes)=>match plan.designed(groups,partials) {
                Err(e)=>Err(e),
                Ok(layout)=>completed(plan,layout,req.field("legacy"@),lanes,dag,fresh),
            },
        }
    }
}

spec fn composed<V:Publish+for<'a> CatalogIter<'a>>(req:&V,plan:V,dag:V)->Output<V>{
    match freshness(req,&plan) {
        Err(e)=>Err(e),
        Ok(fresh)=>match snapshot(plan.field("targets"@),&dag) {
            Err(e)=>Err(e),
            Ok(())=>match req.field("workers"@).count(){
                None=>Err(V::message("missing workers"@)),
                Some(n)=>match V::converted(n) {
                    Err(e)=>Err(e),
                    Ok(workers)=>arranged(req,plan,dag.stripped(),fresh,workers),
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Publish: Shard {
    fn remove_catalog(&mut self);
    fn convert(n: u64) -> Built<Self, usize>;
    fn distribute(work: Work, workers: usize) -> Built<Self, Lanes>;
    fn design(&self, groups: Self::Assets, partials: Self::Assets) -> Built<Self, Self>;
    fn attach(&mut self, legacy: &Self);
    fn check(&self, plan: &Self, tag: &str) -> Built<Self, ()>;
    fn combine(self, lanes: Lanes, dag: Self) -> Self;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==layout_bytes(layout,fresh)))]
fn new_layout<V: Publish>(layout: &V, fresh: bool) -> Built<V, Option<Vec<u8>>> {
    if !fresh {
        return Ok(None);
    }
    let bytes = layout.wire_bytes()?;
    match encode("publication-layout.json", bytes) {
        Ok(data) => Ok(Some(data)),
        Err(message) => Err(V::error(message)),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==completed(plan,layout,legacy,lanes,dag,fresh)))]
fn complete<'a, V: Publish + CatalogIter<'a>>(
    mut plan: V, mut layout: V, legacy: &'a V, lanes: Lanes, dag: V, fresh: bool,
) -> Output<V> {
    if !lanes.is_empty() {
        if let Some(mut rows) = legacy.iter_rows() {
            if V::next(&mut rows).is_some() {
                layout.attach(legacy);
                plan.attach(legacy);
            }
        }
    }
    let Some(tag) = Catalog::get_field(&plan, "version").string() else {
        return Err(V::error("missing compiler tag"));
    };
    layout.check(&plan, tag)?;
    let plan = plan.combine(lanes, dag);
    Ok((plan, new_layout(&layout, fresh)?))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==arranged(req,plan,dag,fresh,workers)))]
fn arrange<V: Publish + for<'a> CatalogIter<'a>>(
    req: &V, plan: V, dag: V, fresh: bool, workers: usize,
) -> Output<V> {
    let Groups { groups, partials, missing } = collect_groups(
        Catalog::get_field(&plan, "shards"), Catalog::get_field(&plan, "inherited"),
        Catalog::get_field(&plan, "targets"), Catalog::get_field(req, "sizes"),
        Catalog::get_field(Catalog::get_field(req, "base"), "shards"),
    )?;
    let lanes = V::distribute(missing, workers)?;
    let layout = plan.design(groups, partials)?;
    complete(plan, layout, Catalog::get_field(req, "legacy"), lanes, dag, fresh)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==composed(req,plan,dag)))]
fn compose<V: Publish + for<'a> CatalogIter<'a>>(req: &V, plan: V, mut dag: V) -> Output<V> {
    let fresh = fresh_plan(req, &plan)?;
    check_snapshot(Catalog::get_field(&plan, "targets"), &dag)?;
    dag.remove_catalog();
    let Some(count) = Catalog::get_field(req, "workers").size() else {
        return Err(V::error("missing workers"));
    };
    let workers = V::convert(count)?;
    arrange(req, plan, dag, fresh, workers)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Console: Sized {
    type Data;
    type Err;
    spec fn decoded(&self)->(Self,Result<Self::Data,Self::Err>);
    spec fn planned(&self,value:Self::Data)->(Self,Result<(Self::Data,Option<Vec<u8>>),Self::Err>);
    spec fn persisted(&self,plan:Self::Data,layout:Option<Vec<u8>>,full:bool)->(Self,Result<Option<Vec<u8>>,Self::Err>);
    spec fn printed(&self,data:Seq<u8>)->(Self,Result<(),Self::Err>);
    fn read(&mut self)->(r:Result<Self::Data,Self::Err>)
        ensures (*final(self),r)==old(self).decoded();
    fn plan(&mut self,data:Self::Data)->(r:Result<(Self::Data,Option<Vec<u8>>),Self::Err>)
        ensures (*final(self),r)==old(self).planned(data);
    fn persist(&mut self,plan:&Self::Data,layout:&Option<Vec<u8>>,full:bool)->(r:Result<Option<Vec<u8>>,Self::Err>)
        ensures (*final(self),r)==old(self).persisted(*plan,*layout,full);
    fn print(&mut self,data:&[u8])->(r:Result<(),Self::Err>)
        ensures (*final(self),r)==old(self).printed(data@);
}

spec fn result_of<C:Console>(io:C,full:bool)->(C,Result<(),C::Err>){
    match io.decoded() {
        (first,Err(e))=>(first,Err(e)),
        (first,Ok(data))=>{
            let prepared=if full {first.planned(data)}else{(first,Ok((data,None)))};
            match prepared {
                (next,Err(e))=>(next,Err(e)),
                (next,Ok((plan,layout)))=>match next.persisted(plan,layout,full) {
                    (end,Err(e))=>(end,Err(e)),
                    (end,Ok(None))=>(end,Ok(())),
                    (end,Ok(Some(bytes)))=>end.printed(bytes@),
                },
            }
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Console {
    type Data;
    type Err;
    fn read(&mut self) -> Result<Self::Data, Self::Err>;
    fn plan(&mut self, data: Self::Data) -> Result<(Self::Data, Option<Vec<u8>>), Self::Err>;
    fn persist(&mut self, plan: &Self::Data, layout: &Option<Vec<u8>>, full: bool)
        -> Result<Option<Vec<u8>>, Self::Err>;
    fn print(&mut self, data: &[u8]) -> Result<(), Self::Err>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==result_of(*old(io),full),
))]
fn publish<C: Console>(io: &mut C, full: bool) -> Result<(), C::Err> {
    let input = io.read()?;
    let (plan, layout) = if full { io.plan(input)? } else { (input, None) };
    if let Some(bytes) = io.persist(&plan, &layout, full)? {
        io.print(&bytes)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{Physical, select};
    use crate::module_promotion::runtime::{put_catalog, verify_checkout};
    use crate::staged_compiler::runtime::wire_json;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    impl Manifest for Value {
        // verus-boundary f4fac45145eceb980b989af7707e79e18595e2d6497a32975cb674ca7ac415ec Format the first uncovered target name as a boxed CLI diagnostic.
        fn unowned(name: &str) -> <Self as Catalog>::Fault {
            format!("missing compiler owner for {name}").into()
        }

        // verus-boundary 24a07bcd7371420de7c8e053f6b32ac898189f0e9669c33803e6799377b7696c Query the same borrowed BTreeSet used for duplicate detection without inserting warm names.
        fn assigned(seen: &Seen, name: &str) -> bool {
            seen.contains(name)
        }

        // verus-boundary 0fcd1a6fea2c740e339f2af70f5a9393221559f0eac29eb5e41cbd5c1674da02 Borrow the native serde_json member while preserving the distinction between a missing key and JSON null.
        fn member<'a>(&'a self, name: &str) -> Option<&'a Value> {
            self.get(name)
        }

        // verus-boundary 7cf7ef9500314ac1eda73e397ab220b97588389b0f54323f258f7c22fcc23c9b Create the empty native ordered set of borrowed module names.
        fn start<'a>() -> Seen<'a> {
            BTreeSet::new()
        }

        // verus-boundary e927cbf98281f640bea380d69ae83452de1c175b2b98bf38dee11bb509b22cd2 Use native ordered set insertion to report whether the borrowed module name is new.
        fn record<'a>(seen: &mut Seen<'a>, member: &'a str) -> bool {
            seen.insert(member)
        }

        // verus-boundary 09d5314eeac9ccdb718bd76c5ff25d9058e7dd1b6deef68e0955eb47fc865756 Encode the supplied input keys, context and dependencies as a v3 serde_json row.
        fn entry(inputs: Self::Assets, context: &Value, deps: &Value) -> Value {
            json!({"inputs":inputs,"context":context,"deps":deps})
        }

        // verus-boundary 4eaa6e46a3abc112543b6f9bdd20226d3ccdda9c8e47a7bb5d79fab593f45cf3 Serialize the compiler-checkpoints-v3 header, mathlib string and supplied unit map.
        fn envelope(mathlib: &str, rows: Self::Table) -> Value {
            json!({"format":"compiler-checkpoints-v3","mathlib":mathlib,"units":rows})
        }

        // verus-boundary 30873abc7370df013ab682c38067728c4b6c6d75977f111839760316a61df278 Wrap normalized units in the native worker plan and forward graph validation to the receipt selector with empty cache and physical maps.
        fn validate(rows: Self::Table) -> Result<()> {
            let checked = json!({"compiler_dag":{"units":rows}});
            select(&checked, &BTreeMap::new(), &Physical::default())?;
            Ok(())
        }

        // verus-boundary ee7ebfebf0d4736650785f346eaa56c46e91abda3138f128c140c59913332a2f Convert the existing wire_json result into UTF-8 bytes, propagating serialization errors.
        fn wire_bytes(&self) -> Result<Vec<u8>> {
            Ok(wire_json(self)?.into_bytes())
        }
    }

    impl Shard for Value {
        // verus-boundary 04c268f261a619f41e098f1779b5d29854636bcf47ab28ee6702a6185d65c132 Read the exact unsigned integer projection from serde_json without a fallback.
        fn size(&self) -> Option<u64> {
            self.as_u64()
        }

        // verus-boundary b1808c4b3cb6aa9d44b6807c7c17dd659499af3d160642229f3483ab391a612f Compare the supplied native JSON values by serde_json equality, including every field.
        fn identical(&self, row: &Value) -> bool {
            self == row
        }
    }

    impl Publish for Value {
        // verus-boundary b02b15ec9b99bb8d50fbedfd5e449e4cc1f7200201afeffa4cf59e71a83dd993 Remove only the catalog key from the already checked native JSON schedule object.
        fn remove_catalog(&mut self) {
            if let Some(fields) = self.as_object_mut() {
                fields.remove("catalog");
            }
        }

        // verus-boundary 4d5118a6667dda6cf7e0bee260d2a895de18cfec85b0cd9fa7916727251d71f8 Use usize::try_from for the platform worker count and preserve the native conversion error.
        fn convert(n: u64) -> Result<usize> {
            Ok(usize::try_from(n)?)
        }

        // verus-boundary 704db6318f70628cd57843f98e0b79afce4ff7032e91adbcdfb5642ee26c0cbe Map the supplied weights to std::cmp::Reverse for the original shard allocator and forward its result.
        fn distribute(work: Work, workers: usize) -> Result<Lanes> {
            let missing = work.into_iter().map(|(weight, name)| (std::cmp::Reverse(weight), name)).collect();
            crate::shard_plan::runtime::distribute(missing, workers)
        }

        // verus-boundary 3f7663b8519d42874b1b7f6c528103ba4fc461a33de2e8f2c055b24c06c0fd1d Serialize the ordered native target key pairs with the compiler domain, use the existing fingerprint implementation and encode the supplied layout fields.
        fn design(&self, groups: Self::Assets, partials: Self::Assets) -> Result<Value> {
            let targets = self["targets"].as_object().ok_or("missing compiler targets")?;
            let inputs = targets.iter().map(|(name, target)| json!([name, target["key"]])).collect::<Vec<_>>();
            let fp = crate::staged_compiler::runtime::fingerprint(&json!([
                ["lean-module-shards-v1", "compiler"], self["mathlib"], inputs
            ]))?;
            Ok(json!({"version":self["version"],"mathlib_version":self["mathlib_version"],
                "base_version":self["base_version"],"kind":"compiler","capacity":self["capacity"],
                "partials":partials,"groups":groups,"fingerprint":fp}))
        }

        // verus-boundary 41371bb93fc33c060e2bcdb05553b2e1b8ac3a5b54caf9108e4f5c45ca787d94 Copy the supplied legacy JSON field into the destination object.
        fn attach(&mut self, legacy: &Value) {
            self["legacy"] = legacy.clone();
        }

        // verus-boundary 040319e31e0a3b76c4ec39b586256935efa281493f042de4194210e106c4e965 Forward the draft, plan and exact version string to the existing publication layout validator.
        fn check(&self, plan: &Value, tag: &str) -> Result<()> {
            crate::module_promotion::runtime::validate_layout(self, plan, tag)
        }

        // verus-boundary d9e246147dd092afb07ff82e9242e8e2da5474fbdd9ac362de9abea0c4d88a29 Serialize the lanes, true source-only flag and checked worker snapshot into the native compiler plan.
        fn combine(mut self, lanes: Lanes, dag: Value) -> Value {
            self["lanes"] = json!(lanes);
            self["source_only"] = json!(true);
            self["compiler_dag"] = dag;
            self
        }
    }

    // verus-boundary 27cb52cec6cdcc8b6eadd201490b7518903a00d5898e54194bd757922bfbb920 Move the two native JSON subtrees out of the request and pass them with the remaining fields to the checked composition routine.
    pub(crate) fn compose(mut req: Value) -> Result<(Value, Option<Vec<u8>>)> {
        let plan = req["plan"].take();
        let dag = req["schedule"].take();
        super::compose(&req, plan, dag)
    }

    struct Plan<'a>(&'a Value);

    impl<'a> Writer<'a> for Plan<'a> {
        type Error = Box<dyn std::error::Error>;

        // verus-boundary 6783088dd12973812deb3285d15a49a63efd2ef3ea282f0914712550ac006c23 Project the repository environment and the source, tag, kind, schema and coherence JSON fields for persist_plan.
        fn header(&mut self) -> Result<Header<'a>> {
            let plan = self.0;
            Ok(Header {
                source: plan["source"].as_str().ok_or("missing compiler source")?,
                tag: plan["version"].as_str().ok_or("missing compiler version")?,
                repository: env::var("GITHUB_REPOSITORY")? == crate::publication_policy::REPO,
                compiler: plan["kind"] == "compiler",
                schema: plan["schema"] == "lean-module-shards-v1",
                coherent: plan["compiler_dag"]["coherent"] == true,
            })
        }

        // verus-boundary 67fe4eb51382fd96281ad0379b03f576f0834d0e87d08137739c4231135106f9 Forward the pinned source to the Git checkout reader and return its result.
        fn verify(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }

        // verus-boundary 336f63cc9a79c8bb2df2005f185a89fd1b56602c388d1642e9828d39950706ad Obtain the original plan's wire JSON without a trailing newline.
        fn serialize(&mut self) -> Result<Vec<u8>> {
            Ok(wire_json(self.0)?.into_bytes())
        }

        // verus-boundary adadb1ec48fe57f2cb56be58b58e9b0f345596b2277032d8ecc3f5c4a9524e8a Pass the operation mode and same immutable serde value to the checked catalog builder. Graph traversal by the receipt selector remains a separate obligation.
        fn catalog(&mut self, full: bool) -> Result<Option<Vec<u8>>> {
            catalog(self.0, full)
        }

        // verus-boundary ed06d605314c6f58932060568c215adda963ee33b81d2053340cd9a353610b95 Forward the catalog bytes to the checkpoint transport including its readback result.
        fn put(&mut self, data: &[u8]) -> Result<()> {
            put_catalog(data)
        }

        // verus-boundary 239f87aae3670a65ef97c91b77f821a0439b63c074fe4b07cbdbb356e3b57266 Hand the original plan, layout and byte slice to the Release metadata store.
        fn store(&mut self, layout: Option<&[u8]>, data: &[u8]) -> Result<()> {
            crate::module_promotion::runtime::store_compiler_metadata(self.0, layout, data)
        }

        // verus-boundary b024095c53276ff83830ce79771091f3a5f47337d8eb89122dc9436a127f9b3b Box the static CLI diagnostic for std::error::Error.
        fn error(&self, message: &'static str) -> Self::Error {
            message.into()
        }
    }

    // verus-boundary 5b450705bd76f051c2086eed23884da60d3307a54e1251ddc14841a7d508e839 Feed the publication admission result and the borrowed JSON adapter to persist_plan.
    pub(crate) fn persist(
        plan: &Value,
        layout: Option<&[u8]>,
        full: bool,
    ) -> Result<Option<Vec<u8>>> {
        let admission = crate::module_publication::runtime::admit_compiler_plan();
        persist_plan(&mut Plan(plan), admission, layout, full)
    }

    struct FileCommand<'a>(&'a OsStr);

    impl Console for FileCommand<'_> {
        type Data = Value;
        type Err = Box<dyn std::error::Error>;

        // verus-boundary 0573011dd96e19ecf709df6503c06553b562b0b9a2c0c7929216f294d02ede1a Read the supplied OS path and decode its JSON, preserving both I/O and decoding failures.
        fn read(&mut self) -> Result<Value> {
            Ok(serde_json::from_slice(&fs::read(self.0)?)?)
        }

        // verus-boundary 6e8a8b8946f3869ad421f29063fb26f7d1d8010eace8939f372c5d2587ea7e70 Forward the decoded request to the compiler plan composer.
        fn plan(&mut self, data: Value) -> Result<(Value, Option<Vec<u8>>)> {
            compose(data)
        }

        // verus-boundary 51da811a79751e6c64532ea4b06478f9469d30c69baa5b13c89936079a2881ee Borrow the optional layout as a byte slice and forward the checked plan, layout and operation mode to persistence.
        fn persist(&mut self, plan: &Value, layout: &Option<Vec<u8>>, full: bool) -> Result<Option<Vec<u8>>> {
            persist(plan, layout.as_deref(), full)
        }

        // verus-boundary 0f2bac152708337f724735fc83599b1394554de9bce0097c8a4f770782371af4 Write every supplied byte to the native stdout lock and propagate any failure.
        fn print(&mut self, data: &[u8]) -> Result<()> {
            use std::io::Write;
            Ok(std::io::stdout().lock().write_all(data)?)
        }
    }

    // verus-boundary cf5e54040c170a4fa2ba0b7cc010caab2e3a83de980101f932ce27691a63ad7d Connect the command to the shared worker exit handler with the original compiler catalog diagnostic.
    pub fn run(path: &OsStr, full: bool) -> ExitCode {
        ExitCode::from(crate::compiler_workers::finish(
            publish(&mut FileCommand(path), full),
            |()| {},
            |err| eprintln!("compiler catalog: {err}"),
        ))
    }

    #[test]
    fn catalog_rejects_bad_headers_before_units_and_skips_an_empty_graph() -> Result<()> {
        for (plan, msg) in [
            (json!({"mathlib":1}), "missing compiler mathlib"),
            (json!({"mathlib":"m","targets":[]}), "missing compiler targets"),
            (json!({"mathlib":"m","targets":{}}), "missing compiler units"),
        ] {
            assert_eq!(catalog(&plan, true).unwrap_err().to_string(), msg);
        }
        let plan = json!({"mathlib":"m","targets":{},"compiler_dag":{"units":{}}});
        assert_eq!(catalog(&plan, true)?, None);
        Ok(())
    }

    #[test]
    fn catalog_rejects_duplicate_members_across_units_before_later_errors() {
        for (rows, msg) in [
            (json!({"u":{}}), "missing compiler members"),
            (json!({"u":{"members":[]}}), "empty compiler unit"),
            (json!({"u":{"members":[false,"A"]}}), "invalid compiler member"),
            (json!({"u":{"members":["C","B"]}}), "unknown compiler member"),
            (json!({"u":{"members":["B","C"]}}), "missing compiler input"),
            (json!({"u":{"members":["A","A","B"]}}), "repeated compiler member"),
            (json!({"u":{"members":["A"]},"v":{"members":["A",null]}}), "repeated compiler member"),
        ] {
            let plan = json!({"mathlib":"m","targets":{"A":{"key":"a"},"B":{"key":0}},
                "compiler_dag":{"units":rows}});
            assert_eq!(catalog(&plan, true).unwrap_err().to_string(), msg);
        }
    }

    // Independent v3 keys for sorted pairs A=a,Z=z and B=b with the same context.
    #[cfg(test)]
    const FIRST: &str = "130ff94ea35a5afc7287483ad95ef64318e1f659513337f0c6e570d90e7d538f";
    #[cfg(test)]
    const SECOND: &str = "adbc6775bb75d29a854a1a2716708246d74d58c3e689803f790a964d7c0feb2c";

    #[cfg(test)]
    fn catalog_plan() -> Value {
        let ctx = "a".repeat(64);
        json!({"mathlib":"m","targets":{"A":{"key":"a"},"Z":{"key":"z"},"B":{"key":"b"}},
            "compiler_dag":{"units":{
                (FIRST):{"members":["Z","A"],"context":ctx,"deps":[]},
                (SECOND):{"members":["B"],"context":ctx,"deps":[FIRST]}
            }}})
    }

    #[test]
    fn catalog_serializes_v3_context_sorted_inputs_and_dependencies_without_a_newline() -> Result<()> {
        let bytes = catalog(&catalog_plan(), true)?.unwrap();
        let ctx = "a".repeat(64);
        let expected = json!({"format":"compiler-checkpoints-v3","mathlib":"m","units":{
            (FIRST):{"context":ctx,"deps":[],"inputs":{"A":"a","Z":"z"}},
            (SECOND):{"context":ctx,"deps":[FIRST],"inputs":{"B":"b"}},
        }});
        assert_eq!(bytes, serde_json::to_vec(&expected)?);
        Ok(())
    }

    #[test]
    fn catalog_checks_the_address_before_the_dependency_graph() {
        for (deps, msg) in [
            (json!(["unknown"]), "invalid compiler dependency"),
            (json!([FIRST,FIRST]), "invalid compiler dependency"),
            (json!([SECOND]), "compiler dependency cycle"),
        ] {
            let mut plan = catalog_plan();
            plan["compiler_dag"]["units"][SECOND]["deps"] = deps;
            assert_eq!(catalog(&plan, true).unwrap_err().to_string(), msg);
            plan["targets"]["Z"]["key"] = json!("other");
            assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "compiler unit inputs differ from catalog");
            plan["compiler_dag"]["units"][FIRST]["context"] = json!(4);
            assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing checkpoint context");
        }
    }

    #[test]
    fn groups_record_only_changed_receipts_and_schedule_only_missing_work() -> Result<()> {
        let shards = json!({
            "a":{"members":["A"]},"b":{"members":["B"]},"c":{"members":["C","D"]},"x":{"members":["X"]}
        });
        let owners = json!({
            "A":{"shard":"a"},"B":{"shard":"b"},"C":{"shard":"c"},"D":{"shard":"c"},"X":{"shard":"x"}
        });
        let sizes = json!({"A":1,"B":99,"C":3,"D":4,"X":0});
        let base = json!({"a":{"asset":"old"},"b":{"asset":"unchanged"}});
        let receipts = json!({"a":{"asset":"new"},"b":{"asset":"unchanged"}});
        let grouped = collect_groups(&shards, &receipts, &owners, &sizes, &base)?;
        assert_eq!(json!(grouped.groups), json!({"a":["A"],"b":["B"],"c":["C","D"],"x":["X"]}));
        assert_eq!(json!(grouped.partials), json!({"a":{"asset":"new"}}));
        assert_eq!(grouped.missing, [(7, "c".to_string()), (0, "x".to_string())]);
        Ok(())
    }

    #[test]
    fn groups_validate_all_inherited_names_before_visiting_shard_members() {
        let invalid = json!({"a":{"members":false}});
        for (shards, existing, reason) in [
            (json!(null), json!(null), "missing compiler shards"),
            (invalid.clone(), json!(null), "missing compiler receipts"),
            (invalid.clone(), json!({"a":null,"z":null}), "unknown inherited group"),
            (invalid, json!({"a":null}), "missing shard members"),
        ] {
            assert_eq!(collect_groups(&shards, &existing, &Value::Null, &Value::Null, &Value::Null)
                .err().unwrap().to_string(), reason);
        }
    }

    #[test]
    fn groups_check_owners_and_sum_sizes_even_for_inherited_members() -> Result<()> {
        let shards = json!({"a":{"members":["A","B"]}});
        let have = json!({"a":{"asset":"kept"}});
        let targets = json!({"A":{"shard":"a"},"B":{"shard":"a"}});
        let max = json!({"A":u64::MAX,"B":0});
        let valid = collect_groups(&shards, &have, &targets, &max, &have)?;
        assert!(valid.missing.is_empty() && valid.partials.is_empty());
        for (shards, owners, sizes, reason) in [
            (json!({"a":{"members":[1,"A"]}}), json!({}), json!({}), "invalid shard member"),
            (shards.clone(), json!({"A":{"shard":"b"}}), json!({}), "wrong compiler shard owner"),
            (shards.clone(), targets.clone(), json!({"A":1,"B":-1}), "missing compiler size"),
            (shards, targets, json!({"A":u64::MAX,"B":1}), "compiler weight overflow"),
        ] {
            let result = collect_groups(&shards, &have, &owners, &sizes, &have);
            assert_eq!(result.err().unwrap().to_string(), reason);
        }
        Ok(())
    }

    #[test]
    fn state_requires_boolean_flags_and_the_exact_base_version() -> Result<()> {
        let fail = |req: Value, plan: Value| fresh_plan(&req, &plan).unwrap_err().to_string();
        assert_eq!(fail(json!({"finished":1}), Value::Null), "missing publication state");
        assert_eq!(fail(json!({"finished":true,"resumed":null}), Value::Null), "missing checkpoint state");
        for finished in [false, true] {
            for resumed in [false, true] {
                let req = json!({"finished":finished,"resumed":resumed,"base":{"version":"v"}});
                let fresh = !finished && !resumed;
                assert_eq!(fresh_plan(&req, &json!({"source_only":!fresh,"base_version":"v"}))?, fresh);
                for plan in [
                    json!({"base_version":"v"}),
                    json!({"source_only":!fresh,"base_version":"other"}),
                    json!({"source_only":fresh,"base_version":"v"}),
                ] {
                    assert_eq!(fail(req.clone(), plan), "inconsistent compiler base or publication state");
                }
            }
        }
        Ok(())
    }

    #[test]
    fn snapshot_requires_exact_module_keys_and_all_worker_metadata() -> Result<()> {
        let targets = json!({"A":{},"B":{}});
        let good = json!({"modules":{"B":[1],"A":[2]},"files":{},"environment":[],"seeds":{}});
        check_snapshot(&targets, &good)?;
        let fail = |t: &Value, dag: &Value| check_snapshot(t, dag).unwrap_err().to_string();
        assert_eq!(fail(&Value::Null, &Value::Null), "missing compiler schedule");
        assert_eq!(fail(&Value::Null, &json!({})), "missing compiler targets");
        assert_eq!(fail(&targets, &json!({"modules":[]})), "missing worker metadata");
        for (field, value) in [
            ("modules", json!({"A":{}})),
            ("modules", json!({"A":{},"B":{},"C":{}})),
            ("modules", json!({"A":{},"C":{}})),
            ("files", json!([])), ("environment", json!({})), ("seeds", json!(false)),
        ] {
            let mut bad = good.clone();
            bad[field] = value;
            assert_eq!(fail(&targets, &bad), "incomplete compiler worker snapshot");
        }
        Ok(())
    }

    #[cfg(test)]
    fn example() -> Value {
        json!({
            "finished":false,"resumed":false,"workers":2,
            "base":{"version":"before","shards":{"a":{"asset":"old"}}},
            "plan":{"version":"new","mathlib":"m","mathlib_version":"v","capacity":5,
                "source_only":false,"base_version":"before","kind":"compiler",
                "targets":{"A":{"shard":"a","key":"a"},"B":{"shard":"b","key":"b"},"C":{"shard":"c","key":"c"}},
                "shards":{"a":{"members":["A"]},"b":{"members":["B"]},"c":{"members":["C"]}},
                "inherited":{"a":{"asset":"confirmed"}}},
            "schedule":{"catalog":"temporary","modules":{"C":{},"B":{},"A":{}},
                "seeds":{},"files":{},"environment":[],"coherent":true},
            "legacy":{"old":"row"},"sizes":{"A":99,"B":1,"C":2}
        })
    }

    #[test]
    fn compose_fresh_layout_has_the_original_fingerprint_and_weighted_lanes() -> Result<()> {
        let req = example();
        let (plan, layout) = compose(req.clone())?;
        let mut expected = req["plan"].clone();
        expected["source_only"] = json!(true);
        expected["lanes"] = json!([["c"],["b"]]);
        expected["compiler_dag"] = req["schedule"].clone();
        expected["compiler_dag"].as_object_mut().unwrap().remove("catalog");
        expected["legacy"] = req["legacy"].clone();
        assert_eq!(plan, expected);
        let wire = json!({"version":"new","mathlib_version":"v","base_version":"before",
            "capacity":5,"kind":"compiler","groups":{"a":["A"],"b":["B"],"c":["C"]},
            "partials":{"a":{"asset":"confirmed"}},"legacy":{"old":"row"},
            "fingerprint":"6bdab63a423ee2563e130d0f68416a698275c6d11a61e3b8de9d8d635497b5aa"});
        assert_eq!(layout.unwrap(), serde_json::to_vec(&wire)?);
        Ok(())
    }

    #[test]
    fn compose_reuses_published_layouts_but_still_validates_them() -> Result<()> {
        for (finished, resumed) in [(true,false),(false,true),(true,true)] {
            let mut req = example();
            req["finished"] = json!(finished);
            req["resumed"] = json!(resumed);
            req["plan"]["source_only"] = json!(true);
            let (plan, layout) = compose(req.clone())?;
            assert_eq!(plan["legacy"], req["legacy"]);
            assert_eq!(layout, None);
            req["plan"]["capacity"] = json!(0);
            assert_eq!(compose(req).unwrap_err().to_string(), "module publication layout differs from checkout");
        }
        Ok(())
    }

    #[test]
    fn compose_skips_legacy_without_pending_groups_or_a_nonempty_object() -> Result<()> {
        for legacy in [json!({}), json!([1]), Value::Null, json!({"old":"row"})] {
            let mut req = example();
            req["legacy"] = legacy.clone();
            if legacy.get("old").is_some() {
                req["plan"]["inherited"] = json!({"a":{},"b":{},"c":{}});
            }
            let (plan, bytes) = compose(req)?;
            let layout: Value = serde_json::from_slice(&bytes.unwrap())?;
            assert!(plan.get("legacy").is_none() && layout.get("legacy").is_none());
            assert_eq!(plan["lanes"].as_array().unwrap().is_empty(), legacy.get("old").is_some());
        }
        Ok(())
    }

    #[test]
    fn compose_reports_the_first_worker_group_balance_and_tag_failure() {
        let fail = |req: &Value| compose(req.clone()).unwrap_err().to_string();
        let mut req = example();
        req["plan"]["version"] = Value::Null;
        req["workers"] = Value::Null;
        req["plan"]["inherited"]["z"] = json!({});
        assert_eq!(fail(&req), "missing workers");
        req["workers"] = json!(0);
        assert_eq!(fail(&req), "unknown inherited group");
        req["plan"]["inherited"].as_object_mut().unwrap().remove("z");
        assert_eq!(fail(&req), "missing workers");
        req["workers"] = json!(1);
        req["sizes"]["B"] = json!(u64::MAX);
        assert_eq!(fail(&req), "worker load overflow");
        req["workers"] = json!(2);
        assert_eq!(fail(&req), "missing compiler tag");
    }

    #[cfg(test)]
    #[derive(Default)]
    struct CommandLog {
        calls: Vec<&'static str>,
        full: bool,
        failure: &'static str,
        bytes: Vec<u8>,
    }

    #[cfg(test)]
    impl CommandLog {
        fn step(&mut self, name: &'static str) -> std::result::Result<(), &'static str> {
            self.calls.push(name);
            if self.failure == name { Err(name) } else { Ok(()) }
        }
    }

    #[cfg(test)]
    impl Console for CommandLog {
        type Data = &'static str;
        type Err = &'static str;

        fn read(&mut self) -> std::result::Result<Self::Data, Self::Err> {
            self.step("read")?;
            Ok("input")
        }

        fn plan(&mut self, data: Self::Data) -> std::result::Result<(Self::Data, Option<Vec<u8>>), Self::Err> {
            assert_eq!(data, "input");
            self.step("plan")?;
            Ok(("planned", Some(vec![7])))
        }

        fn persist(
            &mut self, plan: &Self::Data, layout: &Option<Vec<u8>>, full: bool,
        ) -> std::result::Result<Option<Vec<u8>>, Self::Err> {
            assert_eq!(full, self.full);
            assert_eq!(*plan, if full { "planned" } else { "input" });
            assert_eq!(*layout, full.then(|| vec![7]));
            self.step("persist")?;
            Ok(full.then(|| vec![3,0,4]))
        }

        fn print(&mut self, data: &[u8]) -> std::result::Result<(), Self::Err> {
            self.bytes.extend_from_slice(data);
            self.step("print")
        }
    }

    #[test]
    fn writer_commands_route_only_full_requests_to_planning_and_stdout() {
        for full in [false, true] {
            let mut io = CommandLog { full, ..Default::default() };
            assert_eq!(publish(&mut io, full), Ok(()));
            if full {
                assert_eq!(io.calls, ["read","plan","persist","print"]);
                assert_eq!(io.bytes, [3,0,4]);
            } else {
                assert_eq!(io.calls, ["read","persist"]);
                assert!(io.bytes.is_empty());
            }
        }
    }

    #[test]
    fn writer_commands_propagate_read_plan_persist_and_output_errors_in_order() {
        for full in [false, true] {
            let expected: &[&str] = if full { &["read","plan","persist","print"] } else { &["read","persist"] };
            for (i, &failure) in expected.iter().enumerate() {
                let mut io = CommandLog { full, failure, ..Default::default() };
                assert_eq!(publish(&mut io, full), Err(failure));
                assert_eq!(io.calls, expected[..=i]);
                assert_eq!(io.bytes.is_empty(), failure != "print");
            }
        }
    }
    #[test]
    fn full_plan_rejects_a_missing_independent_target_before_publication() {
        let mut plan = catalog_plan();
        plan["targets"]["Side"] = json!({"key":"s","shard":"side"});
        plan["compiler_dag"]["seeds"] = json!({"owners":{},"rows":{}});
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing compiler owner for Side");
    }

    #[test]
    fn full_plan_checks_unowned_targets_even_without_a_catalog() -> Result<()> {
        let mut plan = json!({"mathlib":"m","targets":{"A":{"shard":"a"},"B":{"shard":"b"}},
            "shards":{"a":{"members":["A"],"fingerprint":"fa"},"b":{"members":["B"],"fingerprint":"fb"}},
            "inherited":{"a":{"members":["A"],"fingerprint":"fa","asset":"from-a"}},"compiler_dag":{"units":{}}});
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing compiler owner for B");
        plan["inherited"]["b"] = json!({"members":["B"],"fingerprint":"fb","asset":"from-b"});
        assert_eq!(catalog(&plan, true)?, None);
        Ok(())
    }

    #[test]
    fn full_plan_uses_a_canonical_seed_only_for_an_unassigned_target() -> Result<()> {
        let mut plan = catalog_plan();
        let original = catalog(&plan, true)?;
        plan["compiler_dag"]["seeds"] = json!({"owners":{"B":"fallback","Side":"seed"},
            "rows":{"fallback":{"sha256":"b".repeat(64)},"seed":{"sha256":"c".repeat(64)}}});
        plan["targets"]["Side"] = json!({"key":"s","shard":"side"});
        assert_eq!(catalog(&plan, true)?, original);
        plan["compiler_dag"]["seeds"]["rows"]["fallback"] = Value::Null;
        assert_eq!(catalog(&plan, true)?, original);
        for bad in [Value::Null, json!(42), json!("c".repeat(63)), json!("C".repeat(64))] {
            plan["compiler_dag"]["seeds"]["rows"]["seed"]["sha256"] = bad;
            assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing compiler owner for Side");
        }
        plan["compiler_dag"]["seeds"]["owners"]["Side"] = json!("absent");
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing compiler owner for Side");
        Ok(())
    }

    #[test]
    fn full_plan_checks_existing_catalog_errors_before_missing_owners() {
        let mut plan = catalog_plan();
        plan["targets"]["Side"] = json!({"key":"s","shard":"side"});
        plan["compiler_dag"]["units"][SECOND]["deps"] = json!([SECOND]);
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "compiler dependency cycle");
        plan["compiler_dag"]["units"][SECOND]["deps"] = json!(["absent"]);
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "invalid compiler dependency");
        plan["targets"]["A"]["key"] = json!("changed");
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "compiler unit inputs differ from catalog");
        plan["compiler_dag"]["units"][SECOND]["members"] = json!(["A"]);
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "repeated compiler member");
    }
    #[test]
    fn catalog_only_keeps_partial_graphs_and_existing_validation() -> Result<()> {
        let mut plan = catalog_plan();
        let expected = catalog(&plan, true)?;
        plan["targets"]["Side"] = json!({"key":"s","shard":"side"});
        assert_eq!(catalog(&plan, false)?, expected);
        plan["compiler_dag"]["units"][SECOND]["deps"] = json!([SECOND]);
        assert_eq!(catalog(&plan, false).unwrap_err().to_string(), "compiler dependency cycle");
        plan["compiler_dag"]["units"] = json!({});
        assert_eq!(catalog(&plan, false)?, None);
        Ok(())
    }

    #[test]
    fn full_plan_names_the_first_gap_and_looks_up_inheritance_by_group() -> Result<()> {
        let mut plan = catalog_plan();
        plan["targets"]["Side"] = json!({"key":"s","shard":"part"});
        plan["targets"]["Tail"] = json!({"key":"t","shard":"tail"});
        plan["shards"]["part"] = json!({"members":["Side"],"fingerprint":"p"});
        plan["shards"]["tail"] = json!({"members":["Tail"],"fingerprint":"t"});
        plan["inherited"] = json!({"Side":{"asset":"unrelated"},"part":null});
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing compiler owner for Side");
        plan["inherited"]["part"] = json!({"members":["Tail"],"fingerprint":"p"});
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing compiler owner for Side");
        plan["inherited"]["part"] = json!({"members":["Side"],"fingerprint":"old"});
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing compiler owner for Side");
        plan["inherited"]["part"] = json!({"asset":"s","version":"v","members":["Side"],"fingerprint":"p"});
        assert_eq!(catalog(&plan, true).unwrap_err().to_string(), "missing compiler owner for Tail");
        plan["compiler_dag"]["seeds"] = json!({"owners":{"Tail":"v/t"},
            "rows":{"v/t":{"sha256":"d".repeat(64),"members":["Tail"]}}});
        assert_eq!(catalog(&plan, true)?, catalog(&catalog_plan(), true)?);
        Ok(())
    }
}
