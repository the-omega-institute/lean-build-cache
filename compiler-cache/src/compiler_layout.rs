//! Compiler ownership and live receipts before dependency scheduling.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures limit == 250))]
fn cold_limit() -> u64 {
    250
}

#[cfg_attr(verus_keep_ghost, verus_spec(split => ensures
    split == (!finished && !resumed && !confirmed && count > 250)
))]
fn split_cold(finished: bool, resumed: bool, confirmed: bool, count: usize) -> bool {
    !finished && !resumed && !confirmed && count > cold_limit() as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(query => ensures
    query == (resumed || unmatched)
))]
fn measured(resumed: bool, unmatched: bool) -> bool {
    resumed || unmatched
}

use crate::compiler_recovery::CatalogIter;
use crate::staged_compiler::{JsonShape, ReleaseRow, matches_plan};
use crate::compiler_schedule::runtime::ScheduleOps;
use std::collections::{BTreeMap, BTreeSet};

type Names = BTreeSet<String>;

type Records<V> = BTreeMap<String, V>;
type Read<V, T> = Result<T, <V as ReleaseRow>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
type Name = Seq<char>;
type Table<V> = Map<Name,V>;
type Pairs<'a,V> = Seq<(&'a String,&'a V)>;

trait Layout:ReleaseRow {
    type Sets: ScheduleOps;
    spec fn partition(group:Name,members:Seq<Self>,limit:u64)->Read<Self,Self>;
    fn cold_groups(group:&str,members:&[Self],limit:u64)->(r:Read<Self,Self>)
        ensures r==Self::partition(group@,members@,limit);
    type Recovered;
    fn empty(data:&Records<Self>)->(r:bool) ensures r==Self::rows(data).dom().is_empty();
    spec fn rows(data:&Records<Self>)->Table<Self>;
    spec fn projected(&self,shards:Table<Self>)->Self;
    spec fn left(it:&Self::Recovered)->Seq<(String,Self)>;

    fn blank()->(out:Records<Self>)
        ensures Self::rows(&out)==Map::<Name,Self>::empty();
    fn has(data:&Records<Self>,name:&String)->(b:bool)
        ensures b==Self::rows(data).contains_key(name@);
    fn put(data:&mut Records<Self>,name:&String,row:Self)
        ensures Self::rows(final(data))==Self::rows(old(data)).insert(name@,row);
    fn merge(data:&mut Records<Self>,other:Records<Self>)
        ensures Self::rows(final(data))==Self::rows(old(data)).union_prefer_right(Self::rows(&other));
    fn with_shards(&self,shards:Self::Assets)->(plan:Self)
        ensures plan==self.projected(Self::table(&shards));
    fn take_next(it:&mut Self::Recovered)->(out:Option<(String,Self)>)
        ensures match out {
            None=>Self::left(old(it)).len()==0,
            Some(pair)=>Self::left(old(it)).len()>0 && Self::left(old(it))[0]==pair &&
                Self::left(final(it))==Self::left(old(it)).drop_first(),
        };
}

trait Receipts<V:Layout>:Sized {
    spec fn confirmed(&self,rows:Table<V>)->(Self,Read<V,Records<V>>);
    spec fn recovered(&self,lookup:&V)->(Self,Read<V,V::Recovered>);
    fn confirm(&mut self,rows:&Records<V>)->(out:Read<V,Records<V>>)
        ensures (*final(self),out)==old(self).confirmed(V::rows(rows));
    fn recover(&mut self,lookup:&V)->(out:Read<V,V::Recovered>)
        ensures (*final(self),out)==old(self).recovered(lookup);
}

spec fn same<V:Layout>(row:&V,planned:&V)->bool {
    row.at("members"@).equal_json(planned.at("members"@)) &&
    row.at("fingerprint"@).equal_json(planned.at("fingerprint"@)) &&
    (planned.item("assembly"@).is_none() || row.at("assembly"@).equal_json(planned.at("assembly"@)))
}

spec fn candidates<V:Layout>(entries:Pairs<V>,previous:&V,existing:Table<V>,found:Table<V>)->Table<V>
    decreases entries.len()
{
    if entries.len()==0 { found }
    else {
        let (group,shard)=entries[0];
        let prior=previous.at(group@);
        let next=if !existing.contains_key(group@) && same(prior,shard) {
            found.insert(group@,*prior)
        } else {found};
        candidates(entries.drop_first(),previous,existing,next)
    }
}

spec fn offered<'a,V:Layout+CatalogIter<'a>>(plan:&'a V,previous:&V,existing:Table<V>)->Read<V,Table<V>> {
    match plan.at("shards"@).entries() {
        None=>Err(V::diagnostic("missing compiler shards"@)),
        Some(entries)=>Ok(candidates(entries,previous,existing,Map::empty())),
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Layout: ReleaseRow {
    type Sets: ScheduleOps;
    fn cold_groups(group: &str, members: &[Self], limit: u64) -> Read<Self, Self>;
    type Recovered;
    fn empty(data: &Records<Self>) -> bool;
    fn blank() -> Records<Self>;
    fn has(data: &Records<Self>, name: &String) -> bool;
    fn put(data: &mut Records<Self>, name: &String, row: Self);
    fn merge(data: &mut Records<Self>, other: Records<Self>);
    fn with_shards(&self, shards: Self::Assets) -> Self;
    fn take_next(it: &mut Self::Recovered) -> Option<(String, Self)>;
}

#[cfg(not(verus_keep_ghost))]
trait Receipts<V: Layout> {
    fn confirm(&mut self, rows: &Records<V>) -> Read<V, Records<V>>;
    fn recover(&mut self, lookup: &V) -> Read<V, V::Recovered>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    offered(plan,previous,V::rows(existing))==match out{Err(e)=>Err(e),Ok(rows)=>Ok(V::rows(&rows))},
))]
fn matching<'a, V: Layout + CatalogIter<'a>>(
    plan: &'a V, previous: &V, existing: &Records<V>,
) -> Read<V, Records<V>> {
    let mut found = V::blank();
    let Some(mut it) = ReleaseRow::get_field(plan, "shards").iter_rows() else {
        return Err(V::problem("missing compiler shards"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant offered(plan,previous,V::rows(existing))==
            Ok(candidates(V::remaining(&it),previous,V::rows(existing),V::rows(&found))),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((group, shard)) = V::next(&mut it) else {
            return Ok(found);
        };
        if !V::has(existing, group) {
            let prior = ReleaseRow::get_field(previous, group.as_str());
            if matches_plan(prior, shard, false) {
                V::put(&mut found, group, prior.copy_row());
            }
        }
    }
}

enum Scope<'a, V> {
    Missing(&'a Records<V>),
    Children(&'a Names),
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn needed<V:Layout>(scope:&Scope<V>)->(Set<Name>,bool) {
    match scope {
        Scope::Missing(rows)=>(V::rows(rows).dom(),false),
        Scope::Children(keys)=>(keys.deep_view(),true),
    }
}

spec fn filtered<V:Layout>(items:Pairs<V>,keep:(Set<Name>,bool),pending:Table<V>)->Table<V>
    decreases items.len()
{
    if items.len()==0 {pending}
    else {
        let (name,shard)=items[0];
        filtered(items.drop_first(),keep,
            if keep.0.contains(name@)==keep.1 {pending.insert(name@,*shard)} else {pending})
    }
}

spec fn subset<'a,V:Layout+CatalogIter<'a>>(plan:&'a V,keep:(Set<Name>,bool),message:Name)->Read<V,Table<V>>{
    match plan.at("shards"@).entries(){
        None=>Err(V::diagnostic(message)),
        Some(items)=>Ok(filtered(items,keep,Map::empty())),
    }
}

spec fn request_for<'a,V:Layout+CatalogIter<'a>>(plan:&'a V,have:Table<V>)->Read<V,Option<V>> {
    match subset(plan,(have.dom(),false),"missing compiler shards"@){
        Err(e)=>Err(e),
        Ok(missing)=>Ok(if missing.dom().is_empty(){None}else{Some(plan.projected(missing))}),
    }
}

spec fn accepted<V:Layout>(plan:&V,recovered:Seq<(String,V)>,existing:Table<V>)->Table<V>
    decreases recovered.len()
{
    if recovered.len()==0 {existing}
    else {
        let (name,row)=recovered[0];
        let next=if same(&row,plan.at("shards"@).at(name@)) {existing.insert(name@,row)}
            else {existing};
        accepted(plan,recovered.drop_first(),next)
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    subset(plan,needed(&scope),message@)==match out{Err(e)=>Err(e),Ok((rows,_))=>Ok(V::table(&rows))},
    out matches Ok((rows,any)) ==> any == !V::table(&rows).dom().is_empty(),
))]
fn select_groups<'a, V: Layout + CatalogIter<'a>>(
    plan: &'a V, scope: Scope<'_, V>, message: &'static str,
) -> Read<V, (V::Assets, bool)> {
    let Some(mut it) = ReleaseRow::get_field(plan, "shards").iter_rows() else {
        return Err(V::problem(message));
    };
    let mut wanted = V::new_assets();
    let mut any = false;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            any == !V::table(&wanted).dom().is_empty(),
            subset(plan,needed(&scope),message@) ==
                Ok(filtered(V::remaining(&it),needed(&scope),V::table(&wanted))),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::next(&mut it) else {
            return Ok((wanted, any));
        };
        let keep = match &scope {
            Scope::Missing(rows) => !V::has(rows, name),
            Scope::Children(keys) => V::Sets::contains(keys, name),
        };
        if keep {
            V::register(&mut wanted, name.as_str(), row);
            any = true;
            #[cfg(verus_keep_ghost)]
            proof! { assert(V::table(&wanted).dom().contains(name@)); }
        }
    }
}

// No second Release lookup when all groups have already been confirmed.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==request_for(plan,V::rows(existing)),
))]
fn missing<'a, V: Layout + CatalogIter<'a>>(
    plan: &'a V, existing: &Records<V>,
) -> Read<V, Option<V>> {
    let (wanted, any) = select_groups(plan, Scope::Missing(existing), "missing compiler shards")?;
    Ok(if any { Some(plan.with_shards(wanted)) } else { None })
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures
    V::rows(final(existing))==accepted(plan,V::left(&rows),V::rows(old(existing))),
))]
fn accept_recovered<V: Layout>(plan: &V, existing: &mut Records<V>, rows: V::Recovered) {
    let mut it = rows;
    let shards = plan.get_field("shards");
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            shards==plan.at("shards"@),
            accepted(plan,V::left(&it),V::rows(existing))==
                accepted(plan,V::left(&rows),V::rows(old(existing))),
        decreases V::left(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::take_next(&mut it) else {
            return;
        };
        if matches_plan(&row, shards.get_field(name.as_str()), false) {
            V::put(existing, &name, row);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn observed<'a,V:Layout+CatalogIter<'a>,I:Receipts<V>>(
    plan:&'a V,previous:&V,initial:Table<V>,io:I,
)->(I,Table<V>,Read<V,()>) {
    match offered(plan,previous,initial) {
        Err(e)=>(io,initial,Err(e)),
        Ok(matching)=>match io.confirmed(matching){
            (after,Err(e))=>(after,initial,Err(e)),
            (after,Ok(rows))=>{
                let existing=initial.union_prefer_right(V::rows(&rows));
                match request_for(plan,existing){
                    Err(e)=>(after,existing,Err(e)),
                    Ok(None)=>(after,existing,Ok(())),
                    Ok(Some(lookup))=>match after.recovered(&lookup){
                        (end,Err(e))=>(end,existing,Err(e)),
                        (end,Ok(data))=>(end,accepted(plan,V::left(&data),existing),Ok(())),
                    }
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),V::rows(final(existing)),out)==observed(plan,previous,V::rows(old(existing)),*old(io)),
))]
fn observe<'a, V: Layout + CatalogIter<'a>, I: Receipts<V>>(
    plan: &'a V, previous: &V, existing: &mut Records<V>, io: &mut I,
) -> Read<V, ()> {
    let candidates = matching(plan, previous, existing)?;
    V::merge(existing, io.confirm(&candidates)?);
    if let Some(lookup) = missing(plan, existing)? {
        accept_recovered(plan, existing, io.recover(&lookup)?);
    }
    Ok(())
}


type Divisions<V> = (Records<V>, Names);

#[cfg(verus_keep_ghost)]
verus! {
type Partition<V> = (Table<V>,Set<Name>);

spec fn child_names<V:Layout>(items:Pairs<V>,names:Set<Name>)->Set<Name>
    decreases items.len()
{
    if items.len()==0 {names}
    else {child_names(items.drop_first(),names.insert(items[0].0@))}
}

spec fn included<'a,V:Layout+CatalogIter<'a>>(layout:&'a V,initial:Set<Name>)->Read<V,Set<Name>> {
    match layout.entries() {
        None=>Err(V::diagnostic("invalid cold groups"@)),
        Some(pairs)=>Ok(child_names(pairs,initial)),
    }
}

spec fn split_result<V:Layout+for<'a> CatalogIter<'a>>(
    row:&V,group:Name,finished:bool,resumed:bool,known:Table<V>,acc:Partition<V>,
)->Read<V,Partition<V>> {
    match row.at("members"@).list(){
        None=>Err(V::diagnostic("missing compiler members"@)),
        Some(members)=>if finished || resumed || known.contains_key(group) || members.len()<=250 {
            Ok(acc)
        } else {
            match V::partition(group,members@,250) {
                Err(e)=>Err(e),
                Ok(layout)=>match included(&layout,acc.1){
                    Err(e)=>Err(e),
                    Ok(names)=>Ok((acc.0.insert(group,layout),names)),
                }
            }
        }
    }
}

spec fn partitioned<V:Layout+for<'a> CatalogIter<'a>>(
    items:Pairs<V>,finished:bool,resumed:bool,known:Table<V>,acc:Partition<V>
)->Read<V,Partition<V>> decreases items.len() {
    if items.len()==0 {Ok(acc)}
    else {
        let (name,row)=items[0];
        match split_result(row,name@,finished,resumed,known,acc) {
            Err(e)=>Err(e),
            Ok(more)=>partitioned(items.drop_first(),finished,resumed,known,more),
        }
    }
}

spec fn divisions<V:Layout+for<'a> CatalogIter<'a>>(
    plan:&V,finished:bool,resumed:bool,known:Table<V>
)->Read<V,Partition<V>> {
    match plan.at("shards"@).entries(){
        None=>Err(V::diagnostic("missing compiler shards"@)),
        Some(items)=>partitioned(items,finished,resumed,known,(Map::empty(),Set::empty())),
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    included(layout,old(keys).deep_view())==
        match out{Err(e)=>Err(e),Ok(())=>Ok(final(keys).deep_view())},
    out is Err ==> final(keys).deep_view()==old(keys).deep_view(),
))]
fn add_children<'a, V: Layout + CatalogIter<'a>>(layout: &'a V, keys: &mut Names) -> Read<V, ()> {
    let Some(mut it) = layout.iter_rows() else {
        return Err(V::problem("invalid cold groups"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant included(layout,old(keys).deep_view())==
            Ok(child_names(V::remaining(&it),keys.deep_view())),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((key, _)) = V::next(&mut it) else { return Ok(()); };
        V::Sets::insert(keys, key);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    split_result(row,group@,finished,resumed,V::rows(known),
        (V::rows(old(splits)),old(keys).deep_view()))==
        match out{Err(e)=>Err(e),Ok(())=>Ok((V::rows(final(splits)),final(keys).deep_view()))},
))]
fn split_group<V: Layout + for<'a> CatalogIter<'a>>(
    row: &V, group: &String, finished: bool, resumed: bool, known: &Records<V>,
    splits: &mut Records<V>, keys: &mut Names,
) -> Read<V, ()> {
    let Some(members) = ReleaseRow::get_field(row, "members").array() else {
        return Err(V::problem("missing compiler members"));
    };
    if split_cold(finished, resumed, V::has(known, group), members.len()) {
        let layout = V::cold_groups(group.as_str(), members, cold_limit())?;
        add_children(&layout, keys)?;
        V::put(splits, group, layout);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    divisions(plan,finished,resumed,V::rows(known))==
        match out{Err(e)=>Err(e),Ok((splits,keys))=>Ok((V::rows(&splits),keys.deep_view()))},
))]
fn cold_splits<V: Layout + for<'a> CatalogIter<'a>>(
    plan: &V, finished: bool, resumed: bool, known: &Records<V>,
) -> Read<V, Divisions<V>> {
    let Some(mut it) = ReleaseRow::get_field(plan, "shards").iter_rows() else {
        return Err(V::problem("missing compiler shards"));
    };
    let mut splits = V::blank();
    let mut keys = Names::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(plan.at("shards"@).entries()==Some(V::remaining(&it)));
        assert(V::rows(&splits)==Map::<Name,V>::empty());
        assert(keys.deep_view()==Set::<Name>::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant divisions(plan,finished,resumed,V::rows(known))==
            partitioned(V::remaining(&it),finished,resumed,V::rows(known),
                (V::rows(&splits),keys.deep_view())),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((group, row)) = V::next(&mut it) else { return Ok((splits, keys)); };
        split_group(row, group, finished, resumed, known, &mut splits, &mut keys)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Splits<V:Layout>:Receipts<V>{
    spec fn expanded(&self,plan:V,splits:Table<V>)->(Self,V,Read<V,()>);
    spec fn loaded(&self,lookup:&V)->(Self,Read<V,Records<V>>);
    fn expand(&mut self,plan:&mut V,splits:Records<V>)->(r:Read<V,()>)
        ensures (*final(self),*final(plan),r)==old(self).expanded(*old(plan),V::rows(&splits));
    fn load(&mut self,lookup:&V)->(r:Read<V,Records<V>>)
        ensures (*final(self),r)==old(self).loaded(lookup);
}

type Applied<V,I> = (I,V,Read<V,()>);

spec fn measured_children<V:Layout+for<'a> CatalogIter<'a>,I:Splits<V>>(
    plan:V,io:I,keys:Set<Name>,
)->Applied<V,I>{
    match subset(&plan,(keys,true),"missing children"@){
        Err(e)=>(io,plan,Err(e)),
        Ok(selected)=>match io.loaded(&plan.projected(selected)){
            (after,Err(e))=>(after,plan,Err(e)),
            (after,Ok(rows))=>after.expanded(plan,V::rows(&rows)),
        }
    }
}

spec fn cold_result<V:Layout+for<'a> CatalogIter<'a>,I:Splits<V>>(
    plan:V,finished:bool,resumed:bool,previous:&V,known:Table<V>,io:I,
)->(I,V,Table<V>,Read<V,()>) {
    match divisions(&plan,finished,resumed,known) {
        Err(e)=>(io,plan,known,Err(e)),
        Ok((splits,keys))=>if splits.dom().is_empty() {
            (io,plan,known,Ok(()))
        } else {match io.expanded(plan,splits){
            (first,p,Err(e))=>(first,p,known,Err(e)),
            (first,p,Ok(()))=>match measured_children(p,first,keys){
                (second,next,Err(e))=>(second,next,known,Err(e)),
                (second,next,Ok(()))=>{
                    let (end,rows,out)=observed(&next,previous,known,second);
                    (end,next,rows,out)
                }
            }
        }},
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Splits<V: Layout>: Receipts<V> {
    fn expand(&mut self, plan: &mut V, splits: Records<V>) -> Read<V, ()>;
    fn load(&mut self, lookup: &V) -> Read<V, Records<V>>;
}

// A child may already have a measured byte split from an earlier attempt.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(plan),out)==measured_children(*old(plan),*old(io),keys.deep_view()),
))]
fn load_children<V: Layout + for<'a> CatalogIter<'a>, I: Splits<V>>(
    plan: &mut V, io: &mut I, keys: &Names,
) -> Read<V, ()> {
    let (children, _) = select_groups(plan, Scope::Children(keys), "missing children")?;
    let lookup = plan.with_shards(children);
    let splits = io.load(&lookup)?;
    io.expand(plan, splits)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(plan),V::rows(final(existing)),out)==
        cold_result(*old(plan),finished,resumed,previous,V::rows(old(existing)),*old(io)),
))]
fn cold<V: Layout + for<'a> CatalogIter<'a>, I: Splits<V>>(
    plan: &mut V, finished: bool, resumed: bool, previous: &V, existing: &mut Records<V>, io: &mut I,
) -> Read<V, ()> {
    let (splits, children) = cold_splits(plan, finished, resumed, existing)?;
    if V::empty(&splits) {
        return Ok(());
    }
    io.expand(plan, splits)?;
    load_children(plan, io, &children)?;
    observe(plan, previous, existing, io)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Allocation:Layout {
    spec fn updated(&self,key:Name,row:Self)->Self;
    fn set_field(&mut self,key:&str,row:&Self)
        ensures *final(self)==old(self).updated(key@,*row);
    spec fn object_of(values:Table<Self>)->Self;
    spec fn owned(&self,group:Name)->Self;
    fn wrap(values:Self::Assets)->(r:Self) ensures r==Self::object_of(Self::table(&values));
    fn owner(rows:&mut Records<Self>,key:&str,group:&str)->(found:bool)
        ensures found==Self::rows(old(rows)).contains_key(key@),
            Self::rows(final(rows))==if found {
                Self::rows(old(rows)).insert(key@,Self::rows(old(rows))[key@].owned(group@))
            } else {Self::rows(old(rows))};
}

spec fn by_group<V:Allocation>(items:Pairs<V>,groups:Table<V>)->Table<V>
    decreases items.len()
{
    if items.len()==0 {groups}
    else {
        let (name,row)=items[0];
        by_group(items.drop_first(),groups.insert(name@,*row.at("members"@)))
    }
}

spec fn starting_groups<'a,V:Allocation+CatalogIter<'a>>(prior:&'a V,checkpoint:&V,finished:bool)->Read<V,V>{
    if !finished { Ok(*checkpoint.at("groups"@)) }
    else { match prior.entries(){
        None=>Err(V::diagnostic("invalid prior groups"@)),
        Some(items)=>Ok(V::object_of(by_group(items,Map::empty()))),
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Allocation: Layout {
    fn set_field(&mut self, key: &str, row: &Self);
    fn wrap(values: Self::Assets) -> Self;
    fn owner(rows: &mut Records<Self>, key: &str, group: &str) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==starting_groups(prior,checkpoint,finished)))]
fn groups<'a, V: Allocation + CatalogIter<'a>>(
    prior: &'a V, checkpoint: &V, finished: bool,
) -> Read<V, V> {
    if !finished {
        return Ok(ReleaseRow::get_field(checkpoint, "groups").copy_row());
    }
    let Some(mut it) = prior.iter_rows() else {
        return Err(V::problem("invalid prior groups"));
    };
    let mut result = V::new_assets();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            finished,
            prior.entries() is Some,
            by_group(V::remaining(&it),V::table(&result))==by_group(prior.entries().unwrap(),Map::empty()),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::next(&mut it) else {
            return Ok(V::wrap(result));
        };
        V::register(&mut result, name.as_str(), ReleaseRow::get_field(row, "members"));
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Assignment<V>=(Table<V>,Read<V,()>);

spec fn assigned<V:Allocation+for<'a> CatalogIter<'a>>(names:Seq<V>,group:Name,targets:Table<V>)
    ->Assignment<V> decreases names.len() {
    if names.len()==0 {(targets,Ok(()))}
    else {match names[0].text(){
        None=>(targets,Err(V::diagnostic("invalid member"@))),
        Some(key)=>if targets.contains_key(key@) {
            assigned(names.drop_first(),group,targets.insert(key@,targets[key@].owned(group)))
        } else {(targets,Err(V::diagnostic("unknown member"@)))},
    }}
}

spec fn assigned_groups<V:Allocation+for<'a> CatalogIter<'a>>(items:Pairs<V>,targets:Table<V>)
    ->Assignment<V> decreases items.len() {
    if items.len()==0 {(targets,Ok(()))}
    else {
        let (name,row)=items[0];
        match row.at("members"@).list(){
            None=>(targets,Err(V::diagnostic("missing members"@))),
            Some(names)=>match assigned(names@,name@,targets){
                (next,Err(e))=>(next,Err(e)),
                (next,Ok(()))=>assigned_groups(items.drop_first(),next),
            },
        }
    }
}

spec fn assignment<V:Allocation+for<'a> CatalogIter<'a>>(allocation:&V,targets:Table<V>)->Assignment<V>{
    match allocation.at("shards"@).entries(){
        None=>(targets,Err(V::diagnostic("missing allocated groups"@))),
        Some(items)=>assigned_groups(items,targets),
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (V::rows(final(targets)),out)==assigned(input@,group@,V::rows(old(targets))),
))]
fn assign_members<V: Allocation + for<'a> CatalogIter<'a>>(
    input: &[V], group: &str, targets: &mut Records<V>,
) -> Read<V, ()> {
    let mut names = input;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant assigned(names@,group@,V::rows(targets))==
            assigned(input@,group@,V::rows(old(targets))),
        decreases names.len(),
    ))]
    loop {
        let Some((item, rest)) = names.split_first() else {
            return Ok(());
        };
        let Some(key) = item.string() else {
            return Err(V::problem("invalid member"));
        };
        if !V::owner(targets, key, group) {
            return Err(V::problem("unknown member"));
        }
        names = rest;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (V::rows(final(targets)),out)==assignment(allocation,V::rows(old(targets))),
))]
fn assign<V: Allocation + for<'a> CatalogIter<'a>>(
    allocation: &V, targets: &mut Records<V>,
) -> Read<V, ()> {
    let Some(mut it) = ReleaseRow::get_field(allocation, "shards").iter_rows() else {
        return Err(V::problem("missing allocated groups"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant assigned_groups(V::remaining(&it),V::rows(targets))==
            assignment(allocation,V::rows(old(targets))),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::next(&mut it) else { return Ok(()); };
        let Some(members) = ReleaseRow::get_field(row, "members").array() else {
            return Err(V::problem("missing members"));
        };
        assign_members(members, name.as_str(), targets)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn overlay<V:Allocation>(items:Pairs<V>,prior:V)->V decreases items.len(){
    if items.len()==0 {prior}
    else {
        let (key,row)=items[0];
        overlay(items.drop_first(),prior.updated(key@,*row))
    }
}

spec fn prior_rows<'a,V:Allocation+CatalogIter<'a>>(previous:&V,checkpoint:&'a V,resumed:bool)->Read<V,V>{
    if !resumed {Ok(*previous)}
    else {match checkpoint.at("partials"@).entries(){
        None=>Err(V::diagnostic("missing checkpoint partials"@)),
        Some(rows)=>Ok(overlay(rows,*previous)),
    }}
}

spec fn mismatched<V:Allocation>(items:Pairs<V>,previous:&V)->bool decreases items.len(){
    items.len()>0 && (!same(previous.at(items[0].0@),items[0].1) || mismatched(items.drop_first(),previous))
}

spec fn changed<'a,V:Allocation+CatalogIter<'a>>(plan:&'a V,previous:&V)->Read<V,bool>{
    match plan.at("shards"@).entries(){
        None=>Err(V::diagnostic("missing shards"@)),
        Some(rows)=>Ok(mismatched(rows,previous)),
    }
}

spec fn report_version<V:Allocation>(plan:V,base:&V)->V{
    let version=if base.item("kind"@).is_none(){base.at("version"@)}
        else{base.at("combined_report_version"@)};
    if version.as_name().is_some(){plan.updated("combined_report_version"@,*version)}
    else{plan}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==prior_rows(previous,checkpoint,resumed)))]
fn partials<'a, V: Allocation + CatalogIter<'a>>(
    previous: &V, checkpoint: &'a V, resumed: bool,
) -> Read<V, V> {
    let mut prior = previous.copy_row();
    if !resumed {
        return Ok(prior);
    }
    let Some(mut it) = ReleaseRow::get_field(checkpoint, "partials").iter_rows() else {
        return Err(V::problem("missing checkpoint partials"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant prior_rows(previous,checkpoint,resumed)==Ok(overlay(V::remaining(&it),prior)),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((key, row)) = V::next(&mut it) else { return Ok(prior); };
        prior.set_field(key.as_str(), row);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==changed(plan,previous)))]
fn unmatched<'a, V: Allocation + CatalogIter<'a>>(
    plan: &'a V, previous: &V,
) -> Read<V, bool> {
    let Some(mut it) = ReleaseRow::get_field(plan, "shards").iter_rows() else {
        return Err(V::problem("missing shards"));
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant changed(plan,previous)==Ok(mismatched(V::remaining(&it),previous)),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((key, row)) = V::next(&mut it) else { return Ok(false); };
        if !matches_plan(ReleaseRow::get_field(previous, key.as_str()), row, false) {
            return Ok(true);
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures *final(plan)==report_version(*old(plan),base)))]
fn inherit_report<V: Allocation>(plan: &mut V, base: &V) {
    let key = if !base.has_field("kind") { "version" } else { "combined_report_version" };
    let combined = ReleaseRow::get_field(base, key);
    if base.string_field(key) {
        plan.set_field("combined_report_version", combined);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn replayed<V:Allocation+for<'a> CatalogIter<'a>,I:Splits<V>>(
    plan:V,previous:&V,resumed:bool,io:I,
)->Applied<V,I>{
    match changed(&plan,previous) {
        Err(e)=>(io,plan,Err(e)),
        Ok(different)=>if !resumed && !different {(io,plan,Ok(()))}
            else {match io.loaded(&plan){
                (after,Err(e))=>(after,plan,Err(e)),
                (after,Ok(rows))=>after.expanded(plan,V::rows(&rows)),
            }},
    }
}

spec fn inherited<V:Allocation+for<'a> CatalogIter<'a>,I:Splits<V>>(
    plan:V,previous:&V,checkpoint:&V,finished:bool,resumed:bool,io:I,
)->(I,V,Read<V,Table<V>>) {
    match replayed(plan,previous,resumed,io) {
        (first,next,Err(e))=>(first,next,Err(e)),
        (first,next,Ok(()))=>match prior_rows(previous,checkpoint,resumed){
            Err(e)=>(first,next,Err(e)),
            Ok(prior)=>match observed(&next,&prior,Map::empty(),first){
                (second,_,Err(e))=>(second,next,Err(e)),
                (second,known,Ok(()))=>match cold_result(next,finished,resumed,previous,known,second){
                    (end,p,_,Err(e))=>(end,p,Err(e)),
                    (end,p,rows,Ok(()))=>(end,p,Ok(rows)),
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(plan),out)==replayed(*old(plan),previous,resumed,*old(io)),
))]
fn replay<V: Allocation + for<'a> CatalogIter<'a>, I: Splits<V>>(
    plan: &mut V, previous: &V, resumed: bool, io: &mut I,
) -> Read<V, ()> {
    if measured(resumed, unmatched(plan, previous)?) {
        let splits = io.load(plan)?;
        io.expand(plan, splits)?;
    }
    Ok(())
}

// Partials are checked against the resumed plan. A new cold split uses the original base.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(plan),match out {Err(e)=>Err(e),Ok(rows)=>Ok(V::rows(&rows))})==
        inherited(*old(plan),previous,checkpoint,finished,resumed,*old(io)),
))]
fn receipts<V: Allocation + for<'a> CatalogIter<'a>, I: Splits<V>>(
    plan: &mut V, previous: &V, checkpoint: &V, finished: bool, resumed: bool, io: &mut I,
) -> Read<V, Records<V>> {
    replay(plan, previous, resumed, io)?;
    let prior = partials(previous, checkpoint, resumed)?;
    let mut existing = V::blank();
    observe(plan, &prior, &mut existing, io)?;
    cold(plan, finished, resumed, previous, &mut existing, io)?;
    Ok(existing)
}

struct Source<V> {
    source: String,
    workspace: Option<String>,
    mathlib: String,
    mathlib_version: String,
    capacity: u64,
    base: V,
    legacy: V,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Planning:Allocation {
    spec fn historical(base:&Self,previous:Self)->Self;
    spec fn draft(source:&Source<Self>,targets:Table<Self>,capacity:&Self,shards:&Self,version:&Self,source_only:bool)->Self;
    spec fn packed(plan:Self,rows:Table<Self>,finished:bool,resumed:bool,sizes:&Self,legacy:&Self,base:&Self)->Self;

    fn history(base:&Self,previous:Self)->(r:Self)
        ensures r==Self::historical(base,previous);
    fn assemble(source:&Source<Self>,targets:&Records<Self>,capacity:&Self,shards:&Self,version:&Self,source_only:bool)->(r:Self)
        ensures r==Self::draft(source,Self::rows(targets),capacity,shards,version,source_only);
    fn pack(plan:Self,rows:Records<Self>,finished:bool,resumed:bool,sizes:&Self,legacy:&Self,base:&Self)->(r:Self)
        ensures r==Self::packed(plan,Self::rows(&rows),finished,resumed,sizes,legacy,base);
}

trait Planner<V:Planning>:Splits<V> {
    spec fn inputs(&self,source:&Source<V>,targets:Table<V>)->(Self,Read<V,V>);
    spec fn allocated(&self,source:&Source<V>,targets:Table<V>,capacity:&V,legacy:&V,previous:&V,groups:V)->(Self,Read<V,V>);
    fn read(&mut self,source:&Source<V>,targets:&Records<V>)->(r:Read<V,V>)
        ensures (*final(self),r)==old(self).inputs(source,V::rows(targets));
    fn allocate(&mut self,source:&Source<V>,targets:&Records<V>,capacity:&V,legacy:&V,previous:&V,groups:V)->(r:Read<V,V>)
        ensures (*final(self),r)==old(self).allocated(source,V::rows(targets),capacity,legacy,previous,groups);
}

spec fn planned<V:Planning+for<'a> CatalogIter<'a>,I:Planner<V>>(
    source:&Source<V>,targets:Table<V>,inputs:&V,previous:&V,allocation:&V,finished:bool,resumed:bool,io:I,
)->(I,Read<V,V>) {
    let base=inputs.at("base"@);
    match assignment(allocation,targets) {
        (_,Err(e))=>(io,Err(e)),
        (rows,Ok(()))=>{
            let plan=V::draft(source,rows,inputs.at("capacity"@),allocation.at("shards"@),
                base.at("version"@),finished || resumed);
            match inherited(report_version(plan,base),previous,inputs.at("layout"@),finished,resumed,io) {
                (end,_,Err(e))=>(end,Err(e)),
                (end,p,Ok(confirmed))=>(end,Ok(V::packed(p,confirmed,finished,resumed,
                    allocation.at("sizes"@),inputs.at("legacy"@),base))),
            }
        }
    }
}

spec fn resolved<V:Planning+for<'a> CatalogIter<'a>,I:Planner<V>>(
    source:&Source<V>,targets:Table<V>,inputs:&V,io:I,
)->(I,Read<V,V>) {
    let base=inputs.at("base"@);
    let previous=if base.shape()==JsonShape::Null {V::object_of(Map::empty())} else {*base.at("shards"@)};
    let finished=inputs.at("finished"@).shape()==JsonShape::Bool(true);
    let checkpoint=inputs.at("layout"@);
    let resumed=checkpoint.shape()!=JsonShape::Null;
    if inputs.at("historical_index"@).shape()==JsonShape::Bool(true) {
        (io,Ok(V::historical(base,previous)))
    } else {match starting_groups(&previous,checkpoint,finished) {
        Err(e)=>(io,Err(e)),
        Ok(groups)=>match io.allocated(source,targets,inputs.at("capacity"@),inputs.at("legacy"@),&previous,groups){
            (after,Err(e))=>(after,Err(e)),
            (after,Ok(allocation))=>planned(source,targets,inputs,&previous,&allocation,finished,resumed,after),
        }
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Planning: Allocation {
    fn history(base: &Self, previous: Self) -> Self;
    fn assemble(source: &Source<Self>, targets: &Records<Self>, capacity: &Self, shards: &Self,
        version: &Self, source_only: bool) -> Self;
    fn pack(plan: Self, rows: Records<Self>, finished: bool, resumed: bool,
        sizes: &Self, legacy: &Self, base: &Self) -> Self;
}

#[cfg(not(verus_keep_ghost))]
trait Planner<V: Planning>: Splits<V> {
    fn read(&mut self, source: &Source<V>, targets: &Records<V>) -> Read<V, V>;
    fn allocate(&mut self, source: &Source<V>, targets: &Records<V>, capacity: &V, legacy: &V,
        previous: &V, groups: V) -> Read<V, V>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==planned(source,V::rows(&targets),inputs,previous,allocation,finished,resumed,*old(io)),
))]
fn materialize<V: Planning + for<'a> CatalogIter<'a>, I: Planner<V>>(
    source: &Source<V>, mut targets: Records<V>, inputs: &V, previous: &V,
    allocation: &V, finished: bool, resumed: bool, io: &mut I,
) -> Read<V, V> {
    assign(allocation, &mut targets)?;
    let base = ReleaseRow::get_field(inputs, "base");
    let mut plan = V::assemble(
        source, &targets, ReleaseRow::get_field(inputs, "capacity"),
        ReleaseRow::get_field(allocation, "shards"), ReleaseRow::get_field(base, "version"),
        finished || resumed,
    );
    inherit_report(&mut plan, base);
    let existing = receipts(
        &mut plan, previous, ReleaseRow::get_field(inputs, "layout"), finished, resumed, io,
    )?;
    Ok(V::pack(
        plan, existing, finished, resumed, ReleaseRow::get_field(allocation, "sizes"),
        ReleaseRow::get_field(inputs, "legacy"), base,
    ))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==match old(io).inputs(source,V::rows(&targets)) {
        (first,Err(e))=>(first,Err(e)),
        (first,Ok(inputs))=>resolved(source,V::rows(&targets),&inputs,first),
    },
))]
fn recover<V: Planning + for<'a> CatalogIter<'a>, I: Planner<V>>(
    source: &Source<V>, targets: Records<V>, io: &mut I,
) -> Read<V, V> {
    let inputs = io.read(source, &targets)?;
    let base = ReleaseRow::get_field(&inputs, "base");
    let previous = if matches!(base.json_shape(), JsonShape::Null) {
        V::wrap(V::new_assets())
    } else {
        ReleaseRow::get_field(base, "shards").copy_row()
    };
    let finished = matches!(ReleaseRow::get_field(&inputs, "finished").json_shape(), JsonShape::Bool(true));
    let checkpoint = ReleaseRow::get_field(&inputs, "layout");
    let resumed = !matches!(checkpoint.json_shape(), JsonShape::Null);
    if matches!(ReleaseRow::get_field(&inputs, "historical_index").json_shape(), JsonShape::Bool(true)) {
        return Ok(V::history(base, previous));
    }
    let groups = groups(&previous, checkpoint, finished)?;
    let allocation = io.allocate(
        source, &targets, ReleaseRow::get_field(&inputs, "capacity"),
        ReleaseRow::get_field(&inputs, "legacy"), &previous, groups,
    )?;
    materialize(source, targets, &inputs, &previous, &allocation, finished, resumed, io)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{
        confirmed_rows, expand, load_splits, publication_inputs, recover_rows,
    };
    use crate::shard_plan::runtime::{cold_groups, compiler_groups};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Rows = BTreeMap<String, Value>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        source: String,
        #[serde(default)]
        workspace: Option<String>,
        mathlib: String,
        mathlib_version: String,
        capacity: u64,
        targets: Rows,
        #[serde(default)]
        base: Value,
        #[serde(default)]
        legacy: Value,
    }

    impl Allocation for Value {
        // verus-boundary f6a381de012fd46ed967820cc8470d9b70bba21f1f0e32550ba25849c2d37bc4 Write the supplied serde_json field without interpreting its value.
        fn set_field(&mut self, key: &str, row: &Self) {
            self[key] = row.clone();
        }

        // verus-boundary da7d73c6cfb9ae08e457016c099b797d5642215ae363d0f449724e1d09d1255d Convert the existing serde_json map directly to a JSON object.
        fn wrap(values: Self::Assets) -> Self {
            Value::Object(values)
        }

        // verus-boundary 1ac326c71ab62a978e8b9c31b4d81f6907f012579935a93d7986057bb4182e35 Use BTreeMap::get_mut and serde_json indexing to set the shard string on an existing target and report whether it was present.
        fn owner(rows: &mut Rows, key: &str, group: &str) -> bool {
            let Some(target) = rows.get_mut(key) else { return false; };
            target["shard"] = json!(group);
            true
        }
    }

    impl Layout for Value {
        type Sets = BTreeMap<String, Names>;

        // verus-boundary d0c276b3bc26311bfea36dd09a07bd9fd9fbc99f97f86083ea2917df66e55760 Observe emptiness of the native ordered split map.
        fn empty(data: &Rows) -> bool {
            data.is_empty()
        }

        // verus-boundary 4cca89c15414712057b8b39e427773012a9e6e20bf11dedfc6553d0b0a3d7042 Pass the verified group, original JSON members and limit to the existing namespace partitioner.
        fn cold_groups(group: &str, members: &[Self], limit: u64) -> Result<Self> {
            cold_groups(group, members, limit)
        }

        type Recovered = std::collections::btree_map::IntoIter<String, Value>;

        // verus-boundary 9b5092cbe714fb7842828f3fa7008cf20b98038909124b2714d0da80a3843e14 Construct an empty native ordered receipt map.
        fn blank() -> Rows {
            Rows::new()
        }

        // verus-boundary 81c51ab27d23b14be995958bded26bdf209c18e13f13448ebc2d5ba9783deb86 Read exact key membership from the native ordered receipt map.
        fn has(data: &Rows, name: &String) -> bool {
            data.contains_key(name)
        }

        // verus-boundary a9f5e9e2011c372f6faa98abb400ebdf24f4852de42de455a4075380d372a0fc Copy the string key and store one value in the native ordered map.
        fn put(data: &mut Rows, name: &String, row: Value) {
            data.insert(name.clone(), row);
        }

        // verus-boundary 47ba290bdbc78b9c44d057aa645906f087c308598d88a0a46d1b3db1b04c6109 Extend the BTreeMap with the confirmed rows using native replacement on identical keys.
        fn merge(data: &mut Rows, other: Rows) {
            data.extend(other);
        }

        // verus-boundary 78054486ab498868fa7d906f11dac8e87142d610b6b7e532cdc84a1cef65fc16 Copy the JSON plan and substitute the supplied shard object without changing the other fields.
        fn with_shards(&self, shards: Self::Assets) -> Self {
            let mut lookup = self.clone();
            lookup["shards"] = Value::Object(shards);
            lookup
        }

        // verus-boundary 6a6cf66f625df728fdff0f5329f2cfa496ca8e691f322fba851b20fb1ae31294 Advance the owned BTreeMap iterator by one row in key order.
        fn take_next(it: &mut Self::Recovered) -> Option<(String, Self)> {
            it.next()
        }
    }

    struct Published;

    impl Receipts<Value> for Published {
        // verus-boundary beb8b244371fc1d491646d95aaa2798a13d1291dbc0143e1c5649c8d44d74c04 Call the existing Release catalog with compiler mode and the exact candidate rows.
        fn confirm(&mut self, rows: &Rows) -> Result<Rows> {
            confirmed_rows(rows, false)
        }

        // verus-boundary 1de1c71f63fa2aedfff7ab6cd58ebb7ce3e17b85f31adc8cc6ea789c9dbf185a Forward the filtered lookup to recover_rows and decode the native serde map, preserving both errors.
        fn recover(&mut self, lookup: &Value) -> Result<<Value as Layout>::Recovered> {
            Ok(serde_json::from_value::<Rows>(recover_rows(lookup)?)?.into_iter())
        }
    }

    impl Splits<Value> for Published {
        // verus-boundary 4268c79fcc13f9e9b8ac3d49ac9b5c1114d873f8e9ffdb875ecb9d639cb1f95e Forward the exact split table to the publication expander, including partial changes on failure.
        fn expand(&mut self, plan: &mut Value, splits: Rows) -> Result<()> {
            expand(plan, splits)
        }

        // verus-boundary aa92a98cf91c43048e2d9159958e3ec37507d0de3530b164c0d213b0fd865a0d Read the measured splits for the given plan with the existing Release reader.
        fn load(&mut self, lookup: &Value) -> Result<Rows> {
            load_splits(lookup)
        }
    }

    impl Planner<Value> for Published {
        // verus-boundary 4870acfcac892929070970919e746b2bec94e92fa18b659076ea25593740746f Encode the compiler request with serde_json and forward the existing publication input lookup and its errors.
        fn read(&mut self, source: &Source<Value>, targets: &Rows) -> Result<Value> {
            publication_inputs(json!({"kind":"compiler","source":source.source,"mathlib":source.mathlib,
                "mathlib_version":source.mathlib_version,"capacity":source.capacity,"targets":targets,
                "base":source.base,"legacy":source.legacy,"workspace":source.workspace}))
        }

        // verus-boundary cdd7352730088fbe149c52084fd68b03946fa1b56d3fb7ec3496c1c070c40bdc Encode the one-worker compiler grouping request with the recovered capacity and legacy rows and forward the allocator result.
        fn allocate(
            &mut self, source: &Source<Value>, targets: &Rows, capacity: &Value, legacy: &Value,
            previous: &Value, groups: Value,
        ) -> Result<Value> {
            compiler_groups(json!({"kind":"compiler","mathlib":source.mathlib,
                "mathlib_version":source.mathlib_version,"capacity":capacity,"workers":1,"legacy":legacy,
                "previous":previous,"targets":targets,"groups":groups}))
        }
    }

    impl Planning for Value {
        // verus-boundary a65c11ff86523b4d2f29f56a6b08012d5dff0c13db26589eed03607c4ea7ddc4 Serialize the historical compiler envelope with inherited shards, empty lanes, finished true and resumed false.
        fn history(base: &Value, previous: Value) -> Value {
            let mut plan = base.clone();
            plan["kind"] = json!("compiler");
            plan["historical_index"] = json!(true);
            plan["lanes"] = json!([]);
            plan["inherited"] = previous;
            json!({"plan":plan,"finished":true,"resumed":false,"base":base})
        }

        // verus-boundary 02060eded7e533681b3de115bf1e2e67369cdf3cc47df7503aaa11057ec5a4ae Serialize the lean-module-shards-v1 plan with its computed publication address and exact assigned targets.
        fn assemble(
            source: &Source<Value>, targets: &Rows, capacity: &Value, shards: &Value,
            version: &Value, source_only: bool,
        ) -> Value {
            json!({"schema":"lean-module-shards-v1","kind":"compiler","source":source.source,
                "version":crate::publication_policy::compiler_version(&source.source,source.workspace.as_deref()),"mathlib":source.mathlib,
                "mathlib_version":source.mathlib_version,"capacity":capacity,"targets":targets,
                "shards":shards,"base_version":version,"source_only":source_only})
        }

        // verus-boundary eb42ce8cb527fab1c68e202f357e45226032c35530b4810b55e1ec93fba9d17a Write the confirmed rows to the plan and serialize the supplied status, sizes, legacy and base fields.
        fn pack(
            mut plan: Value, rows: Rows, finished: bool, resumed: bool,
            sizes: &Value, legacy: &Value, base: &Value,
        ) -> Value {
            plan["inherited"] = json!(rows);
            json!({"plan":plan,"finished":finished,"resumed":resumed,"sizes":sizes,
                "legacy":legacy,"base":base})
        }
    }

    // verus-boundary 27a64f504b91eb4e60b80e583f0f928f8cc839a2b67ef42fb85a81698b1bf445 Unpack the native serde request fields and connect the verified recovery function to the Release reader.
    fn decode(req: Request) -> Result<Value> {
        let Request { source, workspace, mathlib, mathlib_version, capacity, targets, base, legacy } = req;
        let origin = Source { source, workspace, mathlib, mathlib_version, capacity, base, legacy };
        super::recover(&origin, targets, &mut Published)
    }

    // verus-boundary f41d49a951015507eb1bc2ce831bcf31b3a427833118ab5f6226f30ddb53bb9a Decode the checkout request with serde_json and forward the typed layout result.
    pub(crate) fn layout(req: Value) -> Result<Value> {
        decode(serde_json::from_value(req)?)
    }

    // verus-boundary 902d4af27112baf0f305a877c4003beaeeda170d2c95f9e9de87a614bdbd3fb6 Connect file and JSON decoding to recovery and the verified worker result handler with the original layout streams.
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { decode(serde_json::from_slice(&fs::read(path)?)?) };
        ExitCode::from(crate::compiler_workers::finish(
            request(),
            |value| println!("{value}"),
            |err| eprintln!("compiler layout: {err}"),
        ))
    }

    #[cfg(test)]
    #[derive(Default)]
    struct Catalogs {
        inputs: Value,
        allocation: Value,
        requests: Vec<Value>,
        confirmations: Vec<Value>,
        lookups: Vec<Value>,
        confirmed: Rows,
        recovered: Rows,
        expansions: Vec<Value>,
        queries: Vec<Value>,
        measured: Rows,
        fail: Option<&'static str>,
    }

    #[cfg(test)]
    impl Receipts<Value> for Catalogs {
        fn confirm(&mut self, rows: &Rows) -> Result<Rows> {
            self.confirmations.push(json!(rows));
            if self.fail == Some("confirm") {
                return Err("confirm".into());
            }
            Ok(self.confirmed.clone())
        }

        fn recover(&mut self, lookup: &Value) -> Result<<Value as Layout>::Recovered> {
            self.lookups.push(lookup.clone());
            if self.fail == Some("recover") {
                return Err("recover".into());
            }
            Ok(self.recovered.clone().into_iter())
        }
    }

    #[test]
    fn receipts_confirm_only_unseen_matches_and_query_only_missing_groups() -> Result<()> {
        let mut plan = json!({"kind":"compiler","source":"v","targets":{"A":{}},"shards":{
            "a":{"members":["A"],"fingerprint":"1"},
            "b":{"members":["B"],"fingerprint":"2"},
            "c":{"members":["C"],"fingerprint":"3","assembly":"new"},
            "d":{"members":["D"],"fingerprint":"4"},
            "e":{"members":["E"],"fingerprint":"5"}
        }});
        let mut previous = plan["shards"].clone();
        previous["b"]["assembly"] = json!("legacy");
        previous["c"]["assembly"] = json!("old");
        previous["d"]["members"] = json!(["wrong"]);
        let mut have = Rows::from([("a".into(), json!({"unchanged":true}))]);
        let mut io = Catalogs {
            confirmed: Rows::from([("b".into(), previous["b"].clone())]),
            recovered: Rows::from([
                ("c".into(), previous["c"].clone()),
                ("d".into(), plan["shards"]["d"].clone()),
                ("e".into(), json!({"members":["E"],"fingerprint":"bad"})),
            ]),
            ..Default::default()
        };
        observe(&plan, &previous, &mut have, &mut io)?;
        assert_eq!(io.confirmations, [json!({"b":previous["b"],"e":previous["e"]})]);
        assert_eq!(json!(have), json!({"a":{"unchanged":true},"b":previous["b"],"d":plan["shards"]["d"]}));
        plan["shards"].as_object_mut().unwrap().remove("a");
        plan["shards"].as_object_mut().unwrap().remove("b");
        assert_eq!(io.lookups, [plan]);
        Ok(())
    }

    #[test]
    fn receipts_skip_recovery_for_complete_or_empty_plans() -> Result<()> {
        let plan = json!({"shards":{"group":{"members":["one"],"fingerprint":"x"}}});
        let prior = &plan["shards"];
        let mut io = Catalogs {
            confirmed: serde_json::from_value(prior.clone())?,
            fail: Some("recover"),
            ..Default::default()
        };
        let mut have = Rows::new();
        observe(&plan, prior, &mut have, &mut io)?;
        assert_eq!(json!(have), *prior);
        io.confirmed.clear();
        observe(&plan, prior, &mut have, &mut io)?;
        observe(&json!({"shards":{}}), &Value::Null, &mut have, &mut io)?;
        assert_eq!(json!(have), *prior);
        assert_eq!(io.confirmations, [prior.clone(), json!({}), json!({})]);
        assert!(io.lookups.is_empty());
        Ok(())
    }

    #[test]
    fn receipts_stop_at_first_error_and_preserve_prior_confirmations() -> Result<()> {
        let plan = json!({"shards":{"g":{"members":["a"]},"h":{"members":["b"]}}});
        let previous = &plan["shards"];
        let mut io = Catalogs {
            confirmed: Rows::from([("g".to_owned(), previous["g"].clone())]),
            fail: Some("confirm"),
            ..Default::default()
        };
        let mut have = Rows::new();
        let fail = |p: &Value, have: &mut Rows, io: &mut Catalogs| {
            observe(p, previous, have, io).unwrap_err().to_string()
        };
        assert_eq!(fail(&json!({"shards":[]}), &mut have, &mut io), "missing compiler shards");
        assert!(io.confirmations.is_empty());
        assert_eq!(fail(&plan, &mut have, &mut io), "confirm");
        assert!(io.lookups.is_empty() && have.is_empty());
        io.fail = Some("recover");
        assert_eq!(fail(&plan, &mut have, &mut io), "recover");
        assert_eq!(have, io.confirmed);
        assert_eq!(io.lookups, [json!({"shards":{"h":previous["h"]}})]);
        Ok(())
    }

    #[cfg(test)]
    impl Splits<Value> for Catalogs {
        fn expand(&mut self, plan: &mut Value, splits: Rows) -> Result<()> {
            self.expansions.push(json!(splits));
            if self.fail == Some("before") && self.expansions.len() == 1 {
                return Err("before".into());
            }
            if self.fail == Some("after") && self.expansions.len() == 2 {
                return Err("after".into());
            }
            expand(plan, splits)
        }

        fn load(&mut self, lookup: &Value) -> Result<Rows> {
            self.queries.push(lookup.clone());
            if self.fail == Some("load") {
                return Err("load".into());
            }
            Ok(self.measured.clone())
        }
    }

    #[cfg(test)]
    fn group_plan(count: usize) -> Value {
        let names = (0..count).map(|i| format!("G.N{i:03}")).collect::<Vec<_>>();
        let targets = names.iter().map(|name| (name.clone(), json!({"key":name,"shard":"G"})))
            .collect::<Rows>();
        json!({"schema":"lean-module-shards-v1","kind":"compiler","mathlib":"v","targets":targets,
            "shards":{"G":{"members":names},"H":{"members":[]}}})
    }

    #[test]
    fn cold_keeps_confirmed_finished_resumed_and_at_most_250_members() -> Result<()> {
        for (n, finished, resumed, confirmed) in [
            (0, false, false, false),
            (250, false, false, false),
            (251, true, false, false),
            (251, false, true, false),
            (251, false, false, true),
        ] {
            let mut plan = group_plan(n);
            let before = plan.clone();
            let mut known = Rows::new();
            if confirmed {
                known.insert("G".into(), json!("receipt"));
            }
            let prior = known.clone();
            let mut io = Catalogs::default();
            cold(&mut plan, finished, resumed, &Value::Null, &mut known, &mut io)?;
            assert_eq!(plan, before);
            assert_eq!(known, prior);
            assert!(io.expansions.is_empty() && io.queries.is_empty());
            assert!(io.confirmations.is_empty() && io.lookups.is_empty());
        }
        Ok(())
    }

    #[test]
    fn cold_replays_measured_children_before_looking_for_receipts() -> Result<()> {
        let mut plan = group_plan(251);
        let names = plan["shards"]["G"]["members"].as_array().unwrap().clone();
        let first = json!({"G":{"G":names[1..],"G.N000":names[..1]}});
        let second = json!({"G":{"G":names[2..],"G.N001":names[1..2]}});
        let mut io = Catalogs {
            measured: serde_json::from_value(second.clone())?,
            ..Default::default()
        };
        let mut known = Rows::from([("H".to_string(), json!({"keep":true}))]);
        cold(&mut plan, false, false, &Value::Null, &mut known, &mut io)?;
        assert_eq!(io.expansions, [first, second]);
        assert_eq!(io.queries.len(), 1);
        let queried = &io.queries[0]["shards"];
        assert_eq!(queried.as_object().unwrap().len(), 2);
        assert_eq!(queried["G"]["members"], json!(names[1..]));
        assert_eq!(queried["G.N000"]["members"], json!(names[..1]));
        assert_eq!(plan["shards"]["G"]["members"], json!(names[2..]));
        assert_eq!(plan["targets"]["G.N000"]["shard"], "G.N000");
        assert_eq!(plan["targets"]["G.N001"]["shard"], "G.N001");
        assert_eq!(plan["targets"]["G.N002"]["shard"], "G");
        assert_eq!(io.confirmations, [json!({})]);
        plan["shards"].as_object_mut().unwrap().remove("H");
        assert_eq!(io.lookups, [plan]);
        assert_eq!(json!(known), json!({"H":{"keep":true}}));
        Ok(())
    }

    #[test]
    fn cold_stops_at_each_split_failure_before_confirmation() {
        for (failure, expansions, reads) in [("before", 1, 0), ("load", 1, 1), ("after", 2, 1)] {
            let mut io = Catalogs { fail: Some(failure), ..Default::default() };
            let err = cold(&mut group_plan(251), false, false, &Value::Null, &mut Rows::new(), &mut io);
            assert_eq!(err.unwrap_err().to_string(), failure);
            assert_eq!(io.expansions.len(), expansions);
            assert_eq!(io.queries.len(), reads);
            assert!(io.confirmations.is_empty() && io.lookups.is_empty());
        }
    }

    #[test]
    fn cold_validates_members_even_if_no_split_is_allowed() {
        let fail = |p: Value, resumed| cold_splits(&p, false, resumed, &Rows::new()).unwrap_err().to_string();
        assert_eq!(fail(json!(null), false), "missing compiler shards");
        assert_eq!(fail(json!({"shards":{"g":{}}}), true), "missing compiler members");
        assert_eq!(fail(json!({"shards":{"g":{"members":vec!["g";251]}}}), false), "duplicate cold member");
        assert_eq!(add_children(&json!(false), &mut Names::new()).unwrap_err().to_string(), "invalid cold groups");
        assert_eq!(load_children(&mut json!({}), &mut Catalogs::default(), &Names::new()).unwrap_err().to_string(),
            "missing children");
    }

    #[cfg(test)]
    impl Planner<Value> for Catalogs {
        fn read(&mut self, source: &Source<Value>, targets: &Rows) -> Result<Value> {
            self.requests.push(json!([source.source, source.capacity, source.base, source.legacy, targets]));
            if self.fail == Some("read") {
                return Err("read".into());
            }
            Ok(self.inputs.clone())
        }

        fn allocate(
            &mut self, _: &Source<Value>, targets: &Rows, capacity: &Value, legacy: &Value,
            previous: &Value, groups: Value,
        ) -> Result<Value> {
            self.requests.push(json!([capacity, legacy, previous, groups, targets]));
            if self.fail == Some("allocate") {
                return Err("allocate".into());
            }
            Ok(self.allocation.clone())
        }
    }

    #[cfg(test)]
    fn origin() -> Source<Value> {
        Source {
            source: "test".into(), mathlib: "m".into(), mathlib_version: "v".into(),
            workspace: None, capacity: 99, base: json!("request"), legacy: json!("old"),
        }
    }

    #[test]
    fn layout_groups_select_finished_members_or_checkpoint_groups() -> Result<()> {
        let prior = json!({"a":{"members":["A"],"fingerprint":"x"},"b":{}});
        let checkpoint = json!({"groups":{"c":["C"]}});
        assert_eq!(groups(&prior, &checkpoint, true)?, json!({"a":["A"],"b":null}));
        assert_eq!(groups(&Value::Null, &checkpoint, false)?, checkpoint["groups"]);
        assert_eq!(groups(&prior, &Value::Null, false)?, Value::Null);
        assert_eq!(groups(&json!([]), &checkpoint, true).unwrap_err().to_string(), "invalid prior groups");
        Ok(())
    }

    #[test]
    fn layout_assign_keeps_prior_writes_and_reports_the_first_bad_member() -> Result<()> {
        let original = json!({"A":{"key":"raw","shard":"old"},"B":{}});
        for (allocation, err, wrote) in [
            (json!({}), "missing allocated groups", false),
            (json!({"shards":{"g":{}}}), "missing members", false),
            (json!({"shards":{"g":{"members":["A",null,"unknown","B"]}}}), "invalid member", true),
            (json!({"shards":{"g":{"members":["A","unknown",null,"B"]}}}), "unknown member", true),
        ] {
            let mut targets = serde_json::from_value(original.clone())?;
            assert_eq!(assign(&allocation, &mut targets).unwrap_err().to_string(), err);
            let mut expected = original.clone();
            if wrote {
                expected["A"]["shard"] = json!("g");
            }
            assert_eq!(json!(targets), expected);
        }
        let mut targets = serde_json::from_value(original)?;
        assign(&json!({"shards":{"g":{"members":["A","B"]},"h":{"members":["A"]}}}), &mut targets)?;
        assert_eq!(json!(targets), json!({"A":{"key":"raw","shard":"h"},"B":{"shard":"g"}}));
        Ok(())
    }

    #[test]
    fn layout_combined_reports_distinguish_absent_kind_from_null_and_reject_non_strings() {
        for (base, expected) in [
            (json!({"version":"old","combined_report_version":"new"}), "old"),
            (json!({"kind":null,"version":"old","combined_report_version":"new"}), "new"),
            (json!({"kind":"compiler","version":"old"}), "keep"),
            (json!({"kind":"compiler","combined_report_version":5}), "keep"),
            (json!({"version":null}), "keep"),
        ] {
            let mut plan = json!({"combined_report_version":"keep"});
            inherit_report(&mut plan, &base);
            assert_eq!(plan, json!({"combined_report_version":expected}));
        }
    }

    #[test]
    fn layout_partials_overlay_only_on_resume_and_check_the_planned_assembly() -> Result<()> {
        let prior = json!({"g":{"assembly":"old","members":["A"]},"h":{}});
        let checkpoint = json!({"partials":{"g":{"assembly":"new","members":["A"]},"i":false}});
        let merged = partials(&prior, &checkpoint, true)?;
        assert_eq!(merged, json!({"g":checkpoint["partials"]["g"],"h":{},"i":false}));
        assert_eq!(partials(&prior, &Value::Null, false)?, prior);
        assert_eq!(unmatched(&Value::Null, &prior).unwrap_err().to_string(), "missing shards");
        let plan = json!({"shards":{"g":merged["g"]}});
        assert!(unmatched(&plan, &prior)?);
        assert!(!unmatched(&plan, &merged)?);
        assert!(!unmatched(&json!({"shards":{"g":{"members":["A"]}}}), &prior)?);
        Ok(())
    }

    #[test]
    fn layout_history_returns_the_original_base_without_grouping_or_fetches() -> Result<()> {
        let base = json!({"version":"old","lanes":[["g"]],"shards":{"g":{"members":["A"]}}});
        let mut io = Catalogs {
            inputs: json!({"historical_index":true,"base":base,"layout":{},"finished":false}),
            fail: Some("allocate"),
            ..Default::default()
        };
        let out = super::recover(&origin(), Rows::new(), &mut io)?;
        assert_eq!(out, json!({"finished":true,"resumed":false,"base":base,"plan":{
            "version":"old","kind":"compiler","historical_index":true,"shards":base["shards"],
            "lanes":[],"inherited":base["shards"]}}));
        assert_eq!(io.requests, [json!(["test",99,"request","old",{}])]);
        assert!(io.confirmations.is_empty() && io.lookups.is_empty() && io.queries.is_empty());
        Ok(())
    }

    #[test]
    fn layout_resume_confirms_partials_after_replaying_the_same_plan() -> Result<()> {
        let row = json!({"members":["A"],"fingerprint":"x"});
        let previous = json!({"g":row});
        let partials = json!({"g":{"members":["A"],"fingerprint":"x","asset":"live"}});
        let base = json!({"version":"prior","shards":previous});
        let targets = json!({"A":{"key":"target"}});
        let groups = json!({"g":["A"]});
        let mut io = Catalogs {
            inputs: json!({"historical_index":1,"finished":"true","base":base,"capacity":72,
                "layout":{"partials":partials,"groups":groups},"legacy":"from-base"}),
            allocation: json!({"shards":previous,"sizes":{"A":8}}),
            confirmed: serde_json::from_value(partials.clone())?,
            fail: Some("recover"),
            ..Default::default()
        };
        let out = super::recover(&origin(), serde_json::from_value(targets.clone())?, &mut io)?;
        let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler","source":"test",
            "version":"lean-modules-test","mathlib":"m","mathlib_version":"v","capacity":72,
            "targets":{"A":{"key":"target","shard":"g"}},"shards":previous,
            "base_version":"prior","source_only":true,"combined_report_version":"prior"});
        assert_eq!(io.requests, [
            json!(["test",99,"request","old",targets]), json!([72,"from-base",previous,groups,targets]),
        ]);
        assert_eq!(io.queries, [plan.clone()]);
        assert_eq!(io.expansions, [json!({})]);
        assert_eq!(io.confirmations, [partials.clone()]);
        assert!(io.lookups.is_empty());
        plan["inherited"] = partials;
        assert_eq!(out, json!({"plan":plan,"finished":false,"resumed":true,"base":base,
            "legacy":"from-base","sizes":{"A":8}}));
        Ok(())
    }

    #[test]
    fn layout_unchanged_finished_and_fresh_runs_avoid_unneeded_split_lookups() -> Result<()> {
        for finished in [false, true] {
            let shards = json!({"g":{"members":["A"],"fingerprint":"x"}});
            let mut io = Catalogs {
                inputs: json!({"base":{"kind":"compiler","shards":shards},"finished":finished}),
                allocation: json!({"shards":shards}),
                confirmed: serde_json::from_value(shards.clone())?,
                fail: Some("load"),
                ..Default::default()
            };
            let out = super::recover(&origin(), serde_json::from_value(json!({"A":{}}))?, &mut io)?;
            assert_eq!(out["finished"], finished);
            assert_eq!(out["resumed"], false);
            assert_eq!(out["plan"]["source_only"], finished);
            assert_eq!(out["plan"]["inherited"], shards);
            assert_eq!(io.requests[1][3], if finished { json!({"g":["A"]}) } else { Value::Null });
            assert!(io.queries.is_empty() && io.expansions.is_empty() && io.lookups.is_empty());
        }
        Ok(())
    }

    #[test]
    fn layout_recovery_stops_in_input_allocation_split_and_partial_order() {
        for (fail, err, requests, queries, expansions) in [
            (Some("read"), "read", 1, 0, 0),
            (Some("allocate"), "allocate", 2, 0, 0),
            (Some("load"), "load", 2, 1, 0),
            (Some("before"), "before", 2, 1, 1),
            (None, "missing checkpoint partials", 2, 1, 1),
        ] {
            let mut io = Catalogs {
                inputs: json!({"base":null,"layout":false}),
                allocation: json!({"shards":{}}),
                fail,
                ..Default::default()
            };
            let error = super::recover(&origin(), Rows::new(), &mut io).unwrap_err();
            assert_eq!(error.to_string(), err);
            assert_eq!((io.requests.len(), io.queries.len(), io.expansions.len()),
                (requests, queries, expansions));
            if requests == 2 {
                assert_eq!(io.requests[1][2], json!({}));
            }
            assert!(io.confirmations.is_empty() && io.lookups.is_empty());
        }
    }
}
