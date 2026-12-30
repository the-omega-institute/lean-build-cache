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
use crate::staged_compiler::{ReleaseRow, matches_plan};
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
        mathlib: String,
        mathlib_version: String,
        capacity: u64,
        targets: Rows,
        #[serde(default)]
        base: Value,
        #[serde(default)]
        legacy: Value,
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

    pub(crate) fn layout(req: Value) -> Result<Value> {
        recover(serde_json::from_value(req)?)
    }

    fn recover(req: Request) -> Result<Value> {
        let Request {
            source,
            mathlib,
            mathlib_version,
            capacity,
            mut targets,
            base,
            legacy,
        } = req;
        let version = format!("lean-modules-{source}");
        let recovered = publication_inputs(
            json!({"kind":"compiler","source":source,"mathlib":mathlib,
            "mathlib_version":mathlib_version,"capacity":capacity,"targets":targets,"base":base,"legacy":legacy}),
        )?;
        let base = &recovered["base"];
        let previous = if base.is_null() {
            json!({})
        } else {
            base["shards"].clone()
        };
        let finished = recovered["finished"] == true;
        let checkpoint = &recovered["layout"];
        let resumed = !checkpoint.is_null();
        if recovered["historical_index"] == true {
            let mut plan = base.clone();
            plan["kind"] = json!("compiler");
            plan["historical_index"] = json!(true);
            plan["lanes"] = json!([]);
            plan["inherited"] = previous;
            return Ok(json!({"plan":plan,"finished":true,"resumed":false,"base":base}));
        }
        let groups = if finished {
            let mut groups = Rows::new();
            for (name, row) in previous.as_object().ok_or("invalid prior groups")? {
                groups.insert(name.clone(), row["members"].clone());
            }
            json!(groups)
        } else {
            checkpoint["groups"].clone()
        };
        let allocation = compiler_groups(
            json!({"kind":"compiler","mathlib":mathlib,"mathlib_version":mathlib_version,
            "capacity":recovered["capacity"],"workers":1,"legacy":recovered["legacy"],"previous":previous,
            "targets":targets,"groups":groups}),
        )?;
        for (name, row) in allocation["shards"]
            .as_object()
            .ok_or("missing allocated groups")?
        {
            for member in row["members"].as_array().ok_or("missing members")? {
                targets
                    .get_mut(member.as_str().ok_or("invalid member")?)
                    .ok_or("unknown member")?["shard"] = json!(name);
            }
        }
        let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler","source":source,"version":version,
            "mathlib":mathlib,"mathlib_version":mathlib_version,"capacity":recovered["capacity"],"targets":targets,
            "shards":allocation["shards"],"base_version":base["version"],"source_only":finished||resumed});
        let combined = if base.get("kind").is_none() {
            &base["version"]
        } else {
            &base["combined_report_version"]
        };
        if combined.is_string() {
            plan["combined_report_version"] = combined.clone();
        }
        let unmatched = plan["shards"]
            .as_object()
            .ok_or("missing shards")?
            .iter()
            .any(|(name, row)| !matches_plan(&previous[name], row, false));
        if measured(resumed, unmatched) {
            let splits = load_splits(&plan)?;
            expand(&mut plan, splits)?;
        }
        let mut prior = previous.clone();
        if resumed {
            for (name, row) in checkpoint["partials"]
                .as_object()
                .ok_or("missing checkpoint partials")?
            {
                prior[name] = row.clone();
            }
        }
        let mut existing = Rows::new();
        observe(&plan, &prior, &mut existing, &mut Published)?;
        cold(&mut plan, finished, resumed, &previous, &mut existing, &mut Published)?;
        plan["inherited"] = json!(existing);
        Ok(
            json!({"plan":plan,"finished":finished,"resumed":resumed,"sizes":allocation["sizes"],
            "legacy":recovered["legacy"],"base":base}),
        )
    }

    pub fn run(path: &OsStr) -> ExitCode {
        let outcome = fs::read(path)
            .map_err(Into::into)
            .and_then(|bytes| recover(serde_json::from_slice(&bytes)?));
        match outcome {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler layout: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    #[derive(Default)]
    struct Catalogs {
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
}
