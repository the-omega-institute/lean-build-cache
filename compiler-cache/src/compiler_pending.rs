//! Reconstruct the compiler coordinator's pending lanes for one source.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (planned && fresh && id@.len() == 64 && forall|i:int| 0 <= i < id@.len() ==>
        (48 <= (#[trigger] id@[i]) <= 57 || 97 <= id@[i] <= 102)),
))]
fn pending_key(id: &[u8], planned: bool, fresh: bool) -> bool {
    planned && fresh && crate::publication_policy::lowercase_hex(id, 64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (index < count && fresh && mapped)
))]
fn physical_lane(index: u64, count: u64, fresh: bool, mapped: bool) -> bool {
    index < count && fresh && mapped
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (fresh && (scheduled || received))
))]
fn covered_dependency(fresh: bool, scheduled: bool, received: bool) -> bool {
    fresh && (scheduled || received)
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (resume && !coherent && members > 0 && recovered == members)
))]
fn omit_unit(resume: bool, coherent: bool, members: usize, recovered: usize) -> bool {
    resume && !coherent && members > 0 && recovered == members
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (missing > 0)
))]
fn pending_lane(missing: usize) -> bool {
    missing > 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (count > 0 && count == distinct && units != shards)
))]
fn valid_scope(count: usize, distinct: usize, units: bool, shards: bool) -> bool {
    count > 0 && count == distinct && units != shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (groups > 0 && groups <= 256 && received == distinct)
))]
fn scope_request(groups: usize, received: usize, distinct: usize) -> bool {
    groups > 0 && groups <= 256 && received == distinct
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (lane < count && groups > 0 && groups == distinct)
))]
fn assigned_lane(lane: usize, count: usize, groups: usize, distinct: usize) -> bool {
    lane < count && groups > 0 && groups == distinct
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (count > 0 && count == distinct && last < lanes)
))]
fn assigned_batch(count: usize, distinct: usize, last: usize, lanes: usize) -> bool {
    count > 0 && count == distinct && last < lanes
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!coherent && valid_digest && installed)
))]
fn historical_worker(coherent: bool, valid_digest: bool, installed: bool) -> bool {
    !coherent && valid_digest && installed
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (requested > 0 && completed == requested)
))]
fn complete_batch(requested: usize, completed: usize) -> bool {
    requested > 0 && completed == requested
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (!complete && (!coherent || assembled))
))]
fn needs_assembly(complete: bool, coherent: bool, assembled: bool) -> bool {
    !complete && (!coherent || assembled)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (coherent && unique && assigned == completed + pending)
))]
fn worker_layout(
    coherent: bool,
    unique: bool,
    assigned: usize,
    completed: usize,
    pending: usize,
) -> bool {
    coherent && unique && completed <= assigned && assigned - completed == pending
}

pub(crate) mod runtime {
    use super::*;
    #[cfg(not(verus_keep_ghost))]
    use crate::compiler_receipts::runtime::{
        Selected, assembly_rows, bind_inventory, checked_results, complete_rows,
    };
    #[cfg(not(verus_keep_ghost))]
    use crate::module_promotion::runtime::{
        checked_compiler_plan, coherent_units, expand, load_splits, recover_rows, unit_entries,
        verify_checkout,
    };
    #[cfg(not(verus_keep_ghost))]
    use crate::staged_compiler::runtime::matches_plan;
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Map, Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    #[cfg(not(verus_keep_ghost))]
    use std::{ffi::OsString, io::Write, process::ExitCode};
    #[cfg(verus_keep_ghost)]
    use vstd::{
        assert_seqs_equal_internal, assert_sets_equal_internal, map::assert_maps_equal_internal,
    };

    #[cfg(not(verus_keep_ghost))]
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    #[cfg(not(verus_keep_ghost))]
    type Rows = Map<String, Value>;
    #[cfg(not(verus_keep_ghost))]
    type Splits = BTreeMap<String, Value>;
    type Owners<'a> = BTreeMap<&'a str, &'a str>;
    type Checked<V, T> = std::result::Result<T, <V as PendingValue>::Fault>;

    #[cfg(verus_keep_ghost)]
    verus! {
    type Name=Seq<char>;
    type Owned=Map<Name,Name>;
    type Items<'a,V>=Seq<(&'a String,&'a V)>;

    trait PendingValue: Sized {
        type Fault;
        type Rows;
        spec fn batch_json(completed:Seq<usize>)->Self;
        fn completed_lanes(completed:&Vec<usize>)->(r:Self) ensures r==Self::batch_json(completed@);
        spec fn boolean(&self)->Option<bool>;
        spec fn null(&self)->bool;
        spec fn matrix_decoded(bytes:Seq<u8>)->Checked<Self,Self>;
        spec fn partial_empty()->Self;
        spec fn request_data(modules:Self,targets:Map<Name,Self>)->Self;
        fn partial_index()->(p:Self) ensures p==Self::partial_empty();
        fn checkout_query(modules:&Self,targets:Self::Rows)->(q:Self) ensures q==Self::request_data(*modules,Self::table(&targets));
        fn uncovered<'a>(scope:&Needed<'a>,installed:&Vec<String>)->(r:Vec<&'a str>)
            ensures r.deep_view()==Self::sorted_units(scope.deep_view().difference(installed.deep_view().to_set())),
                r.deep_view().to_set()==scope.deep_view().difference(installed.deep_view().to_set()),r.deep_view().no_duplicates();
        fn except<'a>(keys:&Needed<'a>,deps:&Needed<'a>)->(r:Vec<&'a str>)
            ensures r.deep_view()==Self::sorted_units(keys.deep_view().difference(deps.deep_view())),
                r.deep_view().to_set()==keys.deep_view().difference(deps.deep_view()),r.deep_view().no_duplicates();
        fn decode_unique(bytes:&[u8])->(v:Checked<Self,Self>) ensures v==Self::matrix_decoded(bytes@);
        fn is_null_value(&self)->(b:bool) ensures b==self.null();
        fn as_mode(&self)->(r:Option<bool>) ensures r==self.boolean();
        fn requested_set(xs:&Vec<usize>)->(r:BTreeSet<usize>) ensures r@==xs@.to_set();
        fn last_lane(keys:&BTreeSet<usize>)->(r:Option<usize>) ensures match r{None=>keys@.len()==0,Some(n)=>keys@.contains(n) && forall|k:usize| #[trigger] keys@.contains(k)==> k<=n};
        spec fn worker_json(saved:usize)->Self;
        spec fn layout_json(lane:usize,assigned:Seq<Name>,pending:Seq<Name>,shards:Self,complete:Map<Name,Self>,splits:&BTreeMap<String,Self>)->Self;
        fn worker_result(saved:usize)->(r:Self) ensures r==Self::worker_json(saved);
        fn layout_result(lane:usize,assigned:&Vec<&String>,pending:&Vec<&String>,shards:&Self,complete:&Self::Rows,splits:&BTreeMap<String,Self>)->(r:Self) ensures r==Self::layout_json(lane,assigned.deep_view(),pending.deep_view(),*shards,Self::table(complete),splits);
        spec fn with_lane(&self,lane:usize,assigned:Seq<Name>)->Self;
        spec fn empty_list()->Self;
        fn set_lane(&mut self,lane:usize,assigned:&Vec<&String>)->(r:()) ensures *final(self)==old(self).with_lane(lane,assigned.deep_view());
        fn empty_order()->(r:Self) ensures r==Self::empty_list();

        fn remove_group(remaining:&mut Self::Rows,key:&String)->(r:()) ensures Self::table(final(remaining))==Self::table(old(remaining)).remove(key@);
        fn insert_group(remaining:&mut Self::Rows,key:&String,row:&Self)->(r:Option<Self>) ensures Self::table(final(remaining))==Self::table(old(remaining)).insert(key@,*row),
            r.is_some()==Self::table(old(remaining)).contains_key(key@);

        fn append_keys<'a>(dest:&mut Vec<&'a String>,rows:&'a Self::Rows)->(r:()) ensures final(dest).deep_view()==old(dest).deep_view()+Self::keys(rows).map_values(|s:&str|s@);
        fn missing_receipt(name:&str)->(r:Self::Fault) ensures r==Self::message("missing receipts for compiler shard "@+name@);

        fn select_row(selected:&mut Selected,key:&String,id:&str,digest:&str)->(r:()) ensures final(selected).deep_view()==old(selected).deep_view().insert(key@,(id@,digest@));
        fn owned_groups(groups:Vec<&str>)->(r:Vec<String>) ensures r.deep_view()==groups@.map_values(|x:&str|x@);
        spec fn resumed(pending:Self,original:Self)->Self;
        fn is_true(&self)->(r:bool) ensures r==self.equal_json(&Self::flag(true));
        fn resume_json(pending:Self,original:Self)->(r:Self) ensures r==Self::resumed(pending,original);

        fn edit<'a>(&'a mut self,key:&str)->(r:&'a mut Self) ensures *r==*old(self).at(key@),*final(self)==old(self).set_json(key@,*final(r));
        fn into_value(rows:Self::Rows)->(r:Self) ensures r==Self::from_table(Self::table(&rows));
        fn extend_rows(&mut self,items:Self::Rows)->(r:Option<()>) ensures match old(self).as_rows(){
            None=>r.is_none() && *final(self)==*old(self),
            Some(rows)=>r.is_some() && *final(self)==Self::from_table(Self::table(rows).union_prefer_right(Self::table(&items))),
        };
        spec fn from_table(table:Map<Name,Self>)->Self;
        fn scoped_mut(&mut self)->(r:Option<&mut Self::Rows>) ensures match r {
            Some(table)=>old(self).at("shards"@).as_rows().is_some()
                && *table==*old(self).at("shards"@).as_rows().unwrap()
                && *final(self)==old(self).set_json("shards"@,Self::from_table(Self::table(final(table)))),
            None=>old(self).at("shards"@).as_rows().is_none()
                && *final(self)==old(self).set_json("shards"@,*old(self).at("shards"@)),
        };
        spec fn set_json(&self,name:Name,value:Self)->Self;
        spec fn flag(value:bool)->Self;
        fn source_only(&mut self,flag:bool)->(r:()) ensures *final(self)==old(self).set_json("source_only"@,Self::flag(flag));
        fn replace_shards(&mut self,value:Self)->(r:Self) ensures r==*old(self).at("shards"@),*final(self)==old(self).set_json("shards"@,value);

        fn copy_json(&self)->(r:Self) ensures r==*self;
        // Contract of the existing staged_compiler::matches_plan dependency.
        spec fn fits(&self,shard:&Self,report:bool)->bool {
            self.at("members"@).equal_json(shard.at("members"@))
            && self.at("fingerprint"@).equal_json(shard.at("fingerprint"@))
            && (shard.item("assembly"@).is_none() || self.at("assembly"@).equal_json(shard.at("assembly"@)))
            && (!report || (shard.at("key"@).as_name().is_some() && self.at("key"@).equal_json(shard.at("key"@))))
        }
        fn matches(&self,shard:&Self,report:bool)->(r:bool) ensures r==self.fits(shard,report);

        fn count_mut<'a,'b>(pending:&'b mut Counts<'a>,child:&str)->(r:Option<&'b mut usize>) ensures match r {Some(n)=>old(pending).deep_view().contains_key(child@) && *n==old(pending).deep_view()[child@] && final(pending).deep_view()==old(pending).deep_view().insert(child@,*final(n)),None=>!old(pending).deep_view().contains_key(child@)};
        fn downstream<'a,'b>(reverse:&'b Reverse<'a>,key:&str)->(r:&'b [&'a str]) ensures r.deep_view()==children(reverse.deep_view(),key@);
        fn dequeue<'a>(queue:&mut Ready<'a>)->(r:Option<&'a str>) ensures match r {Some(k)=>Self::queued(old(queue)).len()>0 && k@==Self::queued(old(queue))[0] && Self::queued(final(queue))==Self::queued(old(queue)).drop_first(), None=>Self::queued(old(queue)).len()==0};
        fn processed(forwarded:&Forwarded<'_>)->(r:usize) ensures r==forwarded.deep_view().len();
        spec fn with_edges(&self,parents:Set<Name>)->Self;
        spec fn successors(&self)->Option<Seq<Name>>;
        spec fn appended(&self,key:Name)->Self;
        fn parents_of<'a,'b>(seen:&'b Forwarded<'a>,dep:&str)->(r:Option<&'b Needed<'a>>) ensures match r {Some(s)=>seen.deep_view().contains_key(dep@) && s.deep_view()==seen.deep_view()[dep@],None=>!seen.deep_view().contains_key(dep@)};
        fn extend_parents<'a>(parents:&mut Needed<'a>,more:&Needed<'a>)->(r:()) ensures final(parents).deep_view()==old(parents).deep_view().union(more.deep_view());
        fn forward<'a>(seen:&mut Forwarded<'a>,key:&'a str,parents:Needed<'a>)->(r:()) ensures final(seen).deep_view()==old(seen).deep_view().insert(key@,parents.deep_view());
        fn reset_edges(&self,parents:&Needed<'_>)->(r:Self) ensures r==self.with_edges(parents.deep_view()),r.successors()==Some(Seq::empty());
        fn parent_mut<'a>(kept:&'a mut Self::Rows,key:&str)->(r:Option<&'a mut Self>) ensures match r {Some(v)=>Self::table(old(kept)).contains_key(key@) && *v==Self::table(old(kept))[key@]
                   && Self::table(final(kept))==Self::table(old(kept)).insert(key@,*final(v)),None=>!Self::table(old(kept)).contains_key(key@)};
        fn append_next(&mut self,key:&str)->(r:Option<()>) ensures match r {Some(())=>old(self).successors().is_some() && *final(self)==old(self).appended(key@)
                     && final(self).successors()==Some(old(self).successors().unwrap().push(key@)), None=>old(self).successors().is_none()};
        fn self_parent<'a>(key:&'a str)->(r:Needed<'a>) ensures r.deep_view()==Set::<Name>::empty().insert(key@);
        spec fn queued(queue:&Ready<'_>)->Seq<Name>;
        fn connect<'a>(rev:&mut Reverse<'a>,dep:&'a str,key:&'a str)->(r:()) ensures final(rev).deep_view()==connected(old(rev).deep_view(),dep@,key@);
        fn degree<'a>(degrees:&mut Counts<'a>,key:&'a str,count:usize)->(r:()) ensures final(degrees).deep_view()==old(degrees).deep_view().insert(key@,count);
        fn empty_queue<'a>()->(r:Ready<'a>) ensures Self::queued(&r)==Seq::<Name>::empty();
        fn enqueue<'a>(queue:&mut Ready<'a>,key:&'a str)->(r:()) ensures Self::queued(final(queue))==Self::queued(old(queue)).push(key@);
        spec fn message(msg:Name)->Self::Fault;
        spec fn as_rows(&self)->Option<&Self::Rows>;
        spec fn as_name(&self)->Option<&str>;
        spec fn as_list(&self)->Option<&[Self]>;
        spec fn at(&self,key:Name)->&Self;
        fn error(s:&'static str)->(r:Self::Fault) ensures r==Self::message(s@);
        fn object(&self)->(r:Option<&Self::Rows>) ensures r==self.as_rows();
        fn string(&self)->(r:Option<&str>) ensures r==self.as_name();
        fn list(&self)->(r:Option<&[Self]>) ensures r==self.as_list();
        fn field<'a>(&'a self,key:&str)->(r:&'a Self) ensures r==self.at(key@);
        fn assign<'a>(owners:&mut Owners<'a>,name:&'a str,key:&'a str)->(r:Option<&'a str>)
            ensures final(owners).deep_view()==old(owners).deep_view().insert(name@,key@),
                (r is Some)==old(owners).deep_view().contains_key(name@);
        spec fn table(rows:&Self::Rows)->Map<Name,Self>;
        spec fn item(&self,key:Name)->Option<&Self>;
        spec fn equal_json(&self,other:&Self)->bool;
        spec fn string_value(value:Name)->Self;
        fn new_map() -> (r: Self::Rows)
            ensures Self::table(&r)==Map::<Name,Self>::empty();
        fn lookup<'a>(&'a self,key:&str) -> (r: Option<&'a Self>)
            ensures r==self.item(key@);
        fn same(&self,other:&Self) -> (r: bool)
            ensures r==self.equal_json(other);
        fn archive_key(version:&str,asset:&str) -> (r: String)
            ensures r@==version@ + "/"@ + asset@;
        fn address(key:&String) -> (r: Self)
            ensures r==Self::string_value(key@);
        fn put(rows:&mut Self::Rows,key:String,value:Self) -> (r: ())
            ensures Self::table(final(rows))==Self::table(old(rows)).insert(key@,value);
        fn or_insert(rows:&mut Self::Rows,key:&String,row:&Self) -> (r: ())
            ensures Self::table(final(rows))==if Self::table(old(rows)).contains_key(key@){Self::table(old(rows))}else{Self::table(old(rows)).insert(key@,*row)};

        fn row<'a>(rows:&'a Self::Rows,name:&str) -> (r: Option<&'a Self>)
            ensures match r {Some(v)=>Self::table(rows).contains_key(name@) && *v==Self::table(rows)[name@],None=>!Self::table(rows).contains_key(name@)};
        fn visit<'a>(set:&mut Needed<'a>,name:&'a str) -> (r: bool)
            ensures final(set).deep_view()==old(set).deep_view().insert(name@), r==!old(set).deep_view().contains(name@);
        spec fn split_at(splits:&BTreeMap<String,Self>,name:Name)->Option<&Self>;
        spec fn keys(rows:&Self::Rows)->Seq<&str>;
        fn owner<'a>(owners:&Owners<'a>,name:&str) -> (r: Option<&'a str>)
            ensures match r {Some(k)=>owners.deep_view().contains_key(name@) && k@==owners.deep_view()[name@],None=>!owners.deep_view().contains_key(name@)};
        fn has(rows:&Self::Rows,key:&str) -> (r: bool)
            ensures r==Self::table(rows).contains_key(key@);
        fn split<'a>(splits:&'a BTreeMap<String,Self>,key:&str) -> (r: Option<&'a Self>)
            ensures r==Self::split_at(splits,key@);
        fn key_names(rows:&Self::Rows) -> (r: Vec<&str>)
            ensures r@==Self::keys(rows);
        spec fn decimal_key(i:u64)->Name;
        spec fn ordered_set(needed:Set<Name>)->Self;
        spec fn encoded(lanes:Seq<usize>,units:Set<Name>,lane_units:Map<Name,Self>)->Self;
        fn decimal(i:u64) -> (r: String)
            ensures r@==Self::decimal_key(i);
        fn unit_list(needed:&Needed<'_>) -> (r: Self)
            ensures r==Self::ordered_set(needed.deep_view());
        fn merge<'a>(units:&mut Needed<'a>,needed:Needed<'a>) -> (r: ())
            ensures final(units).deep_view()==old(units).deep_view().union(needed.deep_view());
        fn pending_json(lanes:Vec<usize>,units:Needed<'_>,lane_units:Self::Rows) -> (r: Self)
            ensures r==Self::encoded(lanes@,units.deep_view(),Self::table(&lane_units));
        spec fn unsigned(&self)->Option<u64>;
        fn number(&self) -> (r: Option<u64>)
            ensures r==self.unsigned();
        fn length(rows:&Self::Rows) -> (r: usize)
            ensures r==Self::table(rows).len();
        fn includes(keys:&Needed<'_>,name:&str) -> (r: bool)
            ensures r==keys.deep_view().contains(name@);
        spec fn sorted_units(keys:Set<Name>)->Seq<Name>;
        spec fn unseen(it:&UnitIter<'_>)->Seq<Name>;
        fn unit_iter<'a>(keys:&'a Needed<'a>) -> (r: UnitIter<'a>)
            ensures Self::unseen(&r)==Self::sorted_units(keys.deep_view()), Self::unseen(&r).to_set()==keys.deep_view();
        fn next_unit<'a>(it:&mut UnitIter<'a>) -> (r: Option<&'a str>)
            ensures match r {Some(key)=>Self::unseen(old(it)).len()>0 && Self::unseen(old(it))[0]==key@ && Self::unseen(final(it))==Self::unseen(old(it)).drop_first(),None=>Self::unseen(old(it)).len()==0};
        fn indexed<'a>(rows:&'a Self::Rows,key:&str) -> (r: &'a Self)
            requires Self::table(rows).contains_key(key@), ensures *r==Self::table(rows)[key@];
        spec fn by_index(&self,i:usize)->&Self;
        spec fn too_large()->Self::Fault;
        spec fn scope_output(rows:Seq<Seq<Name>>)->Self;
        fn element(&self,i:usize) -> (r: &Self)
            ensures r==self.by_index(i);
        fn to_index(n:u64) -> (r: Checked<Self,usize>)
            ensures r==if n<=usize::MAX {Ok(n as usize)} else {Err(Self::too_large())};
        fn receipt_set<'a>(xs:&Vec<&'a str>) -> (r: Needed<'a>)
            ensures r.deep_view()==labels(xs@).to_set(), r.len()==r.deep_view().len();
        fn intersect<'a>(needed:&Needed<'a>,received:&Needed<'a>) -> (r: Vec<&'a str>)
            ensures r.deep_view()==Self::sorted_units(needed.deep_view().intersect(received.deep_view())),
                r.deep_view().to_set()==needed.deep_view().intersect(received.deep_view()), r.deep_view().no_duplicates();
        fn scopes(rows:Vec<Vec<&str>>) -> (r: Self)
            ensures r==Self::scope_output(rows.deep_view());

        fn insert_key(keys:&mut BTreeSet<String>,key:String) -> (r: ())
            ensures final(keys).deep_view()==old(keys).deep_view().insert(key@);
        fn distinct_count(keys:&BTreeSet<String>) -> (r: usize)
            ensures r==keys.deep_view().len();
    }
    spec fn inherited_hit<V:PendingValue>(prior:Map<Name,V>,key:Name,shard:&V)->bool {
        prior.contains_key(key) && prior[key].fits(shard,false)
    }
    spec fn hit<V:PendingValue>(all:Map<Name,V>,prior:Map<Name,V>,key:Name)->bool {
        all.contains_key(key) && inherited_hit(prior,key,&all[key])
    }
    spec fn unmatched<V:PendingValue>(all:Map<Name,V>,prior:Map<Name,V>)->Map<Name,V> {
        Map::new(all.dom().filter(|k:Name| !hit(all,prior,k)),|k:Name|all[k])
    }
    spec fn hits<V:PendingValue>(all:Map<Name,V>,prior:Map<Name,V>,into:Map<Name,V>)->Map<Name,V> {
        Map::new(into.dom().union(all.dom().filter(|k:Name| hit(all,prior,k))),
            |k:Name|if hit(all,prior,k) {prior[k]} else {into[k]})
    }

    trait Entries<'a>:PendingValue+'a {
        fn retain_lookup(&mut self,inherited:&Self::Rows,complete:&mut Self::Rows)->(r:Option<usize>) ensures match old(self).as_rows() {
            None=>r.is_none(),
            Some(all)=> r.is_some() &&
                r.unwrap()==unmatched(Self::table(all),Self::table(inherited)).len() &&
                *final(self)==Self::from_table(unmatched(Self::table(all),Self::table(inherited))) &&
                Self::table(final(complete))==hits(Self::table(all),Self::table(inherited),Self::table(old(complete))),
        };
        type Iter;
        spec fn ordered(rows:&'a Self::Rows)->Items<'a,Self>;
        spec fn remaining(it:&Self::Iter)->Items<'a,Self>;
        fn entries(rows:&'a Self::Rows)->(r:Self::Iter)
            ensures Self::remaining(&r)==Self::ordered(rows),
                item_keys(Self::ordered(rows)).no_duplicates(),
                item_keys(Self::ordered(rows)).to_set()==Self::table(rows).dom();
        fn next(it:&mut Self::Iter)->(r:Option<(&'a String,&'a Self)>)
            ensures match r {
                None=>Self::remaining(old(it)).len()==0,
                Some(pair)=>Self::remaining(old(it)).len()>0 && Self::remaining(old(it))[0]==pair &&
                    Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
            };
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait PendingValue: Sized {
        type Fault;
        type Rows;
        fn error(s: &'static str) -> Self::Fault;
        fn completed_lanes(completed: &Vec<usize>) -> Self;
        fn as_mode(&self) -> Option<bool>;
        fn is_null_value(&self) -> bool;
        fn decode_unique(bytes: &[u8]) -> Checked<Self, Self>;
        fn partial_index() -> Self;
        fn checkout_query(modules: &Self, targets: Self::Rows) -> Self;
        fn uncovered<'a>(scope: &Needed<'a>, installed: &Vec<String>) -> Vec<&'a str>;
        fn except<'a>(keys: &Needed<'a>, deps: &Needed<'a>) -> Vec<&'a str>;
        fn requested_set(xs: &Vec<usize>) -> BTreeSet<usize>;
        fn last_lane(keys: &BTreeSet<usize>) -> Option<usize>;
        fn worker_result(saved: usize) -> Self;
        fn layout_result(
            lane: usize,
            assigned: &Vec<&String>,
            pending: &Vec<&String>,
            shards: &Self,
            complete: &Self::Rows,
            splits: &BTreeMap<String, Self>,
        ) -> Self;
        fn set_lane(&mut self, lane: usize, assigned: &Vec<&String>) -> ();
        fn empty_order() -> Self;
        fn remove_group(remaining: &mut Self::Rows, key: &String) -> ();
        fn insert_group(remaining: &mut Self::Rows, key: &String, row: &Self) -> Option<Self>;
        fn append_keys<'a>(dest: &mut Vec<&'a String>, rows: &'a Self::Rows) -> ();
        fn missing_receipt(name: &str) -> Self::Fault;
        fn select_row(selected: &mut Selected, key: &String, id: &str, digest: &str) -> ();
        fn owned_groups(groups: Vec<&str>) -> Vec<String>;
        fn is_true(&self) -> bool;
        fn resume_json(pending: Self, original: Self) -> Self;
        fn edit<'a>(&'a mut self, key: &str) -> &'a mut Self;
        fn into_value(rows: Self::Rows) -> Self;
        fn extend_rows(&mut self, items: Self::Rows) -> Option<()>;
        fn scoped_mut(&mut self) -> Option<&mut Self::Rows>;
        fn source_only(&mut self, flag: bool) -> ();
        fn replace_shards(&mut self, value: Self) -> Self;
        fn copy_json(&self) -> Self;
        fn matches(&self, shard: &Self, report: bool) -> bool;
        fn count_mut<'a, 'b>(pending: &'b mut Counts<'a>, child: &str) -> Option<&'b mut usize>;
        fn downstream<'a, 'b>(reverse: &'b Reverse<'a>, key: &str) -> &'b [&'a str];
        fn dequeue<'a>(queue: &mut Ready<'a>) -> Option<&'a str>;
        fn processed(forwarded: &Forwarded<'_>) -> usize;
        fn parents_of<'a, 'b>(seen: &'b Forwarded<'a>, dep: &str) -> Option<&'b Needed<'a>>;
        fn extend_parents<'a>(parents: &mut Needed<'a>, more: &Needed<'a>) -> ();
        fn forward<'a>(seen: &mut Forwarded<'a>, key: &'a str, parents: Needed<'a>) -> ();
        fn reset_edges(&self, parents: &Needed<'_>) -> Self;
        fn parent_mut<'a>(kept: &'a mut Self::Rows, key: &str) -> Option<&'a mut Self>;
        fn append_next(&mut self, key: &str) -> Option<()>;
        fn self_parent<'a>(key: &'a str) -> Needed<'a>;
        fn connect<'a>(rev: &mut Reverse<'a>, dep: &'a str, key: &'a str) -> ();
        fn degree<'a>(degrees: &mut Counts<'a>, key: &'a str, count: usize) -> ();
        fn empty_queue<'a>() -> Ready<'a>;
        fn enqueue<'a>(queue: &mut Ready<'a>, key: &'a str) -> ();
        fn object(&self) -> Option<&Self::Rows>;
        fn string(&self) -> Option<&str>;
        fn list(&self) -> Option<&[Self]>;
        fn field<'a>(&'a self, key: &str) -> &'a Self;
        fn assign<'a>(owners: &mut Owners<'a>, name: &'a str, key: &'a str) -> Option<&'a str>;
        fn new_map() -> Self::Rows;
        fn lookup<'a>(&'a self, key: &str) -> Option<&'a Self>;
        fn same(&self, other: &Self) -> bool;
        fn archive_key(version: &str, asset: &str) -> String;
        fn address(key: &String) -> Self;
        fn put(rows: &mut Self::Rows, key: String, value: Self) -> ();
        fn or_insert(rows: &mut Self::Rows, key: &String, row: &Self) -> ();
        fn row<'a>(rows: &'a Self::Rows, name: &str) -> Option<&'a Self>;
        fn visit<'a>(set: &mut Needed<'a>, name: &'a str) -> bool;
        fn owner<'a>(owners: &Owners<'a>, name: &str) -> Option<&'a str>;
        fn has(rows: &Self::Rows, key: &str) -> bool;
        fn split<'a>(splits: &'a BTreeMap<String, Self>, key: &str) -> Option<&'a Self>;
        fn key_names(rows: &Self::Rows) -> Vec<&str>;
        fn decimal(i: u64) -> String;
        fn unit_list(needed: &Needed<'_>) -> Self;
        fn merge<'a>(units: &mut Needed<'a>, needed: Needed<'a>) -> ();
        fn pending_json(lanes: Vec<usize>, units: Needed<'_>, lane_units: Self::Rows) -> Self;
        fn number(&self) -> Option<u64>;
        fn length(rows: &Self::Rows) -> usize;
        fn includes(keys: &Needed<'_>, name: &str) -> bool;
        fn unit_iter<'a>(keys: &'a Needed<'a>) -> UnitIter<'a>;
        fn next_unit<'a>(it: &mut UnitIter<'a>) -> Option<&'a str>;
        fn indexed<'a>(rows: &'a Self::Rows, key: &str) -> &'a Self;
        fn element(&self, i: usize) -> &Self;
        fn to_index(n: u64) -> Checked<Self, usize>;
        fn receipt_set<'a>(xs: &Vec<&'a str>) -> Needed<'a>;
        fn intersect<'a>(needed: &Needed<'a>, received: &Needed<'a>) -> Vec<&'a str>;
        fn scopes(rows: Vec<Vec<&str>>) -> Self;
        fn insert_key(keys: &mut BTreeSet<String>, key: String) -> ();
        fn distinct_count(keys: &BTreeSet<String>) -> usize;
    }

    #[cfg(not(verus_keep_ghost))]
    trait Entries<'a>: PendingValue + 'a {
        fn retain_lookup(
            &mut self,
            inherited: &Self::Rows,
            complete: &mut Self::Rows,
        ) -> Option<usize>;
        type Iter;
        fn entries(rows: &'a Self::Rows) -> Self::Iter;
        fn next(it: &mut Self::Iter) -> Option<(&'a String, &'a Self)>;
    }

    #[cfg(not(verus_keep_ghost))]
    impl PendingValue for Value {
        // verus-boundary 47db52fff6e1421ce934ccd017b677680a3b7849c048df3f27aa45ba5546e270 Serialize the empty compiler partial index in its original four-field wire shape.
        fn partial_index() -> Self {
            json!({"schema":"lean-module-shards-v1","kind":"compiler","targets":{},"shards":{}})
        }
        // verus-boundary f43d118759adba33743fb6899eca1bffff254355ed099193cc3932708bbd4043 Serialize the provided module and target maps without selecting or changing their contents.
        fn checkout_query(modules: &Self, targets: Self::Rows) -> Self {
            json!({"modules":modules,"targets":targets})
        }
        // verus-boundary 37c6bc151187e123d0124a74660897999ed15ee924bfebb637033ee7ed225053 Collect the standard library set difference from the owned string list, in ascending key order.
        fn uncovered<'a>(scope: &Needed<'a>, installed: &Vec<String>) -> Vec<&'a str> {
            let prior = installed.iter().map(String::as_str).collect::<BTreeSet<_>>();
            scope.iter().copied().filter(|name| !prior.contains(name)).collect()
        }
        // verus-boundary d10b135c787f760919bcfa83a2cc864c3867029b08695c58aa3d706ac49b372f Collect the standard library BTreeSet difference in ascending key order.
        fn except<'a>(keys: &Needed<'a>, deps: &Needed<'a>) -> Vec<&'a str> {
            keys.difference(deps).copied().collect()
        }
        // verus-boundary 4d4faf5704a1fd058f8c97158d5cf4e1339c2c236d335048e456ba9f3e40ef47 Bind the existing duplicate-rejecting generation JSON decoder to the observed wire bytes.
        fn decode_unique(bytes: &[u8]) -> Result<Self> {
            crate::sparse_manifest::runtime::decode(bytes)
        }
        // verus-boundary 72e35d514239a88aeb6c6d6b1478385857e3ccf3302f5a82c1f747ad77089c8d Observe the explicit serde_json null variant, independently of field presence.
        fn is_null_value(&self) -> bool {
            self.is_null()
        }
        type Fault = Box<dyn std::error::Error>;
        type Rows = Rows;
        // verus-boundary 9544c8663ae7478329af2dfe2cababc45a61eb318481ed0353d8db4ed12813f8 Serialize the supplied lane sequence in its original order under the lanes field.
        fn completed_lanes(completed: &Vec<usize>) -> Self {
            json!({"lanes":completed})
        }
        // verus-boundary 179b782fc99da7c21d3e1dce68592c31936c9cd77d09c7232977c243a936da06 Read serde_json's native boolean variant without coercion.
        fn as_mode(&self) -> Option<bool> {
            self.as_bool()
        }
        // verus-boundary 694f3d94a7550eaee4433aeb81813418d7341bc1284664fbb1a51102fe431fd3 Collect the supplied usize values into the original ordered std BTreeSet.
        fn requested_set(xs: &Vec<usize>) -> BTreeSet<usize> {
            xs.iter().copied().collect()
        }
        // verus-boundary cab5c297cb9021a52cc7442db074fe0384c9a1af1e49614f701ca3be2147ec5b Observe the largest element of the ordered BTreeSet, if any.
        fn last_lane(keys: &BTreeSet<usize>) -> Option<usize> {
            keys.last().copied()
        }
        // verus-boundary 9d3c0d8a25efa19ec64618d8cd251dff7eff520af4dc2656e602e92ec1e86925 Encode the worker response with zero compiled modules and the supplied physical shard count.
        fn worker_result(saved: usize) -> Self {
            json!({"compiled_modules":0,"saved_shards":saved})
        }
        // verus-boundary 3004b985c52b54ff829483d19675ed2dc9709881ffe9e8b9612af2feaf6c09b3 Encode the six supplied layout fields with serde_json in the original wire format.
        fn layout_result(
            lane: usize,
            assigned: &Vec<&String>,
            pending: &Vec<&String>,
            shards: &Self,
            complete: &Self::Rows,
            splits: &BTreeMap<String, Self>,
        ) -> Self {
            json!({"lane":lane,"assigned":assigned,"pending":pending,"shards":shards,"complete":complete,"splits":splits})
        }
        // verus-boundary 9105bbc675242f3aa38720cac756ddd5a976092ac3804225375b53f7db0c4b68 Serialize the assigned string references into the existing lane array at the validated lane index.
        fn set_lane(&mut self, lane: usize, assigned: &Vec<&String>) -> () {
            self["lanes"][lane] = json!(assigned);
        }
        // verus-boundary 6ce2b6bbf556a63840928e2838def61809c40f5c4a5b886e5136dfa1f1df2b45 Construct the original empty serde_json array for restore_inputs.
        fn empty_order() -> Self {
            json!([])
        }
        // verus-boundary 6ed6aeeb57531a59b356c42185cb88600e0c239618905a72e7f643019cbad16c Remove the given key from the mutable serde_json map, leaving other entries in place.
        fn remove_group(remaining: &mut Self::Rows, key: &String) -> () {
            remaining.remove(key);
        }
        // verus-boundary 249d7c8535ea74023f3f23d0c0d50c378ba7ce29f2864ff994262969d3fbacb0 Insert a cloned serde_json entry and expose the native previous value, if any. The caller checks for collision.
        fn insert_group(remaining: &mut Self::Rows, key: &String, row: &Self) -> Option<Self> {
            remaining.insert(key.clone(), row.clone())
        }
        // verus-boundary 734a8206cca38a8acc4fd33047d6b4edc2d1ea8663ca63d4f315edfe223a461d Append borrowed serde_json keys in the native map iteration order, including zero keys for an empty object.
        fn append_keys<'a>(dest: &mut Vec<&'a String>, rows: &'a Self::Rows) -> () {
            dest.extend(rows.keys());
        }
        // verus-boundary 502a976d5adde611f35b01903ca3823879be6db46fff32bdef8df9b29b7007bb Format the original missing receipt diagnostic with its caller-supplied shard name.
        fn missing_receipt(name: &str) -> Self::Fault {
            format!("missing receipts for compiler shard {name}").into()
        }
        // verus-boundary 5ec218be46cecd224f02ed9e754f92e213cd840c6443d97a841f4bc70a1a47e1 Copy the supplied borrowed cache ID and digest into the original native BTreeMap under the supplied receipt key.
        fn select_row(selected: &mut Selected, key: &String, id: &str, digest: &str) -> () {
            selected.insert(key.clone(), (id.to_owned(), digest.to_owned()));
        }
        // verus-boundary 918a738f7119bcc890fd89449c3d1efeaca3a017da68ea68a944aa1e0ba19b92 Own the selected serde_json group names in iteration order so the plan may be mutated.
        fn owned_groups(groups: Vec<&str>) -> Vec<String> {
            groups.into_iter().map(str::to_owned).collect()
        }
        // verus-boundary 62f77848c95d4a44bf2fd70f88fe1ead0dc1478f11b71800f4912d245b344981 Observe the original serde_json equality to Boolean true, without coercing a string or number.
        fn is_true(&self) -> bool {
            *self == true
        }
        // verus-boundary ad7a8bb06cd42e12e5d69e16fd8b6f375d1a779d26b6433239b37f9a6f00e12e Encode the original pending and resume_plan fields with serde_json, preserving each supplied value.
        fn resume_json(pending: Self, original: Self) -> Self {
            json!({"pending":pending,"resume_plan":original})
        }
        // verus-boundary f5eff50dfc90eb51da3b8ff8fe323a7f647cd42be16475b1f2df7407751ba75d Use serde_json mutable string indexing on the original object and insert null for an absent key.
        fn edit<'a>(&'a mut self, key: &str) -> &'a mut Self {
            &mut self[key]
        }
        // verus-boundary 9af78d4e6702c4125e5057a9530e9dc8d2381140f990ca728256d9ed694f6251 Move the supplied native map into a serde_json object without copying entries.
        fn into_value(rows: Self::Rows) -> Self {
            Value::Object(rows)
        }
        // verus-boundary 1f90875d3f118d6143ce7c3a7fbd93512026dfacc720b7284cf683335c3e948f Extend a native serde_json map with supplied entries, replacing overlapping keys, and preserve the optional object observation.
        fn extend_rows(&mut self, items: Self::Rows) -> Option<()> {
            self.as_object_mut().map(|table| table.extend(items))
        }
        // verus-boundary b9227ed08b4f675270649af6abcc8fce159939630e80a0cf00c9099d7142fdfe Borrow the indexed serde_json shards object, exposing the null field inserted by mutable indexing on a missing key.
        fn scoped_mut(&mut self) -> Option<&mut Self::Rows> {
            self["shards"].as_object_mut()
        }
        // verus-boundary ae504d9aff41f8a1299083a90503d85972c75bcc9294228a56967df3ecd7d8a3 Set the original serde_json source_only field to the caller-supplied Boolean.
        fn source_only(&mut self, flag: bool) -> () {
            self["source_only"] = json!(flag);
        }
        // verus-boundary 3d826e26ce5acf7cc2dcd7443c220738746942907e1860ce7c54d0d1d9d289f9 Exchange the caller-supplied shard value with the previous serde_json field by move.
        fn replace_shards(&mut self, value: Self) -> Self {
            std::mem::replace(&mut self["shards"], value)
        }
        // verus-boundary a9e29afb1f886813f62c86d380361c4a3425332ba2ba39c9463077c0dbfa8cd1 Clone the original serde_json value without changing its contents.
        fn copy_json(&self) -> Self {
            self.clone()
        }
        // verus-boundary efdad667ccdb5d378a813072a51c2f543c9526eac6edba74eabeb1d90b858fb2 Forward the supplied arguments to staged_compiler::matches_plan. Its field observations and equality contract are checked separately at that module boundary.
        fn matches(&self, shard: &Self, report: bool) -> bool {
            matches_plan(self, shard, report)
        }
        // verus-boundary 59fa951ee2013b40ab13f703a5c28082a8a4d5c19a5ae12fb878c2b3f8075f28 Borrow the dependent count for one existing native map entry, exposing absence.
        fn count_mut<'a, 'b>(pending: &'b mut Counts<'a>, child: &str) -> Option<&'b mut usize> {
            pending.get_mut(child)
        }
        // verus-boundary b244b4589c9e094fa18be0acca9c45e17bc2ab09d4da67df87de304e3c47281a Expose the borrowed successor slice of a native map entry or an empty slice for absence.
        fn downstream<'a, 'b>(reverse: &'b Reverse<'a>, key: &str) -> &'b [&'a str] {
            reverse.get(key).map(Vec::as_slice).unwrap_or_default()
        }
        // verus-boundary b394532afc1aacccd0978a55e9bf15908f087642eff8ba6ae3246b03938d9708 Observe and remove the front of the original native VecDeque.
        fn dequeue<'a>(queue: &mut Ready<'a>) -> Option<&'a str> {
            queue.pop_front()
        }
        // verus-boundary ed171ba7824b87fdf827ab89a08f4dc15e26b13ebd8a8485d98db8e9a096a62e Read the number of native map keys visited by the traversal.
        fn processed(forwarded: &Forwarded<'_>) -> usize {
            forwarded.len()
        }
        // verus-boundary 628f4e9b58ce62ee582067e9585144c95240b1cbf2f8a3d571e78b60156e5040 Borrow the previously forwarded parent set for the supplied key from the native map.
        fn parents_of<'a, 'b>(seen: &'b Forwarded<'a>, dep: &str) -> Option<&'b Needed<'a>> {
            seen.get(dep)
        }
        // verus-boundary a8822cb8d90d72c2dd10dc6a0d73d8382b48d1db1b8656f48892483ecf96f3f3 Copy borrowed keys into the original ordered parent set.
        fn extend_parents<'a>(parents: &mut Needed<'a>, more: &Needed<'a>) -> () {
            parents.extend(more.iter().copied());
        }
        // verus-boundary 17f69f2d17796f46c03ed959bd37f7507f85d9d638eaa2a90c041f34326ba8a5 Insert the supplied parent set at the supplied borrowed key in the native BTreeMap.
        fn forward<'a>(seen: &mut Forwarded<'a>, key: &'a str, parents: Needed<'a>) -> () {
            seen.insert(key, parents);
        }
        // verus-boundary 1f084ffb396bff41270da31e0f0ea5aa2400df696f6c7f9e779897a646c29d0b Serialize the ordered parents and an empty JSON successor array into the original cloned unit.
        fn reset_edges(&self, parents: &Needed<'_>) -> Self {
            let mut row = self.clone();
            row["deps"] = json!(parents);
            row["next"] = json!([]);
            row
        }
        // verus-boundary 777900e36937687a13c780cdc76d5b6656ea620ac4bcfbae0de676fc1ea19d20 Borrow the previous JSON row by key from the retained serde map.
        fn parent_mut<'a>(kept: &'a mut Self::Rows, key: &str) -> Option<&'a mut Self> {
            kept.get_mut(key)
        }
        // verus-boundary 1cef244fbf864f225adc93eed5addedb4a99795d9e15440dd36b33dd25ae107e Append one string to the native next array when present, exposing serde's array observation.
        fn append_next(&mut self, key: &str) -> Option<()> {
            self["next"]
                .as_array_mut()
                .map(|next| next.push(json!(key)))
        }
        // verus-boundary f1bc0fb4d706918fa5a8940bbd50129385bb38fac74245df43be4880319cd300 Construct the native singleton ordered set of one borrowed key.
        fn self_parent<'a>(key: &'a str) -> Needed<'a> {
            Needed::from([key])
        }
        // verus-boundary 7864f447a23efd77aab92122b02075efa94bf694bfcc5b7b61476e238dc9e516 Append a borrowed successor to the std map entry, creating the initial vector on the first use.
        fn connect<'a>(rev: &mut Reverse<'a>, dep: &'a str, key: &'a str) -> () {
            rev.entry(dep).or_default().push(key);
        }
        // verus-boundary be6632471e6c5a6a6a4bc28bc60b128944073d238fdc8704c6593cf8bb700dbb Associate the borrowed unit key with its dependency count in the native BTreeMap.
        fn degree<'a>(degrees: &mut Counts<'a>, key: &'a str, count: usize) -> () {
            degrees.insert(key, count);
        }
        // verus-boundary 1d1402de8c5b98950bd0732d617a0c13aa3c9f4a94f83c7b286c80802004bdd9 Construct the original empty std VecDeque.
        fn empty_queue<'a>() -> Ready<'a> {
            Ready::new()
        }
        // verus-boundary 1c23f117889969b8bb9cf067fef3bf9a545a0f7bd8316741f7331188435f1f5b Append a borrowed name to the back of the native VecDeque.
        fn enqueue<'a>(queue: &mut Ready<'a>, key: &'a str) -> () {
            queue.push_back(key);
        }
        // verus-boundary dfda9fa252e06dafd03178a56ad73123f7e60efbb28c895ce9e039caaa993e3a Box the original static diagnostic via the standard error conversion.
        fn error(s: &'static str) -> Self::Fault {
            s.into()
        }
        // verus-boundary 5f1af0a095063a3d7470691bf66b8a4bb7447d70b2b113d69fa9c453908357e3 Observe the optional borrowed serde_json object.
        fn object(&self) -> Option<&Self::Rows> {
            self.as_object()
        }
        // verus-boundary 5dfbbfc86e57d1566e500706a70516686a9be8c8cc6391468554f8edfe251f7b Observe the optional borrowed serde_json string.
        fn string(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary ce70ca97b46eb639dbd33a22b57f42b9da99b1e64733597348be4c035dbb5d62 Borrow the original serde_json array as a slice, preserving element order.
        fn list(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary 3fda317d82ca64cc3f51543a1659a0a958101109a76228b56d96f22318253150 Use serde_json string indexing, returning JSON null for a missing field.
        fn field<'a>(&'a self, key: &str) -> &'a Self {
            &self[key]
        }
        // verus-boundary eaa1fc26e403fa75e8668a7c3e57dd41cd9ad8b36e08618e6e9dc34579d394f3 Insert borrowed member and owner strings and return the previous std BTreeMap entry, if any.
        fn assign<'a>(owners: &mut Owners<'a>, name: &'a str, key: &'a str) -> Option<&'a str> {
            owners.insert(name, key)
        }
        // verus-boundary 23b9ae091451bf024def30aa3392e29d5844dd0c3506c61f2ea74e637ed8616e Construct the empty serde_json object map.
        fn new_map() -> Self::Rows {
            Rows::new()
        }
        // verus-boundary 9d8408f5632942a05efd489bc805c256f52da9ccc8cd83fdd4f9d4f94a32f835 Use serde_json get to distinguish a missing field from a present null.
        fn lookup<'a>(&'a self, key: &str) -> Option<&'a Self> {
            self.get(key)
        }
        // verus-boundary b8b9ef36ef01af937018873cdf15bbe7dfc1789968db8e592b8946fe1834412f Observe serde_json Value equality without a coercion.
        fn same(&self, other: &Self) -> bool {
            self == other
        }
        // verus-boundary b6650112f98bfef843aed512876b0766198e0aba24c40643c78f5730cdb2dd62 Format the recovered archive address with the original slash separator using std formatting.
        fn archive_key(version: &str, asset: &str) -> String {
            format!("{version}/{asset}")
        }
        // verus-boundary 5a0e202667d9442ef9c9a965fd8db19776438580158bb7306aa846c902d31128 Serialize a checked archive address as a serde_json string.
        fn address(key: &String) -> Self {
            json!(key)
        }
        // verus-boundary 5c119d0c6793121e5dc4600cc03ab07fd646154907295c1ab91409f91bc425dc Insert a supplied owned String key and value into the serde_json object without an extra allocation.
        fn put(rows: &mut Self::Rows, key: String, value: Self) -> () {
            rows.insert(key, value);
        }
        // verus-boundary 672e4065dab1c8b8008cf4ffc42aeeb1b840fe632dec52c22d922560a2742ab3 Use serde_json entry.or_insert_with to retain the first archive row under each address.
        fn or_insert(rows: &mut Self::Rows, key: &String, row: &Self) -> () {
            rows.entry(key.clone()).or_insert_with(|| row.clone());
        }
        // verus-boundary edd933875c3c0996616ff1c123e54582f1bddca4823a18ea31c48fc96c62bb58 Observe the optional borrowed serde_json row at a key.
        fn row<'a>(rows: &'a Self::Rows, name: &str) -> Option<&'a Self> {
            rows.get(name)
        }
        // verus-boundary ed113c23b84859e919541313e3e1822bf3abb4ec5b360c1fb4bfd02606da3462 Insert a borrowed str in std BTreeSet and return freshness. The pinned vstd does not derive the required borrowed str ordering laws.
        fn visit<'a>(set: &mut Needed<'a>, name: &'a str) -> bool {
            set.insert(name)
        }
        // verus-boundary c10f1104aec9bb27c81aecc62bbdc2cf5c0f6997ae856edd5ea9dc393c246365 Look up a borrowed str in the std BTreeMap and copy its optional borrowed value.
        fn owner<'a>(owners: &Owners<'a>, name: &str) -> Option<&'a str> {
            owners.get(name).copied()
        }
        // verus-boundary 9718808c9091826b67b9736353f23e69c4163bb2c40f5dfdeb863f3478856725 Observe serde_json object key presence, including a present null.
        fn has(rows: &Self::Rows, key: &str) -> bool {
            rows.contains_key(key)
        }
        // verus-boundary 22b8576e9bc1c4a4d2f26fc32b525d6650f165c089e79da2067f11a956adfad4 Borrow the std BTreeMap split entry selected by the supplied string.
        fn split<'a>(splits: &'a BTreeMap<String, Self>, key: &str) -> Option<&'a Self> {
            splits.get(key)
        }
        // verus-boundary 1a4e148ffd23a8f7d09600a715a94acf82e62180d6fb5289acc8d76436ff0d2d Collect borrowed serde_json keys in the existing map iteration order.
        fn key_names(rows: &Self::Rows) -> Vec<&str> {
            rows.keys().map(String::as_str).collect()
        }
        // verus-boundary 75c67d089271418d6c1e457bb768dcbcb2ead041466718db2c78d4c65dfbee0d Format the original u64 lane identifier with std decimal formatting.
        fn decimal(i: u64) -> String {
            i.to_string()
        }
        // verus-boundary e6e12a82f3db2a124619011a747ce821c5be63524c0fe6ad2a6144ae46be0baa Serialize the sorted borrowed BTreeSet via serde_json without changing its iteration order.
        fn unit_list(needed: &Needed<'_>) -> Self {
            json!(needed)
        }
        // verus-boundary 7722cfe3dc42bc2361f7afc9bbb740b2d43eb005af53e3e7b589c8dbbef7f11d Extend the ordered std set with the supplied unit set using its native deduplication.
        fn merge<'a>(units: &mut Needed<'a>, needed: Needed<'a>) -> () {
            units.extend(needed);
        }
        // verus-boundary b8ebb237570edbd6d1fcd36c64df96d1f0aa5262d18b4fef6318ce0a6a89d398 Serialize the three already computed collections into the original serde_json envelope.
        fn pending_json(lanes: Vec<usize>, units: Needed<'_>, lane_units: Self::Rows) -> Self {
            json!({"lanes":lanes,"units":units,"lane_units":lane_units})
        }
        // verus-boundary b8cbc06b3991f584466556d63d98ee588a2607fe04c254d77584c3ecea7dbd50 Read an unsigned serde_json number, preserving absence for floats and non-numbers.
        fn number(&self) -> Option<u64> {
            self.as_u64()
        }
        // verus-boundary 8c79b3e6db6dbe96c772a6412f0e0125c8689a9e83646cb642b2946aa6b3711a Observe the original serde_json object cardinality.
        fn length(rows: &Self::Rows) -> usize {
            rows.len()
        }
        // verus-boundary ccf0381f8b5d025afffe4094326909e86935548a3f9b26c8eb896d0a6048e49a Test borrowed string membership in std BTreeSet.
        fn includes(keys: &Needed<'_>, name: &str) -> bool {
            keys.contains(name)
        }
        // verus-boundary 3b3dfefc9c5616eff4a5d426b755bd5815f2ecc708f077a7fda4a3d97921a87f Borrow the std BTreeSet iterator in sorted key order over its exact member set.
        fn unit_iter<'a>(keys: &'a Needed<'a>) -> UnitIter<'a> {
            keys.iter()
        }
        // verus-boundary 48a7058ddc93fb111422d3605407efcd56880d964a4cdf308e125b12b2fe057d Observe one borrowed str from the std set iterator or its exhaustion.
        fn next_unit<'a>(it: &mut UnitIter<'a>) -> Option<&'a str> {
            it.next().copied()
        }
        // verus-boundary d041a4acc9863f9a4f8550483445bd8ac1cbef7c777d699f5db4efaa42b8f76e Index one serde_json row at a key whose presence the caller proves.
        fn indexed<'a>(rows: &'a Self::Rows, key: &str) -> &'a Self {
            &rows[key]
        }
        // verus-boundary a9656dd8ba667c563e49988c584636be426f44ac4c1725312b6df6423af6d051 Observe serde_json numeric indexing, including its null value for an out-of-range index.
        fn element(&self, i: usize) -> &Self {
            &self[i]
        }
        // verus-boundary 947ad89ee2611e2713a40bdbe11522d4ab85a4d3c4cba661d8793471acafd47c Invoke std usize::try_from on a supplied u64 and propagate the original integer conversion error.
        fn to_index(n: u64) -> Checked<Self, usize> {
            Ok(usize::try_from(n)?)
        }
        // verus-boundary ef261e06eed754ff14fae4c23c22a154bfac0a112e46dfc3b0e1a604f5aedc1c Collect the supplied borrowed strings into a std BTreeSet with its content-based deduplication.
        fn receipt_set<'a>(xs: &Vec<&'a str>) -> Needed<'a> {
            xs.iter().copied().collect()
        }
        // verus-boundary c5d1657612542f3ee486a4434fc54fb90a629b77a3d1a59cb7d449b85a2d37d0 Collect the sorted std BTreeSet intersection of two supplied sets, preserving borrowed strings.
        fn intersect<'a>(needed: &Needed<'a>, received: &Needed<'a>) -> Vec<&'a str> {
            needed.intersection(received).copied().collect()
        }
        // verus-boundary b751b4725bbb730716fec2d3b525d136795451d03d83bfb5c39992c6f371d384 Serialize the already selected scope vectors in input order with serde_json.
        fn scopes(rows: Vec<Vec<&str>>) -> Self {
            json!(rows)
        }
        // verus-boundary c946bf00099a9ef85f4badddac1555777dcc7fadc023e36ce2310b198092acb3 Insert the supplied owned string into std BTreeSet by content.
        fn insert_key(keys: &mut BTreeSet<String>, key: String) -> () {
            keys.insert(key);
        }
        // verus-boundary 92430e5e65767ca6ed2f057365e4adafd394a699c57e658a3b00c522fa1e2d9b Observe the std BTreeSet cardinality of distinct owned strings.
        fn distinct_count(keys: &BTreeSet<String>) -> usize {
            keys.len()
        }
    }

    #[cfg(not(verus_keep_ghost))]
    impl<'a> Entries<'a> for Value {
        type Iter = serde_json::map::Iter<'a>;
        // verus-boundary c97d7deba9371ef5d0c220affc976e04017d880db94bb702cd07b84d9137439c Use serde_json Map::retain with the verified retain_pending callback, assuming a single visit per distinct key, then expose the native map length.
        fn retain_lookup(
            &mut self,
            inherited: &Self::Rows,
            complete: &mut Self::Rows,
        ) -> Option<usize> {
            self.as_object_mut().map(|remaining| {
                remaining.retain(|name, shard| retain_pending(name, shard, inherited, complete));
                remaining.len()
            })
        }
        // verus-boundary 9fa1b3ee5605fc65558fa3ddd2558697fc5d4e346dce8178867d0b6d38ce36af Borrow the installed serde_json map iterator in its native key order.
        fn entries(rows: &'a Self::Rows) -> Self::Iter {
            rows.iter()
        }
        // verus-boundary 8d5788e22699561922fb22d496a37f2c411302eea222ced75f6e9332b162feaf Observe one pair and consume the head of the borrowed serde_json iterator.
        fn next(it: &mut Self::Iter) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==match v.as_rows(){Some(r)=>Ok(r),None=>Err(V::message("expected compiler map"@))},
    ))]
    fn rows<V: PendingValue>(v: &V) -> Checked<V, &V::Rows> {
        match v.object() {
            Some(r) => Ok(r),
            None => Err(V::error("expected compiler map")),
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==match v.as_name(){Some(r)=>Ok(r),None=>Err(V::message("expected compiler name"@))},
    ))]
    fn text<V: PendingValue>(v: &V) -> Checked<V, &str> {
        match v.string() {
            Some(r) => Ok(r),
            None => Err(V::error("expected compiler name")),
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn listed<V:PendingValue>(values:Seq<V>,prefix:Seq<&str>)->Result<Seq<&str>,V::Fault>
        decreases values.len()
    {
        if values.len()==0 {Ok(prefix)}
        else {match values[0].as_name() {
            None=>Err(V::message("expected compiler name"@)),
            Some(n)=>listed(values.drop_first(),prefix.push(n)),
        }}
    }

    spec fn parsed<V:PendingValue>(v:&V)->Result<Seq<&str>,V::Fault> {
        match v.as_list() {
            None=>Err(V::message("expected compiler list"@)),
            Some(l)=>listed(l@,Seq::empty()),
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        parsed(v)==match out {Ok(items)=>Ok(items@),Err(e)=>Err(e)},
    ))]
    fn names<V: PendingValue>(v: &V) -> Checked<V, Vec<&str>> {
        let Some(values) = v.list() else {
            return Err(V::error("expected compiler list"));
        };
        let mut result = Vec::with_capacity(values.len());
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(values@.skip(0)==values@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=values.len(), listed(values@.skip(i as int),result@)==parsed(v),
            decreases values.len()-i,
        ))]
        while i < values.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(values@.skip(i as int)[0]==values@[i as int]);
                assert(values@.skip(i as int).drop_first()==values@.skip(i+1));
            }
            result.push(text(&values[i])?);
            i += 1;
        }
        Ok(result)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn applied_rows<V:PendingValue>(items:Items<V>,scope:Option<&V>,result:Map<Name,V>)->Map<Name,V>
        decreases items.len()
    {
        if items.len()==0 { result }
        else {
            let (key,row)=items[0];
            let take=match scope {None=>true,Some(shards)=>row.fits(shards.at(key@),false)};
            applied_rows(items.drop_first(),scope,if take {result.insert(key@,*row)} else {result})
        }
    }
    }

    // serde_json::Map::retain passes each original entry once. Only a matching
    // inherited receipt removes that shard from the subsequent lookup.
    #[cfg_attr(verus_keep_ghost,verus_spec(keep => ensures
        keep==!inherited_hit(V::table(inherited),name@,shard),
        V::table(final(complete))==if keep {V::table(old(complete))} else {
            V::table(old(complete)).insert(name@,V::table(inherited)[name@])},
    ))]
    fn retain_pending<V: PendingValue>(
        name: &String,
        shard: &V,
        inherited: &V::Rows,
        complete: &mut V::Rows,
    ) -> bool {
        if let Some(row) = V::row(inherited, name.as_str()) {
            if row.matches(shard, false) {
                V::put(complete, name.clone(), row.copy_json());
                return false;
            }
        }
        true
    }

    // Ready assembly rows overwrite the original scope. Readback rows must
    // additionally match the exact shard used for that lookup.
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        V::table(final(result))==applied_rows(V::ordered(items),scope,V::table(old(result))),
    ))]
    fn apply_rows<'a, V: Entries<'a>>(items: &'a V::Rows, scope: Option<&V>, result: &mut V::Rows) {
        let mut it = V::entries(items);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant applied_rows(V::remaining(&it),scope,V::table(result))==
                applied_rows(V::ordered(items),scope,V::table(old(result))),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((key, row)) = V::next(&mut it) else {
                return;
            };
            if let Some(shards) = scope {
                if !row.matches(shards.field(key.as_str()), false) {
                    continue;
                }
            }
            V::put(result, key.clone(), row.copy_json());
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Selected=BTreeMap<String,(String,String)>;
    enum Observation<V:PendingValue> {
        Overlay(bool),
        Plan(Seq<u8>,Checked<V,(String,V)>),
        Timeout(Option<Vec<u8>>),
        Raw(Seq<u8>,Checked<V,V>),
        MatrixFile(Seq<u8>,Checked<V,V>),
        Projection(V,Checked<V,V>),
        Base(Name,Checked<V,V>),
        Checked(V,Seq<u8>,Checked<V,V>),
        Assignment(Seq<u8>,Checked<V,Vec<usize>>),
        Metadata(Name,Checked<V,(bool,bool)>),
        Manifest(Name,Checked<V,V>),
        Stamp(Name,Checked<V,String>),
        Worker(Name,Seq<Seq<u8>>,Checked<V,bool>),
        Absolute(Seq<u8>,Checked<V,Seq<u8>>),
        Exists(Seq<u8>,Checked<V,bool>),
        Scratch(Seq<u8>,Name,Checked<V,Seq<u8>>),
        Write(Seq<u8>,V,Checked<V,()>),
        Link(Seq<u8>,Seq<u8>,Checked<V,()>),
        Inventory(V,Checked<V,V>),
        Select(V,V,Seq<V>,V,Seq<V>,Checked<V,Selected>),
        Receipts(V,Selected,V,Seq<V>,Checked<V,V>),
        Verify(Name,Checked<V,()>),
        Assembly(V,Selected,bool,Checked<V,V>),
        Load(V,Checked<V,BTreeMap<String,V>>),
        Expand(V,BTreeMap<String,V>,V,Checked<V,()>),
        Read(V,Checked<V,V>),
    }

    trait Recovery<V:PendingValue> {
        spec fn log(&self)->Seq<Observation<V>>;
        fn assemble(&mut self,plan:&V,units:&Selected,partial:bool)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Assembly(*plan,*units,partial,r));
        fn load(&mut self,plan:&V)->(r:Checked<V,BTreeMap<String,V>>)
            ensures final(self).log()==old(self).log().push(Observation::Load(*plan,r));
        fn expand(&mut self,plan:&mut V,splits:&BTreeMap<String,V>)->(r:Checked<V,()>)
            ensures final(self).log()==old(self).log().push(Observation::Expand(*old(plan),*splits,*final(plan),r));
        fn read(&mut self,plan:&V)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Read(*plan,r));
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Recovery<V: PendingValue> {
        fn assemble(&mut self, plan: &V, units: &Selected, partial: bool) -> Checked<V, V>;
        fn load(&mut self, plan: &V) -> Checked<V, BTreeMap<String, V>>;
        fn expand(&mut self, plan: &mut V, splits: &BTreeMap<String, V>) -> Checked<V, ()>;
        fn read(&mut self, plan: &V) -> Checked<V, V>;
    }

    #[cfg(not(verus_keep_ghost))]
    struct Published;

    #[cfg(not(verus_keep_ghost))]
    impl Recovery<Value> for Published {
        // verus-boundary cffb4ea3695457b6b1a07a2951be84a5d5ef4afc0de2e2cb7fa3ed3ed551270e Forward the exact plan, selection and partial flag to compiler_receipts::assembly_rows. Recovery observes its success or error.
        fn assemble(&mut self, plan: &Value, units: &Selected, partial: bool) -> Result<Value> {
            assembly_rows(plan, units, partial)
        }
        // verus-boundary 5b2ae9051d75b6d2288215a86bb659bcb57a49ad3a0e0fe32b6bfde127517d5c Forward the requested plan to module_promotion::load_splits and expose the original lookup result.
        fn load(&mut self, plan: &Value) -> Result<Splits> {
            load_splits(plan)
        }
        // verus-boundary 326a41b6a656d349b2490cf7b6698dc1309cfa5823765de32266ca773544c0d3 Pass the original plan and a clone of the returned split map to module_promotion::expand, exposing plan mutations even on failure.
        fn expand(&mut self, plan: &mut Value, splits: &Splits) -> Result<()> {
            expand(plan, splits.clone())
        }
        // verus-boundary 9e0991ea47c0a84a28f9e0e6e08f872183c7cdefb4ddbe16816b8c0a008e1f1c Forward the already scoped plan to module_promotion::recover_rows and expose its native result.
        fn read(&mut self, plan: &Value) -> Result<Value> {
            recover_rows(plan)
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    // Follow only the responses obtained from the original dependencies.
    // In particular, a load failure leaves the temporary shard scope in place.
    spec fn expansion<V:PendingValue>(p:&V,original:Option<V>,splits:BTreeMap<String,V>,log:Seq<Observation<V>>,i:int,
            end:&V,out:Checked<V,BTreeMap<String,V>>)->bool {
        let full=match original {None=>*p,Some(v)=>p.set_json("shards"@,v)};
        &&& log.len()==i+1
        &&& match log[i] {
            Observation::Expand(before,s,after,r)=>before==full && s==splits && after==*end &&
                out==match r {Ok(())=>Ok(splits),Err(e)=>Err(e)},
            _=>false,
        }
    }

    spec fn split_request<V:PendingValue>(p:&V,original:Option<V>,log:Seq<Observation<V>>,i:int,
            end:&V,out:Checked<V,BTreeMap<String,V>>)->bool {
        match p.at("shards"@).as_rows() {
            None=>log.len()==i && *p==*end && out==Err(V::message("expected compiler map"@)),
            Some(ready)=>if V::table(ready).len()==0 {
                i<log.len() && match log[i] {
                    Observation::Expand(_,s,_,_)=>s@.len()==0 && expansion(p,original,s,log,i,end,out),
                    _=>false,
                }
            } else {
                i<log.len() && match log[i] {
                    Observation::Load(query,r)=>query==*p && match r {
                        Err(e)=>log.len()==i+1 && *end==*p && out==Err(e),
                        Ok(s)=>expansion(p,original,s,log,i+1,end,out),
                    },
                    _=>false,
                }
            }
        }
    }

    spec fn split_phase<V:PendingValue>(before:&V,selected:Option<&Selected>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
            end:&V,out:Checked<V,BTreeMap<String,V>>)->bool {
        let p=before.set_json("source_only"@,V::flag(true));
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& match selected {
            None=>split_request(&p,None,log,i,end,out),
            Some(u)=>i<log.len() && match log[i] {
                Observation::Assembly(query,units,partial,r)=>query==p && units==*u && partial && match r {
                    Err(e)=>log.len()==i+1 && *end==p && out==Err(e),
                    Ok(ready)=>split_request(&p.set_json("shards"@,ready),Some(*p.at("shards"@)),log,i+1,end,out),
                },
                _=>false,
            },
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        split_phase(old(plan),selected,old(io).log(),final(io).log(),final(plan),out),
    ))]
    fn expand_ready<V: PendingValue, R: Recovery<V>>(
        plan: &mut V,
        selected: Option<&Selected>,
        io: &mut R,
    ) -> Checked<V, BTreeMap<String, V>> {
        plan.source_only(true);
        let original = if let Some(units) = selected {
            let ready = io.assemble(plan, units, true)?;
            Some(plan.replace_shards(ready))
        } else {
            None
        };
        let splits = if V::length(rows(plan.field("shards"))?) == 0 {
            BTreeMap::new()
        } else {
            io.load(plan)?
        };
        if let Some(original) = original {
            plan.replace_shards(original);
        }
        io.expand(plan, &splits)?;
        Ok(splits)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Completion<V> = Checked<V,Map<Name,V>>;

    spec fn read_scope<V:for<'a> Entries<'a>>(plan:&V,ready:&V,log:Seq<Observation<V>>,i:int,
        end:&V,out:Completion<V>)->bool {
        let prior=plan.at("inherited"@).as_rows();
        let all=ready.as_rows();
        if prior.is_none() {
            log.len()==i && *end==*plan && out==Err(V::message("expected compiler map"@))
        } else if all.is_none() {
            log.len()==i && *end==*plan && out==Err(V::message("missing compiler shards"@))
        } else {
            let prior=V::table(prior.unwrap());
            let all=V::table(all.unwrap());
            let done=hits(all,prior,Map::empty());
            let pending=unmatched(all,prior);
            if pending.len()==0 {
                log.len()==i && *end==*plan && out==Ok(done)
            } else {
                let query=plan.set_json("shards"@,V::from_table(pending));
                log.len()==i+1 && match log[i] {
                    Observation::Read(q,r)=>q==query && match r {
                        Err(e)=>*end==q && out==Err(e),
                        Ok(recovered)=>match recovered.as_rows() {
                            None=>*end==q && out==Err(V::message("expected compiler map"@)),
                            Some(items)=>*end==q.set_json("shards"@,*plan.at("shards"@)) &&
                                out==Ok(applied_rows(V::ordered(items),Some(q.at("shards"@)),done)),
                        },
                    },
                    _=>false,
                }
            }
        }
    }

    spec fn completion<V:PendingValue>(r:Checked<V,V::Rows>)->Completion<V> {
        match r {Err(e)=>Err(e),Ok(table)=>Ok(V::table(&table))}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        final(io).log()==old(io).log() || final(io).log()==old(io).log().push(final(io).log().last()),
        read_scope(old(plan),&ready,final(io).log(),old(io).log().len() as int,final(plan),completion::<V>(out)),
    ))]
    fn read_missing<V: for<'a> Entries<'a>, R: Recovery<V>>(
        plan: &mut V,
        ready: V,
        io: &mut R,
    ) -> Checked<V, V::Rows> {
        let mut ready = ready;
        let mut complete = V::new_map();
        let inherited = rows(plan.field("inherited"))?;
        let Some(remaining) = ready.retain_lookup(inherited, &mut complete) else {
            return Err(V::error("missing compiler shards"));
        };
        if remaining != 0 {
            let all = plan.replace_shards(ready);
            let recovered = io.read(plan)?;
            apply_rows(rows(&recovered)?, Some(plan.field("shards")), &mut complete);
            plan.replace_shards(all);
        }
        Ok(complete)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn overlay<V:for<'a> Entries<'a>>(p:&V,ready:&V,log:Seq<Observation<V>>,i:int,
        end:&V,out:Completion<V>)->bool {
        match p.at("shards"@).as_rows() {
            None=>log.len()==i && *end==p.set_json("shards"@,*p.at("shards"@))
                && out==Err(V::message("missing compiler shards"@)),
            Some(table)=>match ready.as_rows() {
                None=>log.len()==i && *end==p.set_json("shards"@,V::from_table(V::table(table)))
                    && out==Err(V::message("expected compiler map"@)),
                Some(additions)=>{
                    let rows=applied_rows(V::ordered(additions),None,V::table(table));
                    read_scope(&p.set_json("shards"@,V::from_table(rows)),ready,log,i,end,out)
                }
            }
        }
    }

    spec fn receipt_phase<V:for<'a> Entries<'a>>(p:&V,selected:Option<&Selected>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        end:&V,out:Completion<V>)->bool {
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& match selected {
            None=>read_scope(p,p.at("shards"@),log,i,end,out),
            Some(u)=>i<log.len() && match log[i] {
                Observation::Assembly(query,units,partial,r)=>query==*p && units==*u && partial && match r {
                    Err(e)=>log.len()==i+1 && *end==*p && out==Err(e),
                    Ok(ready)=>overlay(p,&ready,log,i+1,end,out),
                },
                _=>false,
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        receipt_phase(old(plan),selected,old(io).log(),final(io).log(),final(plan),completion::<V>(out)),
    ))]
    fn assembled_receipts<V: for<'a> Entries<'a>, R: Recovery<V>>(
        plan: &mut V,
        selected: Option<&Selected>,
        io: &mut R,
    ) -> Checked<V, V::Rows> {
        // An unassembled child still belongs to a pending lane, but has no
        // content address to look up until its inputs are known.
        let ready = if let Some(units) = selected {
            io.assemble(plan, units, true)?
        } else {
            plan.field("shards").copy_json()
        };
        if selected.is_some() {
            let Some(scoped) = plan.scoped_mut() else {
                return Err(V::error("missing compiler shards"));
            };
            apply_rows::<V>(rows(&ready)?, None, scoped);
        }
        read_missing(plan, ready, io)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn recovery<V:for<'a> Entries<'a>>(before:&V,selected:Option<&Selected>,
        prefix:Seq<Observation<V>>,events:Seq<Observation<V>>,end:&V,out:Checked<V,(BTreeMap<String,V>,V::Rows)>)->bool {
        (out matches Err(e) && split_phase(before,selected,prefix,events,end,Err(e)))
        || exists|log:Seq<Observation<V>>, expanded:V, splits:BTreeMap<String,V>|
            #[trigger] split_phase(before,selected,prefix,log,&expanded,Ok(splits)) &&
            match out {
                Err(e)=>receipt_phase(&expanded,selected,log,events,end,Err(e)),
                Ok((loaded,done))=>loaded==splits && receipt_phase(&expanded,selected,log,events,end,Ok(V::table(&done))),
            }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        recovery(old(plan),selected,old(io).log(),final(io).log(),final(plan),out),
    ))]
    fn recover<V: for<'a> Entries<'a>, R: Recovery<V>>(
        plan: &mut V,
        selected: Option<&Selected>,
        io: &mut R,
    ) -> Checked<V, (BTreeMap<String, V>, V::Rows)> {
        let splits = expand_ready(plan, selected, io)?;
        let complete = assembled_receipts(plan, selected, io)?;
        Ok((splits, complete))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Seeds<V>=(Map<Name,V>,Map<Name,V>);
    spec fn original_input<V:PendingValue>(target:&V)->bool {
        match target.item("compiler_input"@) { None=>true,Some(value)=>value.equal_json(target.at("key"@)) }
    }

    spec fn assign_seeds<V:PendingValue>(plan:&V,row:&V,group:Name,key:Name,members:Seq<&str>,state:Seeds<V>)->Result<Seeds<V>,V::Fault>
        decreases members.len()
    {
        if members.len()==0 {Ok(state)}
        else {
            let name=members[0]@;
            let target=plan.at("targets"@).at(name);
            if !(target.at("shard"@).as_name() matches Some(s) && s@==group) {
                Err(V::message("invalid compiler shard assignment"@))
            } else {
                let archives=if state.0.contains_key(key) {state.0} else {state.0.insert(key,*row)};
                let owners=state.1.insert(name,V::string_value(key));
                let after=if original_input(target) {(archives,owners)} else {state};
                assign_seeds(plan,row,group,key,members.drop_first(),after)
            }
        }
    }

    spec fn restored<V:PendingValue>(plan:&V,items:Items<V>,state:Seeds<V>)->Result<Seeds<V>,V::Fault>
        decreases items.len()
    {
        if items.len()==0 {Ok(state)}
        else {
            let (group,row)=items[0];
            let version=row.at("version"@).as_name();
            let asset=row.at("asset"@).as_name();
            if version is None || asset is None {Err(V::message("expected compiler name"@))}
            else {
                let key=version->Some_0@ + "/"@ + asset->Some_0@;
                match parsed(row.at("members"@)) {
                    Err(e)=>Err(e),
                    Ok(xs)=>match assign_seeds(plan,row,group@,key,xs,state) {
                        Err(e)=>Err(e),
                        Ok(next)=>restored(plan,items.drop_first(),next),
                    }
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        assign_seeds(plan,row,group@,key@,members@,(V::table(old(archives)),V::table(old(owners))))==
            match out {Ok(())=>Ok((V::table(final(archives)),V::table(final(owners)))),Err(e)=>Err(e)},
    ))]
    fn seed_members<V: PendingValue>(
        plan: &V,
        row: &V,
        group: &String,
        key: &String,
        members: Vec<&str>,
        archives: &mut V::Rows,
        owners: &mut V::Rows,
    ) -> Checked<V, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(members@.skip(0)==members@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=members.len(),
                assign_seeds(plan,row,group@,key@,members@.skip(i as int),(V::table(archives),V::table(owners)))==
                    assign_seeds(plan,row,group@,key@,members@,(V::table(old(archives)),V::table(old(owners)))),
            decreases members.len()-i,
        ))]
        while i < members.len() {
            let name = members[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(members@.skip(i as int)[0]==name);
                assert(members@.skip(i as int).drop_first()==members@.skip(i+1));
            }
            let target = plan.field("targets").field(name);
            if target.field("shard").string() != Some(group.as_str()) {
                return Err(V::error("invalid compiler shard assignment"));
            }
            let keep = match target.lookup("compiler_input") {
                Some(previous) => previous.same(target.field("key")),
                None => true,
            };
            if keep {
                V::or_insert(archives, key, row);
                V::put(owners, name.to_string(), V::address(key));
            }
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        restored(plan,V::ordered(complete),(Map::empty(),Map::empty()))==
            match out {Ok((a,o))=>Ok((V::table(&a),V::table(&o))),Err(e)=>Err(e)},
    ))]
    fn recovered_seeds<'a, V: Entries<'a>>(
        plan: &V,
        complete: &'a V::Rows,
    ) -> Checked<V, (V::Rows, V::Rows)> {
        let mut archives = V::new_map();
        let mut owners = V::new_map();
        let mut it = V::entries(complete);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant restored(plan,V::remaining(&it),(V::table(&archives),V::table(&owners)))==
                restored(plan,V::ordered(complete),(Map::empty(),Map::empty())),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((group, row)) = V::next(&mut it) else {
                return Ok((archives, owners));
            };
            let key = V::archive_key(text(row.field("version"))?, text(row.field("asset"))?);
            let members = names(row.field("members"))?;
            seed_members(plan, row, group, &key, members, &mut archives, &mut owners)?;
        }
    }

    type Reverse<'a> = BTreeMap<&'a str, Vec<&'a str>>;
    type Counts<'a> = BTreeMap<&'a str, usize>;
    type Ready<'a> = std::collections::VecDeque<&'a str>;
    type Initial<'a> = (Reverse<'a>, Counts<'a>, Ready<'a>);

    #[cfg(verus_keep_ghost)]
    verus! {
    type Incoming=Map<Name,Seq<Name>>;
    type Degrees=Map<Name,usize>;
    type Links=(Incoming,Degrees,Seq<Name>);

    spec fn connected(reverse:Incoming,dep:Name,key:Name)->Incoming {
        reverse.insert(dep,if reverse.contains_key(dep) {reverse[dep].push(key)} else {seq![key]})
    }
    spec fn reverse_edges<V:PendingValue>(known:Map<Name,V>,key:Name,deps:Seq<&str>,seen:Set<Name>,rev:Incoming)
        ->Result<Incoming,V::Fault> decreases deps.len()
    {
        if deps.len()==0 {Ok(rev)}
        else if !known.contains_key(deps[0]@) || seen.contains(deps[0]@) {Err(V::message("invalid compiler dependency"@))}
        else {reverse_edges(known,key,deps.drop_first(),seen.insert(deps[0]@),connected(rev,deps[0]@,key))}
    }
    spec fn indexed_units<V:PendingValue>(known:Map<Name,V>,items:Items<V>,state:Links)
        ->Result<Links,V::Fault> decreases items.len()
    {
        if items.len()==0 {Ok(state)}
        else {
            let key=items[0].0@;
            match parsed(items[0].1.at("deps"@)) {
                Err(e)=>Err(e),
                Ok(deps)=>match reverse_edges(known,key,deps,Set::empty(),state.0) {
                    Err(e)=>Err(e),
                    Ok(edges)=>indexed_units(known,items.drop_first(),(edges,state.1.insert(key,deps.len() as usize),
                        if deps.len()==0 {state.2.push(key)} else {state.2})),
                }
            }
        }
    }
    spec fn recovered_count<V:PendingValue>(names:Seq<&str>,warm:Map<Name,V>)->nat
        decreases names.len()
    {
        if names.len()==0 {0} else {
            recovered_count(names.drop_last(),warm)+if warm.contains_key(names.last()@) {1nat} else {0nat}
        }
    }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn children(r:Incoming,k:Name)->Seq<Name> {
        if r.contains_key(k) {r[k]} else {Seq::empty()}
    }
    spec fn sources_of(r:Incoming,n:Name)->Set<Name>{
        r.dom().filter(|p:Name| r[p].to_set().contains(n))
    }
    spec fn sound_edges(r:Incoming,scope:Set<Name>)->bool {
        forall|p:Name| #[trigger] r.contains_key(p) ==>
            r[p].no_duplicates() && r[p].to_set().subset_of(scope)
    }
    spec fn initial_links(r:Incoming,d:Degrees,q:Seq<Name>)->bool{
        &&& sound_edges(r,d.dom())
        &&& forall|k:Name| #[trigger] d.contains_key(k) ==> d[k]==sources_of(r,k).len()
        &&& q.no_duplicates()
        &&& q.to_set()==d.dom().filter(|k:Name|d[k]==0)
    }
    spec fn item_keys<V:PendingValue>(items:Items<V>)->Seq<Name> {
        items.map_values(|row:(&String,&V)|row.0@)
    }

    spec fn unindexed<V:PendingValue>(known:Set<Name>,it:Items<V>,done:Set<Name>)->bool{
        let tail=item_keys(it);
        tail.no_duplicates() && tail.to_set().disjoint(done) && known==tail.to_set().union(done)
    }
    proof fn indexing<V:PendingValue>(known:Set<Name>,it:Items<V>,done:Set<Name>)
        requires unindexed(known,it,done), it.len()>0,
        ensures !done.contains(it[0].0@),unindexed(known,it.drop_first(),done.insert(it[0].0@))
    {
        let all=item_keys(it);
        let next=item_keys(it.drop_first());
        vstd::assert_seqs_equal!(next,all.drop_first());
        assert(all[0]==it[0].0@);
        assert(all.to_set().contains(all[0]));
        assert(!next.to_set().contains(all[0])) by {
            if next.contains(all[0]) {
                let j=choose|j:int| 0<=j<next.len() && next[j]==all[0];
                assert(all[j+1]==all[0]);
            }
        }
        assert(next.no_duplicates());
        vstd::assert_sets_equal!(all.to_set(),next.to_set().insert(all[0]),x=>{
            if all.contains(x) {
                let j=choose|j:int| 0<=j<all.len() && all[j]==x;
                if j>0 {assert(next[j-1]==x);}
            } else if next.contains(x) {
                let j=choose|j:int| 0<=j<next.len() && next[j]==x;
                assert(all[j+1]==x);
            }
        });
        vstd::assert_sets_equal!(known,next.to_set().union(done.insert(all[0])));
    }

    // The reverse map contains at most one occurrence of a child on each
    // incoming edge. Count only distinct parent keys.
    proof fn attached(r:Incoming,scope:Set<Name>,p:Name,key:Name)
        requires sound_edges(r,scope),!sources_of(r,key).contains(p),
        ensures sound_edges(connected(r,p,key),scope.insert(key)),
            sources_of(connected(r,p,key),key)==sources_of(r,key).insert(p),
            forall|n:Name| n!=key ==> #[trigger] sources_of(connected(r,p,key),n)==sources_of(r,n),
    {
        let next=connected(r,p,key);
        assert(next[p]==children(r,p).push(key));
        assert(!children(r,p).contains(key));
        assert(children(r,p).no_duplicates());
        assert(children(r,p).to_set().subset_of(scope));
        assert(next[p].no_duplicates()) by {
            assert forall|i:int,j:int| 0<=i<next[p].len() && 0<=j<next[p].len() && i!=j
                implies #[trigger] next[p][i]!=#[trigger] next[p][j] by {
                if i<children(r,p).len() {assert(children(r,p)[i]==next[p][i]);}
                if j<children(r,p).len() {assert(children(r,p)[j]==next[p][j]);}
            }
        }
        children(r,p).lemma_push_to_set_commute(key);
        assert(next[p].to_set().subset_of(scope.insert(key)));
        assert forall|x:Name| #[trigger] next.contains_key(x) implies
            next[x].no_duplicates() && next[x].to_set().subset_of(scope.insert(key)) by {
            if x!=p {assert(r.contains_key(x));}
        }
        vstd::assert_sets_equal!(sources_of(next,key),sources_of(r,key).insert(p));
        assert forall|n:Name| n!=key implies #[trigger] sources_of(next,n)==sources_of(r,n) by {
            vstd::assert_sets_equal!(sources_of(next,n),sources_of(r,n),x=>{
                if x==p {assert(next[p].to_set().contains(n)==children(r,p).to_set().contains(n));}
            });
        }
    }

    proof fn counted<V:PendingValue>(known:Map<Name,V>,key:Name,deps:Seq<&str>,prior:Set<Name>,
        r:Incoming,scope:Set<Name>,result:Incoming)
        requires sound_edges(r,scope), sources_of(r,key)==prior,
            reverse_edges(known,key,deps,prior,r)==Ok::<Incoming,V::Fault>(result),
        ensures sound_edges(result,scope.insert(key)),sources_of(result,key).len()==prior.len()+deps.len(),
            forall|n:Name| n!=key ==> #[trigger] sources_of(result,n)==sources_of(r,n),
        decreases deps.len(),
    {
        if deps.len()==0 {
            assert forall|p:Name| #[trigger] r.contains_key(p) implies
                r[p].no_duplicates() && r[p].to_set().subset_of(scope.insert(key)) by {}
        } else {
            let dep=deps[0]@;
            attached(r,scope,dep,key);
            counted(known,key,deps.drop_first(),prior.insert(dep),connected(r,dep,key),scope.insert(key),result);
            vstd::assert_sets_equal!(scope.insert(key).insert(key),scope.insert(key));
        }
    }

    proof fn next_indexed<V:PendingValue>(known:Map<Name,V>,key:Name,deps:Seq<&str>,r:Incoming,d:Degrees,q:Seq<Name>,next:Incoming)
        requires initial_links(r,d,q),!d.contains_key(key),deps.len()<=usize::MAX,
            reverse_edges(known,key,deps,Set::empty(),r)==Ok::<Incoming,V::Fault>(next),
        ensures initial_links(next,d.insert(key,deps.len() as usize),if deps.len()==0 {q.push(key)} else {q}),
    {
        vstd::assert_sets_equal!(sources_of(r,key),Set::<Name>::empty(),x=>{
            if r.contains_key(x) {assert(r[x].to_set().subset_of(d.dom()));}
        });
        counted(known,key,deps,Set::empty(),r,d.dom(),next);
        let after=d.insert(key,deps.len() as usize);
        vstd::assert_sets_equal!(after.dom(),d.dom().insert(key));
        assert forall|k:Name| #[trigger] after.contains_key(k) implies after[k]==sources_of(next,k).len() by {
            if k!=key {assert(d.contains_key(k));}
        }
        if deps.len()==0 {
            assert(!q.to_set().contains(key));
            assert(!q.contains(key));
            q.lemma_push_to_set_commute(key);
            assert(q.push(key).no_duplicates());
            vstd::assert_sets_equal!(q.push(key).to_set(),after.dom().filter(|n:Name|after[n]==0));
        } else {
            vstd::assert_sets_equal!(q.to_set(),after.dom().filter(|n:Name|after[n]==0));
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        reverse_edges(V::table(units),key@,deps@,Set::empty(),old(reverse).deep_view())==
            match out {Ok(())=>Ok(final(reverse).deep_view()),Err(e)=>Err(e)},
    ))]
    fn link_unit<'a, V: PendingValue>(
        units: &V::Rows,
        key: &'a str,
        deps: &[&'a str],
        reverse: &mut Reverse<'a>,
    ) -> Checked<V, ()> {
        let mut unique = Needed::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(deps@.skip(0)==deps@);
            vstd::assert_sets_equal!(unique.deep_view(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=deps.len(),reverse_edges(V::table(units),key@,deps@,Set::empty(),old(reverse).deep_view())==
                reverse_edges(V::table(units),key@,deps@.skip(i as int),unique.deep_view(),reverse.deep_view()),
            decreases deps.len()-i,
        ))]
        while i < deps.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(deps@.skip(i as int)[0]==deps@[i as int]);
                assert(deps@.skip(i as int).drop_first()==deps@.skip(i+1));
            }
            let dep = deps[i];
            if !V::has(units, dep) || !V::visit(&mut unique, dep) {
                return Err(V::error("invalid compiler dependency"));
            }
            V::connect(reverse, dep, key);
            i += 1;
        }
        Ok(())
    }

    // Index every edge before entering the breadth-first loop, so even an
    // unreachable row with a malformed dependency fails before member checks.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out matches Ok((r,d,q)) ==> initial_links(r.deep_view(),d.deep_view(),V::queued(&q)) && d.deep_view().dom()==V::table(units).dom(),
        indexed_units(V::table(units),V::ordered(units),(Map::empty(),Map::empty(),Seq::empty()))==
          match out {Ok((r,d,q))=>Ok((r.deep_view(),d.deep_view(),V::queued(&q))),Err(e)=>Err(e)},
    ))]
    fn index_units<'a, V: Entries<'a>>(units: &'a V::Rows) -> Checked<V, Initial<'a>> {
        let mut reverse = Reverse::new();
        let mut pending = Counts::new();
        let mut queue = V::empty_queue();
        let mut it = V::entries(units);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(reverse);
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(pending);
            vstd::assert_maps_equal!(reverse.deep_view(),Incoming::empty());
            vstd::assert_maps_equal!(pending.deep_view(),Degrees::empty());
            vstd::assert_sets_equal!(V::queued(&queue).to_set(),pending.deep_view().dom().filter(|k:Name|pending.deep_view()[k]==0));
            vstd::assert_sets_equal!(V::table(units).dom(),item_keys(V::remaining(&it)).to_set().union(pending.deep_view().dom()));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant initial_links(reverse.deep_view(),pending.deep_view(),V::queued(&queue)),
                unindexed(V::table(units).dom(),V::remaining(&it),pending.deep_view().dom()),
                indexed_units(V::table(units),V::ordered(units),(Map::empty(),Map::empty(),Seq::empty()))==
                indexed_units(V::table(units),V::remaining(&it),(reverse.deep_view(),pending.deep_view(),V::queued(&queue))),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Items<V>> = verus_exec_expr!(Ghost(V::remaining(&it)));
            let Some((key, unit)) = V::next(&mut it) else {
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_sets_equal!(V::table(units).dom(),pending.deep_view().dom());}
                return Ok((reverse, pending, queue));
            };
            let deps = names(unit.field("deps"))?;
            #[cfg(verus_keep_ghost)]
            let previous: Ghost<Incoming> = verus_exec_expr!(Ghost(reverse.deep_view()));
            link_unit::<V>(units, key.as_str(), &deps, &mut reverse)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                indexing(V::table(units).dom(),before@,pending.deep_view().dom());
                next_indexed(V::table(units),key@,deps@,previous@,pending.deep_view(),V::queued(&queue),reverse.deep_view());
            }
            if deps.len() == 0 {
                V::enqueue(&mut queue, key.as_str());
            }
            V::degree(&mut pending, key.as_str(), deps.len());
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        match parsed(unit.at("members"@)) {
            Err(e)=>out==Err::<bool,V::Fault>(e),
            Ok(xs)=>if xs.len()==0 {out==Err::<bool,V::Fault>(V::message("empty compiler unit"@))}
                else {out==Ok::<bool,V::Fault>(resume && !coherent && recovered_count(xs,V::table(warm))==xs.len())},
        },
    ))]
    fn recovered_unit<V: PendingValue>(
        unit: &V,
        warm: &V::Rows,
        resume: bool,
        coherent: bool,
    ) -> Checked<V, bool> {
        let members = names(unit.field("members"))?;
        if members.len() == 0 {
            return Err(V::error("empty compiler unit"));
        }
        let mut count = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=members.len(),count<=i,count==recovered_count(members@.take(i as int),V::table(warm)),
            decreases members.len()-i,
        ))]
        while i < members.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(members@.take(i+1).drop_last()==members@.take(i as int));
                assert(members@.take(i+1).last()==members@[i as int]);
            }
            if V::has(warm, members[i]) {
                count += 1;
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(members@.take(i as int)==members@);}
        Ok(omit_unit(resume, coherent, members.len(), count))
    }

    type Forwarded<'a> = BTreeMap<&'a str, Needed<'a>>;
    #[cfg(verus_keep_ghost)]
    verus! {
    type Bypass=Map<Name,Set<Name>>;
    type Retained<V>=(Map<Name,V>,Bypass);
    spec fn forwarded_parents<V:PendingValue>(deps:Seq<&str>,prior:Bypass,parents:Set<Name>)
        ->Result<Set<Name>,V::Fault> decreases deps.len()
    {
        if deps.len()==0 {Ok(parents)}
        else if !prior.contains_key(deps[0]@) {Err(V::message("missing compiler prerequisite"@))}
        else {forwarded_parents::<V>(deps.drop_first(),prior,parents.union(prior[deps[0]@]))}
    }
    spec fn parent_set<V:PendingValue>(unit:&V,prior:Bypass)->Result<Set<Name>,V::Fault> {
        match parsed(unit.at("deps"@)) {
            Err(e)=>Err(e),
            Ok(deps)=>forwarded_parents::<V>(deps,prior,Set::empty()),
        }
    }
    spec fn linked_parents<V:PendingValue>(parents:Seq<Name>,key:Name,kept:Map<Name,V>)
        ->Result<Map<Name,V>,V::Fault> decreases parents.len()
    {
        if parents.len()==0 {Ok(kept)}
        else if !kept.contains_key(parents[0]) {Err(V::message("unknown compiler parent"@))}
        else if kept[parents[0]].successors().is_none() {Err(V::message("missing successors"@))}
        else {linked_parents(parents.drop_first(),key,kept.insert(parents[0],kept[parents[0]].appended(key)))}
    }
    spec fn reduced<V:PendingValue>(unit:&V,key:Name,warm:Map<Name,V>,resume:bool,coherent:bool,state:Retained<V>)
        ->Result<Retained<V>,V::Fault>
    {
        match parent_set(unit,state.1) {
            Err(e)=>Err(e),
            Ok(parents)=>match parsed(unit.at("members"@)) {
                Err(e)=>Err(e),
                Ok(xs)=>if xs.len()==0 {Err(V::message("empty compiler unit"@))}
                else if resume && !coherent && recovered_count(xs,warm)==xs.len() {
                    Ok((state.0,state.1.insert(key,parents)))
                } else {match linked_parents(V::sorted_units(parents),key,state.0) {
                    Err(e)=>Err(e),
                    Ok(kept)=>Ok((kept.insert(key,unit.with_edges(parents)),state.1.insert(key,Set::empty().insert(key)))),
                }}
            }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        parent_set(unit,prior.deep_view())==match out {Ok(s)=>Ok(s.deep_view()),Err(e)=>Err(e)},
    ))]
    fn inherited_parents<'a, V: PendingValue>(
        unit: &V,
        prior: &Forwarded<'a>,
    ) -> Checked<V, Needed<'a>> {
        let deps = names(unit.field("deps"))?;
        let mut parents = Needed::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_sets_equal!(parents.deep_view(),Set::<Name>::empty());
            assert(deps@.skip(0)==deps@);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=deps.len(),parent_set(unit,prior.deep_view())==
                forwarded_parents::<V>(deps@.skip(i as int),prior.deep_view(),parents.deep_view()),
            decreases deps.len()-i,
        ))]
        while i < deps.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(deps@.skip(i as int)[0]==deps@[i as int]);
                assert(deps@.skip(i as int).drop_first()==deps@.skip(i+1));
            }
            let Some(more) = V::parents_of(prior, deps[i]) else {
                return Err(V::error("missing compiler prerequisite"));
            };
            V::extend_parents(&mut parents, more);
            i += 1;
        }
        Ok(parents)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        linked_parents(V::sorted_units(parents.deep_view()),key@,V::table(old(kept)))==
            match out {Ok(())=>Ok(V::table(final(kept))),Err(e)=>Err(e)},
    ))]
    fn append_successors<V: PendingValue>(
        parents: &Needed<'_>,
        key: &str,
        kept: &mut V::Rows,
    ) -> Checked<V, ()> {
        let mut it = V::unit_iter(parents);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant linked_parents(V::sorted_units(parents.deep_view()),key@,V::table(old(kept)))==
                linked_parents(V::unseen(&it),key@,V::table(kept)),
            decreases V::unseen(&it).len(),
        ))]
        loop {
            let Some(parent) = V::next_unit(&mut it) else {
                return Ok(());
            };
            let Some(row) = V::parent_mut(kept, parent) else {
                return Err(V::error("unknown compiler parent"));
            };
            if row.append_next(key).is_none() {
                return Err(V::error("missing successors"));
            }
        }
    }

    // A fully restored unit forwards its retained parents. A partially
    // restored unit remains and later children must refer to that unit.
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        reduced(unit,key@,V::table(warm),resume,coherent,(V::table(old(kept)),old(forwarded).deep_view()))==
            match out {Ok(())=>Ok((V::table(final(kept)),final(forwarded).deep_view())),Err(e)=>Err(e)},
    ))]
    fn forward_unit<'a, V: PendingValue>(
        unit: &V,
        key: &'a str,
        warm: &V::Rows,
        resume: bool,
        coherent: bool,
        kept: &mut V::Rows,
        forwarded: &mut Forwarded<'a>,
    ) -> Checked<V, ()> {
        let parents = inherited_parents(unit, forwarded)?;
        if recovered_unit(unit, warm, resume, coherent)? {
            V::forward(forwarded, key, parents);
        } else {
            let row = unit.reset_edges(&parents);
            append_successors::<V>(&parents, key, kept)?;
            V::put(kept, key.to_string(), row);
            V::forward(forwarded, key, V::self_parent(key));
        }
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn positive(d:Degrees,xs:Seq<Name>)->bool {
        xs.no_duplicates() && forall|k:Name| #[trigger] xs.to_set().contains(k) ==> d.contains_key(k) && d[k]>0
    }
    spec fn reduced_counts(d:Degrees,xs:Seq<Name>)->Degrees {
        Map::new(d.dom(),|k:Name| if xs.to_set().contains(k) {(d[k]-1) as usize} else {d[k]})
    }
    spec fn enqueue_last(d:Degrees,q:Seq<Name>,xs:Seq<Name>)->Seq<Name>
        decreases xs.len()
    {
        if xs.len()==0 {q}
        else {
            let prev=enqueue_last(d,q,xs.drop_last());
            if d[xs.last()]==1 {prev.push(xs.last())} else {prev}
        }
    }
    proof fn fewer(d:Degrees,q:Seq<Name>,xs:Seq<Name>,i:int)
        requires positive(d,xs),0<=i<xs.len(),
        ensures
            reduced_counts(d,xs.take(i)).contains_key(xs[i]),
            reduced_counts(d,xs.take(i))[xs[i]]==d[xs[i]],d[xs[i]]>0,
            reduced_counts(d,xs.take(i+1))==reduced_counts(d,xs.take(i)).insert(xs[i],(d[xs[i]]-1) as usize),
            enqueue_last(d,q,xs.take(i+1))==if d[xs[i]]==1 {
                enqueue_last(d,q,xs.take(i)).push(xs[i])
            } else {enqueue_last(d,q,xs.take(i))},
    {
        assert(xs.to_set().contains(xs[i]));
        assert(!xs.take(i).to_set().contains(xs[i])) by {
            if xs.take(i).contains(xs[i]) {
                let j=choose|j:int|0<=j<i && xs.take(i)[j]==xs[i];
                assert(xs[j]==xs[i]);
            }
        }
        xs.lemma_take_succ_push(i);
        xs.take(i).lemma_push_to_set_commute(xs[i]);
        vstd::assert_maps_equal!(reduced_counts(d,xs.take(i+1)),reduced_counts(d,xs.take(i)).insert(xs[i],(d[xs[i]]-1) as usize));
        assert(xs.take(i+1).drop_last()==xs.take(i));
    }
    }
    // Keep the coordinator's FIFO order. Only the transition from one
    // remaining prerequisite to zero appends a dependent to the queue.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires positive(old(pending).deep_view(),xs.deep_view()),
        ensures out.is_ok(),
            final(pending).deep_view()==reduced_counts(old(pending).deep_view(),xs.deep_view()),
            V::queued(final(queue))==enqueue_last(old(pending).deep_view(),V::queued(old(queue)),xs.deep_view()),
    ))]
    fn release_children<'a, V: PendingValue>(
        xs: &[&'a str],
        pending: &mut Counts<'a>,
        queue: &mut Ready<'a>,
    ) -> Checked<V, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_maps_equal!(pending.deep_view(),reduced_counts(pending.deep_view(),xs.deep_view().take(0)));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),positive(old(pending).deep_view(),xs.deep_view()),
                pending.deep_view()==reduced_counts(old(pending).deep_view(),xs.deep_view().take(i as int)),
                V::queued(queue)==enqueue_last(old(pending).deep_view(),V::queued(old(queue)),xs.deep_view().take(i as int)),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            let child = xs[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(child@==xs.deep_view()[i as int]);
                fewer(old(pending).deep_view(),V::queued(old(queue)),xs.deep_view(),i as int);
            }
            let Some(n) = V::count_mut(pending, child) else {
                return Err(V::error("unknown dependent"));
            };
            *n -= 1;
            if *n == 0 {
                V::enqueue(queue, child);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs.deep_view().take(i as int)==xs.deep_view());}
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn active_edges(r:Incoming,d:Degrees,q:Seq<Name>,done:Set<Name>)->bool {
        &&& sound_edges(r,d.dom())
        &&& done.subset_of(d.dom())
        &&& forall|k:Name| #[trigger] done.contains(k) ==> d[k]==0
        &&& forall|k:Name| #[trigger] d.contains_key(k) ==> d[k]==sources_of(r,k).difference(done).len()
        &&& q.no_duplicates()
        &&& q.to_set()==d.dom().filter(|k:Name|d[k]==0 && !done.contains(k))
    }
    proof fn initial_ready(r:Incoming,d:Degrees,q:Seq<Name>)
        requires initial_links(r,d,q),
        ensures active_edges(r,d,q,Set::empty()),
    {
        assert forall|k:Name| #[trigger] d.contains_key(k) implies d[k]==sources_of(r,k).difference(Set::empty()).len() by {
            vstd::assert_sets_equal!(sources_of(r,k).difference(Set::empty()),sources_of(r,k));
        }
        vstd::assert_sets_equal!(q.to_set(),d.dom().filter(|k:Name| d[k]==0 && !Set::<Name>::empty().contains(k)));
    }
    proof fn queued_once(d:Degrees,q:Seq<Name>,xs:Seq<Name>)
        requires q.no_duplicates(),xs.no_duplicates(),q.to_set().disjoint(xs.to_set()),
        ensures
            enqueue_last(d,q,xs).no_duplicates(),
            enqueue_last(d,q,xs).to_set()==q.to_set().union(xs.to_set().filter(|k:Name|d[k]==1)),
        decreases xs.len()
    {
        if xs.len()==0 {
            vstd::assert_sets_equal!(q.to_set(),q.to_set().union(xs.to_set().filter(|k:Name|d[k]==1)));
        } else {
            let tail=xs.last();
            let prev=xs.drop_last();
            assert(prev.push(tail)==xs);
            prev.lemma_push_to_set_commute(tail);
            assert(prev.no_duplicates());
            assert(!prev.to_set().contains(tail)) by {
                if prev.contains(tail){
                    let i=choose|i:int|0<=i<prev.len() && prev[i]==tail;
                    assert(xs[i]==xs.last());
                }
            }
            assert(q.to_set().disjoint(prev.to_set()));
            queued_once(d,q,prev);
            let before=enqueue_last(d,q,prev);
            if d[tail]==1 {
                assert(!before.to_set().contains(tail));
                assert(!before.contains(tail));
                assert(before.push(tail).no_duplicates());
                before.lemma_push_to_set_commute(tail);
            }
            vstd::assert_sets_equal!(enqueue_last(d,q,xs).to_set(),q.to_set().union(xs.to_set().filter(|k:Name|d[k]==1)));
        }
    }
    proof fn pop_names(q:Seq<Name>)
        requires q.no_duplicates(),q.len()>0,
        ensures q.drop_first().no_duplicates(),q.to_set().contains(q[0]),
            q.drop_first().to_set()==q.to_set().remove(q[0]),
    {
        let next=q.drop_first();
        assert(!next.to_set().contains(q[0])) by {
            if next.contains(q[0]){
                let i=choose|i:int|0<=i<next.len() && next[i]==q[0];
                assert(q[i+1]==q[0]);
            }
        }
        vstd::assert_sets_equal!(next.to_set(),q.to_set().remove(q[0]),k=>{
            if next.contains(k) {
                let j=choose|j:int|0<=j<next.len() && next[j]==k;
                assert(q[j+1]==k);
            } else if q.contains(k) {
                let j=choose|j:int|0<=j<q.len() && q[j]==k;
                if j>0 {assert(next[j-1]==k);}
            }
        });
    }
    proof fn next_ready(r:Incoming,d:Degrees,q:Seq<Name>,done:Set<Name>)
        requires active_edges(r,d,q,done),q.len()>0,
        ensures
            d.contains_key(q[0]),!done.contains(q[0]),
            positive(d,children(r,q[0])),
            active_edges(r,reduced_counts(d,children(r,q[0])),
                enqueue_last(d,q.drop_first(),children(r,q[0])),done.insert(q[0])),
            d.dom().difference(done.insert(q[0])).len()<d.dom().difference(done).len(),
    {
        pop_names(q);
        let key=q[0];
        let xs=children(r,key);
        let tail=q.drop_first();
        let after=reduced_counts(d,xs);
        let visited=done.insert(key);
        visit_decreases(d.dom(),done,key);
        assert(xs.to_set().subset_of(d.dom()));
        assert(xs.no_duplicates());
        assert forall|n:Name| #[trigger] xs.to_set().contains(n) implies d.contains_key(n) && d[n]>0 by {
            assert(sources_of(r,n).difference(done).contains(key));
            assert(sources_of(r,n).difference(done).len()>0);
        }
        assert(tail.to_set().disjoint(xs.to_set()));
        queued_once(d,tail,xs);
        assert(after.dom()==d.dom());
        assert forall|n:Name| #[trigger] after.contains_key(n) implies after[n]==sources_of(r,n).difference(visited).len() by {
            let old=sources_of(r,n).difference(done);
            assert(d.contains_key(n));
            assert(old.contains(key)==xs.to_set().contains(n));
            vstd::assert_sets_equal!(sources_of(r,n).difference(visited),old.remove(key));
        }
        assert forall|n:Name| #[trigger] visited.contains(n) implies after[n]==0 by {
            assert(d[n]==0);assert(!xs.to_set().contains(n));
        }
        vstd::assert_sets_equal!(enqueue_last(d,tail,xs).to_set(),
            after.dom().filter(|k:Name|after[k]==0 && !visited.contains(k)),k=>{
                if xs.to_set().contains(k) {assert(d[k]>0);assert(!visited.contains(k));}
            });
    }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    // The budget is ghost-only: every pop consumes one previously unseen
    // unit. An empty queue before all units have been seen is the original
    // cycle error, even if malformed members remain in that cycle.
    spec fn drain<V:PendingValue>(known:Map<Name,V>,warm:Map<Name,V>,resume:bool,coherent:bool,links:Links,state:Retained<V>,left:nat)
        ->Result<Map<Name,V>,V::Fault> decreases left
    {
        let (r,d,q)=links;
        if q.len()==0 || left==0 {
            if state.1.len()!=known.len() {Err(V::message("compiler dependency cycle"@))} else {Ok(state.0)}
        } else {
            let key=q[0];
            let xs=children(r,key);
            match reduced(&known[key],key,warm,resume,coherent,state) {
                Err(e)=>Err(e),
                Ok(next)=>drain(known,warm,resume,coherent,
                    (r,reduced_counts(d,xs),enqueue_last(d,q.drop_first(),xs)),next,(left-1) as nat),
            }
        }
    }
    spec fn collapsed<'a,V:Entries<'a>>(units:&'a V::Rows,warm:&V::Rows,resume:bool,coherent:bool)
        ->Result<Map<Name,V>,V::Fault>
    {
        let known=V::table(units);
        match indexed_units(known,V::ordered(units),(Map::empty(),Map::empty(),Seq::empty())) {
            Err(e)=>Err(e),
            Ok(links)=>drain(known,V::table(warm),resume,coherent,links,(Map::empty(),Map::empty()),known.len()),
        }
    }
    proof fn consumed_key<V:PendingValue>(unit:&V,key:Name,warm:Map<Name,V>,resume:bool,coherent:bool,prev:Retained<V>,next:Retained<V>)
        requires reduced(unit,key,warm,resume,coherent,prev)==Ok::<Retained<V>,V::Fault>(next),
        ensures next.1.dom()==prev.1.dom().insert(key),
    {
        vstd::assert_sets_equal!(next.1.dom(),prev.1.dom().insert(key));
    }
    }

    // Traverse breadth-first in dependency order so each retained unit's
    // list of direct successors follows the coordinator's original order.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        collapsed::<V>(units,warm,resume,coherent)==match out {Ok(rows)=>Ok(V::table(&rows)),Err(e)=>Err(e)},
    ))]
    fn collapse<'a, V: Entries<'a>>(
        units: &'a V::Rows,
        warm: &V::Rows,
        resume: bool,
        coherent: bool,
    ) -> Checked<V, V::Rows> {
        let (reverse, mut pending, mut queue) = index_units::<V>(units)?;
        let mut kept = V::new_map();
        let mut forwarded = Forwarded::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(forwarded);
            vstd::assert_maps_equal!(forwarded.deep_view(),Bypass::empty());
            initial_ready(reverse.deep_view(),pending.deep_view(),V::queued(&queue));
            vstd::assert_sets_equal!(V::table(units).dom().difference(forwarded.deep_view().dom()),V::table(units).dom());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                pending.deep_view().dom()==V::table(units).dom(),
                active_edges(reverse.deep_view(),pending.deep_view(),V::queued(&queue),forwarded.deep_view().dom()),
                collapsed::<V>(units,warm,resume,coherent)==drain(V::table(units),V::table(warm),resume,coherent,
                    (reverse.deep_view(),pending.deep_view(),V::queued(&queue)),
                    (V::table(&kept),forwarded.deep_view()),V::table(units).dom().difference(forwarded.deep_view().dom()).len()),
            decreases V::table(units).dom().difference(forwarded.deep_view().dom()).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Seq<Name>, Degrees, Retained<V>)> = verus_exec_expr!(Ghost((
                V::queued(&queue),
                pending.deep_view(),
                (V::table(&kept), forwarded.deep_view())
            )));
            let Some(key) = V::dequeue(&mut queue) else {
                if V::processed(&forwarded) != V::length(units) {
                    return Err(V::error("compiler dependency cycle"));
                }
                return Ok(kept);
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                next_ready(reverse.deep_view(),pending.deep_view(),before@.0,forwarded.deep_view().dom());
                assert(V::table(units).contains_key(key@));
                assert(V::table(units).dom().difference(forwarded.deep_view().dom()).len()>0);
            }
            let unit = V::indexed(units, key);
            forward_unit(unit, key, warm, resume, coherent, &mut kept, &mut forwarded)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                consumed_key(unit,key@,V::table(warm),resume,coherent,before@.2,(V::table(&kept),forwarded.deep_view()));
                let left=V::table(units).dom().difference(before@.2.1.dom());
                vstd::assert_sets_equal!(V::table(units).dom().difference(forwarded.deep_view().dom()),left.remove(key@));
                assert(left.contains(key@));
            }
            release_children::<V>(V::downstream(&reverse, key), &mut pending, &mut queue)?;
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn claimed<V:PendingValue>(xs:Seq<&str>,key:Name,prior:Owned)->Result<Owned,V::Fault>
        decreases xs.len()
    {
        if xs.len()==0 {Ok(prior)}
        else if prior.contains_key(xs[0]@) {Err(V::message("duplicate compiler owner"@))}
        else {claimed::<V>(xs.drop_first(),key,prior.insert(xs[0]@,key))}
    }
    spec fn owner_map<V:PendingValue>(items:Items<V>,prior:Owned)->Result<Owned,V::Fault>
        decreases items.len()
    {
        if items.len()==0 {Ok(prior)}
        else {
            let row=items[0];
            match parsed(row.1.at("members"@)) {
                Err(e)=>Err(e),
                Ok(xs)=>match claimed::<V>(xs,row.0@,prior) {
                    Err(e)=>Err(e),
                    Ok(next)=>owner_map(items.drop_first(),next),
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        claimed::<V>(xs@,key@,old(owners).deep_view())==match out {Ok(())=>Ok(final(owners).deep_view()),Err(e)=>Err(e)},
    ))]
    fn claim_members<'a, V: PendingValue>(
        owners: &mut Owners<'a>,
        key: &'a str,
        xs: Vec<&'a str>,
    ) -> Checked<V, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(0)==xs@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),
                claimed::<V>(xs@.skip(i as int),key@,owners.deep_view())==claimed::<V>(xs@,key@,old(owners).deep_view()),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs@.skip(i as int)[0]==xs@[i as int]);
                assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));
            }
            if V::assign(owners, xs[i], key).is_some() {
                return Err(V::error("duplicate compiler owner"));
            }
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        owner_map(V::ordered(remaining),Map::empty())==match out {Ok(owners)=>Ok(owners.deep_view()),Err(e)=>Err(e)},
    ))]
    fn member_owners<'a, V: Entries<'a>>(remaining: &'a V::Rows) -> Checked<V, Owners<'a>> {
        let mut owners = Owners::new();
        let mut it = V::entries(remaining);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(owners);
            vstd::assert_maps_equal!(owners.deep_view(),Map::<Name,Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant owner_map(V::remaining(&it),owners.deep_view())==owner_map(V::ordered(remaining),Map::empty()),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((key, row)) = V::next(&mut it) else {
                return Ok(owners);
            };
            let members = names(row.field("members"))?;
            claim_members::<V>(&mut owners, key.as_str(), members)?;
        }
    }

    type Needed<'a> = BTreeSet<&'a str>;

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn labels(xs:Seq<&str>)->Seq<Name> { xs.map_values(|x:&str| x@) }

    proof fn visit_decreases(all:Set<Name>,seen:Set<Name>,name:Name)
        requires all.contains(name),!seen.contains(name),
        ensures all.difference(seen.insert(name)).len()<all.difference(seen).len(),
    {
        assert(all.difference(seen).contains(name));
        vstd::assert_sets_equal!(all.difference(seen.insert(name)),all.difference(seen).remove(name));
    }

    // Receipt scopes also use this walk. Revisited nodes are skipped here;
    // dependency cycle rejection belongs to collapse.
    spec fn walk<V:PendingValue>(graph:Map<Name,V>,stack:Seq<Name>,seen:Set<Name>)->Result<Set<Name>,V::Fault>
        decreases graph.dom().difference(seen).len(),stack.len()
        via walk_terminates::<V>
    {
        if stack.len()==0 {Ok(seen)}
        else {
            let key=stack.last();
            let rest=stack.drop_last();
            if seen.contains(key) {walk(graph,rest,seen)}
            else if !graph.contains_key(key) {Err(V::message("unknown compiler prerequisite"@))}
            else {
                match parsed(graph[key].at("deps"@)) {
                    Err(e)=>Err(e),
                    Ok(deps)=>walk(graph,rest+labels(deps),seen.insert(key)),
                }
            }
        }
    }

    #[via_fn]
    proof fn walk_terminates<V:PendingValue>(graph:Map<Name,V>,stack:Seq<Name>,seen:Set<Name>) {
        if stack.len()>0 && !seen.contains(stack.last()) && graph.contains_key(stack.last()) {
            visit_decreases(graph.dom(),seen,stack.last());
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        walk(V::table(units),labels(roots@),Set::empty())==match out {Ok(needed)=>Ok(needed.deep_view()),Err(e)=>Err(e)},
    ))]
    fn ancestors<'a, V: PendingValue + 'a>(
        units: &'a V::Rows,
        roots: Vec<&'a str>,
    ) -> Checked<V, Needed<'a>> {
        let mut stack = roots;
        let mut needed = Needed::new();
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(needed.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant walk(V::table(units),labels(stack@),needed.deep_view())==walk(V::table(units),labels(roots@),Set::empty()),
            decreases V::table(units).dom().difference(needed.deep_view()).len(),stack.len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Set<Name>, Seq<&str>)> =
                verus_exec_expr!(Ghost((needed.deep_view(),stack@)));
            let Some(unit) = stack.pop() else {
                return Ok(needed);
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(labels(before@.1).last()==unit@);
                vstd::assert_seqs_equal!(labels(before@.1).drop_last(),labels(stack@));
            }
            if V::visit(&mut needed, unit) {
                let Some(row) = V::row(units, unit) else {
                    return Err(V::error("unknown compiler prerequisite"));
                };
                #[cfg(verus_keep_ghost)]
                proof! {visit_decreases(V::table(units).dom(),before@.0,unit@);}
                let mut deps = names(row.field("deps"))?;
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(labels(stack@+deps@),labels(stack@)+labels(deps@));}
                stack.append(&mut deps);
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_sets_equal!(before@.0,needed.deep_view());}
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Roots=(bool,Seq<Name>);

    spec fn mapped(xs:Seq<&str>,owners:Owned,stack:Seq<Name>)->Seq<Name>
        decreases xs.len()
    {
        if xs.len()==0 {stack}
        else {
            let name=xs[0]@;
            let next=if owners.contains_key(name) {stack.push(owners[name])} else {stack};
            mapped(xs.drop_first(),owners,next)
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures
        labels(final(stack)@)==mapped(xs@,owners.deep_view(),labels(old(stack)@)),
    ))]
    fn push_members<'a, V: PendingValue>(
        stack: &mut Vec<&'a str>,
        owners: &Owners<'a>,
        xs: Vec<&str>,
    ) {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(0)==xs@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),
                mapped(xs@.skip(i as int),owners.deep_view(),labels(stack@))==mapped(xs@,owners.deep_view(),labels(old(stack)@)),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs@.skip(i as int)[0]==xs@[i as int]);
                assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));
            }
            if let Some(key) = V::owner(owners, xs[i]) {
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(labels(stack@.push(key)),labels(stack@).push(key@));}
                stack.push(key);
            }
            i += 1;
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn finished<V:PendingValue>(rows:Option<&V::Rows>)->Map<Name,V> {
        match rows {Some(r)=>V::table(r),None=>Map::empty()}
    }

    spec fn cold_children<V:PendingValue>(plan:&V,owners:Owned,complete:Map<Name,V>,children:Seq<&str>,state:Roots)->Result<Roots,V::Fault>
        decreases children.len()
    {
        if children.len()==0 {Ok(state)}
        else {
            let child=children[0]@;
            if complete.contains_key(child) {
                cold_children(plan,owners,complete,children.drop_first(),state)
            } else {
                match parsed(plan.at("shards"@).at(child).at("members"@)) {
                    Err(e)=>Err(e),
                    Ok(xs)=>cold_children(plan,owners,complete,children.drop_first(),(true,mapped(xs,owners,state.1))),
                }
            }
        }
    }

    spec fn expanded<'a,V:PendingValue+'a>(splits:&'a BTreeMap<String,V>,group:&'a str)->Result<Seq<&'a str>,V::Fault> {
        match V::split_at(splits,group@) {
            None=>Ok(seq![group]),
            Some(split)=>match split.as_rows() {
                None=>Err(V::message("expected compiler map"@)),
                Some(r)=>Ok(V::keys(r)),
            }
        }
    }

    spec fn cold_groups<V:PendingValue>(plan:&V,owners:Owned,complete:Map<Name,V>,splits:&BTreeMap<String,V>,groups:Seq<&str>,state:Roots)->Result<Roots,V::Fault>
        decreases groups.len()
    {
        if groups.len()==0 {Ok(state)}
        else {
            match expanded(splits,groups[0]) {
                Err(e)=>Err(e),
                Ok(xs)=>match cold_children(plan,owners,complete,xs,state) {
                    Err(e)=>Err(e),
                    Ok(next)=>cold_groups(plan,owners,complete,splits,groups.drop_first(),next),
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        cold_children(plan,owners.deep_view(),finished::<V>(complete),children@,(pending,labels(old(stack)@)))==
            match out {Ok(more)=>Ok((more,labels(final(stack)@))),Err(e)=>Err(e)},
    ))]
    fn group_roots<'a, V: PendingValue>(
        plan: &V,
        owners: &Owners<'a>,
        complete: Option<&V::Rows>,
        children: Vec<&str>,
        pending: bool,
        stack: &mut Vec<&'a str>,
    ) -> Checked<V, bool> {
        // A lane needs work iff some group has a missing child. Count per
        // group, including children whose members all came from seeds.
        let mut missing = 0;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(children@.skip(0)==children@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant missing<=i<=children.len(),
                cold_children(plan,owners.deep_view(),finished::<V>(complete),children@.skip(i as int),(pending||missing>0,labels(stack@)))==
                    cold_children(plan,owners.deep_view(),finished::<V>(complete),children@,(pending,labels(old(stack)@))),
            decreases children.len()-i,
        ))]
        while i < children.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(children@.skip(i as int)[0]==children@[i as int]);
                assert(children@.skip(i as int).drop_first()==children@.skip(i+1));
            }
            let child = children[i];
            let done = match complete {
                Some(rows) => V::has(rows, child),
                None => false,
            };
            if !done {
                missing += 1;
                let members = names(plan.field("shards").field(child).field("members"))?;
                push_members::<V>(stack, owners, members);
            }
            i += 1;
        }
        Ok(pending || pending_lane(missing))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        cold_groups(plan,owners.deep_view(),V::table(complete),splits,groups@,(false,Seq::empty()))==
            match out {Ok((pending,stack))=>Ok((pending,labels(stack@))),Err(e)=>Err(e)},
    ))]
    fn lane_roots<'a, V: PendingValue>(
        plan: &V,
        owners: &Owners<'a>,
        complete: &V::Rows,
        splits: &BTreeMap<String, V>,
        groups: Vec<&str>,
    ) -> Checked<V, (bool, Vec<&'a str>)> {
        let mut stack = Vec::new();
        let mut pending = false;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(groups@.skip(0)==groups@);
            vstd::assert_seqs_equal!(labels(stack@),Seq::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=groups.len(),
                cold_groups(plan,owners.deep_view(),V::table(complete),splits,groups@.skip(i as int),(pending,labels(stack@)))==
                    cold_groups(plan,owners.deep_view(),V::table(complete),splits,groups@,(false,Seq::empty())),
            decreases groups.len()-i,
        ))]
        while i < groups.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(groups@.skip(i as int)[0]==groups@[i as int]);
                assert(groups@.skip(i as int).drop_first()==groups@.skip(i+1));
            }
            let group = groups[i];
            let children = match V::split(splits, group) {
                Some(split) => V::key_names(rows(split)?),
                None => {
                    let mut one = Vec::with_capacity(1);
                    one.push(group);
                    #[cfg(verus_keep_ghost)]
                    proof! {vstd::assert_seqs_equal!(one@,seq![group]);}
                    one
                }
            };
            #[cfg(verus_keep_ghost)]
            proof! {assert(expanded(splits,group)==Ok(children@));}
            pending = group_roots(plan, owners, Some(complete), children, pending, &mut stack)?;
            i += 1;
        }
        Ok((pending, stack))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn lane_work<V:PendingValue>(plan:&V,lane:&V,owners:Owned,graph:Map<Name,V>,splits:&BTreeMap<String,V>,complete:Map<Name,V>)->Result<Option<Set<Name>>,V::Fault> {
        match parsed(lane) {
            Err(e)=>Err(e),
            Ok(groups)=>match cold_groups(plan,owners,complete,splits,groups,(false,Seq::empty())) {
                Err(e)=>Err(e),
                Ok((false,_))=>Ok(None),
                Ok((true,roots))=>match walk(graph,roots,Set::empty()) {
                    Err(e)=>Err(e),
                    Ok(needed)=>Ok(Some(needed)),
                }
            }
        }
    }

    // Preserve physical lane indices. A pending lane with no cold owner
    // still contributes its decimal key and an empty dependency list.
    spec fn scheduled_lanes<V:PendingValue>(
        plan:&V,owners:Owned,graph:Map<Name,V>,splits:&BTreeMap<String,V>,complete:Map<Name,V>,
        lanes:Seq<V>,i:nat,indices:Seq<usize>,units:Set<Name>,lane_units:Map<Name,V>,
    )->Result<V,V::Fault>
        decreases lanes.len()-i
    {
        if i>=lanes.len() {Ok(V::encoded(indices,units,lane_units))}
        else {
            match lane_work(plan,&lanes[i as int],owners,graph,splits,complete) {
                Err(e)=>Err(e),
                Ok(None)=>scheduled_lanes(plan,owners,graph,splits,complete,lanes,i+1,indices,units,lane_units),
                Ok(Some(needed))=>scheduled_lanes(plan,owners,graph,splits,complete,lanes,i+1,indices.push(i as usize),
                    units.union(needed),lane_units.insert(V::decimal_key(i as u64),V::ordered_set(needed))),
            }
        }
    }

    spec fn scheduled<'a,V:Entries<'a>>(plan:&V,remaining:&'a V::Rows,splits:&BTreeMap<String,V>,complete:&V::Rows)->Result<V,V::Fault> {
        match owner_map(V::ordered(remaining),Map::empty()) {
            Err(e)=>Err(e),
            Ok(owners)=>match plan.at("lanes"@).as_list() {
                None=>Err(V::message("missing lanes"@)),
                Some(lanes)=>scheduled_lanes(plan,owners,V::table(remaining),splits,V::table(complete),lanes@,0,Seq::empty(),Set::empty(),Map::empty()),
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==scheduled::<V>(plan,remaining,splits,complete),
    ))]
    fn schedule<'a, V: Entries<'a>>(
        plan: &V,
        remaining: &'a V::Rows,
        splits: &BTreeMap<String, V>,
        complete: &V::Rows,
    ) -> Checked<V, V> {
        let owners = member_owners::<V>(remaining)?;
        let mut lanes = Vec::new();
        let mut units = Needed::new();
        let mut lane_units = V::new_map();
        let Some(physical) = plan.field("lanes").list() else {
            return Err(V::error("missing lanes"));
        };
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(units.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=physical.len(),
                scheduled_lanes(plan,owners.deep_view(),V::table(remaining),splits,V::table(complete),
                    physical@,i as nat,lanes@,units.deep_view(),V::table(&lane_units))==scheduled::<V>(plan,remaining,splits,complete),
            decreases physical.len()-i,
        ))]
        while i < physical.len() {
            let (pending, stack) =
                lane_roots(plan, &owners, complete, splits, names(&physical[i])?)?;
            if pending {
                let needed = ancestors::<V>(remaining, stack)?;
                lanes.push(i);
                V::put(&mut lane_units, V::decimal(i as u64), V::unit_list(&needed));
                V::merge(&mut units, needed);
            }
            i += 1;
        }
        Ok(V::pending_json(lanes, units, lane_units))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn group_table<V:PendingValue>(shards:&V,groups:Seq<&str>,scope:Map<Name,V>)->Checked<V,Map<Name,V>>
        decreases groups.len()
    {
        if groups.len()==0 {Ok(scope)}
        else {
            let key=groups[0]@;
            match shards.item(key) {
                None=>Err(V::message("unknown assigned shard"@)),
                Some(row)=>group_table(shards,groups.drop_first(),scope.insert(key,*row)),
            }
        }
    }

    spec fn lane_scope<V:PendingValue>(plan:&V,lane:usize)->Checked<V,(Seq<Name>,Map<Name,V>)> {
        match plan.at("lanes"@).as_list() {
            None=>Err(V::message("missing compiler lanes"@)),
            Some(lanes)=>if lane>=lanes.len() {Err(V::message("unknown compiler lane"@))}
                else {match parsed(&lanes@[lane as int]) {
                    Err(e)=>Err(e),
                    Ok(groups)=>match group_table(plan.at("shards"@),groups,Map::empty()){
                        Err(e)=>Err(e),
                        Ok(scope)=>if groups.len()>0 && groups.len()==scope.len() {Ok((labels(groups),scope))}
                            else {Err(V::message("invalid compiler lane"@))},
                    }
                }}
        }
    }

    type ReceiptMap=Map<Name,(Name,Name)>;
    spec fn chosen_rows<V:PendingValue>(items:Items<V>,selected:ReceiptMap)->Checked<V,ReceiptMap>
        decreases items.len()
    {
        if items.len()==0 {Ok(selected)}
        else {
            let (key,row)=items[0];
            let id=match row.item("cache_id"@) {None=>Some(key@),Some(v)=>match v.as_name() {
                Some(s)=>Some(s@),None=>None,
            }};
            let digest=row.at("sha256"@).as_name();
            if id.is_none() || digest.is_none() {Err(V::message("expected compiler name"@))}
            else {chosen_rows(items.drop_first(),selected.insert(key@,(id.unwrap(),digest.unwrap()@)))}
        }
    }

    spec fn chosen<'a,V:Entries<'a>>(checked:&'a V,coherent:bool)->Checked<V,ReceiptMap> {
        if !coherent {Ok(Map::empty())}
        else {match checked.as_rows() {
            None=>Err(V::message("expected compiler map"@)),
            Some(table)=>chosen_rows(V::ordered(table),Map::empty()),
        }}
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        group_table(shards,groups@,Map::empty())==completion::<V>(out),
    ))]
    fn collect_shards<V: PendingValue>(shards: &V, groups: &Vec<&str>) -> Checked<V, V::Rows> {
        let mut scoped = V::new_map();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(groups@.skip(0)==groups@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=groups.len(),group_table(shards,groups@.skip(i as int),V::table(&scoped))==
                group_table(shards,groups@,Map::empty()),
            decreases groups.len()-i,
        ))]
        while i < groups.len() {
            let group = groups[i];
            #[cfg(verus_keep_ghost)]
            proof! {assert(groups@.skip(i as int)[0]==group);
            assert(groups@.skip(i as int).drop_first()==groups@.skip(i+1));}
            let Some(row) = shards.lookup(group) else {
                return Err(V::error("unknown assigned shard"));
            };
            V::put(&mut scoped, group.to_string(), row.copy_json());
            i += 1;
        }
        Ok(scoped)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        lane_scope(plan,lane)==match out {Ok((groups,scoped))=>Ok((groups.deep_view(),V::table(&scoped))),Err(e)=>Err(e)},
    ))]
    fn assigned_groups<V: PendingValue>(
        plan: &V,
        lane: usize,
    ) -> Checked<V, (Vec<String>, V::Rows)> {
        let Some(lanes) = plan.field("lanes").list() else {
            return Err(V::error("missing compiler lanes"));
        };
        if lane >= lanes.len() {
            return Err(V::error("unknown compiler lane"));
        }
        let groups = names(&lanes[lane])?;
        let scoped = collect_shards(plan.field("shards"), &groups)?;
        if !assigned_lane(lane, lanes.len(), groups.len(), V::length(&scoped)) {
            return Err(V::error("invalid compiler lane"));
        }
        Ok((V::owned_groups(groups), scoped))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        chosen(checked,coherent)==match out {Ok(selected)=>Ok(selected.deep_view()),Err(e)=>Err(e)},
    ))]
    fn checked_selection<'a, V: Entries<'a>>(
        checked: &'a V,
        coherent: bool,
    ) -> Checked<V, Selected> {
        let mut selected = Selected::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(selected);
            vstd::assert_maps_equal!(selected.deep_view(),ReceiptMap::empty());
        }
        if coherent {
            let mut it = V::entries(rows(checked)?);
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant chosen_rows(V::remaining(&it),selected.deep_view())==chosen(checked,coherent),
                decreases V::remaining(&it).len(),
            ))]
            loop {
                let Some((key, row)) = V::next(&mut it) else {
                    return Ok(selected);
                };
                let id = match row.lookup("cache_id") {
                    Some(v) => text(v)?,
                    None => key.as_str(),
                };
                V::select_row(&mut selected, key, id, text(row.field("sha256"))?);
            }
        }
        Ok(selected)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn assigned_children<V:PendingValue>(splits:&BTreeMap<String,V>,groups:Seq<Name>,assigned:Seq<Name>)->Checked<V,Seq<Name>>
        decreases groups.len()
    {
        if groups.len()==0 {Ok(assigned)}
        else {
            let group=groups[0];
            match V::split_at(splits,group){
                None=>assigned_children(splits,groups.drop_first(),assigned.push(group)),
                Some(split)=>match split.as_rows(){
                    None=>Err(V::message("expected compiler map"@)),
                    Some(table)=>assigned_children(splits,groups.drop_first(),assigned+labels(V::keys(table))),
                }
            }
        }
    }

    spec fn missing_children<V:PendingValue>(plan:&V,coherent:bool,complete:Map<Name,V>,assigned:Seq<Name>,pending:Seq<Name>)
        ->Checked<V,Seq<Name>> decreases assigned.len()
    {
        if assigned.len()==0 {Ok(pending)}
        else {
            let name=assigned[0];
            if complete.contains_key(name) {
                missing_children(plan,coherent,complete,assigned.drop_first(),pending)
            } else if !coherent || plan.at("shards"@).at(name).item("assembly"@).is_some() {
                missing_children(plan,coherent,complete,assigned.drop_first(),pending.push(name))
            } else {Err(V::message("missing receipts for compiler shard "@+name))}
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        assigned_children(splits,groups.deep_view(),Seq::empty())==
            match out {Ok(xs)=>Ok(xs.deep_view()),Err(e)=>Err(e)},
    ))]
    fn lane_children<'a, V: PendingValue>(
        splits: &'a BTreeMap<String, V>,
        groups: &'a Vec<String>,
    ) -> Checked<V, Vec<&'a String>> {
        let mut assigned = Vec::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(groups.deep_view().skip(0)==groups.deep_view());
        vstd::assert_seqs_equal!(assigned.deep_view(),Seq::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=groups.len(),
                assigned_children(splits,groups.deep_view().skip(i as int),assigned.deep_view())==
                assigned_children(splits,groups.deep_view(),Seq::empty()),
            decreases groups.len()-i,
        ))]
        while i < groups.len() {
            let group = &groups[i];
            #[cfg(verus_keep_ghost)]
            proof! {assert(groups.deep_view().skip(i as int)[0]==group@);
            assert(groups.deep_view().skip(i as int).drop_first()==groups.deep_view().skip(i+1));}
            if let Some(split) = V::split(splits, group.as_str()) {
                V::append_keys(&mut assigned, rows(split)?);
            } else {
                #[cfg(verus_keep_ghost)]
                let before: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(assigned.deep_view()));
                assigned.push(group);
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(assigned.deep_view(),before@.push(group@));}
            }
            i += 1;
        }
        Ok(assigned)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        missing_children(plan,coherent,V::table(complete),assigned.deep_view(),Seq::empty())==
            match out {Ok(xs)=>Ok(xs.deep_view()),Err(e)=>Err(e)},
    ))]
    fn pending_children<'a, V: PendingValue>(
        plan: &V,
        coherent: bool,
        complete: &V::Rows,
        assigned: &Vec<&'a String>,
    ) -> Checked<V, Vec<&'a String>> {
        let mut pending = Vec::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(assigned.deep_view().skip(0)==assigned.deep_view());
        vstd::assert_seqs_equal!(pending.deep_view(),Seq::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=assigned.len(),
                missing_children(plan,coherent,V::table(complete),assigned.deep_view().skip(i as int),pending.deep_view())==
                missing_children(plan,coherent,V::table(complete),assigned.deep_view(),Seq::empty()),
            decreases assigned.len()-i,
        ))]
        while i < assigned.len() {
            let name = assigned[i];
            #[cfg(verus_keep_ghost)]
            proof! {assert(assigned.deep_view().skip(i as int)[0]==name@);
            assert(assigned.deep_view().skip(i as int).drop_first()==assigned.deep_view().skip(i+1));}
            let done = V::has(complete, name.as_str());
            if needs_assembly(
                done,
                coherent,
                plan.field("shards")
                    .field(name.as_str())
                    .lookup("assembly")
                    .is_some(),
            ) {
                #[cfg(verus_keep_ghost)]
                let before: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(pending.deep_view()));
                pending.push(name);
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(pending.deep_view(),before@.push(name@));}
            } else if !done {
                return Err(V::missing_receipt(name.as_str()));
            }
            i += 1;
        }
        Ok(pending)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type SeenGroups=(Set<Name>,bool);
    spec fn mark_groups(names:Seq<&str>,seen:SeenGroups)->SeenGroups
        decreases names.len()
    {
        if names.len()==0 {seen}
        else {
            let key=names[0]@;
            mark_groups(names.drop_first(),(seen.0.insert(key),seen.1 && !seen.0.contains(key)))
        }
    }

    spec fn checked_lanes<V:PendingValue>(entries:Seq<V>,seen:SeenGroups)->Checked<V,bool>
        decreases entries.len()
    {
        if entries.len()==0 {Ok(seen.1)}
        else {match parsed(&entries[0]){
            Err(e)=>Err(e),
            Ok(groups)=>checked_lanes(entries.drop_first(),mark_groups(groups,seen)),
        }}
    }

    spec fn checked_worker<V:PendingValue>(plan:&V,coherent:bool,assigned:usize,completed:usize,pending:usize)->Checked<V,()> {
        match plan.at("lanes"@).as_list(){
            None=>Err(V::message("missing compiler lanes"@)),
            Some(entries)=>match checked_lanes(entries@,(Set::empty(),true)){
                Err(e)=>Err(e),
                Ok(unique)=>if coherent && unique && assigned==completed+pending {Ok(())}
                    else {Err(V::message("invalid coherent compiler lane"@))},
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        mark_groups(groups@,(old(seen).deep_view(),unique))==(final(seen).deep_view(),out),
    ))]
    fn mark_lane<'a, V: PendingValue>(
        groups: Vec<&'a str>,
        seen: &mut Needed<'a>,
        unique: bool,
    ) -> bool {
        let mut ok = unique;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(groups@.skip(0)==groups@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=groups.len(),
                mark_groups(groups@.skip(i as int),(seen.deep_view(),ok))==
                mark_groups(groups@,(old(seen).deep_view(),unique)),
            decreases groups.len()-i,
        ))]
        while i < groups.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(groups@.skip(i as int)[0]==groups@[i as int]);
            assert(groups@.skip(i as int).drop_first()==groups@.skip(i+1));}
            let fresh = V::visit(seen, groups[i]);
            ok = ok && fresh;
            i += 1;
        }
        ok
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==checked_lanes(entries@,(Set::empty(),true)),
    ))]
    fn unique_lanes<V: PendingValue>(entries: &[V]) -> Checked<V, bool> {
        let mut seen = Needed::new();
        let mut unique = true;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(entries@.skip(0)==entries@);
        vstd::assert_sets_equal!(seen.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=entries.len(),
                checked_lanes(entries@.skip(i as int),(seen.deep_view(),unique))==checked_lanes(entries@,(Set::empty(),true)),
            decreases entries.len()-i,
        ))]
        while i < entries.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(entries@.skip(i as int)[0]==entries@[i as int]);
            assert(entries@.skip(i as int).drop_first()==entries@.skip(i+1));}
            unique = mark_lane::<V>(names(&entries[i])?, &mut seen, unique);
            i += 1;
        }
        Ok(unique)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==checked_worker(plan,coherent,assigned,completed,pending),
    ))]
    fn check_worker_layout<V: PendingValue>(
        plan: &V,
        coherent: bool,
        assigned: usize,
        completed: usize,
        pending: usize,
    ) -> Checked<V, ()> {
        let Some(lanes) = plan.field("lanes").list() else {
            return Err(V::error("missing compiler lanes"));
        };
        let unique = unique_lanes(lanes)?;
        if !worker_layout(coherent, unique, assigned, completed, pending) {
            return Err(V::error("invalid coherent compiler lane"));
        }
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn reserved<V>(all:Map<Name,V>,groups:Seq<Name>)->Map<Name,V>
        decreases groups.len()
    {
        if groups.len()==0 {all} else {reserved(all.remove(groups[0]),groups.drop_first())}
    }

    spec fn merge_scope<V:PendingValue>(remaining:Map<Name,V>,scoped:Items<V>)->(Map<Name,V>,Checked<V,()>)
        decreases scoped.len()
    {
        if scoped.len()==0 {(remaining,Ok(()))}
        else {
            let (name,row)=scoped[0];
            let next=remaining.insert(name@,*row);
            if remaining.contains_key(name@) {(next,Err(V::message("recovered shard collides with another lane"@)))}
            else {merge_scope(next,scoped.drop_first())}
        }
    }

    spec fn replacement<V:for<'a> Entries<'a>>(p:&V,all:V,groups:Seq<Name>)->(V,Checked<V,()>) {
        let full=p.set_json("shards"@,all);
        let shards=full.at("shards"@);
        match shards.as_rows() {
            None=>(full.set_json("shards"@,*shards),Err(V::message("missing shards"@))),
            Some(rows)=>{
                let rest=reserved(V::table(rows),groups);
                let (result,status)=match p.at("shards"@).as_rows() {
                    None=>(rest,Err(V::message("expected compiler map"@))),
                    Some(scope)=>merge_scope(rest,V::ordered(scope)),
                };
                (full.set_json("shards"@,V::from_table(result)),status)
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        V::table(final(remaining))==reserved(V::table(old(remaining)),groups.deep_view()),
    ))]
    fn reserve_others<V: PendingValue>(remaining: &mut V::Rows, groups: &Vec<String>) {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(groups.deep_view().skip(0)==groups.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=groups.len(),
                reserved(V::table(remaining),groups.deep_view().skip(i as int))==
                reserved(V::table(old(remaining)),groups.deep_view()),
            decreases groups.len()-i,
        ))]
        while i < groups.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(groups.deep_view().skip(i as int)[0]==groups@[i as int]@);
            assert(groups.deep_view().skip(i as int).drop_first()==groups.deep_view().skip(i+1));}
            V::remove_group(remaining, &groups[i]);
            i += 1;
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        merge_scope(V::table(old(remaining)),V::ordered(scoped))==(V::table(final(remaining)),out),
    ))]
    fn merge_assigned<'a, V: Entries<'a>>(
        remaining: &mut V::Rows,
        scoped: &'a V::Rows,
    ) -> Checked<V, ()> {
        let mut it = V::entries(scoped);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant merge_scope(V::table(remaining),V::remaining(&it))==
                merge_scope(V::table(old(remaining)),V::ordered(scoped)),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((group, row)) = V::next(&mut it) else {
                return Ok(());
            };
            if V::insert_group(remaining, group, row).is_some() {
                return Err(V::error("recovered shard collides with another lane"));
            }
        }
    }

    // Recovery already expanded the selected targets. Keep other lanes reserved.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        replacement(old(plan),all,groups.deep_view())==(*final(plan),out),
    ))]
    fn replace_scope<V: for<'a> Entries<'a>>(
        plan: &mut V,
        all: V,
        groups: &Vec<String>,
    ) -> Checked<V, ()> {
        let scoped = plan.replace_shards(all);
        let Some(remaining) = plan.scoped_mut() else {
            return Err(V::error("missing shards"));
        };
        reserve_others::<V>(remaining, groups);
        merge_assigned::<V>(remaining, rows(&scoped)?)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    enum PublishStep<V:PendingValue,A,L> {
        Worker(Checked<V,()>),
        Restore(V,V,V,Checked<V,V>),
        Modules(V,Checked<V,V>),
        Install(A,V,Seq<String>,Seq<String>,bool,bool,Seq<String>,Checked<V,bool>),
        Publish(V,V,V,Name,L,Checked<V,V>),
        Validate(V,V,Checked<V,V>),
        Output(L,Checked<V,()>),
        InstallOld(A,V,Seq<String>,Seq<String>,Seq<String>,Checked<V,usize>),
        PublishOld(V,V,V,Name,L,Checked<V,V>),
        Free(Checked<V,u64>),
        Clear(Seq<String>,V,Checked<V,()>),
        Checkpoint(L,CountsForLane,Checked<V,()>),
        Report(CountsForLane,Checked<V,()>),
        RecoverMatrix(Name,V,V,Checked<V,Vec<String>>),
        CompileMatrix(V,Seq<Name>,Checked<V,()>),
        SaveMatrix(V,V,Name,L,Checked<V,V>),
    }
    type PublishedSteps<V,I>=Seq<PublishStep<V,<I as Publication<V>>::Archive,<I as Publication<V>>::Arg>>;

    trait Publication<V:PendingValue> {
        type Archive;
        type Arg;
        spec fn steps(&self)->Seq<PublishStep<V,Self::Archive,Self::Arg>>;
        spec fn saved(&self)->nat;
        spec fn packed(source:&String,dag:&V,inputs:&V)->Self::Archive;
        spec fn decoded(members:&V)->Checked<V,Vec<String>>;

        fn authorize(&mut self)->(r:Checked<V,()>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Worker(r)),final(self).saved()==0;
        fn restore(&mut self,plan:&V,order:&V,checked:V)->(r:Checked<V,V>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Restore(*plan,*order,checked,r)),
                final(self).saved()==old(self).saved();
        fn modules(&mut self,dag:&V)->(r:Checked<V,V>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Modules(*dag,r)),
                final(self).saved()==old(self).saved();
        fn archive(source:&String,dag:&V,inputs:&mut V)->(r:Self::Archive)
            ensures r==Self::packed(source,dag,old(inputs));
        fn members(row:&V)->(r:Checked<V,Vec<String>>)
            ensures r==Self::decoded(row);
        fn install(&mut self,archive:&Self::Archive,modules:&V,installed:&mut Vec<String>,members:&[String],candidates:bool,fallbacks:bool)->(r:Checked<V,bool>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Install(*archive,*modules,old(installed)@,members@,candidates,fallbacks,final(installed)@,r)),
                final(self).saved()==old(self).saved();

        // External capacity premise of the original usize accumulator.
        // Measured splits may publish several physical rows for one group.
        // The aggregate bound is not proved here from pack_group.
        fn publish(&mut self,plan:&V,checked:&V,modules:&V,group:&String,lane:&Self::Arg)->(r:Checked<V,V>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Publish(*plan,*checked,*modules,group@,*lane,r)),
                match r {
                    Ok(v)=>match v.as_rows(){
                        Some(rows)=>final(self).saved()==old(self).saved()+V::table(rows).len() && final(self).saved()<=usize::MAX,
                        None=>true,
                    },
                    Err(_)=>true,
                };
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Publication<V: PendingValue> {
        type Archive;
        type Arg;
        fn authorize(&mut self) -> Checked<V, ()>;
        fn restore(&mut self, plan: &V, order: &V, checked: V) -> Checked<V, V>;
        fn modules(&mut self, dag: &V) -> Checked<V, V>;
        fn archive(source: &String, dag: &V, inputs: &mut V) -> Self::Archive;
        fn members(row: &V) -> Checked<V, Vec<String>>;
        fn install(
            &mut self,
            archive: &Self::Archive,
            modules: &V,
            installed: &mut Vec<String>,
            members: &[String],
            candidates: bool,
            fallbacks: bool,
        ) -> Checked<V, bool>;
        fn publish(
            &mut self,
            plan: &V,
            checked: &V,
            modules: &V,
            group: &String,
            lane: &Self::Arg,
        ) -> Checked<V, V>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Publication<Value> for Published {
        type Archive = crate::module_promotion::runtime::ArchivePlan;
        type Arg = OsString;
        // verus-boundary b97544a1cafab8f344d76113bdb79d33bc7108523e18cf4d7c320413f2628e17 Call the original check_compiler_worker and expose its result as the start of this worker's publication count.
        fn authorize(&mut self) -> Result<()> {
            crate::module_publication::runtime::check_compiler_worker()
        }
        // verus-boundary fd7ba15bc8a6c46939c029e94d7cb931dc342563b2352c65235aa1416610e6ca Pass the supplied plan, order and receipts to compiler_receipts::restore_inputs, preserving its returned value or error.
        fn restore(&mut self, plan: &Value, order: &Value, checked: Value) -> Result<Value> {
            crate::compiler_receipts::runtime::restore_inputs(plan, order, checked)
        }
        // verus-boundary 0f1312bde026ad53bb2ee756f2be58e9900c7cb8f28614f8ae7c10d056a97f8d Obtain checked_modules from the existing compiler_workers dependency for the supplied DAG.
        fn modules(&mut self, dag: &Value) -> Result<Value> {
            crate::compiler_workers::runtime::checked_modules(dag)
        }
        // verus-boundary 0fab6dedead30d63890b2f69471b66b31d426d012a3e078ea8736811166e60c1 Move rows, owners and fallbacks into the original ArchivePlan and copy the source and DAG as required by that type.
        fn archive(source: &String, dag: &Value, inputs: &mut Value) -> Self::Archive {
            crate::module_promotion::runtime::ArchivePlan {
                source: source.clone(),
                dag: dag.clone(),
                rows: inputs["rows"].take(),
                owners: inputs["owners"].take(),
                fallbacks: inputs["fallbacks"].take(),
            }
        }
        // verus-boundary 2761618ba22a919a891775a326747ebd3cdda309c431782564264768c5eec0af Decode the supplied serde_json member array with its original Vec<String> decoder and error conversion.
        fn members(row: &Value) -> Result<Vec<String>> {
            Ok(serde_json::from_value(row.clone())?)
        }
        // verus-boundary 1fba7236c0227a358b3d07bb47100846569820958f040f46c7520c095c98a95d Forward the supplied archive, member inputs, flags and installation state to assigned_units::install, including its false result.
        fn install(
            &mut self,
            archive: &Self::Archive,
            modules: &Value,
            installed: &mut Vec<String>,
            members: &[String],
            candidates: bool,
            fallbacks: bool,
        ) -> Result<bool> {
            crate::assigned_units::runtime::install(
                archive, modules, installed, members, candidates, fallbacks,
            )
        }
        // verus-boundary e331a502fac72c3cda2f8792c910c1696fcf6c6ce1738537e9f48d806769fa56 Call the original publish_group. Successful physical row counts are assumed cumulatively representable as usize, not limited to one row per group.
        fn publish(
            &mut self,
            plan: &Value,
            checked: &Value,
            modules: &Value,
            group: &String,
            lane: &Self::Arg,
        ) -> Result<Value> {
            crate::module_promotion::runtime::publish_group(plan, checked, modules, group, lane)
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn one_group<V:PendingValue,I:Publication<V>>(
        plan:&V,checked:&V,modules:&V,archive:&I::Archive,lane:&I::Arg,name:Name,
        installed:Seq<String>,after:Seq<String>,prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,
        saved:usize,out:Checked<V,usize>)->bool {
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& match I::decoded(plan.at("shards"@).at(name).at("members"@)){
            Err(e)=>log==prefix && installed==after && out==Err(e),
            Ok(members)=>i<log.len() && match log[i] {
                PublishStep::Install(a,m,before,input,candidates,fallbacks,end,r)=>
                    a==*archive && m==*modules && before==installed && input==members@ && !candidates && !fallbacks && end==after &&
                    match r {
                        Err(e)=>log.len()==i+1 && out==Err(e),
                        Ok(false)=>log.len()==i+1 && out==Err(V::message("missing compiler shard input"@)),
                        Ok(true)=>log.len()==i+2 && match log[i+1] {
                            PublishStep::Publish(p,c,m,g,l,r)=>p==*plan && c==*checked && m==*modules && g==name && l==*lane && match r {
                                Err(e)=>out==Err(e),
                                Ok(v)=>match v.as_rows() {
                                    None=>out==Err(V::message("expected compiler map"@)),
                                    Some(rows)=>out matches Ok(n) && n==saved+V::table(rows).len(),
                                }
                            },
                            _=>false,
                        },
                    },
                _=>false,
            },
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(io).saved()==saved,
        ensures one_group::<V,I>(plan,checked,modules,archive,lane,group@,old(installed)@,final(installed)@,old(io).steps(),final(io).steps(),saved,out),
            out.is_ok() ==> out->Ok_0==final(io).saved(),
    ))]
    fn publish_one<V: PendingValue, I: Publication<V>>(
        plan: &V,
        checked: &V,
        modules: &V,
        archive: &I::Archive,
        lane: &I::Arg,
        group: &String,
        installed: &mut Vec<String>,
        saved: usize,
        io: &mut I,
    ) -> Checked<V, usize> {
        let members = I::members(plan.field("shards").field(group.as_str()).field("members"))?;
        if !io.install(archive, modules, installed, &members, false, false)? {
            return Err(V::error("missing compiler shard input"));
        }
        let published = io.publish(plan, checked, modules, group, lane)?;
        Ok(saved + V::length(rows(&published)?))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn completed_prefix<V:PendingValue,I:Publication<V>>(
        plan:&V,checked:&V,modules:&V,archive:&I::Archive,lane:&I::Arg,groups:Seq<Name>,
        initial:PublishedSteps<V,I>,log:PublishedSteps<V,I>,installed:Seq<String>,saved:usize)->bool
        decreases groups.len()
    {
        if groups.len()==0 {log==initial && installed.len()==0 && saved==0}
        else {
            exists |prior:PublishedSteps<V,I>,before:Seq<String>,count:usize|
                completed_prefix::<V,I>(plan,checked,modules,archive,lane,groups.drop_last(),initial,prior,before,count)
                && #[trigger] one_group::<V,I>(plan,checked,modules,archive,lane,groups.last(),before,installed,prior,log,count,Ok(saved))
        }
    }

    spec fn published_groups<V:PendingValue,I:Publication<V>>(
        plan:&V,checked:&V,modules:&V,archive:&I::Archive,lane:&I::Arg,groups:Seq<Name>,
        initial:PublishedSteps<V,I>,log:PublishedSteps<V,I>,after:Seq<String>,out:Checked<V,usize>)->bool {
        match out {
            Ok(saved)=>completed_prefix::<V,I>(plan,checked,modules,archive,lane,groups,initial,log,after,saved),
            Err(e)=>exists |i:int,prior:PublishedSteps<V,I>,before:Seq<String>,count:usize|
                0<=i<groups.len() &&
                #[trigger] completed_prefix::<V,I>(plan,checked,modules,archive,lane,groups.take(i),initial,prior,before,count)
                && #[trigger] one_group::<V,I>(plan,checked,modules,archive,lane,groups[i],before,after,prior,log,count,Err(e)),
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires old(io).saved()==0, old(installed)@.len()==0,
        ensures published_groups::<V,I>(plan,checked,modules,archive,lane,pending.deep_view(),old(io).steps(),final(io).steps(),final(installed)@,out),
    ))]
    fn publish_children<V: PendingValue, I: Publication<V>>(
        plan: &V,
        checked: &V,
        modules: &V,
        archive: &I::Archive,
        lane: &I::Arg,
        pending: &Vec<&String>,
        installed: &mut Vec<String>,
        io: &mut I,
    ) -> Checked<V, usize> {
        let mut saved = 0;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=pending.len(),io.saved()==saved,
                completed_prefix::<V,I>(plan,checked,modules,archive,lane,pending.deep_view().take(i as int),
                    old(io).steps(),io.steps(),installed@,saved),
            decreases pending.len()-i,
        ))]
        while i < pending.len() {
            let group = pending[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(pending.deep_view()[i as int]==group@);
                assert(pending.deep_view().take(i+1).drop_last()==pending.deep_view().take(i as int));
                assert(pending.deep_view().take(i+1).last()==group@);
            }
            saved = publish_one(
                plan, checked, modules, archive, lane, group, installed, saved, io,
            )?;
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pending.deep_view().take(i as int)==pending.deep_view());
        }
        Ok(saved)
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn prepared<V:for<'a> Entries<'a>,I:Publication<V>>(plan:&V,all:V,groups:Seq<Name>,source:&String,checked:&V,
        lane:usize,assigned:Seq<Name>,prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,end:&V,
        out:Checked<V,(I::Archive,V)>)->bool {
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& i<log.len()
        &&& match log[i] {
            PublishStep::Worker(Err(e))=>log.len()==i+1 && *end==*plan && out==Err(e),
            PublishStep::Worker(Ok(()))=>{
                let (p,status)=replacement(plan,all,groups);
                match status {
                    Err(e)=>log.len()==i+1 && *end==p && out==Err(e),
                    Ok(())=>*end==p.with_lane(lane,assigned) && i+1<log.len() &&
                        match log[i+1] {
                            PublishStep::Restore(p,order,c,r)=>p==*end && order==V::empty_list() && c==*checked &&
                                match r {
                                    Err(e)=>log.len()==i+2 && out==Err(e),
                                    Ok(inputs)=>log.len()==i+3 && match log[i+2] {
                                        PublishStep::Modules(dag,r)=>dag==*end.at("compiler_dag"@) &&
                                            out==match r {Err(e)=>Err(e),Ok(modules)=>Ok((I::packed(source,&dag,&inputs),modules))},
                                        _=>false,
                                    }
                                },
                            _=>false,
                        },
                }
            },
            _=>false,
        }
    }

    spec fn publication<V:for<'a> Entries<'a>,I:Publication<V>>(plan:&V,all:V,groups:Seq<Name>,source:&String,checked:&V,
        lane:usize,arg:&I::Arg,assigned:Seq<Name>,pending:Seq<Name>,prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,
        out:Checked<V,usize>)->bool {
        if pending.len()==0 {log==prefix && out==Ok(0usize)}
        else {
            (out matches Err(e) && exists|p:V| #[trigger] prepared::<V,I>(plan,all,groups,source,checked,lane,assigned,prefix,log,&p,Err(e)))
            || exists|p:V,before:PublishedSteps<V,I>,archive:I::Archive,modules:V,installed:Seq<String>|
                #[trigger] prepared::<V,I>(plan,all,groups,source,checked,lane,assigned,prefix,before,&p,Ok((archive,modules)))
                && #[trigger] published_groups::<V,I>(&p,checked,&modules,&archive,arg,pending,before,log,installed,out)
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        prepared::<V,I>(old(plan),all,groups.deep_view(),source,checked,lane,assigned.deep_view(),old(io).steps(),final(io).steps(),final(plan),out),
        out.is_ok() ==> final(io).saved()==0,
    ))]
    fn prepare_worker<V: for<'a> Entries<'a>, I: Publication<V>>(
        plan: &mut V,
        all: V,
        groups: &Vec<String>,
        source: &String,
        checked: &V,
        lane: usize,
        assigned: &Vec<&String>,
        io: &mut I,
    ) -> Checked<V, (I::Archive, V)> {
        io.authorize()?;
        replace_scope(plan, all, groups)?;
        plan.set_lane(lane, assigned);
        let mut inputs = io.restore(plan, &V::empty_order(), checked.copy_json())?;
        let dag = plan.field("compiler_dag");
        let modules = io.modules(dag)?;
        let archive = I::archive(source, dag, &mut inputs);
        Ok((archive, modules))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        publication::<V,I>(&plan,all,groups.deep_view(),source,checked,lane,arg,assigned.deep_view(),pending.deep_view(),old(io).steps(),final(io).steps(),out),
    ))]
    fn publish_lane<V: for<'a> Entries<'a>, I: Publication<V>>(
        plan: V,
        all: V,
        groups: &Vec<String>,
        source: &String,
        checked: &V,
        lane: usize,
        arg: &I::Arg,
        assigned: &Vec<&String>,
        pending: &Vec<&String>,
        io: &mut I,
    ) -> Checked<V, usize> {
        let mut plan = plan;
        let mut saved = 0;
        if !pending.is_empty() {
            let (archive, modules) =
                prepare_worker(&mut plan, all, groups, source, checked, lane, assigned, io)?;
            saved = publish_children(
                &plan,
                checked,
                &modules,
                &archive,
                arg,
                pending,
                &mut Vec::new(),
                io,
            )?;
        }
        Ok(saved)
    }

    type LaneInput<V> = (String, V, usize, Vec<String>, <V as PendingValue>::Rows, V);
    type LaneReady<V> = (V, BTreeMap<String, V>, <V as PendingValue>::Rows);
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Lane<V:PendingValue>:Checkout<V>{
        spec fn as_text(arg:&Self::Arg)->Option<&str>;
        spec fn parsed_lane(s:Name)->Checked<V,usize>;
        fn arg_text(arg:&Self::Arg)->(s:Option<&str>) ensures s==Self::as_text(arg);
        fn parse_index(s:&str)->(r:Checked<V,usize>) ensures r==Self::parsed_lane(s@);
        fn read_checked(&mut self,plan:&V,path:&Self::Arg)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Checked(*plan,Self::raw(path),r));
    }

    spec fn read_lane<V:PendingValue,C:Lane<V>>(args:Seq<C::Arg>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        out:Checked<V,LaneInput<V>>)->bool {
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& if args.len()!=3 {
            log==prefix && out==Err(V::message("usage: compiler-lane-layout PLAN LANE RECEIPTS"@))
        } else {
            i<log.len() && match log[i] {
                Observation::Plan(path,loaded)=>path==C::raw(&args[0]) && match loaded {
                    Err(e)=>log.len()==i+1 && out==Err(e),
                    Ok((source,p))=>match C::as_text(&args[1]){
                        None=>log.len()==i+1 && out==Err(V::message("invalid compiler lane"@)),
                        Some(text)=>match C::parsed_lane(text@) {
                            Err(e)=>log.len()==i+1 && out==Err(e),
                            Ok(index)=>match lane_scope(&p,index){
                                Err(e)=>log.len()==i+1 && out==Err(e),
                                Ok((groups,scope))=>log.len()==i+2 && match log[i+1] {
                                    Observation::Checked(q,file,r)=>q==p && file==C::raw(&args[2]) && match r {
                                        Err(e)=>out==Err(e),
                                        Ok(v)=>out matches Ok((s,plan,l,xs,rows,checked)) &&
                                            s==source && plan==p && l==index && xs.deep_view()==groups && V::table(&rows)==scope && checked==v,
                                    },
                                    _=>false,
                                }
                            }
                        }
                    }
                },
                _=>false,
            }
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Lane<V: PendingValue>: Checkout<V> {
        fn arg_text(arg: &Self::Arg) -> Option<&str>;
        fn parse_index(s: &str) -> Checked<V, usize>;
        fn read_checked(&mut self, plan: &V, path: &Self::Arg) -> Checked<V, V>;
    }

    #[cfg(not(verus_keep_ghost))]
    impl Lane<Value> for Published {
        // verus-boundary 1f106409759e508e808a0d0dd25620f341babb419fc610d5505b1fa8f5a079f6 Borrow the OS argument as Unicode via OsStr::to_str, leaving invalid input handling to lane_input.
        fn arg_text(arg: &OsString) -> Option<&str> {
            arg.to_str()
        }
        // verus-boundary 0843b8e1f2295f08ebe51228bf945c27929c0bfebab6140905f7a55bc994c09a Forward Rust's str::parse::<usize> result and native parse error without a range policy.
        fn parse_index(s: &str) -> Result<usize> {
            Ok(s.parse::<usize>()?)
        }
        // verus-boundary a11eeb0d72ff0d80fb907de250fc96b07dca25039ec89c7462746101d37c32d1 Read the receipt file, deserialize JSON and forward compiler_receipts::checked for the supplied plan.
        fn read_checked(&mut self, plan: &Value, path: &OsString) -> Result<Value> {
            crate::compiler_receipts::runtime::checked(
                plan,
                &serde_json::from_slice(&std::fs::read(path)?)?,
            )
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        read_lane::<V,C>(args@,old(io).log(),final(io).log(),out),
        out.is_ok()==>args.len()==3,
    ))]
    fn lane_input<V: PendingValue, C: Lane<V>>(
        args: &[C::Arg],
        io: &mut C,
    ) -> Checked<V, LaneInput<V>> {
        if args.len() != 3 {
            return Err(V::error("usage: compiler-lane-layout PLAN LANE RECEIPTS"));
        }
        let (source, plan) = io.checked(&args[0])?;
        let Some(text) = C::arg_text(&args[1]) else {
            return Err(V::error("invalid compiler lane"));
        };
        let lane = C::parse_index(text)?;
        let (groups, scope) = assigned_groups(&plan, lane)?;
        let checked = io.read_checked(&plan, &args[2])?;
        Ok((source, plan, lane, groups, scope, checked))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn lane_recovery<V:for<'a> Entries<'a>>(plan:&V,scope:V::Rows,checked:&V,coherent:bool,prefix:Seq<Observation<V>>,
        log:Seq<Observation<V>>,end:&V,out:Checked<V,LaneReady<V>>)->bool {
        match chosen(checked,coherent) {
            Err(e)=>*plan==*end && log==prefix && out==Err(e),
            Ok(m)=>exists|selection:Selected| selection.deep_view()==m &&
                recovered_lane(plan,scope,coherent,&selection,prefix,log,end,out),
        }
    }

    spec fn recovered_lane<V:for<'a> Entries<'a>>(plan:&V,scope:V::Rows,coherent:bool,selection:&Selected,prefix:Seq<Observation<V>>,
        log:Seq<Observation<V>>,end:&V,out:Checked<V,LaneReady<V>>)->bool {
        let scoped=plan.set_json("shards"@,V::from_table(V::table(&scope)));
        let selected=if coherent {Some(selection)}else{None};
        match out{
            Err(e)=>recovery(&scoped,selected,prefix,log,end,Err(e)),
            Ok((all,splits,complete))=>all==*plan.at("shards"@) && recovery(&scoped,selected,prefix,log,end,Ok((splits,complete))),
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        lane_recovery(old(plan),scope,checked,coherent,old(io).log(),final(io).log(),final(plan),out),
    ))]
    fn recover_lane<V: for<'a> Entries<'a>, C: Recovery<V>>(
        plan: &mut V,
        scope: V::Rows,
        checked: &V,
        coherent: bool,
        io: &mut C,
    ) -> Checked<V, LaneReady<V>> {
        let selected = checked_selection(checked, coherent)?;
        let all = plan.replace_shards(V::into_value(scope));
        let (splits, complete) = recover(plan, if coherent { Some(&selected) } else { None }, io)?;
        Ok((all, splits, complete))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn lane_result<V:for<'a> Entries<'a>,I:Publication<V>>(source:&String,plan:&V,all:V,groups:Seq<Name>,lane:usize,checked:&V,arg:&I::Arg,
        coherent:bool,splits:&BTreeMap<String,V>,complete:Map<Name,V>,run:bool,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,V>)->bool {
        match assigned_children(splits,groups,Seq::empty()) {
            Err(e)=>log==prefix && before==after && out==Err(e),
            Ok(assigned)=>match missing_children(plan,coherent,complete,assigned,Seq::empty()) {
                Err(e)=>log==prefix && before==after && out==Err(e),
                Ok(pending)=> (out matches Err(e) && before==after && log==prefix.push(Observation::Verify(source@,Err(e))))
                || (log==prefix.push(Observation::Verify(source@,Ok(()))) &&
                    if !run {
                        before==after && out==Ok(V::layout_json(lane,assigned,pending,*plan.at("shards"@),complete,splits))
                    } else {
                        match checked_worker(plan,coherent,assigned.len() as usize,complete.len() as usize,pending.len() as usize){
                            Err(e)=>before==after && out==Err(e),
                            Ok(())=>match out{
                                Err(e)=>publication::<V,I>(plan,all,groups,source,checked,lane,arg,assigned,pending,before,after,Err(e)),
                                Ok(v)=>exists|n:usize| v==V::worker_json(n) && #[trigger] publication::<V,I>(plan,all,groups,source,checked,lane,arg,assigned,pending,before,after,Ok(n)),
                            },
                        }
                    })
            }
        }
    }

    spec fn lane_execution<V:for<'a> Entries<'a>,I:Publication<V>>(source:&String,plan:&V,lane:usize,groups:Seq<Name>,scope:V::Rows,checked:&V,
        arg:&I::Arg,run:bool,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,V>)->bool {
        let coherent=plan.at("compiler_dag"@).at("coherent"@).equal_json(&V::flag(true));
        (out matches Err(e) && before==after && exists|end:V| #[trigger] lane_recovery(plan,scope,checked,coherent,prefix,log,&end,Err(e)))
        || exists|end:V,seen:Seq<Observation<V>>,all:V,splits:BTreeMap<String,V>,complete:V::Rows|
            #[trigger] lane_recovery(plan,scope,checked,coherent,prefix,seen,&end,Ok((all,splits,complete))) &&
            lane_result::<V,I>(source,&end,all,groups,lane,checked,arg,coherent,&splits,V::table(&complete),run,seen,log,before,after,out)
    }

    spec fn laid_out<V:for<'a> Entries<'a>,C:Lane<V>,I:Publication<V,Arg=C::Arg>>(args:Seq<C::Arg>,run:bool,
        prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,V>)->bool {
        (out matches Err(e) && before==after && read_lane::<V,C>(args,prefix,log,Err(e)))
        || (args.len()==3 && exists|source:String,plan:V,lane:usize,groups:Vec<String>,scope:V::Rows,checked:V,seen:Seq<Observation<V>>|
            #[trigger] read_lane::<V,C>(args,prefix,seen,Ok((source,plan,lane,groups,scope,checked))) &&
            lane_execution::<V,I>(&source,&plan,lane,groups.deep_view(),scope,&checked,&args[1],run,seen,log,before,after,out))
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        lane_result::<V,I>(source,&plan,all,groups.deep_view(),lane,checked,arg,coherent,splits,V::table(complete),run,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn finish_lane<V: for<'a> Entries<'a>, C: Lane<V>, I: Publication<V, Arg = C::Arg>>(
        source: &String,
        plan: V,
        all: V,
        groups: &Vec<String>,
        lane: usize,
        checked: &V,
        arg: &C::Arg,
        coherent: bool,
        splits: &BTreeMap<String, V>,
        complete: &V::Rows,
        run: bool,
        io: &mut C,
        publisher: &mut I,
    ) -> Checked<V, V> {
        let assigned = lane_children(splits, groups)?;
        let pending = pending_children(&plan, coherent, complete, &assigned)?;
        io.verify(source.as_str())?;
        if run {
            check_worker_layout(
                &plan,
                coherent,
                assigned.len(),
                V::length(complete),
                pending.len(),
            )?;
            let saved = publish_lane(
                plan, all, groups, source, checked, lane, arg, &assigned, &pending, publisher,
            )?;
            return Ok(V::worker_result(saved));
        }
        Ok(V::layout_result(
            lane,
            &assigned,
            &pending,
            plan.field("shards"),
            complete,
            splits,
        ))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        laid_out::<V,C,I>(args@,run,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn lane_layout<V: for<'a> Entries<'a>, C: Lane<V>, I: Publication<V, Arg = C::Arg>>(
        args: &[C::Arg],
        run: bool,
        io: &mut C,
        publisher: &mut I,
    ) -> Checked<V, V> {
        let (source, mut plan, lane, groups, scope, checked) = lane_input(args, io)?;
        let coherent = plan.field("compiler_dag").field("coherent").is_true();
        let (all, splits, complete) = recover_lane(&mut plan, scope, &checked, coherent, io)?;
        finish_lane(
            &source, plan, all, &groups, lane, &checked, &args[1], coherent, &splits, &complete,
            run, io, publisher,
        )
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn extend_seeds<V:PendingValue>(seeds:&V,key:Name,entries:Map<Name,V>)->Checked<V,V> {
        match seeds.at(key).as_rows() {
            None=>Err(V::message("invalid compiler seeds"@)),
            Some(rows)=>Ok(seeds.set_json(key,V::from_table(V::table(rows).union_prefer_right(entries)))),
        }
    }

    spec fn patched<V:PendingValue>(p:&V,resume:bool,coherent:bool,remaining:Map<Name,V>,seeds:Seeds<V>)->Checked<V,V> {
        let dag=p.at("compiler_dag"@);
        if resume && !coherent && dag.item("seeds"@).is_some() {
            let dag=dag.set_json("units"@,V::from_table(remaining));
            match extend_seeds(dag.at("seeds"@),"rows"@,seeds.0) {
                Err(e)=>Err(e),
                Ok(plus)=>match extend_seeds(&plus,"owners"@,seeds.1) {
                    Err(e)=>Err(e),
                    Ok(done)=>Ok(p.set_json("compiler_dag"@,dag.set_json("seeds"@,done))),
                }
            }
        } else {Ok(*p)}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        patched(old(original),resume,coherent,V::table(&remaining),(V::table(&archives),V::table(&warm)))==
            match out {Ok(())=>Ok(*final(original)),Err(e)=>Err(e)},
    ))]
    fn patch_resume<V: PendingValue>(
        original: &mut V,
        resume: bool,
        coherent: bool,
        remaining: V::Rows,
        archives: V::Rows,
        warm: V::Rows,
    ) -> Checked<V, ()> {
        if resume && !coherent && original.field("compiler_dag").lookup("seeds").is_some() {
            let dag = original.edit("compiler_dag");
            *dag.edit("units") = V::into_value(remaining);
            let seeds = dag.edit("seeds");
            if seeds.edit("rows").extend_rows(archives).is_none() {
                return Err(V::error("invalid compiler seeds"));
            }
            if seeds.edit("owners").extend_rows(warm).is_none() {
                return Err(V::error("invalid compiler seeds"));
            }
        }
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn output_plan<V:for<'a> Entries<'a>>(plan:&V,original:&V,resume:bool,coherent:bool,
        splits:&BTreeMap<String,V>,complete:&V::Rows,receipts:Option<V>,out:Checked<V,(V,V)>)->bool {
        let units=plan.at("compiler_dag"@).item("units"@);
        match restored(plan,V::ordered(complete),(Map::empty(),Map::empty())) {
            Err(e)=>out==Err(e),
            Ok(seeds)=>if units.is_some() && units.unwrap().as_rows().is_none() {
                out==Err(V::message("expected compiler map"@))
            } else {
                exists|graph:V::Rows,warm:V::Rows| {
                    &&& V::table(&warm)==seeds.1
                    &&& match units {None=>V::table(&graph)==Map::empty(),Some(v)=>v.as_rows()==Some(&graph)}
                    &&& match #[trigger] collapsed::<V>(&graph,&warm,resume,coherent) {
                        Err(e)=>out==Err(e),
                        Ok(kept)=>exists|remaining:V::Rows| V::table(&remaining)==kept &&
                            match #[trigger] scheduled::<V>(plan,&remaining,splits,complete) {
                                Err(e)=>out==Err(e),
                                Ok(pending)=>match patched(original,resume,coherent,kept,seeds) {
                                    Err(e)=>out==Err(e),
                                    Ok(saved)=>out==Ok((match receipts {
                                        None=>pending,Some(r)=>pending.set_json("receipts"@,r),
                                    },saved)),
                                }
                            }
                    }
                }
            }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        output_plan(plan,&original,resume,coherent,splits,complete,receipts,out),
    ))]
    fn pending_plan<V: for<'a> Entries<'a>>(
        plan: &V,
        original: V,
        resume: bool,
        coherent: bool,
        splits: &BTreeMap<String, V>,
        complete: &V::Rows,
        receipts: Option<V>,
    ) -> Checked<V, (V, V)> {
        let mut original = original;
        let (archives, warm) = recovered_seeds(plan, complete)?;
        let empty = V::new_map();
        let units = match plan.field("compiler_dag").lookup("units") {
            Some(value) => rows(value)?,
            None => &empty,
        };
        let remaining = collapse::<V>(units, &warm, resume, coherent)?;
        let mut pending = schedule(plan, &remaining, splits, complete)?;
        if let Some(receipts) = receipts {
            *pending.edit("receipts") = receipts;
        }
        patch_resume(&mut original, resume, coherent, remaining, archives, warm)?;
        Ok((pending, original))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Checkout<V:PendingValue>:Recovery<V> {
        type Arg;
        spec fn raw(arg:&Self::Arg)->Seq<u8>;
        fn same_arg(arg:&Self::Arg,text:&str)->(r:bool)
            ensures r==(Self::raw(arg)==vstd::utf8::encode_utf8(text@));
        fn checked(&mut self,path:&Self::Arg)->(r:Checked<V,(String,V)>)
            ensures final(self).log()==old(self).log().push(Observation::Plan(Self::raw(path),r));
        fn inventory(&mut self,plan:&V)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Inventory(*plan,r));
        fn select(&mut self,plan:&mut V,entries:&V,parts:&mut Vec<V>)->(r:Checked<V,Selected>)
            ensures final(self).log()==old(self).log().push(Observation::Select(*old(plan),*entries,old(parts)@,*final(plan),final(parts)@,r));
        fn receipts(&mut self,plan:&V,selected:&Selected,entries:&V,parts:&[V])->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Receipts(*plan,*selected,*entries,parts@,r));
        fn verify(&mut self,source:&str)->(r:Checked<V,()>)
            ensures final(self).log()==old(self).log().push(Observation::Verify(source@,r));
    }

    spec fn selection<V:PendingValue>(plan:&V,resume:bool,coherent:bool,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        end:&V,out:Checked<V,(Option<Selected>,Option<V>)>)->bool {
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& if !coherent {log==prefix && *end==*plan && out==Ok((None,None))}
        else {i<log.len() && match log[i] {
            Observation::Inventory(query,r)=>query==*plan && match r {
                Err(e)=>log.len()==i+1 && *end==*plan && out==Err(e),
                Ok(entries)=>i+1<log.len() && match log[i+1] {
                    Observation::Select(before,input,initial,after,parts,r)=>
                        before==*plan && input==entries && initial.len()==0 && after==*end && match r {
                            Err(e)=>log.len()==i+2 && out==Err(e),
                            Ok(selected)=>if !resume {log.len()==i+2 && out==Ok((Some(selected),None))}
                            else {log.len()==i+3 && match log[i+2] {
                                Observation::Receipts(p,s,inventory,physical,r)=> p==after && s==selected &&
                                    inventory==entries && physical==parts && out==match r {
                                        Err(e)=>Err(e),Ok(receipts)=>Ok((Some(selected),Some(receipts))),
                                    },
                                _=>false,
                            }}
                        },
                    _=>false,
                },
            },
            _=>false,
        }}
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Checkout<V: PendingValue>: Recovery<V> {
        type Arg;
        fn same_arg(arg: &Self::Arg, text: &str) -> bool;
        fn checked(&mut self, path: &Self::Arg) -> Checked<V, (String, V)>;
        fn inventory(&mut self, plan: &V) -> Checked<V, V>;
        fn select(&mut self, plan: &mut V, entries: &V, parts: &mut Vec<V>)
        -> Checked<V, Selected>;
        fn receipts(
            &mut self,
            plan: &V,
            selected: &Selected,
            entries: &V,
            parts: &[V],
        ) -> Checked<V, V>;
        fn verify(&mut self, source: &str) -> Checked<V, ()>;
    }

    #[cfg(not(verus_keep_ghost))]
    impl Checkout<Value> for Published {
        type Arg = OsString;
        // verus-boundary ce96d96ec671d8e5a922b5dfb0fce4a5e30afaed569390ac0a0e1be22bb52d0e Compare the OS argument to the supplied text without lossy decoding.
        fn same_arg(arg: &OsString, text: &str) -> bool {
            arg == text
        }
        // verus-boundary 09f7dfeef55b4fdeccbd49261fef1940013785e44e656c84b2a58ccd721cedcc Pass the supplied native path to checked_compiler_plan and expose the original result.
        fn checked(&mut self, path: &OsString) -> Result<(String, Value)> {
            checked_compiler_plan(path)
        }
        // verus-boundary 20c2c6ebc10b9457c171492991a0481c7e73f87a3f1455ef4b537fcb37b2f5ad Observe unit_entries for the selected plan, including the original inventory error.
        fn inventory(&mut self, plan: &Value) -> Result<Value> {
            unit_entries(plan)
        }
        // verus-boundary f4900cdd08e8b041cae15ddadfa3410e4251af8f4f071ecb211bcb4e9d638614 Forward the original plan and inventory to coherent_units and observe the mutated plan, parts and result.
        fn select(
            &mut self,
            plan: &mut Value,
            entries: &Value,
            parts: &mut Vec<Value>,
        ) -> Result<Selected> {
            coherent_units(plan, entries, parts)
        }
        // verus-boundary 999600205fe49e946ff5cf5b0bfba4aafa7c38e63e4d7883fe108d88f5c48064 Expose the complete_rows result for the supplied plan, selection, inventory and physical origins.
        fn receipts(
            &mut self,
            plan: &Value,
            selected: &Selected,
            entries: &Value,
            parts: &[Value],
        ) -> Result<Value> {
            complete_rows(plan, selected, entries, parts)
        }
        // verus-boundary 67fe4eb51382fd96281ad0379b03f576f0834d0e87d08137739c4231135106f9 Call verify_checkout for the supplied source, passing through its success or error.
        fn verify(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        selection(old(plan),resume,coherent,old(io).log(),final(io).log(),final(plan),out),
    ))]
    fn select_receipts<V: PendingValue, C: Checkout<V>>(
        plan: &mut V,
        resume: bool,
        coherent: bool,
        io: &mut C,
    ) -> Checked<V, (Option<Selected>, Option<V>)> {
        let mut receipts = None;
        let selected = if coherent {
            let entries = io.inventory(plan)?;
            let mut parts = Vec::new();
            let selected = io.select(plan, &entries, &mut parts)?;
            if resume {
                receipts = Some(io.receipts(plan, &selected, &entries, &parts)?);
            }
            Some(selected)
        } else {
            None
        };
        Ok((selected, receipts))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn verified_output<V:for<'a> Entries<'a>>(source:&String,plan:&V,original:&V,resume:bool,coherent:bool,
        splits:&BTreeMap<String,V>,complete:&V::Rows,receipts:Option<V>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        out:Checked<V,V>)->bool {
        (out matches Err(e) && log==prefix && output_plan(plan,original,resume,coherent,splits,complete,receipts,Err(e))) ||
        exists|pending:V,saved:V| {
            &&& #[trigger] output_plan(plan,original,resume,coherent,splits,complete,receipts,Ok((pending,saved)))
            &&& log.len()==prefix.len()+1
            &&& match log.last() {
                Observation::Verify(s,r)=>s==source@ && log==prefix.push(Observation::Verify(s,r))
                    && out==match r {Err(e)=>Err(e), Ok(())=>Ok(if resume {V::resumed(pending,saved)} else {pending})},
                _=>false,
            }
        }
    }

    spec fn as_selected(selected:&Option<Selected>)->Option<&Selected> {
        match *selected {Some(sel)=>Some(&sel),None=>None}
    }
    spec fn recovered_output<V:for<'a> Entries<'a>>(source:&String,plan:&V,original:&V,resume:bool,coherent:bool,
        selected:Option<Selected>,receipts:Option<V>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,out:Checked<V,V>)->bool {
        let borrowed=as_selected(&selected);
        (out matches Err(e) && exists|end:V| #[trigger] recovery(plan,borrowed,prefix,log,&end,Err(e))) ||
        exists|end:V,splits:BTreeMap<String,V>,complete:V::Rows,seen:Seq<Observation<V>>|
            #[trigger] recovery(plan,borrowed,prefix,seen,&end,Ok((splits,complete))) &&
            verified_output(source,&end,original,resume,coherent,&splits,&complete,receipts,seen,log,out)
    }

    spec fn selected_output<V:for<'a> Entries<'a>>(source:&String,original:&V,resume:bool,prefix:Seq<Observation<V>>,
        log:Seq<Observation<V>>,out:Checked<V,V>)->bool {
        let coherent=original.at("compiler_dag"@).at("coherent"@).equal_json(&V::flag(true));
        (out matches Err(e) && exists|end:V| #[trigger] selection(original,resume,coherent,prefix,log,&end,Err(e))) ||
        exists|plan:V,selected:Option<Selected>,receipts:Option<V>,seen:Seq<Observation<V>>|
            #[trigger] selection(original,resume,coherent,prefix,seen,&plan,Ok((selected,receipts))) &&
            recovered_output(source,&plan,original,resume,coherent,selected,receipts,seen,log,out)
    }

    spec fn executed<V:for<'a> Entries<'a>,C:Checkout<V>>(args:Seq<C::Arg>,prefix:Seq<Observation<V>>,
        log:Seq<Observation<V>>,out:Checked<V,V>)->bool {
        let resume=args.len()==2 && C::raw(&args[1])==vstd::utf8::encode_utf8("--resume"@);
        if args.len()!=1 && !resume {
            log==prefix && out==Err(V::message("usage: compiler-pending-shards PLAN [--resume]"@))
        } else {
            let path=C::raw(&args[0]);
            (out matches Err(e) && log==prefix.push(Observation::Plan(path,Err(e)))) ||
            exists|source:String,p:V| selected_output(&source,&p,resume,
                #[trigger] prefix.push(Observation::Plan(path,Ok((source,p)))),log,out)
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        verified_output(source,plan,&original,resume,coherent,splits,complete,receipts,old(io).log(),final(io).log(),out),
    ))]
    fn checked_output<V: for<'a> Entries<'a>, C: Checkout<V>>(
        source: &String,
        plan: &V,
        original: V,
        resume: bool,
        coherent: bool,
        splits: &BTreeMap<String, V>,
        complete: &V::Rows,
        receipts: Option<V>,
        io: &mut C,
    ) -> Checked<V, V> {
        let (pending, saved) =
            pending_plan(plan, original, resume, coherent, splits, complete, receipts)?;
        io.verify(source.as_str())?;
        if resume {
            Ok(V::resume_json(pending, saved))
        } else {
            Ok(pending)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        selected_output(&source,&original,resume,old(io).log(),final(io).log(),out),
    ))]
    fn selected_plan<V: for<'a> Entries<'a>, C: Checkout<V>>(
        source: String,
        original: V,
        resume: bool,
        io: &mut C,
    ) -> Checked<V, V> {
        let mut plan = original.copy_json();
        let coherent = plan.field("compiler_dag").field("coherent").is_true();
        let (selected, receipts) = select_receipts(&mut plan, resume, coherent, io)?;
        let (splits, complete) = recover(&mut plan, selected.as_ref(), io)?;
        checked_output(
            &source, &plan, original, resume, coherent, &splits, &complete, receipts, io,
        )
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        executed::<V,C>(args@,old(io).log(),final(io).log(),out),
    ))]
    fn execute<V: for<'a> Entries<'a>, C: Checkout<V>>(
        args: &[C::Arg],
        io: &mut C,
    ) -> Checked<V, V> {
        let resume = args.len() == 2 && C::same_arg(&args[1], "--resume");
        if args.len() != 1 && !resume {
            return Err(V::error("usage: compiler-pending-shards PLAN [--resume]"));
        }
        let (source, original) = io.checked(&args[0])?;
        selected_plan(source, original, resume, io)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 469b4e8fd7c2cbf2f930ea0af248735bcbd5cef015e02139447173afaec55692 Bind native OS arguments and the original checkout callbacks to execute and convert the verified write_result status into std::process::ExitCode.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(write_result(execute(args, &mut Published), &mut ()))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn valid_id(name:Name)->bool {
        let bytes=vstd::utf8::encode_utf8(name);
        bytes.len()==64 && forall|j:int| 0<=j<bytes.len() ==>
            (48<=(#[trigger] bytes[j])<=57 || 97<=bytes[j]<=102)
    }

    spec fn unit_keys(xs:Seq<&str>,planned:Set<Name>,seen:Set<Name>)->Option<Set<Name>>
        decreases xs.len()
    {
        if xs.len()==0 {Some(seen)}
        else if !valid_id(xs[0]@) || !planned.contains(xs[0]@) || seen.contains(xs[0]@) {None}
        else {unit_keys(xs.drop_first(),planned,seen.insert(xs[0]@))}
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        match out {
            Ok(keys)=>unit_keys(xs@,V::table(units).dom(),Set::empty())==Some(keys.deep_view())
                && keys.deep_view().subset_of(V::table(units).dom()),
            Err(e)=>unit_keys(xs@,V::table(units).dom(),Set::empty()).is_none()
                && e==V::message("unknown or duplicate pending compiler unit"@),
        },
    ))]
    fn schedule_keys<'a, V: PendingValue>(
        units: &V::Rows,
        xs: Vec<&'a str>,
    ) -> Checked<V, Needed<'a>> {
        let mut keys = Needed::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(xs@.skip(0)==xs@);
            vstd::assert_sets_equal!(keys.deep_view(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),keys.deep_view().subset_of(V::table(units).dom()),
                unit_keys(xs@.skip(i as int),V::table(units).dom(),keys.deep_view())==unit_keys(xs@,V::table(units).dom(),Set::empty()),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs@.skip(i as int)[0]==xs@[i as int]);
                assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));
            }
            let key = xs[i];
            if !pending_key(key.as_bytes(), V::has(units, key), V::visit(&mut keys, key)) {
                return Err(V::error("unknown or duplicate pending compiler unit"));
            }
            i += 1;
        }
        Ok(keys)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn lane_indices<V:PendingValue>(lanes:Seq<V>,count:u64,rows:Map<Name,V>,seen:Set<u64>)->Result<(),V::Fault>
        decreases lanes.len()
    {
        if lanes.len()==0 {Ok(())}
        else {
            match lanes[0].unsigned() {
                None=>Err(V::message("invalid physical lane"@)),
                Some(index)=>if index>=count || seen.contains(index) || !rows.contains_key(V::decimal_key(index)) {
                    Err(V::message("unknown, duplicate or unmapped pending physical lane"@))
                } else {lane_indices(lanes.drop_first(),count,rows,seen.insert(index))},
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==lane_indices(lanes@,count,V::table(lane_units),Set::empty()),
    ))]
    fn check_lanes<V: PendingValue>(
        lanes: &[V],
        count: u64,
        lane_units: &V::Rows,
    ) -> Checked<V, ()> {
        // Check canonical decimal keys before using cardinality to exclude extra rows.
        let mut seen = BTreeSet::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(lanes@.skip(0)==lanes@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=lanes.len(),vstd::std_specs::btree::btree_set_inv(&seen),
                lane_indices(lanes@.skip(i as int),count,V::table(lane_units),seen@)==lane_indices(lanes@,count,V::table(lane_units),Set::empty()),
            decreases lanes.len()-i,
        ))]
        while i < lanes.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(lanes@.skip(i as int)[0]==lanes@[i as int]);
                assert(lanes@.skip(i as int).drop_first()==lanes@.skip(i+1));
            }
            let Some(index) = lanes[i].number() else {
                return Err(V::error("invalid physical lane"));
            };
            if !physical_lane(
                index,
                count,
                seen.insert(index),
                V::has(lane_units, V::decimal(index).as_str()),
            ) {
                return Err(V::error(
                    "unknown, duplicate or unmapped pending physical lane",
                ));
            }
            i += 1;
        }
        Ok(())
    }

    type UnitIter<'a> = std::collections::btree_set::Iter<'a, &'a str>;

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn covered(xs:Seq<&str>,keys:Set<Name>,received:Set<Name>,distinct:Set<Name>)->bool
        decreases xs.len()
    {
        if xs.len()==0 {true}
        else {
            let dep=xs[0]@;
            !distinct.contains(dep) && (keys.contains(dep)||received.contains(dep))
                && covered(xs.drop_first(),keys,received,distinct.insert(dep))
        }
    }

    spec fn covered_row<V:PendingValue>(row:&V,keys:Set<Name>,received:Set<Name>)->Result<(),V::Fault> {
        match parsed(row) {
            Err(e)=>Err(e),
            Ok(xs)=>if covered(xs,keys,received,Set::empty()) {Ok(())}
                else {Err(V::message("physical plan omits a compiler prerequisite"@))},
        }
    }

    spec fn unit_deps<V:PendingValue>(xs:Seq<Name>,units:Map<Name,V>,keys:Set<Name>,received:Set<Name>)->Result<(),V::Fault>
        decreases xs.len()
    {
        if xs.len()==0 {Ok(())}
        else {
            match covered_row(units[xs[0]].at("deps"@),keys,received) {
                Ok(())=>unit_deps(xs.drop_first(),units,keys,received),
                Err(e)=>Err(e),
            }
        }
    }

    spec fn lane_deps<V:PendingValue>(rows:Items<V>,keys:Set<Name>,received:Set<Name>)->Result<(),V::Fault>
        decreases rows.len()
    {
        if rows.len()==0 {Ok(())}
        else {
            match covered_row(rows[0].1,keys,received) {
                Err(e)=>Err(e),
                Ok(())=>lane_deps(rows.drop_first(),keys,received),
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==covered_row(row,keys.deep_view(),V::table(receipts).dom()),
    ))]
    fn check_deps<V: PendingValue>(
        row: &V,
        keys: &Needed<'_>,
        receipts: &V::Rows,
    ) -> Checked<V, ()> {
        let mut distinct = Needed::new();
        let xs = names(row)?;
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(xs@.skip(0)==xs@);
            vstd::assert_sets_equal!(distinct.deep_view(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),parsed(row)==Ok(xs@),
                covered(xs@.skip(i as int),keys.deep_view(),V::table(receipts).dom(),distinct.deep_view())==
                    covered(xs@,keys.deep_view(),V::table(receipts).dom(),Set::empty()),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs@.skip(i as int)[0]==xs@[i as int]);
                assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));
            }
            let dep = xs[i];
            if !covered_dependency(
                V::visit(&mut distinct, dep),
                V::includes(keys, dep),
                V::has(receipts, dep),
            ) {
                return Err(V::error("physical plan omits a compiler prerequisite"));
            }
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires keys.deep_view().subset_of(V::table(units).dom()),
        ensures out==unit_deps(V::sorted_units(keys.deep_view()),V::table(units),keys.deep_view(),V::table(receipts).dom()),
    ))]
    fn check_unit_deps<V: PendingValue>(
        keys: &Needed<'_>,
        units: &V::Rows,
        receipts: &V::Rows,
    ) -> Checked<V, ()> {
        let mut it = V::unit_iter(keys);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant V::unseen(&it).to_set().subset_of(V::table(units).dom()),
                unit_deps(V::unseen(&it),V::table(units),keys.deep_view(),V::table(receipts).dom())==
                    unit_deps(V::sorted_units(keys.deep_view()),V::table(units),keys.deep_view(),V::table(receipts).dom()),
            decreases V::unseen(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(V::unseen(&it)));
            let Some(key) = V::next_unit(&mut it) else {
                return Ok(());
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(prev@.contains(key@));
                assert(V::unseen(&it).to_set().subset_of(prev@.to_set())) by {
                    assert forall|k:Name| #[trigger] V::unseen(&it).to_set().contains(k) implies prev@.to_set().contains(k) by {
                        let j=choose|j:int| 0<=j<V::unseen(&it).len() && V::unseen(&it)[j]==k;
                        assert(prev@[j+1]==k);
                        assert(prev@.contains(k));
                    }
                }
            }
            check_deps(V::indexed(units, key).field("deps"), keys, receipts)?;
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==lane_deps(V::ordered(lane_units),keys.deep_view(),V::table(receipts).dom()),
    ))]
    fn check_lane_deps<'a, V: Entries<'a>>(
        keys: &Needed<'_>,
        lane_units: &'a V::Rows,
        receipts: &V::Rows,
    ) -> Checked<V, ()> {
        let mut it = V::entries(lane_units);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant lane_deps(V::remaining(&it),keys.deep_view(),V::table(receipts).dom())==
                lane_deps(V::ordered(lane_units),keys.deep_view(),V::table(receipts).dom()),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((_, row)) = V::next(&mut it) else {
                return Ok(());
            };
            check_deps(row, keys, receipts)?;
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn required_deps<'a,V:Entries<'a>>(lanes:Seq<V>,count:u64,lane_units:&'a V::Rows,
        keys:Set<Name>,graph:Map<Name,V>,received:Set<Name>)->Result<(),V::Fault> {
        match lane_indices(lanes,count,V::table(lane_units),Set::empty()) {
            Err(e)=>Err(e),
            Ok(())=>if lanes.len()!=V::table(lane_units).len() {
                Err(V::message("missing or unexpected physical lane dependency list"@))
            } else {
                match unit_deps(V::sorted_units(keys),graph,keys,received) {
                    Err(e)=>Err(e),
                    Ok(())=>lane_deps(V::ordered(lane_units),keys,received),
                }
            }
        }
    }

    spec fn physical_plan<'a,V:Entries<'a>>(input:&'a V,graph:Map<Name,V>,received:Set<Name>)->Result<(),V::Fault> {
        let pending=input.at("pending"@);
        match parsed(pending.at("units"@)) {
            Err(e)=>Err(e),
            Ok(xs)=>match unit_keys(xs,graph.dom(),Set::empty()) {
                None=>Err(V::message("unknown or duplicate pending compiler unit"@)),
                Some(keys)=>match input.at("lane_count"@).unsigned() {
                    None=>Err(V::message("invalid physical lane count"@)),
                    Some(count)=>match pending.at("lane_units"@).as_rows() {
                        None=>Err(V::message("expected compiler map"@)),
                        Some(lane_units)=>match pending.at("lanes"@).as_list() {
                            None=>Err(V::message("expected pending lanes"@)),
                            Some(lanes)=>required_deps::<V>(lanes@,count,lane_units,keys,graph,received),
                        }
                    }
                }
            }
        }
    }
    }

    // Validate the original schedule before checking the recovered inventory.
    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires check.requires((input,)),
            forall|u:&V::Rows,r:&V::Rows| #[trigger] bind.requires((u,r)),
        ensures exists|r:Checked<V,(&V::Rows,&V::Rows)>| #[trigger] check.ensures((input,),r) &&
            match r {
                Err(e)=>out==Err(e),
                Ok((units,receipts))=>match physical_plan(input,V::table(units),V::table(receipts).dom()) {
                    Err(e)=>out==Err(e),
                    Ok(())=>bind.ensures((units,receipts),out),
                },
            },
    ))]
    fn check_schedule<'a, V: Entries<'a>, F, B>(input: &'a V, check: F, bind: B) -> Checked<V, ()>
    where
        F: FnOnce(&'a V) -> Checked<V, (&'a V::Rows, &'a V::Rows)>,
        B: FnOnce(&'a V::Rows, &'a V::Rows) -> Checked<V, ()>,
    {
        let (units, receipts) = check(input)?;
        let pending = input.field("pending");
        let keys = schedule_keys::<V>(units, names(pending.field("units"))?)?;
        let Some(count) = input.field("lane_count").number() else {
            return Err(V::error("invalid physical lane count"));
        };
        let lane_units = rows(pending.field("lane_units"))?;
        let Some(lanes) = pending.field("lanes").list() else {
            return Err(V::error("expected pending lanes"));
        };
        check_lanes(lanes, count, lane_units)?;
        if lanes.len() != V::length(lane_units) {
            return Err(V::error(
                "missing or unexpected physical lane dependency list",
            ));
        }
        check_unit_deps::<V>(&keys, units, receipts)?;
        check_lane_deps::<V>(&keys, lane_units, receipts)?;
        bind(units, receipts)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary b7785874ad27572c085e57b6166603019dbffd5fac34cb25185c69001f26dc4c Read the native file and decode serde_json for check_schedule with the checked_results and bind_inventory callbacks, converting the verified finish status to ExitCode.
    pub fn schedule_command(path: &OsString) -> ExitCode {
        let check = || {
            check_schedule(
                &serde_json::from_slice(&std::fs::read(path)?)?,
                checked_results,
                bind_inventory,
            )
        };
        ExitCode::from(finish::<Value, _, _>(check(), &mut ()))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn cached(owners:&Option<Owners>)->Option<Owned> {
        match owners {Some(m)=>Some(m.deep_view()),None=>None}
    }

    spec fn scope_lane<V:PendingValue>(input:&V,rows:Items<V>,lane:usize,prior:Option<Owned>,roots:Seq<Name>)->Result<(Owned,Seq<Name>),V::Fault> {
        let lookup=match prior { Some(m)=>Ok(m),None=>owner_map(rows,Map::empty()) };
        match lookup {
            Err(e)=>Err(e),
            Ok(by_name)=>match parsed(input.at("lanes"@).by_index(lane)) {
                Err(e)=>Err(e),
                Ok(shards)=>match cold_children(input,by_name,Map::empty(),shards,(false,roots)) {
                    Err(e)=>Err(e),
                    Ok(next)=>Ok((by_name,next.1)),
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        scope_lane(input,V::ordered(units),lane,cached(old(owners)),labels(old(roots)@))==
            match out {
                Err(e)=>Err(e),
                Ok(())=>Ok((cached(final(owners))->Some_0,labels(final(roots)@))),
            },
        out.is_ok() ==> cached(final(owners)).is_some(),
    ))]
    fn scope_shards<'a, V: Entries<'a>>(
        input: &V,
        units: &'a V::Rows,
        lane: usize,
        owners: &mut Option<Owners<'a>>,
        roots: &mut Vec<&'a str>,
    ) -> Checked<V, ()> {
        if owners.is_none() {
            *owners = Some(member_owners::<V>(units)?);
        }
        let Some(by_name) = owners.as_ref() else {
            return Err(V::error("missing compiler owners"));
        };
        // Include assembled pieces: their receipts identify physical splits on retry.
        let shards = names(input.field("lanes").element(lane))?;
        group_roots(input, by_name, None, shards, false, roots)?;
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Assignment=(Option<Owned>,Set<Name>,Seq<Name>);

    spec fn scoped_assignment<V:PendingValue>(
        input:&V,units:Items<V>,by_unit:bool,by_lane:bool,values:Seq<V>,state:Assignment
    )->Result<Assignment,V::Fault>
        decreases values.len()
    {
        if values.len()==0 {Ok(state)}
        else if by_unit {
            match values[0].as_name() {
                None=>Err(V::message("expected compiler name"@)),
                Some(key)=>scoped_assignment(input,units,by_unit,by_lane,values.drop_first(),
                    (state.0,state.1.insert(key@),state.2.push(key@))),
            }
        } else if by_lane {
            match values[0].unsigned() {
                None=>Err(V::message("invalid compiler lane"@)),
                Some(index)=>if index>usize::MAX {Err(V::too_large())}
                else {
                    match scope_lane(input,units,index as usize,state.0,state.2) {
                        Err(e)=>Err(e),
                        Ok((by_name,roots))=>scoped_assignment(input,units,by_unit,by_lane,values.drop_first(),
                            (Some(by_name),state.1.insert(V::decimal_key(index)),roots)),
                    }
                }
            }
        } else {Ok(state)}
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        scoped_assignment(input,V::ordered(units),by_unit,by_lane,values@,(cached(old(owners)),Set::empty(),Seq::empty()))==
            match out {Err(e)=>Err(e),Ok((distinct,roots))=>Ok((cached(final(owners)),distinct.deep_view(),labels(roots@)))},
    ))]
    fn scope_roots<'a, V: Entries<'a>>(
        input: &V,
        units: &'a V::Rows,
        owners: &mut Option<Owners<'a>>,
        by_unit: bool,
        by_lane: bool,
        values: &'a [V],
    ) -> Checked<V, (BTreeSet<String>, Vec<&'a str>)> {
        let mut roots = Vec::new();
        let mut distinct = BTreeSet::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(values@.skip(0)==values@);
            vstd::assert_seqs_equal!(labels(roots@),Seq::<Name>::empty());
            vstd::assert_sets_equal!(distinct.deep_view(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=values.len(),
                scoped_assignment(input,V::ordered(units),by_unit,by_lane,values@.skip(i as int),(cached(owners),distinct.deep_view(),labels(roots@)))==
                scoped_assignment(input,V::ordered(units),by_unit,by_lane,values@,(cached(old(owners)),Set::empty(),Seq::empty())),
            decreases values.len()-i,
        ))]
        while i < values.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(values@.skip(i as int)[0]==values@[i as int]);
                assert(values@.skip(i as int).drop_first()==values@.skip(i+1));
            }
            let value = &values[i];
            if by_unit {
                let key = text(value)?;
                V::insert_key(&mut distinct, key.to_string());
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(labels(roots@.push(key)),labels(roots@).push(key@));}
                roots.push(key);
            } else if by_lane {
                let Some(index) = value.number() else {
                    return Err(V::error("invalid compiler lane"));
                };
                let lane = V::to_index(index)?;
                V::insert_key(&mut distinct, V::decimal(lane as u64));
                scope_shards(input, units, lane, owners, &mut roots)?;
            }
            i += 1;
        }
        Ok((distinct, roots))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn phase_is<V:PendingValue>(phase:&V,key:Name)->bool {
        match phase.as_name() {Some(s)=>s@==key,None=>false}
    }

    spec fn one_scope<V:PendingValue>(input:&V,units:Items<V>,graph:Map<Name,V>,
        received:Set<Name>,prior:Option<Owned>,group:&V)->Result<(Option<Owned>,Seq<Name>),V::Fault> {
        match group.as_list() {
            None=>Err(V::message("invalid compiler group"@)),
            Some(pair)=>if pair@.len()!=2 {Err(V::message("expected phase and assignment"@))}
            else {
                let by_unit=phase_is(&pair@[0],"units"@);
                let by_lane=phase_is(&pair@[0],"shards"@);
                match pair@[1].as_list() {
                    None=>Err(V::message("missing assignment"@)),
                    Some(xs)=>match scoped_assignment(input,units,by_unit,by_lane,xs@,(prior,Set::empty(),Seq::empty())) {
                        Err(e)=>Err(e),
                        Ok((owners,distinct,roots))=>if xs@.len()==0 || xs@.len()!=distinct.len() || by_unit==by_lane {
                            Err(V::message("invalid receipt assignment"@))
                        } else {
                            match walk(graph,roots,Set::empty()) {
                                Err(e)=>Err(e),
                                Ok(needed)=>Ok((owners,V::sorted_units(needed.intersect(received)))),
                            }
                        }
                    }
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        one_scope(input,V::ordered(units),V::table(units),received.deep_view(),cached(old(owners)),group)==
            match out {Err(e)=>Err(e),Ok(xs)=>Ok((cached(final(owners)),xs.deep_view()))},
        out matches Ok(xs) ==> xs.deep_view().no_duplicates() && xs.deep_view().to_set().subset_of(received.deep_view()),
    ))]
    fn group_scope<'a, V: Entries<'a>>(
        input: &V,
        units: &'a V::Rows,
        received: &Needed<'a>,
        owners: &mut Option<Owners<'a>>,
        group: &'a V,
    ) -> Checked<V, Vec<&'a str>> {
        let Some(pair) = group.list() else {
            return Err(V::error("invalid compiler group"));
        };
        if pair.len() != 2 {
            return Err(V::error("expected phase and assignment"));
        }
        let Some(assignment) = pair[1].list() else {
            return Err(V::error("missing assignment"));
        };
        let (by_unit, by_lane) = match pair[0].string() {
            Some(s) => (s == "units", s == "shards"),
            None => (false, false),
        };
        let (distinct, roots) = scope_roots(input, units, owners, by_unit, by_lane, assignment)?;
        if !valid_scope(
            assignment.len(),
            V::distinct_count(&distinct),
            by_unit,
            by_lane,
        ) {
            return Err(V::error("invalid receipt assignment"));
        }
        let needed = ancestors::<V>(units, roots)?;
        Ok(V::intersect(&needed, received))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn group_scopes<V:PendingValue>(input:&V,units:Items<V>,graph:Map<Name,V>,
        received:Set<Name>,prior:Option<Owned>,groups:Seq<V>,done:Seq<Seq<Name>>)->Result<V,V::Fault>
        decreases groups.len()
    {
        if groups.len()==0 {Ok(V::scope_output(done))}
        else {
            match one_scope(input,units,graph,received,prior,&groups[0]) {
                Err(e)=>Err(e),
                Ok((owners,scope))=>group_scopes(input,units,graph,received,owners,groups.drop_first(),done.push(scope)),
            }
        }
    }

    spec fn requested_scopes<'a,V:Entries<'a>>(input:&'a V)->Result<V,V::Fault> {
        match input.at("units"@).as_rows() {
            None=>Err(V::message("expected compiler map"@)),
            Some(units)=>match parsed(input.at("received"@)) {
                Err(e)=>Err(e),
                Ok(xs)=>match input.at("groups"@).as_list() {
                    None=>Err(V::message("missing compiler groups"@)),
                    Some(groups)=>if groups@.len()==0 || groups@.len()>256 || xs.len()!=labels(xs).to_set().len() {
                        Err(V::message("invalid compiler scope request"@))
                    } else {
                        group_scopes(input,V::ordered(units),V::table(units),labels(xs).to_set(),None,groups@,Seq::empty())
                    }
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out==requested_scopes(input),
    ))]
    fn receipt_scopes<'a, V: Entries<'a>>(input: &'a V) -> Checked<V, V> {
        let units = rows(input.field("units"))?;
        let receipts = names(input.field("received"))?;
        let received = V::receipt_set(&receipts);
        let Some(groups) = input.field("groups").list() else {
            return Err(V::error("missing compiler groups"));
        };
        if !scope_request(groups.len(), receipts.len(), received.len()) {
            return Err(V::error("invalid compiler scope request"));
        }
        let mut owners = None;
        let mut scopes = Vec::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(groups@.skip(0)==groups@);
            vstd::assert_seqs_equal!(scopes.deep_view(),Seq::<Seq<Name>>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=groups.len(),
                group_scopes(input,V::ordered(units),V::table(units),received.deep_view(),cached(&owners),
                    groups@.skip(i as int),scopes.deep_view())==requested_scopes(input),
            decreases groups.len()-i,
        ))]
        while i < groups.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(groups@.skip(i as int)[0]==groups@[i as int]);
                assert(groups@.skip(i as int).drop_first()==groups@.skip(i+1));
            }
            let scope = group_scope(input, units, &received, &mut owners, &groups[i])?;
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Seq<Seq<Name>>> = verus_exec_expr!(Ghost(scopes.deep_view()));
            scopes.push(scope);
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(scopes.deep_view(),prev@.push(scope.deep_view()));}
            i += 1;
        }
        Ok(V::scopes(scopes))
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary dea107f482a5a0cf0cc2aff05bd7ec4577492820214a5be7b86d257c41e17c0b Read and decode the native JSON input for receipt_scopes, converting the verified write_result status to ExitCode.
    pub fn scope_command(path: &OsString) -> ExitCode {
        let select = || receipt_scopes::<Value>(&serde_json::from_slice(&std::fs::read(path)?)?);
        ExitCode::from(write_result(select(), &mut ()))
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 06218b87f70567c316d24d54413e713c522732c83fc9324061aa723744e06db0 Pass native OS arguments to lane_layout in layout-only mode and convert the verified write_result status into ExitCode.
    pub fn lane_command(args: &[OsString]) -> ExitCode {
        ExitCode::from(write_result(
            lane_layout(args, false, &mut Published, &mut Published),
            &mut (),
        ))
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 056df1b4c2adc6b78a5bf878f1a49b39fbf6dc7fe402c72fc41efee7873fcef1 Pass native OS arguments to lane_layout in worker mode and convert the verified write_result status into ExitCode.
    pub fn worker_command(args: &[OsString]) -> ExitCode {
        ExitCode::from(write_result(
            lane_layout(args, true, &mut Published, &mut Published),
            &mut (),
        ))
    }

    // A lane layout can have units and seeds without a worker snapshot.
    // Preserve its checkout launcher. Once any snapshot field is present,
    // validate in Rust unless the checkout owns extra or shared outputs.
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn overlay_items<V:PendingValue>(xs:Items<V>)->bool
        decreases xs.len()
    {
        xs.len()>0 && ((xs[0].1.as_list() matches Some(a) && a.len()==7 &&
            ((a[3].as_list() matches Some(extra) && extra.len()>0)
            || (a[5].as_list() matches Some(shared) && shared.len()>0)))
            || overlay_items(xs.drop_first()))
    }
    spec fn ordinary_dag<V:for<'a> Entries<'a>>(plan:&V)->bool {
        let dag = plan.at("compiler_dag"@);
        (dag.item("environment"@).is_some() || dag.item("files"@).is_some() || dag.item("modules"@).is_some())
        && match dag.at("modules"@).as_rows() {
            None=>true,
            Some(rows)=>!overlay_items(V::ordered(rows)),
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==ordinary_dag(plan)))]
    fn ordinary_historical_dag<V: for<'a> Entries<'a>>(plan: &V) -> bool {
        let dag = plan.field("compiler_dag");
        if dag.lookup("environment").is_none()
            && dag.lookup("files").is_none()
            && dag.lookup("modules").is_none()
        {
            return false;
        }
        let Some(modules) = dag.field("modules").object() else {
            return true;
        };
        let mut it = V::entries(modules);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant *dag==*plan.at("compiler_dag"@),
                dag.item("environment"@).is_some() || dag.item("files"@).is_some() || dag.item("modules"@).is_some(),
                dag.at("modules"@).as_rows()==Some(modules),
                overlay_items(V::remaining(&it))==overlay_items(V::ordered(modules)),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((_, row)) = V::next(&mut it) else {
                return true;
            };
            if let Some(a) = row.list() {
                if a.len() == 7 {
                    if let Some(extra) = a[3].list() {
                        if !extra.is_empty() {
                            return false;
                        }
                    }
                    if let Some(shared) = a[5].list() {
                        if !shared.is_empty() {
                            return false;
                        }
                    }
                }
            }
        }
    }

    #[cfg_attr(not(verus_keep_ghost), derive(Debug))]
    struct BatchPlan<V> {
        source: String,
        plan: V,
        coherent: bool,
        ordinary: bool,
    }

    type BatchInput<V> = (BatchPlan<V>, Vec<usize>);

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Assignments<V:PendingValue>:Checkout<V>{
        fn assignment(&mut self,path:&Self::Arg)->(r:Checked<V,Vec<usize>>)
            ensures final(self).log()==old(self).log().push(Observation::Assignment(Self::raw(path),r));
    }
    spec fn requested_mode<V:PendingValue>(plan:&V,requested:Seq<usize>,count:nat)->Checked<V,bool>{
        if requested.len()==0 || requested.to_set().len()!=requested.len()
            || !(forall|n:usize| #[trigger] requested.to_set().contains(n) ==> n<count) {
            Err(V::message("invalid assigned compiler batch"@))
        } else {
            match plan.at("compiler_dag"@).item("coherent"@) {
                None=>Ok(false),
                Some(v)=>match v.boolean(){
                    None=>Err(V::message("invalid compiler assembly mode"@)),
                    Some(b)=>Ok(b),
                }
            }
        }
    }

    spec fn batch_read<V:for<'a> Entries<'a>,C:Assignments<V>>(args:Seq<C::Arg>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        out:Checked<V,BatchInput<V>>)->bool{
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& if args.len()!=4 {
            log==prefix && out==Err(V::message("usage: run-compiler-shard-batch PLAN ASSIGNMENT RECEIPTS RESULT"@))
        } else {
            i<log.len() && match log[i] {
                Observation::Plan(file,r)=>file==C::raw(&args[0]) && match r {
                    Err(e)=>log.len()==i+1 && out==Err(e),
                    Ok((source,p))=>match p.at("lanes"@).as_list(){
                        None=>log.len()==i+1 && out==Err(V::message("missing compiler lanes"@)),
                        Some(lanes)=>log.len()==i+2 && match log[i+1] {
                            Observation::Assignment(a,r)=>a==C::raw(&args[1]) && match r {
                                Err(e)=>out==Err(e),
                                Ok(xs)=>out==match requested_mode(&p,xs@,lanes@.len()) {
                                    Err(e)=>Err(e),
                                    Ok(b)=>Ok((BatchPlan{source:source,plan:p,coherent:b,ordinary:!b && ordinary_dag(&p)},xs)),
                                }
                            },
                            _=>false,
                        }
                    }
                },
                _=>false,
            }
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Assignments<V: PendingValue>: Checkout<V> {
        fn assignment(&mut self, path: &Self::Arg) -> Checked<V, Vec<usize>>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Assignments<Value> for Published {
        // verus-boundary 012108e950a68c771eceace52bdac1b24af53616ccee69c6bb29f4ce7c9c88c1 Read and deserialize the assigned lane indices as the original ordered Vec<usize>, preserving native I/O and decoding errors.
        fn assignment(&mut self, path: &OsString) -> Result<Vec<usize>> {
            Ok(serde_json::from_slice(&std::fs::read(path)?)?)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==requested_mode(plan,requested@,count as nat),
        out.is_ok() ==> requested.len()>0,
    ))]
    fn batch_mode<V: PendingValue>(
        plan: &V,
        requested: &Vec<usize>,
        count: usize,
    ) -> Checked<V, bool> {
        let unique = V::requested_set(requested);
        let last = match V::last_lane(&unique) {
            None => 0,
            Some(n) => n,
        };
        if !assigned_batch(requested.len(), unique.len(), last, count) {
            return Err(V::error("invalid assigned compiler batch"));
        }
        match plan.field("compiler_dag").lookup("coherent") {
            None => Ok(false),
            Some(v) => match v.as_mode() {
                Some(b) => Ok(b),
                None => Err(V::error("invalid compiler assembly mode")),
            },
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        batch_read::<V,C>(args@,old(io).log(),final(io).log(),out),
        out matches Ok((_,xs)) ==> args.len()==4 && xs@.len()>0,
    ))]
    fn batch_input<V: for<'a> Entries<'a>, C: Assignments<V>>(
        args: &[C::Arg],
        io: &mut C,
    ) -> Checked<V, BatchInput<V>> {
        if args.len() != 4 {
            return Err(V::error(
                "usage: run-compiler-shard-batch PLAN ASSIGNMENT RECEIPTS RESULT",
            ));
        }
        let (source, plan) = io.checked(&args[0])?;
        let Some(lanes) = plan.field("lanes").list() else {
            return Err(V::error("missing compiler lanes"));
        };
        let requested = io.assignment(&args[1])?;
        let coherent = batch_mode(&plan, &requested, lanes.len())?;
        let ordinary = !coherent && ordinary_historical_dag(&plan);
        Ok((BatchPlan { source, plan, coherent, ordinary }, requested))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Historical<V:PendingValue>:Recovery<V> {
        fn kind(&mut self,path:&str)->(r:Checked<V,(bool,bool)>)
            ensures final(self).log()==old(self).log().push(Observation::Metadata(path@,r));
        fn manifest(&mut self,path:&str)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Manifest(path@,r));
        fn stamp(&mut self,path:&str)->(r:Checked<V,String>)
            ensures final(self).log()==old(self).log().push(Observation::Stamp(path@,r));
    }
    spec fn files_checked<V:PendingValue>(paths:Seq<Name>,directories:bool,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,out:Checked<V,()>)->bool
        decreases paths.len()
    {
        let i=prefix.len() as int;
        if paths.len()==0 {log==prefix && out==Ok(())}
        else {
            prefix.is_prefix_of(log) && i<log.len() && match log[i]{
                Observation::Metadata(p,r)=>p==paths[0] && match r{
                    Err(e)=>log.len()==i+1 && out==Err(e),
                    Ok((dir,file))=>if directories && !dir {
                        log.len()==i+1 && out==Err(V::message("invalid historical compiler directory"@))
                    } else if !directories && !file {
                        log.len()==i+1 && out==Err(V::message("invalid historical compiler input"@))
                    } else {
                        files_checked(paths.drop_first(),directories,prefix.push(log[i]),log,out)
                    }
                },
                _=>false,
            }
        }
    }
    spec fn digest_checked<V:PendingValue>(prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,out:Checked<V,()>)->bool {
        let i=prefix.len() as int;
        prefix.is_prefix_of(log) && i<log.len() && match log[i] {
            Observation::Manifest(p,r)=>p=="Meta/tools-release.json"@ && match r{
                Err(e)=>log.len()==i+1 && out==Err(e),
                Ok(manifest)=>match manifest.at("sha256"@).as_name(){
                    None=>log.len()==i+1 && out==Err(V::message("expected compiler name"@)),
                    Some(digest)=>log.len()==i+2 && match log[i+1] {
                        Observation::Stamp(s,r)=>s=="tools/.release-sha256"@ && out==match r {
                            Err(e)=>Err(e),
                            Ok(value)=>if valid_id(digest@) && value@==digest@ {Ok(())}
                                else {Err(V::message("unmatched historical compiler worker"@))},
                        },
                        _=>false,
                    }
                }
            },
            _=>false,
        }
    }
    spec fn historical_files<V:PendingValue>(script:Name,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,out:Checked<V,()>)->bool {
        let files=seq!["Meta/tools-release.json"@,"tools/.release-sha256"@,script];
        (out.is_err() && files_checked(files,false,prefix,log,out))
        || exists|seen:Seq<Observation<V>>| #[trigger] files_checked(files,false,prefix,seen,Ok(())) && digest_checked(seen,log,out)
    }
    spec fn history<V:PendingValue>(coherent:bool,script:Name,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,out:Checked<V,()>)->bool{
        let dirs=seq!["Meta"@,"tools"@,"tools/scripts"@,"tools/scripts/worktree"@];
        if coherent {log==prefix && out==Ok(())}
        else {(out.is_err() && files_checked(dirs,true,prefix,log,out))
            || exists|seen:Seq<Observation<V>>| #[trigger] files_checked(dirs,true,prefix,seen,Ok(())) && historical_files(script,seen,log,out)}
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Historical<V: PendingValue>: Recovery<V> {
        fn kind(&mut self, path: &str) -> Checked<V, (bool, bool)>;
        fn manifest(&mut self, path: &str) -> Checked<V, V>;
        fn stamp(&mut self, path: &str) -> Checked<V, String>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Historical<Value> for Published {
        // verus-boundary 0e394a30c65396decdde4a4a213b6a9d41421849c41c6a602d0fa56f9049a666 Read std symlink_metadata once and expose both directory and regular-file observations without following links.
        fn kind(&mut self, path: &str) -> Result<(bool, bool)> {
            let meta = std::fs::symlink_metadata(path)?;
            Ok((meta.is_dir(), meta.is_file()))
        }
        // verus-boundary 12ce6f7c8fcaef1a63ada84b68093060118a0648c5dbb7c03f1d3678f26f6a2d Read the release manifest file and decode it as a serde_json value.
        fn manifest(&mut self, path: &str) -> Result<Value> {
            Ok(serde_json::from_slice(&std::fs::read(path)?)?)
        }
        // verus-boundary 0211cf991280b7109f893c3b8ef2d2879836777b463ee9662610b8324fdbefab Read the installed stamp as UTF-8 and return the trimmed string without testing its contents.
        fn stamp(&mut self, path: &str) -> Result<String> {
            Ok(std::fs::read_to_string(path)?.trim().to_owned())
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        files_checked(labels(paths@),directories,old(io).log(),final(io).log(),out),
    ))]
    fn check_paths<V: PendingValue, C: Historical<V>>(
        paths: &[&str],
        directories: bool,
        io: &mut C,
    ) -> Checked<V, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(labels(paths@).skip(0)==labels(paths@));}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=paths.len(),forall|log:Seq<Observation<V>>,r:Checked<V,()>|
                #[trigger] files_checked(labels(paths@).skip(i as int),directories,io.log(),log,r)
                ==>files_checked(labels(paths@),directories,old(io).log(),log,r),
            decreases paths.len()-i,
        ))]
        while i < paths.len() {
            #[cfg(verus_keep_ghost)]
            let pre: Ghost<Seq<Observation<V>>> = verus_exec_expr!(Ghost(io.log()));
            let state = io.kind(paths[i]);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(labels(paths@).skip(i as int)[0]==paths@[i as int]@);
                assert(labels(paths@).skip(i as int).drop_first()==labels(paths@).skip(i+1));
                assert forall|log:Seq<Observation<V>>,r:Checked<V,()>|
                    #[trigger] files_checked(labels(paths@).skip(i+1),directories,io.log(),log,r)
                    && (state matches Ok((d,f)) && (if directories {d} else {f}))
                    implies files_checked(labels(paths@),directories,old(io).log(),log,r) by {
                    assert(io.log().is_prefix_of(log));
                    assert(pre@.is_prefix_of(log));
                    assert(log[pre@.len() as int]==io.log().last());
                    assert(files_checked(labels(paths@).skip(i as int),directories,pre@,log,r));
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let suffix=labels(paths@).skip(i as int);
                match &state {
                    Err(e)=>assert(files_checked(suffix,directories,pre@,io.log(),Err(*e))),
                    Ok((d,f))=>{
                        let (dir,file)=(*d,*f);
                        if directories && !dir {assert(files_checked(suffix,directories,pre@,io.log(),Err(V::message("invalid historical compiler directory"@))));}
                        if !directories && !file {assert(files_checked(suffix,directories,pre@,io.log(),Err(V::message("invalid historical compiler input"@))));}
                    }
                }
            }
            let (dir, file) = state?;
            if directories && !dir {
                return Err(V::error("invalid historical compiler directory"));
            }
            if !directories && !file {
                return Err(V::error("invalid historical compiler input"));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(files_checked(labels(paths@).skip(i as int),directories,io.log(),io.log(),Ok(()))); }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        history(coherent,script@,old(io).log(),final(io).log(),out),
    ))]
    fn check_history<V: PendingValue, C: Historical<V>>(
        coherent: bool,
        script: &str,
        io: &mut C,
    ) -> Checked<V, ()> {
        if !coherent {
            let pin = "Meta/tools-release.json";
            let stamp = "tools/.release-sha256";
            let dirs = ["Meta", "tools", "tools/scripts", "tools/scripts/worktree"];
            let files = [pin, stamp, script];
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(labels(dirs@),seq!["Meta"@,"tools"@,"tools/scripts"@,"tools/scripts/worktree"@]);
                vstd::assert_seqs_equal!(labels(files@),seq!["Meta/tools-release.json"@,"tools/.release-sha256"@,script@]);
            }
            check_paths(&dirs, true, io)?;
            check_paths(&files, false, io)?;
            let manifest = io.manifest(pin)?;
            let digest = text(manifest.field("sha256"))?;
            let valid = crate::publication_policy::lowercase_hex(digest.as_bytes(), 64);
            let installed = io.stamp(stamp)?;
            if !historical_worker(coherent, valid, installed.as_str() == digest) {
                return Err(V::error("unmatched historical compiler worker"));
            }
        }
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait ReceiptFiles<V:PendingValue>:Checkout<V>{
        type Scratch;
        spec fn parent_of(path:&Self::Arg)->Option<Self::Arg>;
        spec fn folder(handle:&Self::Scratch)->Seq<u8>;
        spec fn joined(handle:&Self::Scratch,file:Name)->Self::Arg;
        fn absolute(&mut self,path:&Self::Arg)->(r:Checked<V,Self::Arg>)
            ensures final(self).log()==old(self).log().push(Observation::Absolute(Self::raw(path),match r {Err(e)=>Err(e),Ok(p)=>Ok(Self::raw(&p))}));
        fn exists(&mut self,path:&Self::Arg)->(r:Checked<V,bool>)
            ensures final(self).log()==old(self).log().push(Observation::Exists(Self::raw(path),r));
        fn parent(path:&Self::Arg)->(r:Option<Self::Arg>) ensures r==Self::parent_of(path);
        fn scratch(&mut self,dir:&Self::Arg,name:&str)->(r:Checked<V,Self::Scratch>)
            ensures final(self).log()==old(self).log().push(Observation::Scratch(Self::raw(dir),name@,match r {Err(e)=>Err(e),Ok(s)=>Ok(Self::folder(&s))}));
        fn temporary(handle:&Self::Scratch,file:&str)->(r:Self::Arg)
            ensures r==Self::joined(handle,file@);
        fn write_receipt(&mut self,path:&Self::Arg,receipt:&V)->(r:Checked<V,()>)
            ensures final(self).log()==old(self).log().push(Observation::Write(Self::raw(path),*receipt,r));
        fn link(&mut self,from:&Self::Arg,to:&Self::Arg)->(r:Checked<V,()>)
            ensures final(self).log()==old(self).log().push(Observation::Link(Self::raw(from),Self::raw(to),r));
    }

    spec fn receipt_open<V:PendingValue,C:ReceiptFiles<V>>(path:&C::Arg,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        out:Checked<V,(C::Arg,C::Scratch)>)->bool{
        let i=prefix.len() as int;
        prefix.is_prefix_of(log) && i<log.len() && match log[i]{
            Observation::Absolute(a,r)=>a==C::raw(path) && match r{
                Err(e)=>log.len()==i+1 && out==Err(e),
                Ok(dest)=>log.len()>=i+2 && match log[i+1]{
                    Observation::Exists(b,r)=>b==dest && match r{
                        Err(e)=>log.len()==i+2 && out==Err(e),
                        Ok(true)=>log.len()==i+2 && out==Err(V::message("compiler batch receipt already exists"@)),
                        Ok(false)=>exists|result:C::Arg| #[trigger] C::raw(&result)==dest &&
                            match C::parent_of(&result){
                                None=>log.len()==i+2 && out==Err(V::message("missing receipt parent"@)),
                                Some(dir)=>log.len()==i+3 && match log[i+2]{
                                    Observation::Scratch(d,name,r)=>d==C::raw(&dir) && name=="batch"@ && match out {
                                        Err(e)=>r==Err(e),
                                        Ok((p,s))=>p==result && r==Ok(C::folder(&s)),
                                    },
                                    _=>false,
                                }
                            }
                    },
                    _=>false,
                }
            },
            _=>false,
        }
    }

    spec fn receipt_closed<V:PendingValue,C:ReceiptFiles<V>>(source:&String,requested:usize,completed:Seq<usize>,result:&C::Arg,
        scratch:&C::Scratch,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,out:Checked<V,V>)->bool{
        let i=prefix.len() as int;
        let json=V::batch_json(completed);
        let temp=C::raw(&C::joined(scratch,"result.json"@));
        prefix.is_prefix_of(log) && i<log.len() && match log[i]{
            Observation::Verify(s,r)=>s==source@ && match r{
                Err(e)=>log.len()==i+1 && out==Err(e),
                Ok(())=>if requested==0 || requested!=completed.len() {
                    log.len()==i+1 && out==Err(V::message("incomplete compiler batch"@))
                }else{
                    log.len()>=i+2 && match log[i+1]{
                        Observation::Write(p,v,r)=>p==temp && v==json && match r {
                            Err(e)=>log.len()==i+2 && out==Err(e),
                            Ok(())=>log.len()==i+3 && match log[i+2]{
                                Observation::Link(from,to,r)=>from==temp && to==C::raw(result)
                                    && out==match r{Err(e)=>Err(e),Ok(())=>Ok(json)},
                                _=>false,
                            }
                        },
                        _=>false,
                    }
                }
            },
            _=>false,
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait ReceiptFiles<V: PendingValue>: Checkout<V> {
        type Scratch;
        fn absolute(&mut self, path: &Self::Arg) -> Checked<V, Self::Arg>;
        fn exists(&mut self, path: &Self::Arg) -> Checked<V, bool>;
        fn parent(path: &Self::Arg) -> Option<Self::Arg>;
        fn scratch(&mut self, dir: &Self::Arg, name: &str) -> Checked<V, Self::Scratch>;
        fn temporary(handle: &Self::Scratch, file: &str) -> Self::Arg;
        fn write_receipt(&mut self, path: &Self::Arg, receipt: &V) -> Checked<V, ()>;
        fn link(&mut self, from: &Self::Arg, to: &Self::Arg) -> Checked<V, ()>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl ReceiptFiles<Value> for Published {
        type Scratch = crate::module_promotion::runtime::Scratch;
        // verus-boundary 7d06e9024525757cb2d9b981328f49bec1c3df870e6f3ce6d3a0b38c99722fc8 Forward std::path::absolute and preserve the native path bytes.
        fn absolute(&mut self, path: &OsString) -> Result<OsString> {
            Ok(std::path::absolute(path)?.into_os_string())
        }
        // verus-boundary 59adb599fff2faecf89467ba1f44d8c79afdd9beb674de42a80d6fdec40705a2 Observe std::path::Path::try_exists including errors. The caller decides whether to proceed.
        fn exists(&mut self, path: &OsString) -> Result<bool> {
            Ok(std::path::Path::new(path).try_exists()?)
        }
        // verus-boundary b775768b39e6757bd7328742399bb9d0ed2e421e8e0e0d782b36e710621c63c0 Borrow the native path parent and return its OS string, preserving missing parents.
        fn parent(path: &OsString) -> Option<OsString> {
            std::path::Path::new(path)
                .parent()
                .map(|p| p.as_os_str().to_owned())
        }
        // verus-boundary a5fb5456d809c61968b0629d54bae57b9aa8973248972dccbd0ce0a9be8c563c Forward Scratch::named with the supplied parent directory and prefix, keeping the scratch guard alive.
        fn scratch(&mut self, dir: &OsString, name: &str) -> Result<Self::Scratch> {
            Self::Scratch::named(std::path::Path::new(dir), name)
        }
        // verus-boundary 5a89ebe85bdc44901ca8fd559ecb019c2138609acea8f9a540d9b5a5d1374ad4 Join the scratch directory with the supplied temporary file name using native path semantics.
        fn temporary(handle: &Self::Scratch, file: &str) -> OsString {
            handle.0.join(file).into_os_string()
        }
        // verus-boundary 563a7b0a5f01dd076bb4c6aa07a3974a44d0b652872fde2146e7253486b8320d Serialize the supplied JSON with serde_json::to_vec and write the bytes to the supplied temporary path.
        fn write_receipt(&mut self, path: &OsString, receipt: &Value) -> Result<()> {
            Ok(std::fs::write(path, serde_json::to_vec(receipt)?)?)
        }
        // verus-boundary 03d817678b1335aea075c430162064f85a7cf03197c7cfb74df069f61e70b560 Forward std::fs::hard_link with the temporary and final paths and report any OS error.
        fn link(&mut self, from: &OsString, to: &OsString) -> Result<()> {
            Ok(std::fs::hard_link(from, to)?)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        receipt_open::<V,C>(path,old(io).log(),final(io).log(),out),
    ))]
    fn begin_receipt<V: PendingValue, C: ReceiptFiles<V>>(
        path: &C::Arg,
        io: &mut C,
    ) -> Checked<V, (C::Arg, C::Scratch)> {
        let result = io.absolute(path)?;
        if io.exists(&result)? {
            return Err(V::error("compiler batch receipt already exists"));
        }
        let Some(dir) = C::parent(&result) else {
            return Err(V::error("missing receipt parent"));
        };
        let scratch = io.scratch(&dir, "batch")?;
        Ok((result, scratch))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        receipt_closed::<V,C>(source,requested,completed@,result,scratch,old(io).log(),final(io).log(),out),
    ))]
    fn finish_receipt<V: PendingValue, C: ReceiptFiles<V>>(
        source: &String,
        requested: usize,
        completed: &Vec<usize>,
        result: &C::Arg,
        scratch: &C::Scratch,
        io: &mut C,
    ) -> Checked<V, V> {
        io.verify(source.as_str())?;
        if !complete_batch(requested, completed.len()) {
            return Err(V::error("incomplete compiler batch"));
        }
        let receipt = V::completed_lanes(completed);
        let temporary = C::temporary(scratch, "result.json");
        io.write_receipt(&temporary, &receipt)?;
        io.link(&temporary, result)?;
        Ok(receipt)
    }

    type CountsForLane = (usize, usize);

    #[cfg(verus_keep_ghost)]
    verus! {
    trait HistoricalPublication<V:PendingValue>:Publication<V> {
        fn recover_matrix(&mut self,source:&str,index:&V,query:&V)->(r:Checked<V,Vec<String>>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::RecoverMatrix(source@,*index,*query,r));
        fn compile_matrix(&mut self,modules:&V,roots:&Vec<String>)->(r:Checked<V,()>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::CompileMatrix(*modules,roots.deep_view(),r));
        fn save_matrix(&mut self,plan:&V,modules:&V,group:&String,lane:&Self::Arg)->(r:Checked<V,V>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::SaveMatrix(*plan,*modules,group@,*lane,r));
        fn prepare_output(&mut self,dir:&Self::Arg)->(r:Checked<V,()>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Output(*dir,r));
        fn validate(&mut self,plan:&V,raw:&V)->(r:Checked<V,V>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Validate(*plan,*raw,r));
        fn install_old(&mut self,archive:&Self::Archive,modules:&V,installed:&mut Vec<String>,members:&[String])->(r:Checked<V,usize>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::InstallOld(*archive,*modules,old(installed)@,members@,final(installed)@,r));
        fn publish_old(&mut self,plan:&V,checked:&V,modules:&V,group:&String,lane:&Self::Arg)->(r:Checked<V,V>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::PublishOld(*plan,*checked,*modules,group@,*lane,r));
        fn free(&mut self)->(r:Checked<V,u64>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Free(r));
        fn clear(&mut self,installed:&[String],modules:&V)->(r:Checked<V,()>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Clear(installed@,*modules,r));
        fn checkpoint(&mut self,dir:&Self::Arg,counts:CountsForLane)->(r:Checked<V,()>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Checkpoint(*dir,counts,r));
        fn report(&mut self,counts:CountsForLane)->(r:Checked<V,()>)
            ensures final(self).steps()==old(self).steps().push(PublishStep::Report(counts,r));
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait HistoricalPublication<V: PendingValue>: Publication<V> {
        fn recover_matrix(&mut self, source: &str, index: &V, query: &V) -> Checked<V, Vec<String>>;
        fn compile_matrix(&mut self, modules: &V, roots: &Vec<String>) -> Checked<V, ()>;
        fn save_matrix(&mut self, plan: &V, modules: &V, group: &String, lane: &Self::Arg) -> Checked<V, V>;
        fn prepare_output(&mut self, dir: &Self::Arg) -> Checked<V, ()>;
        fn validate(&mut self, plan: &V, raw: &V) -> Checked<V, V>;
        fn install_old(&mut self, archive: &Self::Archive, modules: &V, installed: &mut Vec<String>, members: &[String]) -> Checked<V, usize>;
        fn publish_old(&mut self, plan: &V, checked: &V, modules: &V, group: &String, lane: &Self::Arg) -> Checked<V, V>;
        fn free(&mut self) -> Checked<V, u64>;
        fn clear(&mut self, installed: &[String], modules: &V) -> Checked<V, ()>;
        fn checkpoint(&mut self, dir: &Self::Arg, counts: CountsForLane) -> Checked<V, ()>;
        fn report(&mut self, counts: CountsForLane) -> Checked<V, ()>;
    }

    #[cfg(not(verus_keep_ghost))]
    impl HistoricalPublication<Value> for Published {
        // verus-boundary 96ae0aa0849dd07a78d1d2618ea8330a9461f355aa1dffc5bb916c5e6d375721 Forward the exact index and scoped request to the ordinary physical compiler reader.
        fn recover_matrix(&mut self, source: &str, index: &Value, query: &Value) -> Result<Vec<String>> {
            crate::module_promotion::runtime::restore_matrix(source, index, query)
        }
        // verus-boundary ddf82ee5d560aa0eef18237ada1c3d7df34c2cf4b28c8ebe0521af8f4e66cb61 Bind the native process status to the original Lake root batcher on the supplied checkout.
        fn compile_matrix(&mut self, modules: &Value, roots: &Vec<String>) -> Result<()> {
            crate::assigned_units::runtime::build_roots(modules, roots, std::process::Command::status)
        }
        // verus-boundary 6ba322e4a78d2034e7f574b73604a5f8a8c3cc0365225eebbfacd98b759b2fbf Pass the physical group and lane to the checked matrix publisher.
        fn save_matrix(&mut self, plan: &Value, modules: &Value, group: &String, lane: &OsString) -> Result<Value> {
            crate::module_promotion::runtime::publish_matrix_group(plan, modules, group, lane)
        }
        // verus-boundary b78c75ae263674493cd548dde23df6e07b51c9fbbccf1499cb5c149238d9ebb9 Create the lane output directory through the original recursive mkdir operation.
        fn prepare_output(&mut self, dir: &OsString) -> Result<()> {
            Ok(std::fs::create_dir_all(dir)?)
        }
        // verus-boundary 957d10ddaf5554d1e741a9ecf9b91d9ebd49feb8120e77d18c68624bd4f94990 Forward the complete decoded receipts to the existing unit and physical address verifier.
        fn validate(&mut self, plan: &Value, raw: &Value) -> Result<Value> {
            crate::compiler_receipts::runtime::checked(plan, raw)
        }
        // verus-boundary c48d9a264dcdd17af70c8c7cdfbe2b26f5121f8924898578297a1fdd6b5deb11 Forward the checked archive and current installation to the historical member installer.
        fn install_old(&mut self, archive: &Self::Archive, modules: &Value, installed: &mut Vec<String>, members: &[String]) -> Result<usize> {
            crate::assigned_units::runtime::install_historical(archive, modules, installed, members)
        }
        // verus-boundary eb9fb7f84fd5822087c8a16334c76771261e76a2ed1950e6d2a87a901a18b358 Bind the lane argument to the historical packer and return its physical rows.
        fn publish_old(&mut self, plan: &Value, checked: &Value, modules: &Value, group: &String, lane: &OsString) -> Result<Value> {
            crate::module_promotion::runtime::publish_historical_group(plan, checked, modules, group, lane)
        }
        // verus-boundary 244150d6a10609089a39896c46eb3c7b2ece40f9e0ea2ef5eb3b2c7ad824e0e2 Observe available checkout bytes through the same filesystem adapter used by archive installation.
        fn free(&mut self) -> Result<u64> {
            crate::module_promotion::runtime::checkout_free_bytes()
        }
        // verus-boundary 687fdcd172e4d780bba2ab897f68c3f1445bc6f833cbf865c605c55ed669dca8 Restrict the existing descriptor-based conflict remover to the installed names in the project build tree.
        fn clear(&mut self, installed: &[String], modules: &Value) -> Result<()> {
            crate::module_promotion::runtime::clear_conflicts(
                &std::env::current_dir()?.join(".lake/build"), installed, modules,
            )
        }
        // verus-boundary 8be3d95a8ee76d9679037f999d28a8398227744804cd8e4dd53761694e0e8857 Write the two decimal counters as compact JSON plus LF. Rename from a private sibling to replace the prior checkpoint.
        fn checkpoint(&mut self, dir: &OsString, (compiled, saved): CountsForLane) -> Result<()> {
            let output = std::path::Path::new(dir);
            std::fs::create_dir_all(output)?;
            let scratch = crate::module_promotion::runtime::Scratch::named(output, "worker")?;
            let path = scratch.0.join("worker.json");
            let mut bytes = serde_json::to_vec(&json!({"compiled_modules":compiled,"saved_shards":saved}))?;
            bytes.push(b'\n');
            std::fs::write(&path, bytes)?;
            Ok(std::fs::rename(path, output.join("worker.json"))?)
        }
        // verus-boundary 2fb15dc5fc4526e7a6bd06a44d7f30afb1ec5bedd02a762f91a9be76ffd75582 Emit the original worker's spaced JSON line to the inherited standard output.
        fn report(&mut self, (compiled, saved): CountsForLane) -> Result<()> {
            Ok(writeln!(std::io::stdout().lock(), "{{\"compiled_modules\": {compiled}, \"saved_shards\": {saved}}}")?)
        }
    }

    // The old worker checkpoints only after saving every physical row for this
    // group. A low-space eviction must finish before the count becomes visible.
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn checkpointed<V:PendingValue,I:HistoricalPublication<V>>(
        modules:&V,dir:&I::Arg,counts:CountsForLane,names:Seq<String>,after:Seq<String>,
        prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,()>)->bool{
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& i<log.len()
        &&& match log[i] {
            PublishStep::Free(Err(e))=>log.len()==i+1 && names==after && out==Err(e),
            PublishStep::Free(Ok(bytes))=>if bytes<4294967296 {
                i+1<log.len() && match log[i+1] {
                    PublishStep::Clear(xs,m,r)=>xs==names && m==*modules && match r {
                        Err(e)=>log.len()==i+2 && names==after && out==Err(e),
                        Ok(())=>after.len()==0 && log.len()==i+3 && log[i+2]==PublishStep::Checkpoint(*dir,counts,out),
                    },
                    _=>false,
                }
            } else {names==after && log.len()==i+2 && log[i+1]==PublishStep::Checkpoint(*dir,counts,out)},
            _=>false,
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        checkpointed::<V,I>(modules,dir,counts,old(installed)@,final(installed)@,old(io).steps(),final(io).steps(),out),
        old(io).steps().is_prefix_of(final(io).steps()),
    ))]
    fn checkpoint_group<V: PendingValue, I: HistoricalPublication<V>>(
        modules: &V, dir: &I::Arg, counts: CountsForLane,
        installed: &mut Vec<String>, io: &mut I,
    ) -> Checked<V, ()> {
        if io.free()? < 4 * 1024 * 1024 * 1024 {
            io.clear(installed, modules)?;
            *installed = Vec::new();
        }
        io.checkpoint(dir, counts)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn historical_group<V:PendingValue,I:HistoricalPublication<V>>(
        plan:&V,checked:&V,modules:&V,archive:&I::Archive,lane:&I::Arg,dir:&I::Arg,name:Name,
        installed:Seq<String>,after:Seq<String>,prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,
        counts:CountsForLane,out:Checked<V,CountsForLane>)->bool {
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& match I::decoded(plan.at("shards"@).at(name).at("members"@)){
            Err(e)=>log==prefix && installed==after && out==Err(e),
            Ok(members)=>i<log.len() && match log[i] {
                PublishStep::InstallOld(a,m,before,input,end,r)=>
                    a==*archive && m==*modules && before==installed && input==members@ &&
                    match r {
                        Err(e)=>log.len()==i+1 && end==after && out==Err(e),
                        Ok(n)=>if counts.0+n>usize::MAX {
                            log.len()==i+1 && end==after && out==Err(V::message("compiler worker count overflow"@))
                        } else { i+1<log.len() && match log[i+1] {
                            PublishStep::PublishOld(p,c,m,g,l,r)=>p==*plan && c==*checked && m==*modules && g==name && l==*lane && match r {
                                Err(e)=>log.len()==i+2 && end==after && out==Err(e),
                                Ok(v)=>match v.as_rows() {
                                    None=>log.len()==i+2 && end==after && out==Err(V::message("expected compiler map"@)),
                                    Some(rows)=>{
                                        let saved=counts.1+V::table(rows).len();
                                        if saved>usize::MAX {
                                            log.len()==i+2 && end==after && out==Err(V::message("compiler worker count overflow"@))
                                        } else {
                                            let next=((counts.0+n) as usize,saved as usize);
                                            let seen=prefix.push(log[i]).push(log[i+1]);
                                            checkpointed::<V,I>(modules,dir,next,end,after,seen,log,match out{Ok(_)=>Ok(()),Err(e)=>Err(e)}) &&
                                            (out.is_ok() ==> out==Ok(next))
                                        }
                                    }
                                },
                            },
                            _=>false,
                        }},
                    },
                _=>false,
            },
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        historical_group::<V,I>(plan,checked,modules,archive,lane,dir,group@,old(installed)@,final(installed)@,old(io).steps(),final(io).steps(),counts,out),
        old(io).steps().is_prefix_of(final(io).steps()),
    ))]
    fn save_historical<V: PendingValue, I: HistoricalPublication<V>>(
        plan: &V, checked: &V, modules: &V, archive: &I::Archive,
        lane: &I::Arg, dir: &I::Arg, group: &String, installed: &mut Vec<String>,
        counts: CountsForLane, io: &mut I,
    ) -> Checked<V, CountsForLane> {
        let members = I::members(plan.field("shards").field(group.as_str()).field("members"))?;
        let compiled = io.install_old(archive, modules, installed, &members)?;
        if compiled > usize::MAX - counts.0 {
            return Err(V::error("compiler worker count overflow"));
        }
        let published = io.publish_old(plan, checked, modules, group, lane)?;
        let saved = V::length(rows(&published)?);
        if saved > usize::MAX - counts.1 {
            return Err(V::error("compiler worker count overflow"));
        }
        let next = (counts.0 + compiled, counts.1 + saved);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<PublishedSteps<V,I>> = verus_exec_expr!(Ghost(io.steps()));
        let checkpoint = checkpoint_group(modules, dir, next, installed, io);
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = old(io).steps().len() as int;
            assert(io.steps()[i]==prior@[i]);
            assert(io.steps()[i+1]==prior@[i+1]);
            assert(old(io).steps().is_prefix_of(io.steps()));
        }
        checkpoint?;
        Ok(next)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn historical_prefix<V:PendingValue,I:HistoricalPublication<V>>(
        plan:&V,checked:&V,modules:&V,archive:&I::Archive,lane:&I::Arg,dir:&I::Arg,groups:Seq<Name>,
        initial:PublishedSteps<V,I>,log:PublishedSteps<V,I>,installed:Seq<String>,counts:CountsForLane)->bool
        decreases groups.len()
    {
        if groups.len()==0 {log==initial && installed.len()==0 && counts==(0usize,0usize)}
        else {
            exists |prior:PublishedSteps<V,I>,before:Seq<String>,prev:CountsForLane|
                historical_prefix::<V,I>(plan,checked,modules,archive,lane,dir,groups.drop_last(),initial,prior,before,prev)
                && #[trigger] historical_group::<V,I>(plan,checked,modules,archive,lane,dir,groups.last(),before,installed,prior,log,prev,Ok(counts))
        }
    }

    spec fn historical_groups<V:PendingValue,I:HistoricalPublication<V>>(
        plan:&V,checked:&V,modules:&V,archive:&I::Archive,lane:&I::Arg,dir:&I::Arg,groups:Seq<Name>,
        initial:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,()>)->bool{
        (exists|seen:PublishedSteps<V,I>,installed:Seq<String>,counts:CountsForLane|
            #[trigger] historical_prefix::<V,I>(plan,checked,modules,archive,lane,dir,groups,initial,seen,installed,counts)
            && log==seen.push(PublishStep::Report(counts,out)))
        || (out matches Err(e) && exists|i:int,prior:PublishedSteps<V,I>,before:Seq<String>,counts:CountsForLane,after:Seq<String>|
            0<=i<groups.len() &&
            #[trigger] historical_prefix::<V,I>(plan,checked,modules,archive,lane,dir,groups.take(i),initial,prior,before,counts)
            && #[trigger] historical_group::<V,I>(plan,checked,modules,archive,lane,dir,groups[i],before,after,prior,log,counts,Err(e)))
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        historical_groups::<V,I>(plan,checked,modules,archive,lane,dir,pending.deep_view(),old(io).steps(),final(io).steps(),out),
        old(io).steps().is_prefix_of(final(io).steps()),
    ))]
    fn historical_children<V: PendingValue, I: HistoricalPublication<V>>(
        plan: &V, checked: &V, modules: &V, archive: &I::Archive,
        lane: &I::Arg, dir: &I::Arg, pending: &Vec<&String>, io: &mut I,
    ) -> Checked<V, ()> {
        let mut counts = (0usize, 0usize);
        let mut installed = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=pending.len(),old(io).steps().is_prefix_of(io.steps()),
                historical_prefix::<V,I>(plan,checked,modules,archive,lane,dir,pending.deep_view().take(i as int),
                    old(io).steps(),io.steps(),installed@,counts),
            decreases pending.len()-i,
        ))]
        while i < pending.len() {
            let group = pending[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(pending.deep_view()[i as int]==group@);
                assert(pending.deep_view().take(i+1).drop_last()==pending.deep_view().take(i as int));
                assert(pending.deep_view().take(i+1).last()==group@);
            }
            counts = save_historical(plan, checked, modules, archive, lane, dir, group, &mut installed, counts, io)?;
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(pending.deep_view().take(i as int)==pending.deep_view());}
        io.report(counts)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn historical_ready<V:PendingValue,I:HistoricalPublication<V>>(plan:&V,source:&String,raw:&V,
        modules:&V,lane:&I::Arg,dir:&I::Arg,pending:Seq<Name>,prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,()>)->bool{
        let i=prefix.len() as int;
        &&& prefix.is_prefix_of(log)
        &&& i<log.len()
        &&& match log[i] {
            PublishStep::Validate(p,v,r)=>p==*plan && v==*raw && match r {
                Err(e)=>log.len()==i+1 && out==Err(e),
                Ok(checked)=>i+1<log.len() && match log[i+1] {
                    PublishStep::Restore(q,order,c,r)=>q==*plan && order==V::empty_list() && c==checked && match r {
                        Err(e)=>log.len()==i+2 && out==Err(e),
                        Ok(inputs)=>{
                            let prior=prefix.push(log[i]).push(log[i+1]);
                            let archive=I::packed(source,plan.at("compiler_dag"@),&inputs);
                            let opened=prior.push(PublishStep::Output(*dir,Ok(())));
                            (out matches Err(e) && log==prior.push(PublishStep::Output(*dir,Err(e)))) ||
                            if pending.len()==0 {
                                historical_groups::<V,I>(plan,&checked,modules,&archive,lane,dir,pending,opened,log,out)
                            } else {
                                (out matches Err(e) && log==opened.push(PublishStep::Worker(Err(e)))) ||
                                historical_groups::<V,I>(plan,&checked,modules,&archive,lane,dir,pending,opened.push(PublishStep::Worker(Ok(()))),log,out)
                            }
                        }
                    },
                    _=>false,
                }
            },
            _=>false,
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        historical_ready::<V,I>(plan,source,raw,modules,lane,dir,pending.deep_view(),old(io).steps(),final(io).steps(),out),
    ))]
    fn restore_historical_lane<V: PendingValue, I: HistoricalPublication<V>>(
        plan: &V, source: &String, raw: &V, modules: &V, lane: &I::Arg, dir: &I::Arg,
        pending: &Vec<&String>, io: &mut I,
    ) -> Checked<V, ()> {
        let checked = io.validate(plan, raw)?;
        let mut inputs = io.restore(plan, &V::empty_order(), checked.copy_json())?;
        let archive = I::archive(source, plan.field("compiler_dag"), &mut inputs);
        io.prepare_output(dir)?;
        if !pending.is_empty() {
            io.authorize()?;
        }
        #[cfg(verus_keep_ghost)]
        let start: Ghost<PublishedSteps<V,I>> = verus_exec_expr!(Ghost(io.steps()));
        let result = historical_children(plan, &checked, modules, &archive, lane, dir, pending, io);
        #[cfg(verus_keep_ghost)]
        proof! {
            let i=old(io).steps().len() as int;
            assert(io.steps()[i]==start@[i]);
            assert(io.steps()[i+1]==start@[i+1]);
            assert(old(io).steps().is_prefix_of(io.steps()));
        }
        result
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn historical_layout<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        plan:&V,all:V,groups:Seq<Name>,source:&String,raw:&V,modules:&V,lane:usize,arg:&I::Arg,dir:&I::Arg,
        splits:&BTreeMap<String,V>,complete:Map<Name,V>,before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,()>)->bool{
        match assigned_children(splits,groups,Seq::empty()) {
            Err(e)=>before==after && out==Err(e),
            Ok(assigned)=>{
                let (replaced,result)=replacement(plan,all,groups);
                match result {
                    Err(e)=>before==after && out==Err(e),
                    Ok(())=>{
                        let full=replaced.with_lane(lane,assigned);
                        match missing_children(&full,false,complete,assigned,Seq::empty()){
                            Err(e)=>before==after && out==Err(e),
                            Ok(pending)=>historical_ready::<V,I>(&full,source,raw,modules,arg,dir,pending,before,after,out),
                        }
                    }
                }
            }
        }
    }

    spec fn historical_recovery<V:for<'a> Entries<'a>>(
        plan:&V,lane:usize,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,end:&V,
        out:Checked<V,(Vec<String>,LaneReady<V>)>)->bool {
        match lane_scope(plan,lane) {
            Err(e)=>*end==*plan && prefix==log && out==Err(e),
            Ok((groups,scope))=>{
                let scoped=plan.set_json("shards"@,V::from_table(scope));
                match out {
                    Err(e)=>recovery(&scoped,None,prefix,log,end,Err(e)),
                    Ok((names,(all,splits,complete)))=>groups==names.deep_view()
                        && all==*plan.at("shards"@) && recovery(&scoped,None,prefix,log,end,Ok((splits,complete))),
                }
            }
        }
    }

    spec fn historical_work<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        input:&BatchPlan<V>,raw:&V,modules:&V,lane:usize,arg:&I::Arg,dir:&I::Arg,
        prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,()>)->bool{
        (out matches Err(e) && before==after && exists|p:V| #[trigger] historical_recovery(&input.plan,lane,prefix,log,&p,Err(e)))
        || exists|p:V,groups:Vec<String>,all:V,splits:BTreeMap<String,V>,complete:V::Rows|
            #[trigger] historical_recovery(&input.plan,lane,prefix,log,&p,Ok((groups,(all,splits,complete)))) &&
            historical_layout::<V,I>(&p,all,groups.deep_view(),&input.source,raw,modules,lane,arg,dir,&splits,
                V::table(&complete),before,after,out)
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        historical_recovery(old(plan),lane,old(io).log(),final(io).log(),final(plan),out),
    ))]
    fn recover_historical<V: for<'a> Entries<'a>, C: Recovery<V>>(
        plan: &mut V, lane: usize, io: &mut C,
    ) -> Checked<V, (Vec<String>, LaneReady<V>)> {
        let (groups, scope) = assigned_groups(plan, lane)?;
        let all = plan.replace_shards(V::into_value(scope));
        let (splits, complete) = recover(plan, None, io)?;
        Ok((groups, (all, splits, complete)))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        historical_work::<V,I>(input,raw,modules,lane,arg,dir,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn work_historical<V: for<'a> Entries<'a>, C: BatchWorker<V>, I: HistoricalPublication<V, Arg = C::Arg>>(
        input: &BatchPlan<V>, raw: &V, modules: &V, lane: usize, arg: &C::Arg, dir: &C::Arg,
        io: &mut C, publisher: &mut I,
    ) -> Checked<V, ()> {
        let mut plan = input.plan.copy_json();
        let (groups, (all, splits, complete)) = recover_historical(&mut plan, lane, io)?;
        let assigned = lane_children(&splits, &groups)?;
        replace_scope(&mut plan, all, &groups)?;
        plan.set_lane(lane, &assigned);
        let pending = pending_children(&plan, false, &complete, &assigned)?;
        restore_historical_lane(&plan, &input.source, raw, modules, arg, dir, &pending, publisher)
    }

    // Keep a distinct partial index. A split saved during this lane changes
    // its owners without changing the checkout keys or the original assignment.
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn add_targets<V:PendingValue>(targets:&V,group:Name,left:Seq<&str>,current:V)->Checked<V,V>
        decreases left.len()
    {
        if left.len()==0 {Ok(current)}
        else {let name=left[0]@;
            match targets.item(name) {
                None=>Err(V::message("unknown compiler prerequisite"@)),
                Some(row)=>add_targets(targets,group,left.drop_first(),
                    current.set_json(name,row.set_json("shard"@,V::string_value(group)))),
            }
        }
    }
    spec fn added_parts<V:PendingValue>(targets:&V,left:Items<V>,current:V)->Checked<V,V>
        decreases left.len()
    {
        if left.len()==0 {Ok(current)}
        else {let (group,row)=left[0];
            match parsed(row.at("members"@)){
                Err(e)=>Err(e),
                Ok(names)=>match add_targets(targets,group@,names,*current.at("targets"@)){
                    Err(e)=>Err(e),
                    Ok(t)=>{
                        let p=current.set_json("targets"@,t);
                        added_parts(targets,left.drop_first(),p.set_json("shards"@,p.at("shards"@).set_json(group@,*row)))
                    }
                }
            }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        add_targets(targets,group@,members@,*old(current))==match out{Err(e)=>Err(e),Ok(())=>Ok(*final(current))},
    ))]
    fn index_members<V: PendingValue>(
        targets: &V, group: &String, members: &[&str], current: &mut V,
    ) -> Checked<V,()> {
        let mut left = members;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant add_targets(targets,group@,left@,*current)==add_targets(targets,group@,members@,*old(current)),
            decreases left.len(),
        ))]
        while !left.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {reveal_with_fuel(add_targets,2);}
            let name = left[0];
            let Some(row) = targets.lookup(name) else {
                return Err(V::error("unknown compiler prerequisite"));
            };
            let mut target = row.copy_json();
            *target.edit("shard") = V::address(group);
            *current.edit(name) = target;
            left = &left[1..];
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==added_parts(targets,V::ordered(parts),current),
    ))]
    fn index_parts<'a,V: Entries<'a>>(
        targets: &V, parts: &'a V::Rows, current: V,
    ) -> Checked<V,V> {
        let mut index = current;
        let mut it = V::entries(parts);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant added_parts(targets,V::remaining(&it),index)==added_parts(targets,V::ordered(parts),current),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            proof! {reveal_with_fuel(added_parts,2);}
            let Some((group,row)) = V::next(&mut it) else { return Ok(index) };
            let members = names(row.field("members"))?;
            index_members(targets, group, &members, index.edit("targets"))?;
            *index.edit("shards").edit(group.as_str()) = row.copy_json();
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn direct_parents<V:PendingValue>(targets:&V,left:Seq<&str>,seen:Set<Name>)->Result<Set<Name>,V::Fault>
        decreases left.len()
    {
        if left.len()==0 {Ok(seen)}
        else {match parsed(targets.at(left[0]@).at("deps"@)){
            Err(e)=>Err(e),
            Ok(deps)=>direct_parents(targets,left.drop_first(),seen.union(labels(deps).to_set())),
        }}
    }
    spec fn terminal_choice<V:PendingValue>(targets:&V,missing:Seq<&str>)->Checked<V,Seq<Name>>{
        match direct_parents(targets,missing,Set::empty()){
            Err(e)=>Err(e),
            Ok(parents)=>Ok(V::sorted_units(labels(missing).to_set().difference(parents))),
        }
    }
    }
    // Only direct edges between missing modules remove a root. Lake builds
    // their closure but the worker counts every miss, not just the roots.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        terminal_choice(targets,missing@)==match out{Err(e)=>Err(e),Ok(roots)=>Ok(roots.deep_view())},
    ))]
    fn terminal_roots<V: PendingValue>(targets: &V, missing: &Vec<&str>) -> Checked<V,Vec<String>> {
        let mut parents = Needed::new();
        let mut left = missing.as_slice();
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(parents.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant direct_parents(targets,left@,parents.deep_view())==direct_parents(targets,missing@,Set::empty()),
            decreases left.len(),
        ))]
        while !left.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {reveal_with_fuel(direct_parents,2);}
            let deps = names(targets.field(left[0]).field("deps"))?;
            V::merge(&mut parents,V::receipt_set(&deps));
            left = &left[1..];
        }
        let roots = V::except(&V::receipt_set(missing),&parents);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(labels(roots@),roots.deep_view());}
        Ok(V::owned_groups(roots))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn matrix_scope<V:PendingValue>(plan:&V,key:Name)->Result<Set<Name>,V::Fault>{
        match plan.at("targets"@).as_rows(){
            None=>Err(V::message("expected compiler map"@)),
            Some(ts)=>match parsed(plan.at("shards"@).at(key).at("members"@)){
                Err(e)=>Err(e),Ok(roots)=>walk(V::table(ts),labels(roots),Set::empty()),
            },
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_scope(plan,key@)==match out{Err(e)=>Err(e),Ok(scope)=>Ok(scope.deep_view())},
    ))]
    fn group_imports<'a,V: PendingValue>(plan: &'a V, key: &str) -> Checked<V,Needed<'a>> {
        let targets = rows(plan.field("targets"))?;
        let roots = names(plan.field("shards").field(key).field("members"))?;
        ancestors::<V>(targets,roots)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn matrix_restore<V:PendingValue,I:HistoricalPublication<V>>(
        source:Name,targets:&V,modules:&V,index:&V,scope:Set<Name>,names:Seq<String>,
        prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,Seq<String>>)->bool{
        let remaining=V::sorted_units(scope.difference(names.map_values(|name:String|name@).to_set()));
        if remaining.len()==0 {log==prefix && out==Ok(names)}
        else {
            exists|xs:Seq<&str>| labels(xs)==remaining && match #[trigger] group_table(targets,xs,Map::empty()) {
                Err(e)=>log==prefix && out==Err(e),
                Ok(query)=>log.len()==prefix.len()+1 && log==prefix.push(log.last()) && match log.last(){
                    PublishStep::RecoverMatrix(s,idx,q,r)=>s==source && idx==*index && q==V::request_data(*modules,query)
                        && out==match r {Err(e)=>Err(e),Ok(delta)=>Ok(names+delta@)},
                    _=>false,
                },
            }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_restore::<V,I>(source@,targets,modules,index,scope.deep_view(),installed@,old(io).steps(),final(io).steps(),
            match out{Err(e)=>Err(e),Ok(done)=>Ok(done@)}),
    ))]
    fn restore_matrix_rows<V: PendingValue, I: HistoricalPublication<V>>(
        source: &str, targets: &V, modules: &V, index: &V,
        scope: &Needed<'_>, installed: Vec<String>, io: &mut I,
    ) -> Checked<V,Vec<String>> {
        let remaining = V::uncovered(scope,&installed);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(installed@.map_values(|name:String|name@),installed.deep_view());
            vstd::assert_seqs_equal!(labels(remaining@),remaining.deep_view());
        }
        if remaining.is_empty() { return Ok(installed) }
        let query = V::checkout_query(modules,collect_shards(targets,&remaining)?);
        let mut added = io.recover_matrix(source,index,&query)?;
        let mut result = installed;
        result.append(&mut added);
        Ok(result)
    }
    struct Matrix<'a,V> {
        source: &'a String,
        plan: &'a V,
        modules: &'a V,
        base: Option<V>,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn matrix_build<V:PendingValue,I:HistoricalPublication<V>>(targets:&V,modules:&V,scope:Set<Name>,names:Seq<String>,
        prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,(Seq<String>,usize)>)->bool {
        let remaining=V::sorted_units(scope.difference(names.map_values(|name:String|name@).to_set()));
        if remaining.len()==0 {log==prefix && out==Ok((names,0usize))}
        else { exists|xs:Seq<&str>| labels(xs)==remaining && match #[trigger] terminal_choice(targets,xs){
            Err(e)=>log==prefix && out==Err(e),
            Ok(roots)=>log.len()==prefix.len()+1 && log==prefix.push(log.last()) && match log.last(){
                PublishStep::CompileMatrix(m,rs,r)=>m==*modules && rs==roots && match r {
                    Err(e)=>out==Err(e),
                    Ok(())=>out matches Ok((all,n)) && n==xs.len() && all.map_values(|name:String|name@)==names.map_values(|name:String|name@)+remaining,
                },
                _=>false,
            },
        }}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_build::<V,I>(targets,modules,scope.deep_view(),installed@,old(io).steps(),final(io).steps(),
            match out{Err(e)=>Err(e),Ok((xs,count))=>Ok((xs@,count))}),
    ))]
    fn build_matrix_missing<V:PendingValue,I:HistoricalPublication<V>>(
        targets:&V, modules:&V, scope:&Needed<'_>, installed:Vec<String>, io:&mut I,
    ) -> Checked<V,(Vec<String>,usize)> {
        let missing = V::uncovered(scope,&installed);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(installed@.map_values(|name:String|name@),installed.deep_view());
            vstd::assert_seqs_equal!(labels(missing@),missing.deep_view());
        }
        if missing.is_empty() { return Ok((installed,0)) }
        let roots = terminal_roots(targets,&missing)?;
        io.compile_matrix(modules,&roots)?;
        let count = missing.len();
        let mut added = V::owned_groups(missing);
        let mut result = installed;
        result.append(&mut added);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(result@.map_values(|name:String|name@),installed.deep_view()+missing.deep_view());}
        Ok((result,count))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn matrix_after_partial<V:PendingValue,I:HistoricalPublication<V>>(
        job:&Matrix<V>,scope:Set<Name>,a:Seq<String>,prior:PublishedSteps<V,I>,
        log:PublishedSteps<V,I>,out:Checked<V,(Seq<String>,usize)>)->bool{
        let targets=job.plan.at("targets"@);
        match job.base {
            None=>matrix_build::<V,I>(targets,job.modules,scope,a,prior,log,out),
            Some(base)=>
                (out matches Err(e) && matrix_restore::<V,I>(job.source@,targets,job.modules,&base,scope,a,prior,log,Err(e)))
                || exists|b:Seq<String>,seen:PublishedSteps<V,I>| #[trigger] matrix_build::<V,I>(targets,job.modules,scope,b,seen,log,out)
                    && matrix_restore::<V,I>(job.source@,targets,job.modules,&base,scope,a,prior,seen,Ok(b)),
        }
    }
    spec fn matrix_inputs<V:PendingValue,I:HistoricalPublication<V>>(job:&Matrix<V>,idx:&V,key:Name,installed:Seq<String>,
        initial:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,(Seq<String>,usize)>)->bool{
        let targets=job.plan.at("targets"@);
        match matrix_scope(job.plan,key){
            Err(e)=>initial==log && out==Err(e),
            Ok(scope)=>
                (out matches Err(e) && matrix_restore::<V,I>(job.source@,targets,job.modules,idx,scope,installed,initial,log,Err(e)))
                || exists|a:Seq<String>,prior:PublishedSteps<V,I>| #[trigger] matrix_after_partial::<V,I>(job,scope,a,prior,log,out) &&
                    matrix_restore::<V,I>(job.source@,targets,job.modules,idx,scope,installed,initial,prior,Ok(a)),
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_inputs::<V,I>(job,idx,key@,installed@,old(io).steps(),final(io).steps(),
            match out{Err(e)=>Err(e),Ok((xs,count))=>Ok((xs@,count))}),
    ))]
    fn install_matrix<V:PendingValue,I:HistoricalPublication<V>>(
        job:&Matrix<V>, idx:&V, key:&str, installed:Vec<String>, io:&mut I,
    ) -> Checked<V,(Vec<String>,usize)> {
        let scope = group_imports(job.plan,key)?;
        let targets = job.plan.field("targets");
        let source = job.source.as_str();
        let names = restore_matrix_rows(source,targets,job.modules,idx,&scope,installed,io)?;
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<PublishedSteps<V,I>> = verus_exec_expr!(Ghost(io.steps()));
        let result = finish_matrix_inputs(job,&scope,names,io);
        #[cfg(verus_keep_ghost)]
        proof! {
            let value = match &result {Err(e)=>Err(*e),Ok((xs,count))=>Ok((xs@,*count))};
            assert(matrix_scope(job.plan,key@)==Ok(scope.deep_view()));
            assert(matrix_restore::<V,I>(job.source@,targets,job.modules,idx,scope.deep_view(),installed@,old(io).steps(),prior@,Ok(names@)));
            assert(matrix_after_partial::<V,I>(job,scope.deep_view(),names@,prior@,io.steps(),value));
            assert(exists|a:Seq<String>,seen:PublishedSteps<V,I>|
                #[trigger] matrix_after_partial::<V,I>(job,scope.deep_view(),a,seen,io.steps(),value) &&
                matrix_restore::<V,I>(job.source@,targets,job.modules,idx,scope.deep_view(),installed@,old(io).steps(),seen,Ok(a)));
            assert(matrix_inputs::<V,I>(job,idx,key@,installed@,old(io).steps(),io.steps(),value));
        }
        result
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_after_partial::<V,I>(job,scope.deep_view(),names@,old(io).steps(),final(io).steps(),
            match out{Err(e)=>Err(e),Ok((xs,count))=>Ok((xs@,count))}),
    ))]
    fn finish_matrix_inputs<V:PendingValue,I:HistoricalPublication<V>>(
        job:&Matrix<V>, scope:&Needed<'_>, names:Vec<String>, io:&mut I,
    ) -> Checked<V,(Vec<String>,usize)> {
        let targets = job.plan.field("targets");
        if let Some(base) = &job.base {
            let all = restore_matrix_rows(job.source.as_str(),targets,job.modules,base,scope,names,io)?;
            build_matrix_missing(targets,job.modules,scope,all,io)
        } else {
            build_matrix_missing(targets,job.modules,scope,names,io)
        }
    }

    struct MatrixState<V> {
        index: V,
        installed: Vec<String>,
        counts: CountsForLane,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn matrix_saved<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>,idx:V,names:Seq<String>,group:Name,lane:&I::Arg,dir:&I::Arg,
        counts:CountsForLane,initial:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,MatrixState<V>>)->bool{
        (out matches Err(e) && log==initial.push(PublishStep::Output(*dir,Err(e)))) ||
        exists|result:Checked<V,V>|
            #![trigger initial.push(PublishStep::Output(*dir,Ok(()))).push(PublishStep::SaveMatrix(*job.plan,*job.modules,group,*lane,result))] {
            let start=initial.push(PublishStep::Output(*dir,Ok(())));
            let prior=start.push(PublishStep::SaveMatrix(*job.plan,*job.modules,group,*lane,result));
            match result {
                Err(e)=>log==prior && out==Err(e),
                Ok(rows)=>match rows.as_rows(){
                    None=>log==prior && out==Err(V::message("expected compiler map"@)),
                    Some(parts)=>if V::table(parts).len()+counts.1>usize::MAX {
                        log==prior && out==Err(V::message("compiler worker count overflow"@))
                    } else {match added_parts(job.plan.at("targets"@),V::ordered(parts),idx){
                        Err(e)=>log==prior && out==Err(e),
                        Ok(index)=>{
                            let next=(counts.0,(V::table(parts).len()+counts.1) as usize);
                            (out matches Err(e) && exists|after:Seq<String>| #[trigger] checkpointed::<V,I>(job.modules,dir,next,names,after,prior,log,Err(e)))
                            || (out matches Ok(st) && st.index==index && st.counts==next &&
                                checkpointed::<V,I>(job.modules,dir,next,names,st.installed@,prior,log,Ok(())))
                        },
                    }},
                },
            }
        }
    }

    spec fn matrix_group<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>,state:MatrixState<V>,group:Name,lane:&I::Arg,dir:&I::Arg,
        initial:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,MatrixState<V>>)->bool{
        (out matches Err(e) && matrix_inputs::<V,I>(job,&state.index,group,state.installed@,initial,log,Err(e))) ||
        exists|xs:Seq<String>,n:usize,seen:PublishedSteps<V,I>| #[trigger] matrix_inputs::<V,I>(job,&state.index,group,
            state.installed@,initial,seen,Ok((xs,n))) &&
            if state.counts.0+n>usize::MAX {log==seen && out==Err(V::message("compiler worker count overflow"@))}
            else {matrix_saved::<V,I>(job,state.index,xs,group,lane,dir,((state.counts.0+n) as usize,state.counts.1),seen,log,out)}
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_saved::<V,I>(job,idx,names@,group@,lane,dir,counts,old(io).steps(),final(io).steps(),out),
    ))]
    fn save_matrix_group<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>, idx:V, names:Vec<String>, group:&String, lane:&I::Arg, dir:&I::Arg,
        counts:CountsForLane, io:&mut I,
    ) -> Checked<V,MatrixState<V>> {
        io.prepare_output(dir)?;
        let published = io.save_matrix(job.plan,job.modules,group,lane)?;
        let parts = rows(&published)?;
        let saved = V::length(parts);
        if saved > usize::MAX - counts.1 {
            return Err(V::error("compiler worker count overflow"));
        }
        let index = index_parts::<V>(job.plan.field("targets"),parts,idx)?;
        let counts = (counts.0,counts.1+saved);
        let mut installed = names;
        checkpoint_group(job.modules,dir,counts,&mut installed,io)?;
        Ok(MatrixState {index,installed,counts})
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_group::<V,I>(job,state,group@,lane,dir,old(io).steps(),final(io).steps(),out),
    ))]
    fn run_matrix_group<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>, state:MatrixState<V>, group:&String, lane:&I::Arg, dir:&I::Arg, io:&mut I,
    ) -> Checked<V,MatrixState<V>> {
        let (installed,compiled) = install_matrix(job,&state.index,group.as_str(),state.installed,io)?;
        if compiled > usize::MAX-state.counts.0 {
            return Err(V::error("compiler worker count overflow"));
        }
        save_matrix_group(job,state.index,installed,group,lane,dir,(state.counts.0+compiled,state.counts.1),io)
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn matrix_prefix<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>,lane:&I::Arg,dir:&I::Arg,groups:Seq<Name>,initial:PublishedSteps<V,I>,
        log:PublishedSteps<V,I>,idx:V,end:MatrixState<V>)->bool
        decreases groups.len()
    {
        if groups.len()==0 {initial==log && end.index==idx && end.installed@.len()==0 && end.counts==(0usize,0usize)}
        else {exists|prior:PublishedSteps<V,I>,state:MatrixState<V>|
            matrix_prefix::<V,I>(job,lane,dir,groups.drop_last(),initial,prior,idx,state)
            && #[trigger] matrix_group::<V,I>(job,state,groups.last(),lane,dir,prior,log,Ok(end))}
    }
    spec fn matrix_loop<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>,lane:&I::Arg,dir:&I::Arg,groups:Seq<Name>,idx:V,initial:PublishedSteps<V,I>,
        log:PublishedSteps<V,I>,out:Checked<V,()>)->bool {
        (exists|prior:PublishedSteps<V,I>,end:MatrixState<V>|
            #[trigger] matrix_prefix::<V,I>(job,lane,dir,groups,initial,prior,idx,end)
            && log==prior.push(PublishStep::Report(end.counts,out)))
        || (out matches Err(e) && exists|i:int,prior:PublishedSteps<V,I>,state:MatrixState<V>| 0<=i<groups.len() &&
            #[trigger] matrix_prefix::<V,I>(job,lane,dir,groups.take(i),initial,prior,idx,state) &&
            #[trigger] matrix_group::<V,I>(job,state,groups[i],lane,dir,prior,log,Err(e)))
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_loop::<V,I>(job,lane,dir,groups.deep_view(),idx,old(io).steps(),final(io).steps(),out),
    ))]
    fn matrix_children<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>, lane:&I::Arg, dir:&I::Arg, groups:&Vec<&String>, idx:V, io:&mut I,
    ) -> Checked<V,()> {
        let mut state = MatrixState { index:idx, installed:Vec::new(), counts:(0,0) };
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=groups.len(),matrix_prefix::<V,I>(job,lane,dir,groups.deep_view().take(i as int),old(io).steps(),io.steps(),idx,state),
            decreases groups.len()-i,
        ))]
        while i < groups.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(groups.deep_view().take(i+1).drop_last()==groups.deep_view().take(i as int));
                assert(groups.deep_view().take(i+1).last()==groups.deep_view()[i as int]);
            }
            state = run_matrix_group(job,state,groups[i],lane,dir,io)?;
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(groups.deep_view().take(i as int)==groups.deep_view());}
        io.report(state.counts)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn matrix_ready<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>,lane:&I::Arg,dir:&I::Arg,groups:Seq<Name>,parts:&V::Rows,
        prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,()>)->bool {
        if groups.len()==0 {log==prefix.push(PublishStep::Report((0usize,0usize),out))}
        else {
            (out matches Err(e) && log==prefix.push(PublishStep::Worker(Err(e)))) ||
            match added_parts(job.plan.at("targets"@),V::ordered(parts),V::partial_empty()) {
                Err(e)=>out==Err(e) && log==prefix.push(PublishStep::Worker(Ok(()))),
                Ok(idx)=>matrix_loop::<V,I>(job,lane,dir,groups,idx,prefix.push(PublishStep::Worker(Ok(()))),log,out),
            }
        }
    }
    spec fn matrix_layout<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>,original:&V,lane:usize,arg:&I::Arg,dir:&I::Arg,splits:&BTreeMap<String,V>,parts:&V::Rows,
        prefix:PublishedSteps<V,I>,log:PublishedSteps<V,I>,out:Checked<V,()>)->bool {
        match lane_scope(original,lane) {
            Err(e)=>prefix==log && out==Err(e),
            Ok((groups,_))=>match assigned_children(splits,groups,Seq::empty()){
                Err(e)=>prefix==log && out==Err(e),
                Ok(xs)=>match missing_children(job.plan,false,V::table(parts),xs,Seq::empty()){
                    Err(e)=>prefix==log && out==Err(e),
                    Ok(pending)=>matrix_ready::<V,I>(job,arg,dir,pending,parts,prefix,log,out),
                },
            }
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_layout::<V,I>(job,original,lane,arg,dir,splits,parts,old(io).steps(),final(io).steps(),out),
    ))]
    fn run_matrix_lane<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        job:&Matrix<V>, original:&V, lane:usize, arg:&I::Arg, dir:&I::Arg, splits:&BTreeMap<String,V>,
        parts:&V::Rows, io:&mut I,
    ) -> Checked<V,()> {
        let (groups,_) = assigned_groups(original,lane)?;
        let assigned = lane_children(splits,&groups)?;
        let pending = pending_children(job.plan,false,parts,&assigned)?;
        if pending.is_empty() {
            return io.report((0,0));
        }
        io.authorize()?;
        let index = index_parts::<V>(job.plan.field("targets"),parts,V::partial_index())?;
        matrix_children(job,arg,dir,&pending,index,io)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn matrix_base_read<V:PendingValue>(p:&V,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,out:Checked<V,Option<V>>)->bool {
        match p.item("base_version"@){
            None=>log==prefix && out==Err(V::message("missing compiler base version"@)),
            Some(version)=>if version.null() {log==prefix && out==Ok(None)}
                else {match version.as_name(){
                    None=>log==prefix && out==Err(V::message("expected compiler name"@)),
                    Some(v)=>if v@.len()==0 {log==prefix && out==Ok(None)}
                        else { exists|r:Checked<V,V>| log==#[trigger] prefix.push(Observation::Base(v@,r)) &&
                            out==match r {Err(e)=>Err(e),Ok(index)=>Ok(Some(index))} },
                }},
        }
    }
    spec fn matrix_after_expand<V:for<'a> Entries<'a>,I:HistoricalPublication<V>>(
        input:&BatchPlan<V>,expanded:&V,lane:usize,arg:&I::Arg,dir:&I::Arg,splits:&BTreeMap<String,V>,
        prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,()>)->bool {
        (out matches Err(e) && before==after && log==prefix.push(Observation::Projection(*expanded,Err(e))))
        || exists|modules:V|
            #![trigger prefix.push(Observation::Projection(*expanded,Ok(modules)))] { let seen=prefix.push(Observation::Projection(*expanded,Ok(modules)));
            (out matches Err(e) && before==after && matrix_base_read(expanded,seen,log,Err(e))) ||
            exists|base:Option<V>,next:Seq<Observation<V>>| #[trigger] matrix_base_read(expanded,seen,next,Ok(base)) &&
                ((out matches Err(e) && before==after && exists|p:V| #[trigger] receipt_phase(expanded,None,next,log,&p,Err(e))) ||
                 exists|p:V,parts:V::Rows| #[trigger] receipt_phase(expanded,None,next,log,&p,Ok(V::table(&parts))) &&
                    #[trigger] matrix_layout::<V,I>(&Matrix{source:&input.source,plan:&p,modules:&modules,base},&input.plan,
                        lane,arg,dir,splits,&parts,before,after,out))
        }
    }
    spec fn matrix_work<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        input:&BatchPlan<V>,lane:usize,arg:&C::Arg,dir:&C::Arg,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,()>)->bool{
        (out matches Err(e) && before==after && exists|p:V| #[trigger] split_phase(&input.plan,None,prefix,log,&p,Err(e))) ||
        exists|p:V,seen:Seq<Observation<V>>,splits:BTreeMap<String,V>| #[trigger] split_phase(&input.plan,None,prefix,seen,&p,Ok(splits)) &&
            matrix_after_expand::<V,I>(input,&p,lane,arg,dir,&splits,seen,log,before,after,out)
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_base_read(plan,old(io).log(),final(io).log(),out),
    ))]
    fn matrix_base<V: PendingValue,C: BatchWorker<V>>(plan:&V,io:&mut C) -> Checked<V,Option<V>> {
        let Some(version) = plan.lookup("base_version") else {
            return Err(V::error("missing compiler base version"));
        };
        if version.is_null_value() { return Ok(None) }
        let tag = text(version)?;
        if tag.is_empty() { return Ok(None) }
        Ok(Some(io.base_index(tag)?))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_after_expand::<V,I>(input,&plan,lane,arg,dir,splits,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn compare_matrix<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        input:&BatchPlan<V>,plan:V,lane:usize,arg:&C::Arg,dir:&C::Arg,splits:&BTreeMap<String,V>,io:&mut C,publisher:&mut I,
    ) -> Checked<V,()> {
        let modules = io.projection(&plan)?;
        let base = matrix_base(&plan,io)?;
        let mut expanded = plan;
        let complete = assembled_receipts(&mut expanded,None,io)?;
        let job = Matrix { source:&input.source, plan:&expanded, modules:&modules, base };
        run_matrix_lane(&job,&input.plan,lane,arg,dir,splits,&complete,publisher)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        matrix_work::<V,C,I>(input,lane,arg,dir,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn work_matrix<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        input:&BatchPlan<V>,lane:usize,arg:&C::Arg,dir:&C::Arg,io:&mut C,publisher:&mut I,
    ) -> Checked<V,()> {
        let mut plan = input.plan.copy_json();
        let splits = expand_ready(&mut plan,None,io)?;
        compare_matrix(input,plan,lane,arg,dir,&splits,io,publisher)
    }

    // A null DAG is still a present field. Legacy volumes keep their original
    // checkout worker. The batch parser has already validated kind and schema.
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn plain_matrix<V:PendingValue>(plan:&V)->bool {
        plan.item("compiler_dag"@).is_none() &&
        (plan.at("kind"@).as_name() matches Some(k) && k@=="compiler"@) &&
        match plan.item("legacy"@) { None=>true,Some(x)=>x.null() }
    }
    spec fn legal_matrix_lane<V:PendingValue>(plan:&V,lane:usize)->bool {
        plan.at("lanes"@).as_list() matches Some(xs) && lane<xs.len() && xs.len()<=256
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==plain_matrix(plan)))]
    fn ordinary_matrix<V: PendingValue>(plan: &V) -> bool {
        plan.lookup("compiler_dag").is_none()
            && matches!(plan.field("kind").string(), Some(k) if k == "compiler")
            && match plan.lookup("legacy") {
                Some(value) => value.is_null_value(),
                None => true,
            }
    }

    // The worker reads the receipt file at entry but validates the rows after
    // recovering this lane. Snapshot and receipt errors also apply to full hits.
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn lane_deadline(setting:Option<Vec<u8>>)->bool {
        match setting {
            None=>true,
            Some(bytes)=>crate::operation_budget::timeout_prefix(bytes@,bytes@.len()) matches Some(n) && n>0,
        }
    }
    }
    const MATRIX_LIMIT: usize = 128 * 1024 * 1024;

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==if bytes.len()>MATRIX_LIMIT {Err(V::message("generation index exceeds size limit"@))}
            else {V::matrix_decoded(bytes@)},
    ))]
    fn matrix_json<V: PendingValue>(bytes: &[u8]) -> Checked<V,V> {
        if bytes.len() > MATRIX_LIMIT {
            return Err(V::error("generation index exceeds size limit"));
        }
        V::decode_unique(bytes)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn worker_start<V:PendingValue>(p:&V,path:Seq<u8>,lane:usize,start:Seq<Observation<V>>,
        log:Seq<Observation<V>>,out:Checked<V,()>)->bool{
        if !plain_matrix(p) {log==start && out==Ok(())}
        else {
            (out matches Err(e) && log==start.push(Observation::MatrixFile(path,Err(e)))) ||
            exists|value:V| log==#[trigger] start.push(Observation::MatrixFile(path,Ok(value))) &&
                out==if !value.equal_json(p){Err(V::message("compiler plan changed before worker"@))}
                     else if !legal_matrix_lane(p,lane){Err(V::message("invalid module Release lane"@))}
                     else {Ok(())}
        }
    }
    spec fn worker_file<V:PendingValue>(matrix:bool,file:Seq<u8>,out:Checked<V,V>)->Observation<V>{
        if matrix {Observation::MatrixFile(file,out)} else {Observation::Raw(file,out)}
    }
    spec fn worker_reads<V:PendingValue>(p:&V,file:Seq<u8>,source:Name,start:Seq<Observation<V>>,
        log:Seq<Observation<V>>,out:Checked<V,V>)->bool{
        exists|setting:Option<Vec<u8>>|
            #![trigger start.push(Observation::Timeout(setting))] { let prefix=start.push(Observation::Timeout(setting));
            if !lane_deadline(setting) {
                log==prefix && out==Err(V::message(LANE_TIMEOUT@))
            } else {
                (out matches Err(e) && log==prefix.push(worker_file(plain_matrix(p),file,Err(e))))
                || (out matches Ok(raw) && log==prefix.push(worker_file(plain_matrix(p),file,Ok(raw)))
                    .push(Observation::Verify(source,Ok(()))))
                || (out matches Err(e) && exists|raw:V| log==(#[trigger] prefix.push(worker_file(plain_matrix(p),file,Ok(raw))))
                    .push(Observation::Verify(source,Err(e))))
            }
        }
    }
    spec fn historical_call<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        path:&C::Arg,receipts:&C::Arg,input:&BatchPlan<V>,lane:usize,start:Seq<Observation<V>>,log:Seq<Observation<V>>,
        before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,()>)->bool{
        let dag=input.plan.at("compiler_dag"@);
        match C::parent_of(path) {
            None=>log==start && before==after && out==Err(V::message("missing compiler plan parent"@)),
            Some(dir)=>{
                let arg=C::literal(V::decimal_key(lane as u64));
                let dest=C::shard_dir(&dir,lane);
                (out matches Err(e) && before==after && worker_start(&input.plan,C::raw(path),lane,start,log,Err(e)))
                || exists|seen:Seq<Observation<V>>| #[trigger] worker_start(&input.plan,C::raw(path),lane,start,seen,Ok(())) && (
                    (out matches Err(e) && before==after && worker_reads(&input.plan,C::raw(receipts),input.source@,seen,log,Err(e)))
                    || exists|raw:V,next:Seq<Observation<V>>| #[trigger] worker_reads(&input.plan,C::raw(receipts),input.source@,seen,next,Ok(raw)) &&
                    if plain_matrix(&input.plan) {
                        matrix_work::<V,C,I>(input,lane,&arg,&dest,next,log,before,after,out)
                    } else {
                        (out matches Err(e) && log==next && after==before.push(PublishStep::Modules(*dag,Err(e))))
                        || exists|modules:V| #[trigger] historical_work::<V,I>(input,&raw,&modules,lane,&arg,&dest,
                            next,log,before.push(PublishStep::Modules(*dag,Ok(modules))),after,out)
                    })
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        worker_start(plan,C::raw(path),lane,old(io).log(),final(io).log(),out),
    ))]
    fn start_matrix<V: PendingValue, C: BatchWorker<V>>(
        plan: &V, path: &C::Arg, lane: usize, io: &mut C,
    ) -> Checked<V,()> {
        if ordinary_matrix(plan) {
            let current = io.matrix_file(path)?;
            if !current.same(plan) {
                return Err(V::error("compiler plan changed before worker"));
            }
            if !matches!(plan.field("lanes").list(), Some(xs) if lane < xs.len() && xs.len() <= 256) {
                return Err(V::error("invalid module Release lane"));
            }
        }
        Ok(())
    }

    const LANE_TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600";
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        worker_reads(&input.plan,C::raw(receipts),input.source@,old(io).log(),final(io).log(),out),
    ))]
    fn worker_receipts<V: PendingValue, C: BatchWorker<V>>(
        input: &BatchPlan<V>, receipts: &C::Arg, io: &mut C,
    ) -> Checked<V,V> {
        let setting = io.release_timeout();
        let timeout = match &setting {
            Some(bytes) => Some(bytes.as_slice()),
            None => None,
        };
        if crate::operation_budget::operation_timeout(timeout).is_none() {
            return Err(V::error(LANE_TIMEOUT));
        }
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<Observation<V>>> = verus_exec_expr!(Ghost(io.log()));
        let raw = if ordinary_matrix(&input.plan) {
            io.matrix_file(receipts)?
        } else {
            io.raw_receipts(receipts)?
        };
        #[cfg(verus_keep_ghost)]
        proof! {assert(io.log()==prior@.push(worker_file(plain_matrix(&input.plan),C::raw(receipts),Ok(raw))));}
        io.verify(input.source.as_str())?;
        Ok(raw)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        historical_call::<V,C,I>(path,receipts,input,lane,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn native_history<V: for<'a> Entries<'a>, C: BatchWorker<V>, I: HistoricalPublication<V, Arg = C::Arg>>(
        path: &C::Arg, receipts: &C::Arg, input: &BatchPlan<V>, lane: usize,
        io: &mut C, publisher: &mut I,
    ) -> Checked<V, ()> {
        let Some(parent) = C::parent(path) else {
            return Err(V::error("missing compiler plan parent"));
        };
        start_matrix(&input.plan, path, lane, io)?;
        let raw = worker_receipts(input, receipts, io)?;
        let arg = C::native(V::decimal(lane as u64).as_str());
        let dir = C::shard_path(&parent, lane);
        if ordinary_matrix(&input.plan) {
            return work_matrix(input, lane, &arg, &dir, io, publisher);
        }
        let modules = publisher.modules(input.plan.field("compiler_dag"))?;
        work_historical(input, &raw, &modules, lane, &arg, &dir, io, publisher)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait BatchWorker<V:PendingValue>:ReceiptFiles<V>+Lane<V>{
        fn overlay(&mut self)->(r:bool)
            ensures final(self).log()==old(self).log().push(Observation::Overlay(r));
        fn matrix_file(&mut self,path:&Self::Arg)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::MatrixFile(Self::raw(path),r));
        fn projection(&mut self,plan:&V)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Projection(*plan,r));
        fn base_index(&mut self,version:&str)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Base(version@,r));
        fn release_timeout(&mut self)->(r:Option<Vec<u8>>)
            ensures final(self).log()==old(self).log().push(Observation::Timeout(r));
        fn raw_receipts(&mut self,path:&Self::Arg)->(r:Checked<V,V>)
            ensures final(self).log()==old(self).log().push(Observation::Raw(Self::raw(path),r));
        spec fn literal(s:Name)->Self::Arg;
        spec fn shard_dir(dir:&Self::Arg,lane:usize)->Self::Arg;
        fn native(text:&str)->(a:Self::Arg)
            ensures a==Self::literal(text@),Self::raw(&a)==vstd::utf8::encode_utf8(text@);
        fn copy_arg(arg:&Self::Arg)->(a:Self::Arg) ensures a==*arg;
        fn shard_path(dir:&Self::Arg,lane:usize)->(a:Self::Arg) ensures a==Self::shard_dir(dir,lane);
        fn command(&mut self,program:&str,args:&[Self::Arg])->(r:Checked<V,bool>)
            ensures final(self).log()==old(self).log().push(Observation::Worker(program@,args@.map_values(|a:Self::Arg|Self::raw(&a)),r));
    }

    spec fn legacy_call<V:PendingValue,C:BatchWorker<V>>(path:&C::Arg,receipts:&C::Arg,script:Name,lane:usize,
        prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,out:Checked<V,()>)->bool {
        match C::parent_of(path) {
            None=>log==prefix && out==Err(V::message("missing compiler plan parent"@)),
            Some(dir)=>{
                let argv=seq![C::literal("-B"@),C::literal(script),C::literal("worker"@),C::literal("--plan"@),*path,
                    C::literal("--lane"@),C::literal(V::decimal_key(lane as u64)),C::literal("--receipts"@),*receipts,
                    C::literal("--output"@),C::shard_dir(&dir,lane)];
                log.len()==prefix.len()+1 && match log.last(){
                    Observation::Worker(exe,args,r)=>exe=="python3"@ && args==argv.map_values(|a:C::Arg|C::raw(&a))
                        && log==prefix.push(log.last()) && out==match r {
                            Err(e)=>Err(e),
                            Ok(false)=>Err(V::message("historical compiler worker failed"@)),
                            Ok(true)=>Ok(()),
                        },
                    _=>false,
                }
            }
        }
    }

    spec fn batch_member<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        path:&C::Arg,receipts:&C::Arg,input:&BatchPlan<V>,script:Name,lane:usize,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,()>)->bool{
        if input.coherent {
            let args=seq![*path,C::literal(V::decimal_key(lane as u64)),*receipts];
            match out{
                Err(e)=>laid_out::<V,C,I>(args,true,prefix,log,before,after,Err(e)),
                Ok(())=>exists|v:V| #[trigger] laid_out::<V,C,I>(args,true,prefix,log,before,after,Ok(v)),
            }
        } else if input.ordinary {
            historical_call::<V,C,I>(path,receipts,input,lane,prefix,log,before,after,out)
        } else if plain_matrix(&input.plan) {
            historical_call::<V,C,I>(path,receipts,input,lane,prefix.push(Observation::Overlay(false)),log,before,after,out)
            || (before==after && legacy_call::<V,C>(path,receipts,script,lane,prefix.push(Observation::Overlay(true)),log,out))
        } else {
            before==after && legacy_call::<V,C>(path,receipts,script,lane,prefix,log,out)
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait BatchWorker<V: PendingValue>: ReceiptFiles<V> + Lane<V> {
        fn overlay(&mut self) -> bool;
        fn matrix_file(&mut self, path: &Self::Arg) -> Checked<V, V>;
        fn projection(&mut self, plan: &V) -> Checked<V, V>;
        fn base_index(&mut self, version: &str) -> Checked<V, V>;
        fn release_timeout(&mut self) -> Option<Vec<u8>>;
        fn raw_receipts(&mut self, path: &Self::Arg) -> Checked<V, V>;
        fn native(text: &str) -> Self::Arg;
        fn copy_arg(arg: &Self::Arg) -> Self::Arg;
        fn shard_path(dir: &Self::Arg, lane: usize) -> Self::Arg;
        fn command(&mut self, program: &str, args: &[Self::Arg]) -> Checked<V, bool>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl BatchWorker<Value> for Published {
        // verus-boundary 62115098d9ab35f40339c1b1ab2d125ec844f019ff95f12b7d4f9121190221b8 Forward the inventory's checkout marker observation, leaving worker selection in run_member.
        fn overlay(&mut self) -> bool {
            crate::source_graph::runtime::overlay_present()
        }
        // verus-boundary cc42a1ba346da3017337164de993d2c9a2da8852fc698ef175ec3a02052ca5ed Read at most the old generation reader's limit plus one byte, preserving the first file or decoder error.
        fn matrix_file(&mut self, path: &OsString) -> Result<Value> {
            use std::io::Read;
            let mut bytes = Vec::new();
            std::fs::File::open(path)?.take((MATRIX_LIMIT + 1) as u64).read_to_end(&mut bytes)?;
            matrix_json::<Value>(&bytes)
        }
        // verus-boundary 0d4d382fd7f74c8f347b89847e454c011fe00236c26e2d8cce7873b320722298 Forward the expanded plan to the checkout key comparison with the bound host's source and package observers.
        fn projection(&mut self, plan: &Value) -> Result<Value> {
            crate::compiler_keys::runtime::matrix_checkout(plan)
        }
        // verus-boundary 668e0326e3866c3017cc064bdd619d9b4f62d2679cf12b838e2ba9f00ce768b3 Read the exact version selected by the plan using the repository's existing index transport.
        fn base_index(&mut self, version: &str) -> Result<Value> {
            crate::module_promotion::runtime::matrix_base(version)
        }
        // verus-boundary 32e5870b0bb04da88e5a7d7e69613f27adc6ba24858f21ac730e4c2967ed3451 Observe the native Release timeout bytes without lossy conversion.
        fn release_timeout(&mut self) -> Option<Vec<u8>> {
            std::env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS")
                .map(OsString::into_encoded_bytes)
        }
        // verus-boundary 588b74b7f3cc81597f1749f29758f0dc1ba3be55a16381fd45f404e018554019 Read and decode the native receipt file without validating any unit rows yet.
        fn raw_receipts(&mut self, path: &OsString) -> Result<Value> {
            Ok(serde_json::from_slice(&std::fs::read(path)?)?)
        }
        // verus-boundary 55119292289166a3112c2ef4f57524d26b6c1a273f285e23e6f761fa2cc38335 Convert UTF-8 text to a native OsString without parsing or inspecting it.
        fn native(text: &str) -> OsString {
            text.into()
        }
        // verus-boundary beab67943c68f54db723767844bd7cd133d871ca1b258bc42a262fd03d10d50d Clone the supplied native OsString preserving all argument bytes.
        fn copy_arg(arg: &OsString) -> OsString {
            arg.clone()
        }
        // verus-boundary cf7371d41394da9d0ce34b8154d932914feed2b4ccc629d72b37c1f68aae2567 Apply the original compiler-shards-{lane} decimal format and Path::join to the supplied parent.
        fn shard_path(dir: &OsString, lane: usize) -> OsString {
            std::path::Path::new(dir)
                .join(format!("compiler-shards-{lane}"))
                .into_os_string()
        }
        // verus-boundary d3c2568e33c4560ff35c3d58460c4a9af8fdfb1995c27f3e930294bcefba3830 Run the supplied command and expose the process status success bit or OS error. The caller selects arguments and handles failure.
        fn command(&mut self, program: &str, args: &[OsString]) -> Result<bool> {
            Ok(std::process::Command::new(program)
                .args(args)
                .status()?
                .success())
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        legacy_call::<V,C>(path,receipts,script@,lane,old(io).log(),final(io).log(),out),
    ))]
    fn historical_lane<V: PendingValue, C: BatchWorker<V>>(
        path: &C::Arg,
        receipts: &C::Arg,
        script: &str,
        lane: usize,
        io: &mut C,
    ) -> Checked<V, ()> {
        let Some(directory) = C::parent(path) else {
            return Err(V::error("missing compiler plan parent"));
        };
        let argv = [
            C::native("-B"),
            C::native(script),
            C::native("worker"),
            C::native("--plan"),
            C::copy_arg(path),
            C::native("--lane"),
            C::native(V::decimal(lane as u64).as_str()),
            C::native("--receipts"),
            C::copy_arg(receipts),
            C::native("--output"),
            C::shard_path(&directory, lane),
        ];
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(argv@,seq![C::literal("-B"@),C::literal(script@),C::literal("worker"@),C::literal("--plan"@),*path,
                C::literal("--lane"@),C::literal(V::decimal_key(lane as u64)),C::literal("--receipts"@),*receipts,
                C::literal("--output"@),C::shard_dir(&directory,lane)]);
        }
        if !io.command("python3", &argv)? {
            return Err(V::error("historical compiler worker failed"));
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        batch_member::<V,C,I>(path,receipts,input,script@,lane,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn run_member<V: for<'a> Entries<'a>, C: BatchWorker<V>, I: HistoricalPublication<V, Arg = C::Arg>>(
        path: &C::Arg,
        receipts: &C::Arg,
        input: &BatchPlan<V>,
        script: &str,
        lane: usize,
        io: &mut C,
        publisher: &mut I,
    ) -> Checked<V, ()> {
        if input.coherent {
            let args = [
                C::copy_arg(path),
                C::native(V::decimal(lane as u64).as_str()),
                C::copy_arg(receipts),
            ];
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(args@,seq![*path,C::literal(V::decimal_key(lane as u64)),*receipts]);}
            lane_layout(&args, true, io, publisher)?;
        } else if input.ordinary || (ordinary_matrix(&input.plan) && !io.overlay()) {
            native_history(path, receipts, input, lane, io, publisher)?;
        } else {
            historical_lane(path, receipts, script, lane, io)?;
        }
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn batch_prefix<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        path:&C::Arg,receipts:&C::Arg,input:&BatchPlan<V>,script:Name,lanes:Seq<usize>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        before:PublishedSteps<V,I>,after:PublishedSteps<V,I>)->bool
        decreases lanes.len()
    {
        if lanes.len()==0 {prefix==log && before==after}
        else {
            exists|seen:Seq<Observation<V>>,prior:PublishedSteps<V,I>|
                batch_prefix::<V,C,I>(path,receipts,input,script,lanes.drop_last(),prefix,seen,before,prior)
                && #[trigger] batch_member::<V,C,I>(path,receipts,input,script,lanes.last(),seen,log,prior,after,Ok(()))
        }
    }
    spec fn batch_lanes<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        path:&C::Arg,receipts:&C::Arg,input:&BatchPlan<V>,script:Name,lanes:Seq<usize>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,Vec<usize>>)->bool {
        match out {
            Ok(xs)=>xs@==lanes && batch_prefix::<V,C,I>(path,receipts,input,script,lanes,prefix,log,before,after),
            Err(e)=>exists|i:int,seen:Seq<Observation<V>>,prior:PublishedSteps<V,I>| 0<=i<lanes.len() &&
                #[trigger] batch_prefix::<V,C,I>(path,receipts,input,script,lanes.take(i),prefix,seen,before,prior)
                && #[trigger] batch_member::<V,C,I>(path,receipts,input,script,lanes[i],seen,log,prior,after,Err(e)),
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        batch_lanes::<V,C,I>(path,receipts,input,script@,requested@,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn run_batch_lanes<
        V: for<'a> Entries<'a>,
        C: BatchWorker<V>,
        I: HistoricalPublication<V, Arg = C::Arg>,
    >(
        path: &C::Arg,
        receipts: &C::Arg,
        input: &BatchPlan<V>,
        script: &str,
        requested: &Vec<usize>,
        io: &mut C,
        publisher: &mut I,
    ) -> Checked<V, Vec<usize>> {
        let mut completed = Vec::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=requested.len(),completed@==requested@.take(i as int),
                batch_prefix::<V,C,I>(path,receipts,input,script@,requested@.take(i as int),old(io).log(),io.log(),old(publisher).steps(),publisher.steps()),
            decreases requested.len()-i,
        ))]
        while i < requested.len() {
            let lane = requested[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(requested@.take(i+1).drop_last()==requested@.take(i as int));
                assert(requested@.take(i+1).last()==lane);
                assert(completed@.push(lane)==requested@.take(i+1));
            }
            run_member(path, receipts, input, script, lane, io, publisher)?;
            completed.push(lane);
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(requested@.take(i as int)==requested@);}
        Ok(completed)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn workers_and_receipt<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        path:&C::Arg,receipts:&C::Arg,input:&BatchPlan<V>,requested:&Vec<usize>,script:Name,result:&C::Arg,scratch:&C::Scratch,
        prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,V>)->bool{
        (out matches Err(e) && batch_lanes::<V,C,I>(path,receipts,input,script,requested@,prefix,log,before,after,Err(e)))
        || exists|seen:Seq<Observation<V>>,done:Vec<usize>|
            #[trigger] batch_lanes::<V,C,I>(path,receipts,input,script,requested@,prefix,seen,before,after,Ok(done))
            && done@==requested@ && receipt_closed::<V,C>(&input.source,requested@.len() as usize,done@,result,scratch,seen,log,out)
    }
    spec fn reserved_batch<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        args:Seq<C::Arg>,input:&BatchPlan<V>,requested:&Vec<usize>,script:Name,prefix:Seq<Observation<V>>,
        log:Seq<Observation<V>>,before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,V>)->bool{
        (out matches Err(e) && before==after && receipt_open::<V,C>(&args[3],prefix,log,Err(e)))
        || exists|seen:Seq<Observation<V>>,result:C::Arg,scratch:C::Scratch|
            #[trigger] receipt_open::<V,C>(&args[3],prefix,seen,Ok((result,scratch)))
            && workers_and_receipt::<V,C,I>(&args[0],&args[2],input,requested,script,&result,&scratch,seen,log,before,after,out)
    }
    spec fn selected_batch<V:for<'a> Entries<'a>,C:BatchWorker<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        args:Seq<C::Arg>,input:&BatchPlan<V>,requested:&Vec<usize>,prefix:Seq<Observation<V>>,
        log:Seq<Observation<V>>,before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,V>)->bool{
        let script="tools/scripts/worktree/lean_module_cache.py"@;
        (out matches Err(e) && before==after && history(input.coherent,script,prefix,log,Err(e)))
        || exists|seen:Seq<Observation<V>>| #[trigger] history(input.coherent,script,prefix,seen,Ok(()))
            && reserved_batch::<V,C,I>(args,input,requested,script,seen,log,before,after,out)
    }
    spec fn batch_result<V:for<'a> Entries<'a>,C:BatchWorker<V>+Assignments<V>,I:HistoricalPublication<V,Arg=C::Arg>>(
        args:Seq<C::Arg>,prefix:Seq<Observation<V>>,log:Seq<Observation<V>>,
        before:PublishedSteps<V,I>,after:PublishedSteps<V,I>,out:Checked<V,V>)->bool{
        (out matches Err(e) && before==after && batch_read::<V,C>(args,prefix,log,Err(e)))
        || (args.len()==4 && exists|input:BatchPlan<V>,requested:Vec<usize>,seen:Seq<Observation<V>>|
            #[trigger] batch_read::<V,C>(args,prefix,seen,Ok((input,requested))) && requested@.len()>0
            && selected_batch::<V,C,I>(args,&input,&requested,seen,log,before,after,out))
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        batch_result::<V,C,I>(args@,old(io).log(),final(io).log(),old(publisher).steps(),final(publisher).steps(),out),
    ))]
    fn batch<
        V: for<'a> Entries<'a>,
        C: BatchWorker<V> + Assignments<V> + Historical<V>,
        I: HistoricalPublication<V, Arg = C::Arg>,
    >(
        args: &[C::Arg],
        io: &mut C,
        publisher: &mut I,
    ) -> Checked<V, V> {
        let (input, requested) = batch_input(args, io)?;
        let (path, receipts, result) = (&args[0], &args[2], &args[3]);
        let script = "tools/scripts/worktree/lean_module_cache.py";
        check_history(input.coherent, script, io)?;
        let (result, scratch) = begin_receipt(result, io)?;
        let completed =
            run_batch_lanes(path, receipts, &input, script, &requested, io, publisher)?;
        finish_receipt(&input.source, requested.len(), &completed, &result, &scratch, io)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 4bcd6b91e784717b02d49ef48a52f3ffb60a1e953713c3426033f3bb16e5efcd Pass the native argv and I/O adapters to batch and convert the verified write_result status into ExitCode.
    pub fn batch_command(args: &[OsString]) -> ExitCode {
        ExitCode::from(write_result(
            batch(args, &mut Published, &mut Published),
            &mut (),
        ))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    enum Output<V,E> {
        Lock,
        Encode(V,Result<Vec<u8>,E>),
        Write(Seq<u8>,Result<(),E>),
        Error(E),
    }
    trait Console<V,E> {
        type Guard;
        spec fn events(&self)->Seq<Output<V,E>>;
        fn lock(&mut self)->(g:Self::Guard)
            ensures final(self).events()==old(self).events().push(Output::Lock);
        fn encode(&mut self,value:&V)->(r:Result<Vec<u8>,E>)
            ensures final(self).events()==old(self).events().push(Output::Encode(*value,r));
        fn write(&mut self,guard:Self::Guard,bytes:&[u8])->(r:Result<(),E>)
            ensures final(self).events()==old(self).events().push(Output::Write(bytes@,r));
        fn stderr(&mut self,error:E)
            ensures final(self).events()==old(self).events().push(Output::Error(error));
    }

    spec fn written<V,E>(log:Seq<Output<V,E>>,start:int,result:Result<V,E>,code:u8)->bool {
        let n=log.len()-start;
        match result {
            Err(e)=>n==1 && code==1 && log[start]==Output::<V,E>::Error(e),
            Ok(value)=>n>=3 && log[start]==Output::<V,E>::Lock && match log[start+1] {
                Output::Encode(input,r)=>input==value && match r {
                    Err(e)=>n==3 && code==1 && log[start+2]==Output::<V,E>::Error(e),
                    Ok(bytes)=>match log[start+2] {
                        Output::Write(sent,result)=>sent==bytes@ && match result {
                            Ok(())=>n==3 && code==0,
                            Err(e)=>n==4 && code==1 && log[start+3]==Output::<V,E>::Error(e),
                        },
                        _=>false,
                    }
                },
                _=>false,
            },
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Console<V, E> {
        type Guard;
        fn lock(&mut self) -> Self::Guard;
        fn encode(&mut self, value: &V) -> std::result::Result<Vec<u8>, E>;
        fn write(&mut self, guard: Self::Guard, bytes: &[u8]) -> std::result::Result<(), E>;
        fn stderr(&mut self, error: E);
    }

    #[cfg(not(verus_keep_ghost))]
    impl Console<Value, Box<dyn std::error::Error>> for () {
        type Guard = std::io::StdoutLock<'static>;
        // verus-boundary 80bff5f7eff4f482cb7f5362fd7417580bd27e380a758c8666bf93fe6703437c Acquire the native stdout guard before encoding the pending JSON.
        fn lock(&mut self) -> Self::Guard {
            std::io::stdout().lock()
        }
        // verus-boundary ac7c224f4f61a2f0f2f89f71da4f6a87bc6c239950a2cc80df16733ac3234a53 Return the bytes or error from serde_json::to_vec, without a trailing newline.
        fn encode(&mut self, value: &Value) -> Result<Vec<u8>> {
            Ok(serde_json::to_vec(value)?)
        }
        // verus-boundary 02270f4b137c80b71ba25db38e5a8a3c177268bfe9067056aa9d5e609fa8de3a Pass the supplied slice to the native locked stdout write_all and propagate the original I/O error.
        fn write(&mut self, mut guard: Self::Guard, bytes: &[u8]) -> Result<()> {
            Ok(guard.write_all(bytes)?)
        }
        // verus-boundary 04288f71a3373309cc178bda9b98e9000b418e6fe24d6487c7aceb2ca2c98679 Print the unmodified diagnostic to the native stderr stream with its newline.
        fn stderr(&mut self, error: Box<dyn std::error::Error>) {
            eprintln!("{error}");
        }
    }

    // The schedule check produces no bytes on success. Every command uses the
    // same error stream and reports even serialization and write failures.
    #[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
        code==if result.is_ok(){0u8}else{1u8},
        final(io).events()==match result {Ok(())=>old(io).events(),Err(e)=>old(io).events().push(Output::Error(e))},
    ))]
    fn finish<V, E, C: Console<V, E>>(result: std::result::Result<(), E>, io: &mut C) -> u8 {
        match result {
            Ok(()) => 0,
            Err(e) => {
                io.stderr(e);
                1
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
        old(io).events().is_prefix_of(final(io).events()),
        written(final(io).events(),old(io).events().len() as int,result,code),
    ))]
    fn write_result<V, E, C: Console<V, E>>(result: std::result::Result<V, E>, io: &mut C) -> u8 {
        let status = match result {
            Err(e) => Err(e),
            Ok(data) => {
                let guard = io.lock();
                match io.encode(&data) {
                    Ok(bytes) => io.write(guard, &bytes),
                    Err(e) => Err(e),
                }
            }
        };
        finish::<V, E, C>(status, io)
    }
    #[cfg(test)]
    mod tests {
        use super::*;

        #[derive(Default)]
        struct Streams {
            encode_error: bool,
            write_error: bool,
            events: Vec<&'static str>,
            bytes: Vec<u8>,
        }
        impl Console<Value, &'static str> for Streams {
            type Guard = ();
            fn lock(&mut self) {
                self.events.push("lock");
            }
            fn encode(&mut self, value: &Value) -> std::result::Result<Vec<u8>, &'static str> {
                self.events.push("encode");
                if self.encode_error {
                    Err("encode failed")
                } else {
                    Ok(serde_json::to_vec(value).unwrap())
                }
            }
            fn write(&mut self, (): (), bytes: &[u8]) -> std::result::Result<(), &'static str> {
                self.events.push("write");
                self.bytes.extend_from_slice(bytes);
                if self.write_error {
                    Err("write failed")
                } else {
                    Ok(())
                }
            }
            fn stderr(&mut self, error: &'static str) {
                self.events.push(error);
            }
        }

        #[test]
        fn pending_stdout_has_no_line_feed_and_reports_the_first_failure() {
            let input = json!({"pending":{"lanes":[2]},"resume_plan":{}});
            let expected = br#"{"pending":{"lanes":[2]},"resume_plan":{}}"#;
            let mut io = Streams::default();
            assert_eq!(write_result(Ok(input.clone()), &mut io), 0);
            assert_eq!(io.events, ["lock", "encode", "write"]);
            assert_eq!(io.bytes, expected);

            let mut io = Streams::default();
            assert_eq!(write_result::<Value, _, _>(Err("plan failed"), &mut io), 1);
            assert_eq!(io.events, ["plan failed"]);
            assert!(io.bytes.is_empty());

            let mut io = Streams {
                encode_error: true,
                write_error: true,
                ..Streams::default()
            };
            assert_eq!(write_result(Ok(input.clone()), &mut io), 1);
            assert_eq!(io.events, ["lock", "encode", "encode failed"]);
            assert!(io.bytes.is_empty());

            let mut io = Streams {
                write_error: true,
                ..Streams::default()
            };
            assert_eq!(write_result(Ok(input), &mut io), 1);
            assert_eq!(io.events, ["lock", "encode", "write", "write failed"]);
            assert_eq!(io.bytes, expected);
        }

        #[test]
        fn schedule_success_is_silent_and_failure_reports_only_the_original_error() {
            let mut io = Streams::default();
            assert_eq!(finish::<Value, _, _>(Ok(()), &mut io), 0);
            assert!(io.events.is_empty());
            assert_eq!(finish::<Value, _, _>(Err("duplicate unit"), &mut io), 1);
            assert_eq!(io.events, ["duplicate unit"]);
            assert!(io.bytes.is_empty());
        }

        #[test]
        fn resume_only_replaces_noncoherent_units_with_present_seeds_and_merges_in_order() {
            let original = json!({"compiler_dag":{"units":{"old":{}},"seeds":{"rows":{"keep":0,"same":1},"owners":{"A":"prior","B":"keep"}}}});
            let update = |p: &mut Value, resume, coherent| {
                patch_resume(
                    p,
                    resume,
                    coherent,
                    rows(&json!({"left":{"deps":[]}})).unwrap().clone(),
                    rows(&json!({"same":2,"new":3})).unwrap().clone(),
                    rows(&json!({"A":"same","C":"new"})).unwrap().clone(),
                )
            };
            for (resume, coherent) in [(false, false), (false, true), (true, true)] {
                let mut p = original.clone();
                update(&mut p, resume, coherent).unwrap();
                assert_eq!(p, original);
            }
            let mut absent = json!({"compiler_dag":{"units":{"old":{}}}});
            update(&mut absent, true, false).unwrap();
            assert_eq!(absent, json!({"compiler_dag":{"units":{"old":{}}}}));
            let mut p = original.clone();
            update(&mut p, true, false).unwrap();
            assert_eq!(
                p,
                json!({"compiler_dag":{"units":{"left":{"deps":[]}},"seeds":{"rows":{"keep":0,"same":2,"new":3},"owners":{"A":"same","B":"keep","C":"new"}}}})
            );
            let mut p = original.clone();
            p["compiler_dag"]["seeds"]["rows"] = json!([]);
            assert_eq!(
                update(&mut p, true, false).unwrap_err().to_string(),
                "invalid compiler seeds"
            );
            assert_eq!(
                p["compiler_dag"]["seeds"]["owners"],
                original["compiler_dag"]["seeds"]["owners"]
            );
            let mut p = original;
            p["compiler_dag"]["seeds"]["owners"] = json!([]);
            assert_eq!(
                update(&mut p, true, false).unwrap_err().to_string(),
                "invalid compiler seeds"
            );
            assert_eq!(p["compiler_dag"]["seeds"]["rows"]["same"], 2);
            assert_eq!(p["compiler_dag"]["units"], json!({"left":{"deps":[]}}));
        }

        #[test]
        fn pending_plan_keeps_original_metadata_and_only_rewrites_recovered_inputs() {
            let original = json!({"version":"fixed","compiler_dag":{"units":{"a":{"members":["A"],"deps":[]},
                "b":{"members":["B"],"deps":["a"]}},"seeds":{"rows":{},"owners":{}}}});
            let mut p = original.clone();
            p["targets"] = json!({"A":{"shard":"left","key":"old"}});
            p["lanes"] = json!([["left"], ["right"]]);
            p["shards"] = json!({"left":{"members":["A"]},"right":{"members":["B"]}});
            let done = json!({"left":{"version":"v","asset":"part","members":["A"]}});
            let completed = rows(&done).unwrap();
            let call = |p: &Value, resume, coherent, receipts| {
                pending_plan(
                    p,
                    original.clone(),
                    resume,
                    coherent,
                    &Splits::new(),
                    completed,
                    receipts,
                )
                .unwrap()
            };
            let (pending, saved) = call(&p, true, false, None);
            assert_eq!(
                pending,
                json!({"lanes":[1],"units":["b"],"lane_units":{"1":["b"]}})
            );
            assert_eq!(
                saved,
                json!({"version":"fixed","compiler_dag":{"units":{"b":{"members":["B"],"deps":[],"next":[]}},
                "seeds":{"rows":{"v/part":done["left"]},"owners":{"A":"v/part"}}}})
            );
            for (resume, coherent) in [(false, false), (true, true)] {
                let receipts = coherent.then(|| json!({"a":{"cache_id":"id"}}));
                let (pending, saved) = call(&p, resume, coherent, receipts.clone());
                assert_eq!(pending["units"], json!(["a", "b"]));
                assert_eq!(pending.get("receipts"), receipts.as_ref());
                assert_eq!(saved, original);
            }
            p["targets"]["A"]["compiler_input"] = json!("new");
            let (pending, saved) = call(&p, true, false, None);
            assert_eq!(pending["units"], json!(["a", "b"]));
            assert_eq!(
                saved["compiler_dag"]["seeds"],
                original["compiler_dag"]["seeds"]
            );
        }

        #[test]
        fn pending_plan_rejects_bad_seeds_before_bad_graph_and_checks_schedule_before_merging() {
            let check = |p: &Value, done: Value| {
                pending_plan(
                    p,
                    p.clone(),
                    true,
                    false,
                    &Splits::new(),
                    rows(&done).unwrap(),
                    None,
                )
            };
            let mut p = json!({"compiler_dag":{"units":[],"seeds":{"rows":[]}}});
            assert_eq!(
                check(&p, json!({"x":{}})).unwrap_err().to_string(),
                "expected compiler name"
            );
            assert_eq!(
                check(&p, json!({})).unwrap_err().to_string(),
                "expected compiler map"
            );
            p["compiler_dag"].as_object_mut().unwrap().remove("units");
            assert_eq!(
                check(&p, json!({})).unwrap_err().to_string(),
                "missing lanes"
            );
            p["lanes"] = json!([]);
            assert_eq!(
                check(&p, json!({})).unwrap_err().to_string(),
                "invalid compiler seeds"
            );
            p["compiler_dag"].as_object_mut().unwrap().remove("seeds");
            let (pending, saved) = check(&p, json!({})).unwrap();
            assert_eq!(pending, json!({"lanes":[],"units":[],"lane_units":{}}));
            assert_eq!(saved, p);
        }

        #[test]
        fn lane_scopes_check_every_shard_before_rejecting_duplicates_and_preserve_group_order() {
            let p = json!({"lanes":[["b","a"],[],["a","a"],["a","a","missing"],[1],["missing",false]],"shards":{"a":1,"b":2,"c":3}});
            let (groups, scope) = assigned_groups(&p, 0).unwrap();
            assert_eq!(groups, ["b", "a"]);
            assert_eq!(Value::Object(scope), json!({"b":2,"a":1}));
            for (i, message) in [
                (1, "invalid compiler lane"),
                (2, "invalid compiler lane"),
                (3, "unknown assigned shard"),
                (4, "expected compiler name"),
                (5, "expected compiler name"),
                (6, "unknown compiler lane"),
            ] {
                assert_eq!(assigned_groups(&p, i).unwrap_err().to_string(), message);
            }
            assert_eq!(
                assigned_groups(&json!({}), 0).unwrap_err().to_string(),
                "missing compiler lanes"
            );
        }

        #[test]
        fn lane_selection_uses_key_only_when_cache_id_is_absent() {
            let p = json!({"a":{"cache_id":"prior","sha256":"first"},"b":{"sha256":"second"}});
            let selected = checked_selection(&p, true).unwrap();
            assert_eq!(
                selected,
                Selected::from([
                    ("a".into(), ("prior".into(), "first".into())),
                    ("b".into(), ("b".into(), "second".into()))
                ])
            );
            for value in [
                json!({"a":{"cache_id":null,"sha256":"first"}}),
                json!({"a":{}}),
            ] {
                assert_eq!(
                    checked_selection(&value, true).unwrap_err().to_string(),
                    "expected compiler name"
                );
            }
            assert_eq!(
                checked_selection(&json!(false), true)
                    .unwrap_err()
                    .to_string(),
                "expected compiler map"
            );
            assert!(checked_selection(&json!(false), false).unwrap().is_empty());
        }

        #[test]
        fn lane_children_expand_in_place_and_skip_only_completed_receipts() {
            let groups = vec![
                "raw".to_owned(),
                "empty".to_owned(),
                "split".to_owned(),
                "late".to_owned(),
            ];
            let splits = Splits::from([
                ("split".into(), json!({"b":{},"a":{}})),
                ("empty".into(), json!({})),
            ]);
            let children = lane_children(&splits, &groups).unwrap();
            assert_eq!(json!(children), json!(["raw", "a", "b", "late"]));
            let mut plan = json!({"shards":{"a":{"assembly":null},"raw":{},"b":{},"late":{}}});
            let done = rows(&json!({"raw":{}})).unwrap().clone();
            let pending = |p: &Value, coherent| pending_children(p, coherent, &done, &children);
            assert_eq!(
                json!(pending(&plan, false).unwrap()),
                json!(["a", "b", "late"])
            );
            assert_eq!(
                pending(&plan, true).unwrap_err().to_string(),
                "missing receipts for compiler shard b"
            );
            plan["shards"]["b"]["assembly"] = json!({});
            assert_eq!(
                pending(&plan, true).unwrap_err().to_string(),
                "missing receipts for compiler shard late"
            );
            plan["shards"]["late"]["assembly"] = json!({});
            assert_eq!(
                json!(pending(&plan, true).unwrap()),
                json!(["a", "b", "late"])
            );
            let bad = Splits::from([("empty".into(), json!([]))]);
            assert_eq!(
                lane_children(&bad, &groups).unwrap_err().to_string(),
                "expected compiler map"
            );
        }

        #[test]
        fn worker_layout_parses_all_lanes_before_reporting_duplicate_groups_or_bad_counts() {
            let plan = json!({"lanes":[["first"],["other"]]});
            check_worker_layout(&plan, true, 3, 1, 2).unwrap();
            check_worker_layout(&plan, true, 0, 0, 0).unwrap();
            for (coherent, n, done, left) in [
                (false, 3, 1, 2),
                (true, 3, 1, 1),
                (true, 1, 2, 0),
                (true, 1, usize::MAX, 2),
            ] {
                assert_eq!(
                    check_worker_layout(&plan, coherent, n, done, left)
                        .unwrap_err()
                        .to_string(),
                    "invalid coherent compiler lane"
                );
            }
            for (lanes, expected) in [
                (json!(false), "missing compiler lanes"),
                (json!([["x"], ["x"]]), "invalid coherent compiler lane"),
                (json!([["x"], ["x"], false]), "expected compiler list"),
                (json!([["x", "x"], [false]]), "expected compiler name"),
            ] {
                let plan = json!({"lanes":lanes});
                assert_eq!(
                    check_worker_layout(&plan, true, 3, 1, 2)
                        .unwrap_err()
                        .to_string(),
                    expected
                );
            }
        }

        #[test]
        fn replacing_expanded_groups_keeps_other_lanes_and_stops_at_the_first_collision() {
            let groups = vec!["parent".to_owned(), "untouched".to_owned()];
            let all = json!({"parent":"reserved","untouched":0,"elsewhere":"other"});
            let mut p = json!({"shards":{"a":1,"b":2,"untouched":3}});
            replace_scope(&mut p, all.clone(), &groups).unwrap();
            assert_eq!(
                p["shards"],
                json!({"a":1,"b":2,"untouched":3,"elsewhere":"other"})
            );
            let mut p = json!({"shards":{"a":1,"elsewhere":2,"later":3}});
            assert_eq!(
                replace_scope(&mut p, all.clone(), &groups)
                    .unwrap_err()
                    .to_string(),
                "recovered shard collides with another lane"
            );
            // The original insert returns the old value after replacing it.
            assert_eq!(p["shards"], json!({"a":1,"elsewhere":2}));
            let mut p = json!({"shards":false});
            assert_eq!(
                replace_scope(&mut p, all, &groups).unwrap_err().to_string(),
                "expected compiler map"
            );
            assert_eq!(p["shards"], json!({"elsewhere":"other"}));
            assert_eq!(
                replace_scope(&mut p, json!(null), &groups)
                    .unwrap_err()
                    .to_string(),
                "missing shards"
            );
        }

        enum WorkerStep {
            RecoverMatrix(Value, Value, Result<Vec<String>>),
            CompileMatrix(Vec<&'static str>, Result<()>),
            SaveMatrix(&'static str, Result<Value>),
            Output(Result<()>),
            Snapshot(Value, Result<Value>),
            Validate(Result<Value>),
            Recover(&'static str, Vec<&'static str>, Result<usize>),
            Space(Result<u64>),
            Clear(Vec<&'static str>, Result<()>),
            Checkpoint(CountsForLane, Result<()>),
            Report(CountsForLane, Result<()>),
            Authorize(Result<()>),
            Restore(Result<Value>),
            Modules(Result<Value>),
            Install(&'static str, Vec<&'static str>, Result<bool>),
            Publish(&'static str, Result<Value>),
        }
        struct WorkerScript(std::collections::VecDeque<WorkerStep>);
        impl Publication<Value> for WorkerScript {
            type Archive = Value;
            type Arg = OsString;
            fn authorize(&mut self) -> Result<()> {
                let Some(WorkerStep::Authorize(r)) = self.0.pop_front() else {
                    panic!("unexpected authorization")
                };
                r
            }
            fn restore(&mut self, plan: &Value, order: &Value, checked: Value) -> Result<Value> {
                assert_eq!(plan["lanes"][0], json!(["left", "right"]));
                assert_eq!(order, &json!([]));
                assert_eq!(checked, json!({"verified":true}));
                let Some(WorkerStep::Restore(r)) = self.0.pop_front() else {
                    panic!("unexpected restore")
                };
                r
            }
            fn modules(&mut self, dag: &Value) -> Result<Value> {
                if matches!(self.0.front(),Some(WorkerStep::Snapshot(_, _))) {
                    let Some(WorkerStep::Snapshot(expected,r)) = self.0.pop_front() else { unreachable!() };
                    assert_eq!(dag, &expected);
                    return r;
                }
                assert_eq!(dag, &json!({"coherent":true}));
                let Some(WorkerStep::Modules(r)) = self.0.pop_front() else {
                    panic!("unexpected modules")
                };
                r
            }
            fn archive(source: &String, dag: &Value, inputs: &mut Value) -> Value {
                assert_eq!(source, "source");
                assert_eq!(dag, inputs.get("dag").unwrap_or(&json!({"coherent":true})));
                assert_eq!(inputs["rows"], json!({"shard":1}));
                json!("archive")
            }
            fn members(row: &Value) -> Result<Vec<String>> {
                Published::members(row)
            }
            fn install(
                &mut self,
                archive: &Value,
                modules: &Value,
                installed: &mut Vec<String>,
                members: &[String],
                candidates: bool,
                fallbacks: bool,
            ) -> Result<bool> {
                assert_eq!(archive, &json!("archive"));
                assert_eq!(modules, &json!("modules"));
                assert!(!candidates && !fallbacks);
                let Some(WorkerStep::Install(member, prior, result)) = self.0.pop_front() else {
                    panic!("unexpected install")
                };
                assert_eq!(members, &[member]);
                assert_eq!(installed.as_slice(), prior);
                installed.extend_from_slice(members);
                result
            }
            fn publish(
                &mut self,
                plan: &Value,
                checked: &Value,
                modules: &Value,
                group: &String,
                lane: &OsString,
            ) -> Result<Value> {
                let Some(WorkerStep::Publish(expected, r)) = self.0.pop_front() else {
                    panic!("unexpected publish")
                };
                assert_eq!(lane, "0");
                assert_eq!(modules, &json!("modules"));
                assert_eq!(group, expected);
                assert_eq!(checked, &json!({"verified":true}));
                assert!(plan["shards"][group].is_object());
                r
            }
        }
        impl HistoricalPublication<Value> for WorkerScript {
            fn recover_matrix(&mut self, source: &str, index: &Value, query: &Value) -> Result<Vec<String>> {
                let Some(WorkerStep::RecoverMatrix(expected, targets, result)) = self.0.pop_front() else {
                    panic!("unexpected matrix restore")
                };
                assert_eq!(source, "source");
                assert_eq!(index, &expected);
                assert_eq!(query, &json!({"modules":"modules","targets":targets}));
                result
            }
            fn compile_matrix(&mut self, modules: &Value, roots: &Vec<String>) -> Result<()> {
                let Some(WorkerStep::CompileMatrix(expected, result)) = self.0.pop_front() else {
                    panic!("unexpected matrix build")
                };
                assert_eq!(modules, &json!("modules"));
                assert_eq!(roots.as_slice(), expected);
                result
            }
            fn save_matrix(&mut self, plan: &Value, modules: &Value, group: &String, lane: &OsString) -> Result<Value> {
                let Some(WorkerStep::SaveMatrix(expected, result)) = self.0.pop_front() else {
                    panic!("unexpected matrix save")
                };
                assert_eq!(group, expected);
                assert_eq!(lane, "0");
                assert!(plan.get("compiler_dag").is_none() && plan["shards"][group].is_object());
                assert_eq!(modules, &json!("modules"));
                result
            }
            fn prepare_output(&mut self, dir: &OsString) -> Result<()> {
                assert!(dir == "compiler-shards-0" || dir == "compiler-shards-1");
                let Some(WorkerStep::Output(r)) = self.0.pop_front() else {
                    panic!("unexpected output directory")
                };
                r
            }
            fn validate(&mut self, plan: &Value, raw: &Value) -> Result<Value> {
                assert_eq!(plan["lanes"], json!([["left", "right"], ["other"]]));
                assert!(plan["shards"]["other"].is_object());
                assert_eq!(raw, &json!({"raw":"all"}));
                let Some(WorkerStep::Validate(r)) = self.0.pop_front() else {
                    panic!("unexpected receipt validation")
                };
                r
            }
            fn install_old(&mut self, archive: &Value, modules: &Value, installed: &mut Vec<String>, members: &[String]) -> Result<usize> {
                assert_eq!(archive, &json!("archive"));
                assert_eq!(modules, &json!("modules"));
                let Some(WorkerStep::Recover(member, prior, r)) = self.0.pop_front() else {
                    panic!("unexpected historical install")
                };
                assert_eq!(members, &[member]);
                assert_eq!(installed.as_slice(), prior);
                installed.extend_from_slice(members);
                r
            }
            fn publish_old(&mut self, plan: &Value, checked: &Value, modules: &Value, group: &String, lane: &OsString) -> Result<Value> {
                assert_ne!(plan["compiler_dag"]["coherent"], true);
                assert!(plan["shards"][group].get("assembly").is_none());
                self.publish(plan, checked, modules, group, lane)
            }
            fn free(&mut self) -> Result<u64> {
                let Some(WorkerStep::Space(r)) = self.0.pop_front() else {
                    panic!("unexpected space observation")
                };
                r
            }
            fn clear(&mut self, installed: &[String], modules: &Value) -> Result<()> {
                assert_eq!(modules, &json!("modules"));
                let Some(WorkerStep::Clear(names, r)) = self.0.pop_front() else {
                    panic!("unexpected removal")
                };
                assert_eq!(installed, names);
                r
            }
            fn checkpoint(&mut self, dir: &OsString, counts: CountsForLane) -> Result<()> {
                assert_eq!(dir, "compiler-shards-0");
                let Some(WorkerStep::Checkpoint(expected, r)) = self.0.pop_front() else {
                    panic!("unexpected checkpoint")
                };
                assert_eq!(counts, expected);
                r
            }
            fn report(&mut self, counts: CountsForLane) -> Result<()> {
                let Some(WorkerStep::Report(expected, r)) = self.0.pop_front() else {
                    panic!("unexpected historical worker report")
                };
                assert_eq!(counts, expected);
                r
            }
        }
        #[test]
        fn worker_accumulates_all_physical_rows_and_stops_on_install_or_publication_failure() {
            use WorkerStep::*;
            let left = "left".to_string();
            let right = "right".to_string();
            let run = |steps: Vec<WorkerStep>| {
                let mut io = WorkerScript(steps.into());
                let result = publish_children(
                    &json!({"shards":{"left":{"members":["A"]},"right":{"members":["B"]}}}),
                    &json!({"verified":true}),
                    &json!("modules"),
                    &json!("archive"),
                    &OsString::from("0"),
                    &vec![&left, &right],
                    &mut Vec::new(),
                    &mut io,
                );
                assert!(io.0.is_empty());
                result
            };
            let installed = || Install("A", vec![], Ok(true));
            let split = || Publish("left", Ok(json!({"left.1":{},"left.2":{}})));
            assert_eq!(
                run(vec![
                    installed(),
                    split(),
                    Install("B", vec!["A"], Ok(true)),
                    Publish("right", Ok(json!({"right":{}})))
                ])
                .unwrap(),
                3
            );
            assert_eq!(
                run(vec![
                    installed(),
                    split(),
                    Install("B", vec!["A"], Ok(false))
                ])
                .unwrap_err()
                .to_string(),
                "missing compiler shard input"
            );
            assert_eq!(
                run(vec![Install("A", vec![], Err("install".into()))])
                    .unwrap_err()
                    .to_string(),
                "install"
            );
            assert_eq!(
                run(vec![installed(), Publish("left", Err("publish".into()))])
                    .unwrap_err()
                    .to_string(),
                "publish"
            );
            assert_eq!(
                run(vec![installed(), Publish("left", Ok(json!([])))])
                    .unwrap_err()
                    .to_string(),
                "expected compiler map"
            );
        }

        #[test]
        fn worker_skips_empty_publication_and_stops_before_install_on_invalid_preparation() {
            use WorkerStep::*;
            let left = "left".to_owned();
            let right = "right".to_owned();
            let run = |remaining: bool, collision: bool, steps: Vec<WorkerStep>| {
                let mut io = WorkerScript(steps.into());
                let all = if collision {
                    json!({"parent":{},"right":{}})
                } else {
                    json!({"parent":{},"other":{}})
                };
                let assigned = vec![&left, &right];
                let pending = if remaining { vec![&left] } else { vec![] };
                let result = publish_lane(
                    json!({"shards":{"left":{"members":["A"]},"right":{"members":["B"]}},
                    "lanes":[["parent"],["other"]],"compiler_dag":{"coherent":true}}),
                    all,
                    &vec!["parent".to_owned()],
                    &"source".into(),
                    &json!({"verified":true}),
                    0,
                    &OsString::from("0"),
                    &assigned,
                    &pending,
                    &mut io,
                );
                assert!(io.0.is_empty());
                result
            };
            let auth = || Authorize(Ok(()));
            let inputs = || Restore(Ok(json!({"rows":{"shard":1}})));
            assert_eq!(run(false, false, vec![]).unwrap(), 0);
            assert_eq!(
                run(true, true, vec![Authorize(Err("declined".into()))])
                    .unwrap_err()
                    .to_string(),
                "declined"
            );
            assert_eq!(
                run(true, true, vec![auth()]).unwrap_err().to_string(),
                "recovered shard collides with another lane"
            );
            assert_eq!(
                run(true, false, vec![auth(), Restore(Err("restore".into()))])
                    .unwrap_err()
                    .to_string(),
                "restore"
            );
            assert_eq!(
                run(
                    true,
                    false,
                    vec![auth(), inputs(), Modules(Err("invalid modules".into()))]
                )
                .unwrap_err()
                .to_string(),
                "invalid modules"
            );
            assert_eq!(
                run(
                    true,
                    false,
                    vec![
                        auth(),
                        inputs(),
                        Modules(Ok(json!("modules"))),
                        Install("A", vec![], Ok(true)),
                        Publish("left", Ok(json!({"a":1,"b":2})))
                    ]
                )
                .unwrap(),
                2
            );
        }

        enum Step {
            Overlay(bool),
            Projection(Result<Value>),
            Base(&'static str, Result<Value>),
            Timeout(Option<Vec<u8>>),
            Raw(Result<Value>),
            Command(usize, Result<bool>),
            Absolute(Result<&'static str>),
            Exists(Result<bool>),
            Scratch(Result<()>),
            Write(Value, Result<()>),
            Link(Result<()>),
            Kind(&'static str, Result<(bool, bool)>),
            Manifest(Result<Value>),
            Stamp(Result<String>),
            Assignment(Value),
            Checked(Result<Value>),
            Plan(Result<Value>),
            Inventory(Result<Value>),
            Select(Result<Selected>),
            Receipts(Result<Value>),
            Verify(Result<()>),
            Assemble(Value, Result<Value>),
            Load(Value, Result<Splits>),
            Expand(Value, Splits, Value, Result<()>),
            Read(Value, Result<Value>),
        }

        // Every step names the exact shard scope the original dependency must receive.
        // No Release, filesystem or network access in recovery tests.
        struct Script(std::collections::VecDeque<Step>);
        impl Script {
            fn step(&mut self, plan: &Value) -> Step {
                assert_eq!(plan["source_only"], true);
                self.0.pop_front().expect("unexpected recovery call")
            }
        }
        impl Recovery<Value> for Script {
            fn assemble(&mut self, plan: &Value, units: &Selected, partial: bool) -> Result<Value> {
                assert!(partial);
                assert_eq!(units, &selection());
                let Step::Assemble(shards, result) = self.step(plan) else {
                    panic!("unexpected assembly")
                };
                assert_eq!(plan["shards"], shards);
                result
            }
            fn load(&mut self, plan: &Value) -> Result<Splits> {
                let Step::Load(shards, result) = self.step(plan) else {
                    panic!("unexpected split query")
                };
                assert_eq!(plan["shards"], shards);
                result
            }
            fn expand(&mut self, plan: &mut Value, splits: &Splits) -> Result<()> {
                let Step::Expand(shards, expected, expanded, result) = self.step(plan) else {
                    panic!("unexpected expansion")
                };
                assert_eq!(plan["shards"], shards);
                assert_eq!(splits, &expected);
                plan["shards"] = expanded;
                result
            }
            fn read(&mut self, plan: &Value) -> Result<Value> {
                let Step::Read(shards, result) = self.step(plan) else {
                    panic!("unexpected readback")
                };
                assert_eq!(plan["shards"], shards);
                result
            }
        }
        impl Checkout<Value> for Script {
            type Arg = OsString;
            fn same_arg(arg: &OsString, text: &str) -> bool {
                Published::same_arg(arg, text)
            }
            fn checked(&mut self, path: &OsString) -> Result<(String, Value)> {
                assert_eq!(path, "plan");
                let Some(Step::Plan(r)) = self.0.pop_front() else {
                    panic!("unexpected plan")
                };
                Ok(("source".into(), r?))
            }
            fn inventory(&mut self, plan: &Value) -> Result<Value> {
                assert_eq!(plan["compiler_dag"]["coherent"], true);
                assert!(plan.get("source_only").is_none());
                let Some(Step::Inventory(r)) = self.0.pop_front() else {
                    panic!("unexpected inventory")
                };
                r
            }
            fn select(
                &mut self,
                plan: &mut Value,
                entries: &Value,
                parts: &mut Vec<Value>,
            ) -> Result<Selected> {
                let Some(Step::Select(r)) = self.0.pop_front() else {
                    panic!("unexpected selection")
                };
                assert_eq!(entries, &json!(["inventory"]));
                assert!(parts.is_empty());
                plan["source_only"] = json!(true);
                parts.push(json!("physical"));
                r
            }
            fn receipts(
                &mut self,
                plan: &Value,
                selected: &Selected,
                entries: &Value,
                parts: &[Value],
            ) -> Result<Value> {
                let Step::Receipts(r) = self.step(plan) else {
                    panic!("unexpected receipts")
                };
                assert_eq!(selected, &selection());
                assert_eq!(entries, &json!(["inventory"]));
                assert_eq!(parts, &[json!("physical")]);
                r
            }
            fn verify(&mut self, source: &str) -> Result<()> {
                assert_eq!(source, "source");
                let Some(Step::Verify(r)) = self.0.pop_front() else {
                    panic!("unexpected verification")
                };
                r
            }
        }

        #[test]
        fn execute_checks_arguments_before_checkout_and_stops_on_the_first_selection_error() {
            use Step::*;
            let run = |args: &[&str], steps: Vec<Step>, expected: &str| {
                let mut io = Script(steps.into());
                let args: Vec<_> = args.iter().map(OsString::from).collect();
                let error = execute(&args, &mut io).unwrap_err();
                assert_eq!(error.to_string(), expected);
                assert!(io.0.is_empty());
            };
            let usage = "usage: compiler-pending-shards PLAN [--resume]";
            for args in [
                &[][..],
                &["plan", "--Resume"],
                &["plan", "--resume", "ignored"],
            ] {
                run(args, vec![], usage);
            }
            let args = &["plan", "--resume"];
            run(args, vec![Plan(Err("bad plan".into()))], "bad plan");
            let checked = || Plan(Ok(json!({"compiler_dag":{"coherent":true}})));
            run(
                args,
                vec![checked(), Inventory(Err("bad inventory".into()))],
                "bad inventory",
            );
            let inventory = || Inventory(Ok(json!(["inventory"])));
            run(
                args,
                vec![checked(), inventory(), Select(Err("bad selection".into()))],
                "bad selection",
            );
            run(
                args,
                vec![
                    checked(),
                    inventory(),
                    Select(Ok(selection())),
                    Receipts(Err("bad receipts".into())),
                ],
                "bad receipts",
            );
        }

        #[test]
        fn execute_rechecks_source_before_returning_pending_or_the_unchanged_coherent_plan() {
            use Step::*;
            for resume in [false, true] {
                for coherent in [json!(true), json!(false), json!("true")] {
                    let selected = coherent == true;
                    let p = json!({"compiler_dag":{"coherent":coherent},"shards":{},"lanes":[],"inherited":{}});
                    let mut args = vec![OsString::from("plan")];
                    if resume {
                        args.push(OsString::from("--resume"));
                    }
                    let mut pending = json!({"lanes":[],"units":[],"lane_units":{}});
                    let receipts = json!({"unit":{"sha256":"receipt"}});
                    if resume && selected {
                        pending["receipts"] = receipts.clone();
                    }
                    let expected = if resume {
                        json!({"pending":pending,"resume_plan":p})
                    } else {
                        pending
                    };
                    for changed in [false, true] {
                        let mut steps = vec![Plan(Ok(p.clone()))];
                        if selected {
                            steps.push(Inventory(Ok(json!(["inventory"]))));
                            steps.push(Select(Ok(selection())));
                            if resume {
                                steps.push(Receipts(Ok(receipts.clone())));
                            }
                            steps.push(Assemble(json!({}), Ok(json!({}))));
                        }
                        steps.push(Expand(json!({}), Splits::new(), json!({}), Ok(())));
                        if selected {
                            steps.push(Assemble(json!({}), Ok(json!({}))));
                        }
                        steps.push(Verify(if changed {
                            Err("source changed".into())
                        } else {
                            Ok(())
                        }));
                        let mut io = Script(steps.into());
                        let actual = execute(&args, &mut io);
                        assert!(io.0.is_empty());
                        if changed {
                            assert_eq!(actual.unwrap_err().to_string(), "source changed");
                        } else {
                            assert_eq!(actual.unwrap(), expected);
                        }
                    }
                }
            }
        }

        #[test]
        fn execute_does_not_recheck_checkout_after_failed_recovery_or_schedule() {
            use Step::*;
            for (expansion, reason) in [
                (Err("bad expansion".into()), "bad expansion"),
                (Ok(()), "missing lanes"),
            ] {
                let mut io = Script(
                    [
                        Plan(Ok(json!({"shards":{},"inherited":{}}))),
                        Expand(json!({}), Splits::new(), json!({}), expansion),
                    ]
                    .into(),
                );
                let err = execute(&[OsString::from("plan")], &mut io).unwrap_err();
                assert!(io.0.is_empty());
                assert_eq!(err.to_string(), reason);
            }
        }

        impl Lane<Value> for Script {
            fn arg_text(arg: &OsString) -> Option<&str> {
                Published::arg_text(arg)
            }
            fn parse_index(s: &str) -> Result<usize> {
                Published::parse_index(s)
            }
            fn read_checked(&mut self, plan: &Value, path: &OsString) -> Result<Value> {
                assert_eq!(path, "receipts");
                assert!(plan.get("source_only").is_none());
                let Some(Step::Checked(r)) = self.0.pop_front() else {
                    panic!("unexpected receipt check")
                };
                r
            }
        }
        fn layout(
            args: &[&str],
            run: bool,
            steps: Vec<Step>,
            worker: Vec<WorkerStep>,
        ) -> Result<Value> {
            let mut io = Script(steps.into());
            let mut publisher = WorkerScript(worker.into());
            let args: Vec<OsString> = args.iter().map(OsString::from).collect();
            let result = lane_layout(&args, run, &mut io, &mut publisher);
            assert!(io.0.is_empty() && publisher.0.is_empty());
            result
        }

        #[test]
        fn lane_layout_checks_plan_before_lane_then_checks_receipts_before_recovery() {
            use Step::*;
            let plan = || {
                Plan(Ok(
                    json!({"lanes":[["x"],[],["y"]],"shards":{"x":{}},"compiler_dag":{"coherent":true}}),
                ))
            };
            assert_eq!(
                layout(&[], true, vec![], vec![]).unwrap_err().to_string(),
                "usage: compiler-lane-layout PLAN LANE RECEIPTS"
            );
            for (id, steps, expected) in [
                ("?", vec![Plan(Err("bad plan".into()))], "bad plan"),
                ("?", vec![plan()], "invalid digit found in string"),
                ("1", vec![plan()], "invalid compiler lane"),
                ("2", vec![plan()], "unknown assigned shard"),
                ("3", vec![plan()], "unknown compiler lane"),
                (
                    "0",
                    vec![plan(), Checked(Err("bad JSON".into()))],
                    "bad JSON",
                ),
                (
                    "0",
                    vec![plan(), Checked(Ok(json!([])))],
                    "expected compiler map",
                ),
            ] {
                assert_eq!(
                    layout(&["plan", id, "receipts"], true, steps, vec![])
                        .unwrap_err()
                        .to_string(),
                    expected
                );
            }
        }

        fn lane_steps(ready: &Value, read: Value) -> Vec<Step> {
            use Step::*;
            let shards = json!({"left":{"members":["A"]},"right":{"members":["B"]}});
            let p = json!({"lanes":[["left","right"]],"compiler_dag":{"coherent":true},"shards":shards,"inherited":{}});
            vec![
                Plan(Ok(p)),
                Checked(Ok(json!({"unit":{"cache_id":"cache","sha256":"receipt"}}))),
                Assemble(shards.clone(), Ok(ready.clone())),
                Load(ready.clone(), Ok(Splits::new())),
                Expand(shards.clone(), Splits::new(), shards.clone(), Ok(())),
                Assemble(shards, Ok(ready.clone())),
                Read(ready.clone(), Ok(read)),
            ]
        }

        #[test]
        fn lane_layout_stops_on_missing_receipts_and_checks_source_before_publishing() {
            use Step::*;
            let args = &["plan", "0", "receipts"];
            let ready = json!({"left":{"members":["A"],"assembly":"a"},"right":{"members":["B"],"assembly":"b"}});
            let left = json!({"left":ready["left"]});
            assert_eq!(
                layout(args, true, lane_steps(&left, json!({})), vec![])
                    .unwrap_err()
                    .to_string(),
                "missing receipts for compiler shard right"
            );
            let mut changed = lane_steps(&ready, left.clone());
            changed.push(Verify(Err("checkout changed".into())));
            assert_eq!(
                layout(args, true, changed, vec![]).unwrap_err().to_string(),
                "checkout changed"
            );
            let mut query = lane_steps(&ready, left.clone());
            query.push(Verify(Ok(())));
            assert_eq!(
                layout(args, false, query, vec![]).unwrap(),
                json!({"lane":0,"assigned":["left","right"],"pending":["right"],"shards":ready,"complete":left,"splits":{}})
            );
        }

        #[test]
        fn lane_worker_skips_full_hits_and_authorizes_only_after_layout_checks() {
            use Step::*;
            let args = &["plan", "0", "receipts"];
            let ready = json!({"left":{"members":["A"],"assembly":"a"},"right":{"members":["B"],"assembly":"b"}});
            let mut hit = lane_steps(&ready, ready.clone());
            hit.push(Verify(Ok(())));
            assert_eq!(
                layout(args, true, hit, vec![]).unwrap(),
                json!({"compiled_modules":0,"saved_shards":0})
            );
            let mut duplicate = lane_steps(&ready, json!({}));
            let Plan(Ok(p)) = &mut duplicate[0] else {
                unreachable!()
            };
            p["lanes"] = json!([["left", "right"], ["right"]]);
            duplicate.push(Verify(Ok(())));
            assert_eq!(
                layout(args, true, duplicate, vec![])
                    .unwrap_err()
                    .to_string(),
                "invalid coherent compiler lane"
            );
            let mut cold = lane_steps(&ready, json!({}));
            cold.push(Verify(Ok(())));
            assert_eq!(
                layout(
                    args,
                    true,
                    cold,
                    vec![WorkerStep::Authorize(Err("denied".into()))]
                )
                .unwrap_err()
                .to_string(),
                "denied"
            );
        }

        impl Assignments<Value> for Script {
            fn assignment(&mut self, path: &OsString) -> Result<Vec<usize>> {
                assert_eq!(path, "assignment");
                let Some(Step::Assignment(raw)) = self.0.pop_front() else {
                    panic!("unexpected assignment read")
                };
                Ok(serde_json::from_value(raw)?)
            }
        }
        fn batch_args() -> [OsString; 4] {
            ["plan", "assignment", "receipts", "result"].map(OsString::from)
        }
        #[test]
        fn batch_input_requires_plan_and_lanes_before_assignment() {
            use Step::*;
            let run = |args: &[OsString], steps: Vec<Step>| {
                let mut io = Script(steps.into());
                let out = batch_input(args, &mut io);
                assert!(io.0.is_empty());
                out
            };
            assert_eq!(
                run(&batch_args()[..3], vec![]).unwrap_err().to_string(),
                "usage: run-compiler-shard-batch PLAN ASSIGNMENT RECEIPTS RESULT"
            );
            assert_eq!(
                run(&batch_args(), vec![Plan(Err("bad plan".into()))])
                    .unwrap_err()
                    .to_string(),
                "bad plan"
            );
            assert_eq!(
                run(&batch_args(), vec![Plan(Ok(json!({"lanes":null})))])
                    .unwrap_err()
                    .to_string(),
                "missing compiler lanes"
            );
            for raw in [json!([-1]), json!(["0"])] {
                assert!(
                    run(
                        &batch_args(),
                        vec![Plan(Ok(json!({"lanes":[["a"]]}))), Assignment(raw)]
                    )
                    .unwrap_err()
                    .is::<serde_json::Error>()
                );
            }
        }

        #[test]
        fn batch_input_rejects_empty_duplicate_and_out_of_range_before_bad_mode() {
            use Step::*;
            let run = |mode: Value, raw: Value| {
                let p = json!({"compiler_dag":mode,"lanes":[["a"],["b"]]});
                let mut io = Script([Plan(Ok(p)), Assignment(raw)].into());
                let out = batch_input(&batch_args(), &mut io);
                assert!(io.0.is_empty());
                out
            };
            let bad = json!({"coherent":"false"});
            for raw in [json!([]), json!([0, 0]), json!([0, 2]), json!([2, 0])] {
                assert_eq!(
                    run(bad.clone(), raw).unwrap_err().to_string(),
                    "invalid assigned compiler batch"
                );
            }
            for mode in [bad, json!({"coherent":null})] {
                assert_eq!(
                    run(mode, json!([0])).unwrap_err().to_string(),
                    "invalid compiler assembly mode"
                );
            }
            for (mode, coherent, ordinary) in [
                (json!({}), false, false),
                (json!({"coherent":false}), false, false),
                (json!({"coherent":true}), true, false),
                (json!({"modules":{}}), false, true),
                (json!({"coherent":false,"files":{}}), false, true),
                (json!({"coherent":true,"modules":{}}), true, false),
            ] {
                let (input, xs) = run(mode.clone(), json!([1, 0])).unwrap();
                assert_eq!(
                    (input.source, xs, input.coherent),
                    ("source".into(), vec![1, 0], coherent)
                );
                assert_eq!(input.plan["compiler_dag"], mode);
                assert_eq!(input.ordinary, ordinary);
            }
        }

        impl Historical<Value> for Script {
            fn kind(&mut self, path: &str) -> Result<(bool, bool)> {
                let Some(Step::Kind(expected, out)) = self.0.pop_front() else {
                    panic!("unexpected metadata read {path}")
                };
                assert_eq!(path, expected);
                out
            }
            fn manifest(&mut self, path: &str) -> Result<Value> {
                assert_eq!(path, "Meta/tools-release.json");
                let Some(Step::Manifest(out)) = self.0.pop_front() else {
                    panic!("unexpected manifest")
                };
                out
            }
            fn stamp(&mut self, path: &str) -> Result<String> {
                assert_eq!(path, "tools/.release-sha256");
                let Some(Step::Stamp(out)) = self.0.pop_front() else {
                    panic!("unexpected stamp")
                };
                Ok(out?.trim().to_owned())
            }
        }
        const HISTORICAL: &str = "tools/scripts/worktree/lean_module_cache.py";
        fn history_metadata() -> Vec<Step> {
            use Step::*;
            vec![
                Kind("Meta", Ok((true, false))),
                Kind("tools", Ok((true, false))),
                Kind("tools/scripts", Ok((true, false))),
                Kind("tools/scripts/worktree", Ok((true, false))),
                Kind("Meta/tools-release.json", Ok((false, true))),
                Kind("tools/.release-sha256", Ok((false, true))),
                Kind(HISTORICAL, Ok((false, true))),
            ]
        }
        fn history_check(coherent: bool, steps: Vec<Step>) -> Result<()> {
            let mut io = Script(steps.into());
            let r = check_history(coherent, HISTORICAL, &mut io);
            assert!(io.0.is_empty());
            r
        }
        #[test]
        fn history_checks_metadata_in_order_without_following_links_or_reading_past_an_error() {
            use Step::*;
            history_check(true, vec![]).unwrap();
            for (i, path, error) in [
                (0, "Meta", "invalid historical compiler directory"),
                (
                    3,
                    "tools/scripts/worktree",
                    "invalid historical compiler directory",
                ),
                (
                    4,
                    "Meta/tools-release.json",
                    "invalid historical compiler input",
                ),
                (6, HISTORICAL, "invalid historical compiler input"),
            ] {
                let mut steps = history_metadata();
                steps.truncate(i);
                steps.push(Kind(path, Ok((false, false))));
                assert_eq!(history_check(false, steps).unwrap_err().to_string(), error);
            }
            let mut steps = history_metadata();
            steps.truncate(1);
            steps.push(Kind("tools", Err("metadata".into())));
            assert_eq!(
                history_check(false, steps).unwrap_err().to_string(),
                "metadata"
            );
            let mut steps = history_metadata();
            steps.push(Manifest(Ok(json!({"sha256":false}))));
            assert_eq!(
                history_check(false, steps).unwrap_err().to_string(),
                "expected compiler name"
            );
        }
        fn historical_steps(pin: &str, stamp: Result<String>) -> Vec<Step> {
            let mut steps = history_metadata();
            steps.push(Step::Manifest(Ok(json!({"sha256":pin}))));
            steps.push(Step::Stamp(stamp));
            steps
        }
        #[test]
        fn history_requires_exact_lowercase_digest_and_observes_stamp_errors_first() {
            let d = "d".repeat(64);
            history_check(false, historical_steps(&d, Ok(format!("{d}\n")))).unwrap();
            for (pin, stamp) in [
                (d, "e".repeat(64)),
                ("D".repeat(64), "D".repeat(64)),
                ("d".repeat(63), "d".repeat(63)),
                ("d".repeat(65), "d".repeat(65)),
            ] {
                assert_eq!(
                    history_check(false, historical_steps(&pin, Ok(stamp)))
                        .unwrap_err()
                        .to_string(),
                    "unmatched historical compiler worker"
                );
            }
            assert_eq!(
                history_check(false, historical_steps("invalid", Err("stamp read".into())))
                    .unwrap_err()
                    .to_string(),
                "stamp read"
            );
        }

        impl ReceiptFiles<Value> for Script {
            type Scratch = OsString;
            fn absolute(&mut self, path: &OsString) -> Result<OsString> {
                assert_eq!(path, "result");
                let Some(Step::Absolute(r)) = self.0.pop_front() else {
                    panic!("unexpected absolute path")
                };
                Ok(r?.into())
            }
            fn exists(&mut self, path: &OsString) -> Result<bool> {
                assert!(path == "/out/result" || path == "/");
                let Some(Step::Exists(r)) = self.0.pop_front() else {
                    panic!("unexpected existence check")
                };
                r
            }
            fn parent(path: &OsString) -> Option<OsString> {
                Published::parent(path)
            }
            fn scratch(&mut self, dir: &OsString, name: &str) -> Result<OsString> {
                assert_eq!(dir, "/out");
                assert_eq!(name, "batch");
                let Some(Step::Scratch(r)) = self.0.pop_front() else {
                    panic!("unexpected scratch")
                };
                r?;
                Ok("/out/batch-1".into())
            }
            fn temporary(handle: &OsString, file: &str) -> OsString {
                std::path::Path::new(handle).join(file).into_os_string()
            }
            fn write_receipt(&mut self, path: &OsString, receipt: &Value) -> Result<()> {
                assert_eq!(path, "/out/batch-1/result.json");
                let Some(Step::Write(expected, r)) = self.0.pop_front() else {
                    panic!("unexpected receipt")
                };
                assert_eq!(receipt, &expected);
                r
            }
            fn link(&mut self, from: &OsString, to: &OsString) -> Result<()> {
                assert_eq!(from, "/out/batch-1/result.json");
                assert_eq!(to, "/out/result");
                let Some(Step::Link(r)) = self.0.pop_front() else {
                    panic!("unexpected receipt link")
                };
                r
            }
        }
        #[test]
        fn batch_receipt_does_not_make_scratch_if_path_is_unusable_or_already_exists() {
            use Step::*;
            let begin = |steps: Vec<Step>| {
                let mut io = Script(steps.into());
                let r = begin_receipt(&OsString::from("result"), &mut io);
                assert!(io.0.is_empty());
                r
            };
            let good = || Absolute(Ok("/out/result"));
            for (steps, expected) in [
                (vec![Absolute(Err("path".into()))], "path"),
                (vec![good(), Exists(Err("access".into()))], "access"),
                (
                    vec![good(), Exists(Ok(true))],
                    "compiler batch receipt already exists",
                ),
                (
                    vec![Absolute(Ok("/")), Exists(Ok(false))],
                    "missing receipt parent",
                ),
                (
                    vec![good(), Exists(Ok(false)), Scratch(Err("scratch".into()))],
                    "scratch",
                ),
            ] {
                assert_eq!(begin(steps).unwrap_err().to_string(), expected);
            }
            assert_eq!(
                begin(vec![good(), Exists(Ok(false)), Scratch(Ok(()))]).unwrap(),
                (
                    OsString::from("/out/result"),
                    OsString::from("/out/batch-1")
                )
            );
        }
        #[test]
        fn batch_receipt_verifies_checkout_and_count_before_write_then_links_without_replacing() {
            use Step::*;
            let finish = |count: usize, steps: Vec<Step>| {
                let mut io = Script(steps.into());
                let r = finish_receipt(
                    &"source".into(),
                    count,
                    &vec![1, 0],
                    &"/out/result".into(),
                    &"/out/batch-1".into(),
                    &mut io,
                );
                assert!(io.0.is_empty());
                r
            };
            let receipt = json!({"lanes":[1,0]});
            let verify = || Verify(Ok(()));
            let wrote = || Write(receipt.clone(), Ok(()));
            for (count, steps, error) in [
                (3, vec![Verify(Err("changed".into()))], "changed"),
                (3, vec![verify()], "incomplete compiler batch"),
                (
                    2,
                    vec![verify(), Write(receipt.clone(), Err("write".into()))],
                    "write",
                ),
                (
                    2,
                    vec![verify(), wrote(), Link(Err("exists".into()))],
                    "exists",
                ),
            ] {
                assert_eq!(finish(count, steps).unwrap_err().to_string(), error);
            }
            assert_eq!(
                finish(2, vec![verify(), wrote(), Link(Ok(()))]).unwrap(),
                receipt
            );
        }

        impl BatchWorker<Value> for Script {
            fn overlay(&mut self) -> bool {
                let Some(Step::Overlay(value)) = self.0.pop_front() else { panic!("unexpected overlay query") };
                value
            }
            fn matrix_file(&mut self, path: &OsString) -> Result<Value> {
                if path == "receipts" {
                    return self.raw_receipts(path);
                }
                assert_eq!(path,"plan");
                let Some(Step::Plan(r)) = self.0.pop_front() else { panic!("unexpected matrix plan") };
                r
            }
            fn projection(&mut self, plan: &Value) -> Result<Value> {
                assert!(!plan["shards"].is_null());
                let Some(Step::Projection(r)) = self.0.pop_front() else { panic!("unexpected projection") };
                r
            }
            fn base_index(&mut self, version: &str) -> Result<Value> {
                let Some(Step::Base(v,r)) = self.0.pop_front() else { panic!("unexpected base") };
                assert_eq!(version,v);
                r
            }
            fn release_timeout(&mut self) -> Option<Vec<u8>> {
                let Some(Step::Timeout(setting)) = self.0.pop_front() else {
                    panic!("unexpected timeout observation")
                };
                setting
            }
            fn raw_receipts(&mut self, path: &OsString) -> Result<Value> {
                assert_eq!(path, "receipts");
                let Some(Step::Raw(r)) = self.0.pop_front() else {
                    panic!("unexpected historical receipt read")
                };
                r
            }
            fn native(text: &str) -> OsString {
                Published::native(text)
            }
            fn copy_arg(arg: &OsString) -> OsString {
                Published::copy_arg(arg)
            }
            fn shard_path(dir: &OsString, lane: usize) -> OsString {
                Published::shard_path(dir, lane)
            }
            fn command(&mut self, program: &str, args: &[OsString]) -> Result<bool> {
                let Some(Step::Command(lane, r)) = self.0.pop_front() else {
                    panic!("unexpected worker invocation")
                };
                assert_eq!(program, "python3");
                let expected = [
                    "-B",
                    HISTORICAL,
                    "worker",
                    "--plan",
                    "plan",
                    "--lane",
                    &lane.to_string(),
                    "--receipts",
                    "receipts",
                    "--output",
                    &format!("compiler-shards-{lane}"),
                ]
                .map(OsString::from);
                assert_eq!(args, expected);
                r
            }
        }

        fn scripted_batch(steps: Vec<Step>) -> Result<Value> {
            let mut io = Script(steps.into());
            let mut publisher = WorkerScript(Default::default());
            let result = batch(&batch_args(), &mut io, &mut publisher);
            assert!(io.0.is_empty() && publisher.0.is_empty());
            result
        }
        fn open_steps() -> [Step; 3] {
            use Step::*;
            [
                Absolute(Ok("/out/result")),
                Exists(Ok(false)),
                Scratch(Ok(())),
            ]
        }
        fn matrix_start(plan: Value) -> Vec<Step> {
            let mut steps = historical_batch(json!([0]));
            steps[0] = Step::Plan(Ok(plan.clone()));
            steps.extend(open_steps());
            if ordinary_matrix(&plan) { steps.extend([Step::Overlay(false), Step::Plan(Ok(plan))]); }
            steps
        }

        #[test]
        fn matrix_lane_limit_precedes_timeout_receipts_and_second_checkout() {
            use Step::*;
            let start = |n| matrix_start(json!({
                "lanes":vec![vec!["D5"];n], "kind":"compiler","legacy":null
            }));
            let mut steps = start(257);
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(), "invalid module Release lane");
            steps = start(256);
            steps.push(Timeout(Some(b"0".to_vec())));
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(), LANE_TIMEOUT);
            let mut steps = start(256);
            steps.extend([Timeout(None),Raw(Err("bad receipt".into()))]);
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(), "bad receipt");
            let mut steps = start(1);
            steps.extend([Timeout(None),Raw(Ok(json!([]))),Verify(Err("changed".into()))]);
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(), "changed");
            let mut steps = matrix_start(json!({
                "compiler_dag":{"modules":{}},"lanes":vec![vec!["D5"];500],
            }));
            steps.extend([Timeout(None),Raw(Err("read for DAG".into()))]);
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(), "read for DAG");
            let mut steps = start(1);
            steps.truncate(steps.len()-2);
            steps.extend([Overlay(true),Command(0,Err("overlay launcher".into()))]);
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(), "overlay launcher");
            for guard in [
                json!({"kind":"compiler","legacy":{},"lanes":[["D5"]]}),
                json!({"kind":"compiler","compiler_dag":null,"lanes":[["D5"]]}),
                json!({"kind":"compiler","compiler_dag":{},"lanes":[["D5"]]}),
            ] {
                let mut steps = matrix_start(guard);
                steps.push(Command(0,Err("launcher".into())));
                assert_eq!(scripted_batch(steps).unwrap_err().to_string(), "launcher");
            }
        }

        fn d5_plan() -> Value {
            json!({
                "kind":"compiler","lanes":[["D5"]],"base_version":"prior","inherited":{},
                "targets":{
                    "D5.A":{"deps":[],"key":"new A","shard":"D5"},
                    "D5.B":{"deps":[],"key":"same B","shard":"D5"},
                    "D5.C":{"deps":["D5.A"],"key":"new C","shard":"D5"}
                },
                "shards":{"D5":{"members":["D5.A","D5.B","D5.C"],"fingerprint":"new"}}
            })
        }

        fn matrix_expanded(plan:&Value, splits:Splits, shards:&Value) -> Vec<Step> {
            use Step::*;
            let mut steps = matrix_start(plan.clone());
            steps.extend([
                Timeout(None), Raw(Ok(json!({}))), Verify(Ok(())),
                Load(plan["shards"].clone(),Ok(splits.clone())),
                Expand(plan["shards"].clone(),splits,shards.clone(),Ok(())),
            ]);
            steps
        }

        fn matrix_finish(steps:&mut Vec<Step>) {
            steps.extend([Step::Verify(Ok(())),Step::Write(json!({"lanes":[0]}),Ok(())),Step::Link(Ok(()))]);
        }

        #[test]
        fn matrix_plan_and_receipts_are_bounded_and_checkout_precedes_published_reads() {
            assert!(matrix_json::<Value>(br#"{"rows":{"f":1,"f":2}}"#).unwrap_err().to_string().contains("duplicate JSON field"));
            assert_eq!(matrix_json::<Value>(&vec![0; MATRIX_LIMIT+1]).unwrap_err().to_string(), "generation index exceeds size limit");
            let plan = d5_plan();
            let mut steps = matrix_start(plan.clone());
            *steps.last_mut().unwrap() = Step::Plan(Ok(json!({})));
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(),"compiler plan changed before worker");
            let mut steps = matrix_expanded(&plan, Splits::new(), &plan["shards"]);
            steps.push(Step::Projection(Err("keys".into())));
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(),"keys");
            let mut steps = matrix_expanded(&plan, Splits::new(), &plan["shards"]);
            steps.extend([Step::Projection(Ok(json!("modules"))),Step::Base("prior",Err("index".into()))]);
            assert_eq!(scripted_batch(steps).unwrap_err().to_string(),"index");
        }

        #[test]
        fn matrix_d5_prior_restores_b_compiles_c_and_saves_all_or_stops_on_first_error() {
            use WorkerStep::*;
            let plan = d5_plan();
            let targets = plan["targets"].clone();
            let empty = json!({"schema":"lean-module-shards-v1","kind":"compiler","targets":{},"shards":{}});
            let owner = json!({"version":"previous","asset":"physical.tar.gz","sha256":"unchanged","members":["D5.A","D5.B","D5.C"]});
            let prior = json!({"shards":{"D5":owner},"targets":{"D5.B":targets["D5.B"]}});
            for failure in 0..=5 {
                let mut steps = matrix_expanded(&plan,Splits::new(),&plan["shards"]);
                steps.extend([Step::Projection(Ok(json!("modules"))),Step::Base("prior",Ok(prior.clone())),
                    Step::Read(plan["shards"].clone(),Ok(json!({})))]);
                let at = |i| if failure==i {Err(format!("failure {i}").into())} else {Ok(())};
                let mut work = vec![Authorize(Ok(()))];
                work.extend([
                    RecoverMatrix(empty.clone(),targets.clone(),at(0).map(|_|vec![])),
                    RecoverMatrix(prior.clone(),targets.clone(),at(1).map(|_|vec!["D5.B".into()])),
                    CompileMatrix(vec!["D5.C"],at(2)),
                    Output(at(3)),
                    SaveMatrix("D5",at(4).map(|_|plan["shards"].clone())),
                ].into_iter().take(failure+1));
                if failure < 5 {
                    assert_eq!(old_batch(steps,work).unwrap_err().to_string(),format!("failure {failure}"));
                } else {
                    work.extend([Space(Ok(1<<32)),Checkpoint((2,1),Ok(())),Report((2,1),Ok(()))]);
                    matrix_finish(&mut steps);
                    assert_eq!(old_batch(steps,work).unwrap(),json!({"lanes":[0]}));
                }
            }
        }

        #[test]
        fn matrix_complete_skips_worker_and_split_resume_uses_partial_before_base() {
            use WorkerStep::*;
            let mut plan = d5_plan();
            plan["legacy"] = Value::Null;
            let mut steps = matrix_expanded(&plan,Splits::new(),&plan["shards"]);
            steps.extend([Step::Projection(Ok(json!("modules"))),Step::Base("prior",Ok(json!("fixed"))),
                Step::Read(plan["shards"].clone(),Ok(plan["shards"].clone()))]);
            matrix_finish(&mut steps);
            assert_eq!(old_batch(steps,vec![Report((0,0),Ok(()))]).unwrap(),json!({"lanes":[0]}));

            let shards = json!({"left":{"members":["D5.A"]},"right":{"members":["D5.B","D5.C"]}});
            let splits = Splits::from([("D5".into(),json!({"left":["D5.A"],"right":["D5.B","D5.C"]}))]);
            let mut steps = matrix_expanded(&plan,splits,&shards);
            let row = json!({"members":["D5.A"],"version":"original","asset":"saved","sha256":"fixed"});
            steps.extend([Step::Projection(Ok(json!("modules"))),Step::Base("prior",Ok(json!("fixed"))),
                Step::Read(shards.clone(),Ok(json!({"left":row})))]);
            let mut a = plan["targets"]["D5.A"].clone();
            a["shard"]=json!("left");
            let partial = json!({"schema":"lean-module-shards-v1","kind":"compiler","shards":{"left":row},"targets":{"D5.A":a}});
            let mut remaining = plan["targets"].clone();
            remaining.as_object_mut().unwrap().remove("D5.A");
            let work = vec![
                Authorize(Ok(())),
                RecoverMatrix(partial,plan["targets"].clone(),Ok(vec!["D5.A".into()])),
                RecoverMatrix(json!("fixed"),remaining,Ok(vec!["D5.B".into()])),
                CompileMatrix(vec!["D5.C"],Ok(())),Output(Ok(())),
                SaveMatrix("right",Ok(json!({"right":shards["right"]}))),Space(Ok(0)),
                Clear(vec!["D5.A","D5.B","D5.C"],Ok(())),Checkpoint((1,1),Ok(())),Report((1,1),Ok(())),
            ];
            matrix_finish(&mut steps);
            assert_eq!(old_batch(steps,work).unwrap(),json!({"lanes":[0]}));
        }

        #[test]
        fn matrix_low_space_reopens_saved_split_at_its_physical_owner() {
            use WorkerStep::*;
            let plan = json!({
                "kind":"compiler","lanes":[["first","second"]],"base_version":null,"inherited":{},
                "targets":{"A":{"deps":[],"shard":"first"},"B":{"deps":[],"shard":"first"},"C":{"deps":["A"],"shard":"second"}},
                "shards":{"first":{"members":["A","B"]},"second":{"members":["C"]}}
            });
            let shards = &plan["shards"];
            let mut steps = matrix_expanded(&plan,Splits::new(),shards);
            steps.extend([Step::Projection(Ok(json!("modules"))),Step::Read(shards.clone(),Ok(json!({})))]);
            let empty = json!({"schema":"lean-module-shards-v1","kind":"compiler","targets":{},"shards":{}});
            let first = json!({"A":plan["targets"]["A"],"B":plan["targets"]["B"]});
            let split = json!({
                "one":{"members":["A"],"asset":"one.tar.gz","version":"owner-1","part":4},
                "two":{"members":["B"],"asset":"two.tar.gz","version":"owner-2","part":2}
            });
            let mut index = empty.clone();
            index["targets"] = first.clone();
            index["targets"]["A"]["shard"]=json!("one");
            index["targets"]["B"]["shard"]=json!("two");
            index["shards"] = split.clone();
            let next = json!({"A":plan["targets"]["A"],"C":plan["targets"]["C"]});
            let work = vec![
                Authorize(Ok(())), RecoverMatrix(empty,first,Ok(vec![])),
                CompileMatrix(vec!["A","B"],Ok(())), Output(Ok(())), SaveMatrix("first",Ok(split)),
                Space(Ok((1u64<<32)-1)), Clear(vec!["A","B"],Ok(())), Checkpoint((2,2),Ok(())),
                RecoverMatrix(index,next,Ok(vec!["A".into()])), CompileMatrix(vec!["C"],Ok(())),
                Output(Ok(())), SaveMatrix("second",Ok(json!({"second":shards["second"]}))),
                Space(Ok(1u64<<32)),Checkpoint((3,3),Ok(())),Report((3,3),Ok(())),
            ];
            matrix_finish(&mut steps);
            assert_eq!(old_batch(steps,work).unwrap(),json!({"lanes":[0]}));
        }

        fn historical_batch(assignment: Value) -> Vec<Step> {
            use Step::*;
            let mut steps = vec![
                Plan(Ok(json!({"lanes":[["a"],["b"],["c"]]}))),
                Assignment(assignment),
            ];
            steps.extend(historical_steps(
                &"d".repeat(64),
                Ok(format!("{}\n", "d".repeat(64))),
            ));
            steps
        }
        fn dag_batch(dag: Value, lanes: Value) -> Vec<Step> {
            let mut steps = historical_batch(lanes);
            steps[0] = Step::Plan(Ok(json!({
                "compiler_dag":dag,"lanes":[["left","right"],["other"]],
                "shards":{"left":{"members":["A"]},"right":{"members":["B"]},"other":{"members":["C"]}},
                "inherited":{}
            })));
            steps.extend(open_steps());
            steps
        }

        #[test]
        fn historical_dag_batch_opens_receipts_without_starting_a_script() {
            for dag in [
                json!({"modules":{}}), json!({"coherent":false,"modules":{}}),
                json!({"environment":null}), json!({"files":null}), json!({"modules":null}),
            ] {
                let mut steps = dag_batch(dag, json!([1,0]));
                steps.push(Step::Timeout(Some(b"21600".to_vec())));
                steps.push(Step::Raw(Err("bad receipt file".into())));
                assert_eq!(scripted_batch(steps).unwrap_err().to_string(), "bad receipt file");
            }
        }
        fn old_lane(steps: &mut Vec<Step>, lane: usize, done: bool) {
            use Step::*;
            let shards = if lane == 0 {
                json!({"left":{"members":["A"]},"right":{"members":["B"]}})
            } else {
                json!({"other":{"members":["C"]}})
            };
            let read = if done { shards.clone() } else { json!({}) };
            steps.extend([
                Timeout(None),
                Raw(Ok(json!({"raw":"all"}))),
                Verify(Ok(())),
                Load(shards.clone(), Ok(Splits::new())),
                Expand(shards.clone(), Splits::new(), shards.clone(), Ok(())),
                Read(shards, Ok(read)),
            ]);
        }

        fn old_inputs(dag: &Value) -> Vec<WorkerStep> {
            use WorkerStep::*;
            vec![
                Snapshot(dag.clone(), Ok(json!("modules"))),
                Validate(Ok(json!({"verified":true}))),
                Restore(Ok(json!({"rows":{"shard":1},"dag":dag}))),
                Output(Ok(())),
            ]
        }

        fn old_batch(steps: Vec<Step>, work: Vec<WorkerStep>) -> Result<Value> {
            let mut io = Script(steps.into());
            let mut publisher = WorkerScript(work.into());
            let result = batch(&batch_args(), &mut io, &mut publisher);
            assert!(io.0.is_empty() && publisher.0.is_empty());
            result
        }

        #[test]
        fn historical_dag_batch_checks_complete_lanes_and_keeps_the_first_error() {
            use WorkerStep::*;
            let dag = json!({"modules":{}});
            let start = || dag_batch(dag.clone(), json!([1,0]));
            let mut steps = start();
            steps.push(Step::Timeout(Some(b"0".to_vec())));
            assert_eq!(old_batch(steps, vec![]).unwrap_err().to_string(), LANE_TIMEOUT);
            let mut steps = start();
            steps.extend([Step::Timeout(None),Step::Raw(Ok(json!({}))),Step::Verify(Ok(()))]);
            assert_eq!(old_batch(steps, vec![Snapshot(dag.clone(),Err("snapshot".into()))]).unwrap_err().to_string(),"snapshot");
            let mut steps = start();
            old_lane(&mut steps, 1, true);
            let mut work = old_inputs(&dag);
            work.truncate(1);
            work.push(Validate(Err("bad unrelated row".into())));
            assert_eq!(old_batch(steps,work).unwrap_err().to_string(),"bad unrelated row");
            let mut steps = start();
            old_lane(&mut steps, 1, true);
            let mut work = old_inputs(&dag);
            work.pop();
            work.push(Output(Err("output is a file".into())));
            assert_eq!(old_batch(steps,work).unwrap_err().to_string(),"output is a file");
            let mut steps = start();
            old_lane(&mut steps, 1, true);
            old_lane(&mut steps, 0, false);
            let mut work = old_inputs(&dag);
            work.push(Report((0,0),Ok(())));
            work.extend(old_inputs(&dag));
            work.push(Authorize(Err("denied".into())));
            assert_eq!(old_batch(steps,work).unwrap_err().to_string(),"denied");
        }

        #[test]
        fn historical_dag_batch_counts_physical_rows_and_evicts_only_below_four_gib() {
            use WorkerStep::*;
            for (dag, free, changed) in [
                (json!({"modules":{}}), 1u64<<32, false),
                (json!({"coherent":false,"modules":{}}), (1u64<<32)-1, true),
            ] {
                let mut steps = dag_batch(dag.clone(),json!([1,0]));
                old_lane(&mut steps,1,true);
                old_lane(&mut steps,0,false);
                let mut work = old_inputs(&dag);
                work.push(Report((0,0),Ok(())));
                work.extend(old_inputs(&dag));
                work.extend([Authorize(Ok(())),Recover("A",vec![],Ok(1)),
                    Publish("left",Ok(json!({"a":1,"b":2}))),Space(Ok(free))]);
                let prior = if changed {
                    work.push(Clear(vec!["A"],Ok(())));
                    vec![]
                } else { vec!["A"] };
                work.extend([
                    Checkpoint((1,2),Ok(())),Recover("B",prior,Ok(0)),
                    Publish("right",Ok(json!({"c":3}))),Space(Ok(u64::MAX)),
                    Checkpoint((1,3),Ok(())),Report((1,3),Ok(())),
                ]);
                if changed {
                    steps.push(Step::Verify(Err("changed".into())));
                    assert_eq!(old_batch(steps,work).unwrap_err().to_string(),"changed");
                } else {
                    let expected = json!({"lanes":[1,0]});
                    steps.extend([Step::Verify(Ok(())),Step::Write(expected.clone(),Ok(())),Step::Link(Ok(()))]);
                    assert_eq!(old_batch(steps,work).unwrap(),expected);
                }
            }
        }

        #[test]
        fn historical_dag_batch_stops_before_the_next_child_or_lane() {
            use WorkerStep::*;
            let dag=json!({"coherent":false,"modules":{}});
            for (index,error) in ["member","save","space","cleanup","checkpoint","second"].into_iter().enumerate() {
                let mut steps=dag_batch(dag.clone(),json!([0,1]));
                old_lane(&mut steps,0,false);
                let mut work=old_inputs(&dag);
                work.push(Authorize(Ok(())));
                let result = |n| if n == index {Err(error.into())} else {Ok(())};
                work.extend([
                    Recover("A",vec![],result(0).map(|_|1)),
                    Publish("left",result(1).map(|_|json!({"a":1}))),
                    Space(result(2).map(|_|0)),
                    Clear(vec!["A"],result(3)),
                    Checkpoint((1,1),result(4)),
                    Recover("B",vec![],result(5).map(|_|0)),
                ].into_iter().take(index+1));
                assert_eq!(old_batch(steps,work).unwrap_err().to_string(),error);
            }
        }

        #[test]
        fn historical_dag_overlay_snapshots_keep_the_checkout_builder() {
            for dag in [json!({}), json!({"coherent":false,"units":{},"seeds":{}})] {
                let mut steps = dag_batch(dag, json!([1]));
                steps.push(Step::Command(1, Err("checkout builder".into())));
                assert_eq!(scripted_batch(steps).unwrap_err().to_string(), "checkout builder");
            }
            for index in [3,5] {
                let mut row=json!(["pkg","A.lean",".",[],false,[],false]);
                assert!(ordinary_historical_dag(&json!({"compiler_dag":{"modules":{"A":row}}})));
                row[index]=json!(["overlay"]);
                let mut steps=dag_batch(json!({"modules":{"A":row}}),json!([1]));
                steps.push(Step::Command(1,Err("checkout builder".into())));
                assert_eq!(scripted_batch(steps).unwrap_err().to_string(),"checkout builder");
            }
        }

        #[test]
        fn batch_workers_preserve_assignment_order_and_stop_without_receipt_on_first_failure() {
            use Step::*;
            let mut steps = historical_batch(json!([1, 0]));
            steps.extend(open_steps());
            let expected = json!({"lanes":[1,0]});
            steps.extend([
                Command(1, Ok(true)),
                Command(0, Ok(true)),
                Verify(Ok(())),
                Write(expected.clone(), Ok(())),
                Link(Ok(())),
            ]);
            assert_eq!(scripted_batch(steps).unwrap(), expected);
            for (status, error) in [
                (Ok(false), "historical compiler worker failed"),
                (Err("spawn".into()), "spawn"),
            ] {
                let mut steps = historical_batch(json!([0, 2, 1]));
                steps.extend(open_steps());
                steps.extend([Command(0, Ok(true)), Command(2, status)]);
                assert_eq!(scripted_batch(steps).unwrap_err().to_string(), error);
            }
        }
        #[test]
        fn batch_stops_before_workers_for_an_existing_receipt_and_before_write_on_source_change() {
            use Step::*;
            let mut steps = historical_batch(json!([1]));
            steps.extend([Absolute(Ok("/out/result")), Exists(Ok(true))]);
            assert_eq!(
                scripted_batch(steps).unwrap_err().to_string(),
                "compiler batch receipt already exists"
            );
            let mut steps = historical_batch(json!([0]));
            steps.extend(open_steps());
            steps.extend([Command(0, Ok(true)), Verify(Err("checkout changed".into()))]);
            assert_eq!(
                scripted_batch(steps).unwrap_err().to_string(),
                "checkout changed"
            );
            let mut io = Script(Default::default());
            assert_eq!(
                historical_lane(&"/".into(), &"receipts".into(), HISTORICAL, 1, &mut io)
                    .unwrap_err()
                    .to_string(),
                "missing compiler plan parent"
            );
        }
        #[test]
        fn batch_coherent_runs_original_layout_without_historical_input_and_rechecks_before_link() {
            use Step::*;
            let ready = json!({"left":{"members":["A"],"assembly":"a"},"right":{"members":["B"],"assembly":"b"}});
            let start = |xs: Value| {
                let plan =
                    json!({"compiler_dag":{"coherent":true},"lanes":[["left","right"],["extra"]]});
                let mut steps = vec![Plan(Ok(plan)), Assignment(xs)];
                steps.extend(open_steps());
                steps.extend(lane_steps(&ready, ready.clone()));
                steps.push(Verify(Ok(())));
                steps
            };
            let mut steps = start(json!([0]));
            let receipt = json!({"lanes":[0]});
            steps.extend([Verify(Ok(())), Write(receipt.clone(), Ok(())), Link(Ok(()))]);
            assert_eq!(scripted_batch(steps).unwrap(), receipt);
            let mut steps = start(json!([0, 1]));
            steps.push(Plan(Err("plan changed".into())));
            assert_eq!(
                scripted_batch(steps).unwrap_err().to_string(),
                "plan changed"
            );
        }

        fn selection() -> Selected {
            Selected::from([("unit".into(), ("cache".into(), "receipt".into()))])
        }

        #[test]
        fn recovery_expands_all_groups_but_only_queries_addressable_missing_children() {
            use Step::*;
            let initial = json!({"group":{"members":["A","B"]},"late":{"members":["C"]}});
            let parent = json!({"group":{"members":["A","B"],"assembly":"parent"}});
            let splits = Splits::from([("group".into(), json!({"left":["A"],"right":["B"]}))]);
            let expanded =
                json!({"left":{"members":["A"]},"right":{"members":["B"]},"late":initial["late"]});
            let ready = json!({"left":{"members":["A"],"fingerprint":"aa","assembly":"old"},
                             "right":{"members":["B"],"fingerprint":"bb","assembly":"new"}});
            let right = json!({"right":ready["right"]});
            let mut plan = json!({"shards":initial,"inherited":{"left":ready["left"]}});
            let mut io = Script(
                [
                    Assemble(initial.clone(), Ok(parent.clone())),
                    Load(parent, Ok(splits.clone())),
                    Expand(initial, splits.clone(), expanded.clone(), Ok(())),
                    Assemble(expanded.clone(), Ok(ready.clone())),
                    Read(right.clone(), Ok(right)),
                ]
                .into(),
            );
            let (loaded, complete) = recover(&mut plan, Some(&selection()), &mut io).unwrap();
            assert!(io.0.is_empty());
            assert_eq!(loaded, splits);
            assert_eq!(Value::Object(complete), ready);
            assert_eq!(
                plan["shards"],
                json!({"left":ready["left"],"right":ready["right"],"late":expanded["late"]})
            );
        }

        #[test]
        fn recovery_empty_selection_skips_load_and_full_inheritance_skips_readback() {
            use Step::*;
            let initial = json!({"group":{"members":["A"]}});
            let mut plan = json!({"shards":initial,"inherited":initial});
            let mut io = Script(
                [
                    Assemble(initial.clone(), Ok(json!({}))),
                    Expand(initial.clone(), Splits::new(), initial.clone(), Ok(())),
                    Assemble(initial.clone(), Ok(json!({}))),
                ]
                .into(),
            );
            let (loaded, complete) = recover(&mut plan, Some(&selection()), &mut io).unwrap();
            assert!(io.0.is_empty() && loaded.is_empty() && complete.is_empty());
            assert_eq!(plan["shards"], initial);
            let mut io = Script(
                [
                    Load(initial.clone(), Ok(Splits::new())),
                    Expand(initial.clone(), Splits::new(), initial.clone(), Ok(())),
                ]
                .into(),
            );
            let (_, complete) = recover(&mut plan, None, &mut io).unwrap();
            assert!(io.0.is_empty());
            assert_eq!(Value::Object(complete), initial);
        }

        #[test]
        fn recovery_preserves_the_failing_scope_and_stops_before_the_next_callback() {
            use Step::*;
            let all = json!({"ready":{"members":["A"]},"waiting":{"members":["B"]}});
            let one = json!({"ready":all["ready"]});
            let fail = |steps: Vec<Step>, expected: &str, shards: &Value| {
                let mut plan = json!({"shards":all,"inherited":{}});
                let mut io = Script(steps.into());
                assert_eq!(
                    recover(&mut plan, Some(&selection()), &mut io)
                        .unwrap_err()
                        .to_string(),
                    expected
                );
                assert!(io.0.is_empty());
                assert_eq!(&plan["shards"], shards);
            };
            fail(
                vec![Assemble(all.clone(), Err("no assembly".into()))],
                "no assembly",
                &all,
            );
            fail(
                vec![Assemble(all.clone(), Ok(json!(false)))],
                "expected compiler map",
                &json!(false),
            );
            fail(
                vec![
                    Assemble(all.clone(), Ok(one.clone())),
                    Load(one.clone(), Err("split request".into())),
                ],
                "split request",
                &one,
            );
            fail(
                vec![
                    Assemble(all.clone(), Ok(json!({}))),
                    Expand(
                        all.clone(),
                        Splits::new(),
                        one.clone(),
                        Err("expansion".into()),
                    ),
                ],
                "expansion",
                &one,
            );
            for (response, message) in [
                (Err("read".into()), "read"),
                (Ok(json!(false)), "expected compiler map"),
            ] {
                fail(
                    vec![
                        Assemble(all.clone(), Ok(json!({}))),
                        Expand(all.clone(), Splits::new(), all.clone(), Ok(())),
                        Assemble(all.clone(), Ok(one.clone())),
                        Read(one.clone(), response),
                    ],
                    message,
                    &one,
                );
            }
        }

        #[test]
        fn recovery_preserves_scope_error_precedence_over_bad_inherited_receipts() {
            use Step::Assemble;
            let invalid = json!(false);
            let empty = json!({});
            for (shards, ready, expected) in [
                (&invalid, &invalid, "missing compiler shards"),
                (&empty, &invalid, "expected compiler map"),
                (&empty, &empty, "expected compiler map"),
            ] {
                let mut plan = json!({"source_only":true,"shards":shards,"inherited":false});
                let mut io = Script([Assemble(shards.clone(), Ok(ready.clone()))].into());
                assert_eq!(
                    assembled_receipts(&mut plan, Some(&selection()), &mut io)
                        .unwrap_err()
                        .to_string(),
                    expected
                );
                assert_eq!(plan["shards"], *shards);
                assert!(io.0.is_empty());
            }

            let mut plan = json!({"source_only":true,"shards":false,"inherited":false});
            let mut io = Script([].into());
            let mut check = |plan: &mut Value| {
                assembled_receipts(plan, None, &mut io)
                    .unwrap_err()
                    .to_string()
            };
            assert_eq!(check(&mut plan), "expected compiler map");
            plan["inherited"] = json!({});
            assert_eq!(check(&mut plan), "missing compiler shards");
            let mut plan = json!({"source_only":true,"inherited":{}});
            let mut io = Script([Assemble(Value::Null, Ok(json!({})))].into());
            assert_eq!(
                assembled_receipts(&mut plan, Some(&selection()), &mut io)
                    .unwrap_err()
                    .to_string(),
                "missing compiler shards"
            );
            assert_eq!(plan.get("shards"), Some(&Value::Null));
        }

        #[test]
        fn recovery_keeps_mismatched_inherited_receipts_pending_and_checks_readback() {
            let shard = json!({"members":["A","B"],"fingerprint":"p","assembly":"bound","key":"x"});
            let hit = json!({"members":["A","B"],"fingerprint":"p","assembly":"bound","key":"another","origin":"prior"});
            let mut plan = json!({"ok":shard,"order":shard,"digest":shard,"assembly":shard,"missing":shard,"unbound":shard});
            plan["unbound"].as_object_mut().unwrap().remove("assembly");
            let mut prior = json!({"ok":hit,"order":hit,"digest":hit,"assembly":hit,"unbound":hit,"unplanned":hit});
            prior["order"]["members"] = json!(["B", "A"]);
            prior["digest"]["fingerprint"] = json!("old");
            prior["assembly"]["assembly"] = json!("wrong");
            let mut complete = Rows::new();
            plan.as_object_mut()
                .unwrap()
                .retain(|k, v| retain_pending(k, v, rows(&prior).unwrap(), &mut complete));
            assert_eq!(
                Value::Object(complete.clone()),
                json!({"ok":hit,"unbound":hit})
            );
            assert_eq!(
                plan,
                json!({"order":shard,"assembly":shard,"digest":shard,"missing":shard})
            );

            let mut readback = prior;
            readback["digest"] = hit.clone();
            readback["digest"]["origin"] = json!("new");
            readback["ok"]["origin"] = json!("unexpected");
            apply_rows(rows(&readback).unwrap(), Some(&plan), &mut complete);
            assert_eq!(
                Value::Object(complete),
                json!({"ok":hit,"unbound":hit,"digest":readback["digest"]})
            );
        }

        #[test]
        fn recovery_overlays_ready_groups_without_replacing_unassembled_children() {
            let mut current = json!({"unready":{"members":["X"]},"changed":{"members":["Y"]}});
            let ready =
                json!({"changed":{"members":["Y"],"assembly":"bound"},"new":{"members":["Z"]}});
            apply_rows::<Value>(
                rows(&ready).unwrap(),
                None,
                current.as_object_mut().unwrap(),
            );
            assert_eq!(
                current,
                json!({"unready":{"members":["X"]},"changed":ready["changed"],"new":ready["new"]})
            );
        }

        #[test]
        fn collapse_keeps_breadth_first_successor_order_through_warm_diamonds() {
            let graph = json!({"a":{"members":["A"],"deps":[],"next":["stale"]},
                "b":{"members":["B","B2"],"deps":["a"]},
                "c":{"members":["C"],"deps":["a"]},
                "d":{"members":["D"],"deps":["b","c"]},
                "z":{"members":["Z"],"deps":["a"]}});
            let warm = json!({"B":"x","B2":"x","C":"y"});
            let units = rows(&graph).unwrap();
            let result = collapse::<Value>(units, rows(&warm).unwrap(), true, false).unwrap();
            assert_eq!(result.len(), 3);
            assert_eq!(result["a"]["next"], json!(["z", "d"]));
            assert_eq!(result["d"]["deps"], json!(["a"]));
            assert_eq!(result["d"]["next"], json!([]));
            for (resume, coherent) in [(true, true), (false, false)] {
                let result =
                    collapse::<Value>(units, rows(&warm).unwrap(), resume, coherent).unwrap();
                assert_eq!(result.len(), 5);
                assert_eq!(result["a"]["next"], json!(["b", "c", "z"]));
                assert_eq!(result["d"]["deps"], json!(["b", "c"]));
            }
            let partial = json!({"B":"x","C":"y"});
            let kept = collapse::<Value>(units, rows(&partial).unwrap(), true, false).unwrap();
            assert!(kept.contains_key("b"));
            assert_eq!(kept["d"]["deps"], json!(["a", "b"]));
        }

        #[test]
        fn collapse_requires_forwarded_prerequisites_and_retained_successors() {
            let missing = json!({"deps":["unknown"],"members":[]});
            assert_eq!(
                inherited_parents(&missing, &Forwarded::new())
                    .unwrap_err()
                    .to_string(),
                "missing compiler prerequisite"
            );
            let parents = Needed::from(["a", "z"]);
            let mut kept = Rows::new();
            let check = |table: &mut Rows| {
                append_successors::<Value>(&parents, "k", table)
                    .unwrap_err()
                    .to_string()
            };
            assert_eq!(check(&mut kept), "unknown compiler parent");
            kept.insert("a".into(), json!({"next":["earlier"]}));
            kept.insert("z".into(), json!({"next":null}));
            assert_eq!(check(&mut kept), "missing successors");
            assert_eq!(kept["a"]["next"], json!(["earlier", "k"]));
            let units = json!({"a":{"members":["A"],"deps":[]},"b":{"members":["B"],"deps":["a"]}});
            let warm = json!({"A":"x","B":"y"});
            assert!(
                collapse::<Value>(rows(&units).unwrap(), rows(&warm).unwrap(), true, false)
                    .unwrap()
                    .is_empty()
            );
        }

        #[test]
        fn collapse_waits_for_every_parent_before_enqueuing_once() {
            let units = json!({
                "a":{"members":["A"],"deps":[]},
                "b":{"members":["B"],"deps":["a","c"]},
                "c":{"members":["C"],"deps":[]},
                "d":{"members":["D"],"deps":["a"]},
                "e":{"members":["E"],"deps":["b","d"]},
            });
            let input = rows(&units).unwrap();
            let (reverse, mut counts, mut queue) = index_units::<Value>(input).unwrap();
            assert_eq!(queue, ["a", "c"]);
            assert_eq!(reverse["a"], ["b", "d"]);
            assert_eq!(counts["b"], 2);
            let out = collapse::<Value>(input, &Rows::new(), false, false).unwrap();
            assert_eq!(out["a"]["next"], json!(["d", "b"]));
            assert_eq!(out["c"]["next"], json!(["b"]));
            assert_eq!(out["e"]["deps"], json!(["b", "d"]));
            for (unit, expected) in [
                ("a", vec!["c", "d"]),
                ("c", vec!["d", "b"]),
                ("d", vec!["b"]),
                ("b", vec!["e"]),
                ("e", vec![]),
            ] {
                assert_eq!(Value::dequeue(&mut queue), Some(unit));
                release_children::<Value>(
                    Value::downstream(&reverse, unit),
                    &mut counts,
                    &mut queue,
                )
                .unwrap();
                assert_eq!(queue, expected);
            }
            assert!(counts.values().all(|&d| d == 0));
            assert!(
                collapse::<Value>(&Rows::new(), &Rows::new(), true, false)
                    .unwrap()
                    .is_empty()
            );
        }

        #[test]
        fn collapse_rejects_bad_edges_before_empty_members_and_unprocessed_cycles() {
            let check = |v: Value| {
                collapse::<Value>(rows(&v).unwrap(), &Rows::new(), true, false)
                    .unwrap_err()
                    .to_string()
            };
            let mut graph =
                json!({"a":{"members":[],"deps":[]},"b":{"members":["B"],"deps":["a","a"]}});
            assert_eq!(check(graph.clone()), "invalid compiler dependency");
            graph["b"]["deps"] = json!(["missing"]);
            assert_eq!(check(graph.clone()), "invalid compiler dependency");
            graph["b"]["deps"] = json!(["b"]);
            assert_eq!(check(graph.clone()), "empty compiler unit");
            graph["a"]["members"] = json!(["A"]);
            assert_eq!(check(graph), "compiler dependency cycle");
        }

        #[test]
        fn receipt_scopes_validate_owners_only_after_the_first_valid_lane_number() {
            let mut req = json!({"units":{"a":{"members":["A"],"deps":[]},"b":{"members":["A"],"deps":[]}},
                "groups":[["units",["a"]]],"received":["a","b"],"lanes":[["x"]],"shards":{"x":{"members":["A"]}}});
            let err = |r: &Value| receipt_scopes(r).unwrap_err().to_string();
            assert_eq!(receipt_scopes(&req).unwrap(), json!([["a"]]));
            req["groups"] = json!([["shards", ["0"]]]);
            assert_eq!(err(&req), "invalid compiler lane");
            req["groups"] = json!([["shards", [1]]]);
            assert_eq!(err(&req), "duplicate compiler owner");
            req["units"]["b"]["members"] = json!(["B"]);
            assert_eq!(err(&req), "expected compiler list");
            req["groups"] = json!([["units", []]]);
            assert_eq!(err(&req), "invalid receipt assignment");
            req["groups"] = json!([["units", ["a", "a"]]]);
            assert_eq!(err(&req), "invalid receipt assignment");
            req["groups"] = json!([["units", ["a"]], ["shards", [0]], ["shards", [0]]]);
            assert_eq!(receipt_scopes(&req).unwrap(), json!([["a"], ["a"], ["a"]]));
        }

        #[test]
        fn receipt_scopes_keep_assembled_splits_and_bound_the_group_count() {
            let mut req = json!({"units":{"a":{"members":["A"],"deps":[]},"b":{"members":["B"],"deps":["a"]}},
                "groups":[["shards",[0]],["units",["a"]]],"received":["ignored","b","a"],
                "lanes":[["x"]],"shards":{"x":{"members":["Seed","B"],"assembly":{}}}});
            let err = |r: &Value| receipt_scopes(r).unwrap_err().to_string();
            assert_eq!(receipt_scopes(&req).unwrap(), json!([["a", "b"], ["a"]]));
            req["received"] = json!(["a"]);
            assert_eq!(receipt_scopes(&req).unwrap(), json!([["a"], ["a"]]));
            req["groups"] = json!(vec![json!(["shards", [0]]); 256]);
            assert_eq!(receipt_scopes(&req).unwrap(), json!(vec![vec!["a"]; 256]));
            req["groups"] = json!(vec![Value::Null; 257]);
            assert_eq!(err(&req), "invalid compiler scope request");
            req["groups"] = json!([]);
            assert_eq!(err(&req), "invalid compiler scope request");
            req["groups"] = json!([null]);
            req["received"] = json!(["a", "a"]);
            assert_eq!(err(&req), "invalid compiler scope request");
            req["received"] = json!([]);
            assert_eq!(err(&req), "invalid compiler group");
            req["groups"] = json!([["shards"]]);
            assert_eq!(err(&req), "expected phase and assignment");
            req["groups"] = json!([["other", null]]);
            assert_eq!(err(&req), "missing assignment");
        }

        #[test]
        fn schedule_binds_recovered_workers_after_existing_diagnostics() {
            use sha2::{Digest, Sha256};
            let hash = |v: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&v).unwrap()));
            let a = "f".repeat(64);
            let b = "a".repeat(64); // Child sorts before its parent.
            let digest = "b".repeat(64);
            let parent = hash(json!(["lean-compiler-checkpoint-v3", a, []]));
            let child = hash(json!([
                "lean-compiler-checkpoint-v3",
                b,
                [[a, parent, digest]]
            ]));
            let unit = |key: &str, deps: Value| {
                json!({"context":null,"key":key,"fingerprint":key,"members":[key],
                    "asset":"archive","artifact_kind":"compiler","deps":deps})
            };
            let mut input = json!({
                "units":{(a.clone()):unit(&a,json!([])),(b.clone()):unit(&b,json!([a]))},
                "pending":{"units":[],"lanes":[],"lane_units":{}},"lane_count":1
            });
            for (key, id) in [(&a, &parent), (&b, &child)] {
                let mut row = input["units"][key].clone();
                row["version"] = json!("actions-cache");
                row["sha256"] = json!(digest);
                row["cache_id"] = json!(id);
                row["bytes"] = json!(2);
                input["receipts"][key] = row;
            }
            let run = |r: &Value| {
                check_schedule(r, checked_results, bind_inventory).map_err(|e| e.to_string())
            };
            assert_eq!(run(&input), Ok(()));
            let mut missing = input.clone();
            missing["receipts"].as_object_mut().unwrap().remove(&a);
            // Partial result files deliberately omit parents from earlier batches.
            checked_results(&missing).unwrap();
            assert_eq!(
                run(&missing).unwrap_err(),
                "missing compiler prerequisite receipt"
            );
            missing["pending"] = json!({"units":[],"lanes":[0],"lane_units":{"0":[a,b]}});
            assert_eq!(
                run(&missing).unwrap_err(),
                "physical plan omits a compiler prerequisite"
            );
            missing["receipts"][&b]["asset"] = json!("other");
            assert_eq!(
                run(&missing).unwrap_err(),
                "compiler receipt differs from planned inputs"
            );
            input["pending"] = json!({"units":[],"lanes":[0],"lane_units":{"0":[a,b]}});
            input["units"][&b]["context"] = json!(false);
            assert_eq!(run(&input), Ok(()));
            for (key, field, value, want) in [
                (
                    &b,
                    "cache_id",
                    json!("0".repeat(64)),
                    "compiler checkpoint differs from selected prerequisites",
                ),
                (
                    &a,
                    "sha256",
                    json!("1".repeat(64)),
                    "compiler checkpoint differs from selected prerequisites",
                ),
                (
                    &a,
                    "cache_id",
                    json!("2".repeat(64)),
                    "compiler checkpoint differs from selected prerequisites",
                ),
                (
                    &a,
                    "version",
                    json!("old"),
                    "invalid compiler worker cache address",
                ),
                (
                    &a,
                    "cache_id",
                    json!("F".repeat(64)),
                    "invalid compiler worker cache address",
                ),
                (&b, "cache_id", Value::Null, "invalid compiler cache_id"),
            ] {
                let mut wrong = input.clone();
                wrong["receipts"][key][field] = value;
                assert_eq!(run(&wrong).unwrap_err(), want);
            }
            // With no context the original Release row has no worker address.
            for key in [&a, &b] {
                input["units"][key]
                    .as_object_mut()
                    .unwrap()
                    .remove("context");
                input["receipts"][key]
                    .as_object_mut()
                    .unwrap()
                    .remove("cache_id");
                input["receipts"][key]["version"] = json!("old-part-1");
            }
            assert_eq!(run(&input), Ok(()));
        }

        #[test]
        fn check_schedule_reports_the_first_invalid_layer() {
            let a = "a".repeat(64);
            let b = "b".repeat(64);
            let mut req = json!({"units":{(a.clone()):{"deps":[b]},(b.clone()):{"deps":[]}},
                "receipts":{},"pending":{"units":[a,a],"lanes":[1,1],"lane_units":{"01":[]}}});
            let err = |r: &Value| {
                check_schedule(r, checked_results, bind_inventory)
                    .unwrap_err()
                    .to_string()
            };
            req["receipts"] = json!({"missing":{}});
            assert_eq!(err(&req), "unknown compiler receipt");
            req["receipts"] = json!({});
            assert_eq!(err(&req), "unknown or duplicate pending compiler unit");
            req["pending"]["units"] = json!([a]);
            assert_eq!(err(&req), "invalid physical lane count");
            req["lane_count"] = json!(2);
            assert_eq!(
                err(&req),
                "unknown, duplicate or unmapped pending physical lane"
            );
            req["pending"]["lanes"] = json!([1]);
            assert_eq!(
                err(&req),
                "unknown, duplicate or unmapped pending physical lane"
            );
            req["pending"]["lane_units"]["1"] = json!([false]);
            assert_eq!(
                err(&req),
                "missing or unexpected physical lane dependency list"
            );
            req["pending"]["lane_units"] = json!({"1":[false]});
            assert_eq!(err(&req), "physical plan omits a compiler prerequisite");
            req["pending"]["units"] = json!([a, b]);
            assert_eq!(err(&req), "expected compiler name");
            req["pending"]["lane_units"] = json!({"1":[b,b]});
            assert_eq!(err(&req), "physical plan omits a compiler prerequisite");
            req["pending"]["lane_units"] = json!({"1":[b,a]});
            check_schedule(&req, checked_results, bind_inventory).unwrap();
        }

        #[test]
        fn check_schedule_checks_exact_unsigned_indices_and_key_bytes() {
            let key = "F".repeat(64);
            let last = (u64::MAX - 1).to_string();
            let mut req = json!({"units":{(key.clone()):{"deps":[]}},"receipts":{},"lane_count":u64::MAX,
                "pending":{"units":[key],"lanes":[u64::MAX-1],"lane_units":{(last):[]}}});
            let err = |r: &Value| {
                check_schedule(r, checked_results, bind_inventory)
                    .unwrap_err()
                    .to_string()
            };
            assert_eq!(err(&req), "unknown or duplicate pending compiler unit");
            req["pending"]["units"] = json!([]);
            check_schedule(&req, checked_results, bind_inventory).unwrap();
            req["pending"]["lanes"] = json!([u64::MAX]);
            assert_eq!(
                err(&req),
                "unknown, duplicate or unmapped pending physical lane"
            );
            req["pending"]["lanes"] = json!([1.0]);
            assert_eq!(err(&req), "invalid physical lane");
        }

        #[test]
        fn pending_lanes_retain_their_index_across_empty_splits_and_completed_groups() {
            let dag = json!({"a":{"members":["A"],"deps":[]},"b":{"members":["B"],"deps":["a"]}});
            let splits = Splits::from([
                ("split".into(), json!({"done":{},"right":{}})),
                ("empty".into(), json!({})),
            ]);
            let done = json!({"done":{}});
            let shards = json!({"right":{"members":["B"]},"only":{"members":["Seed"]}});
            let plan = json!({"lanes":[["split","done"],["empty"],["done"],[],[],[],[],[],[],[],["only","empty"]],"shards":shards});
            assert_eq!(
                schedule(&plan, rows(&dag).unwrap(), &splits, rows(&done).unwrap()).unwrap(),
                json!({"lanes":[0,10],"units":["a","b"],"lane_units":{"0":["a","b"],"10":[]}})
            );
            let missing = json!({"lanes":[["split","missing"]],"shards":shards});
            assert_eq!(
                schedule(&missing, rows(&dag).unwrap(), &splits, rows(&done).unwrap())
                    .unwrap_err()
                    .to_string(),
                "expected compiler list"
            );
        }

        #[test]
        fn ancestry_revisits_once_and_reports_the_last_pushed_bad_root_first() {
            let dag = json!({"a":{"deps":["b","c"]},"b":{"deps":["a"]},"c":{"deps":["b"]},"bad":{"deps":false}});
            let units = rows(&dag).unwrap();
            assert_eq!(
                ancestors::<Value>(units, vec!["a", "b", "a"]).unwrap(),
                BTreeSet::from(["a", "b", "c"])
            );
            assert_eq!(
                ancestors::<Value>(units, vec!["missing", "bad"])
                    .unwrap_err()
                    .to_string(),
                "expected compiler list"
            );
            assert_eq!(
                ancestors::<Value>(units, vec!["bad", "missing"])
                    .unwrap_err()
                    .to_string(),
                "unknown compiler prerequisite"
            );
            assert!(ancestors::<Value>(units, vec![]).unwrap().is_empty());
        }

        #[test]
        fn duplicate_members_precede_bad_lanes_and_complete_children_do_not_require_members() {
            let dag = json!({"a":{"members":["A","A"],"deps":[]}});
            let splits = Splits::from([("g".into(), json!({"x":{},"y":{}}))]);
            let empty = Rows::new();
            let done = json!({"x":{},"y":{}});
            let plan = json!({"lanes":[["g"]],"shards":{"x":{},"y":{"members":["Seed"]}}});
            assert_eq!(
                schedule(&Value::Null, rows(&dag).unwrap(), &splits, &empty)
                    .unwrap_err()
                    .to_string(),
                "duplicate compiler owner"
            );
            assert_eq!(
                schedule(&plan, &empty, &splits, rows(&done).unwrap()).unwrap(),
                json!({"lanes":[],"units":[],"lane_units":{}})
            );
            assert_eq!(
                schedule(&plan, &empty, &splits, &empty)
                    .unwrap_err()
                    .to_string(),
                "expected compiler list"
            );
            let partial = json!({"x":{}});
            assert_eq!(
                schedule(&plan, &empty, &splits, rows(&partial).unwrap()).unwrap(),
                json!({"lanes":[0],"units":[],"lane_units":{"0":[]}})
            );
            assert_eq!(
                schedule(
                    &plan,
                    &empty,
                    &Splits::from([("g".into(), Value::Null)]),
                    &empty
                )
                .unwrap_err()
                .to_string(),
                "expected compiler map"
            );
        }

        #[test]
        fn seeds_check_shard_first_and_skip_only_changed_compiler_inputs() {
            let mut plan = json!({"targets":{"A":{"shard":"x","key":"a"},"B":{"shard":"x","key":"b","compiler_input":"old"},
                "C":{"shard":"y","key":"c","compiler_input":"c"}}});
            let complete = json!({"x":{"version":"v","asset":"part","members":["A","B"]},
                "y":{"version":"v","asset":"part","members":["C"]}});
            let (archives, owners) = recovered_seeds(&plan, rows(&complete).unwrap()).unwrap();
            assert_eq!(json!(archives), json!({"v/part":complete["x"]}));
            assert_eq!(json!(owners), json!({"A":"v/part","C":"v/part"}));
            plan["targets"]["B"]["shard"] = json!("y");
            assert_eq!(
                recovered_seeds(&plan, rows(&complete).unwrap())
                    .unwrap_err()
                    .to_string(),
                "invalid compiler shard assignment"
            );
            for (bad, reason) in [
                (
                    json!({"x":{"version":null,"members":[false]}}),
                    "expected compiler name",
                ),
                (
                    json!({"x":{"version":"v","asset":"a","members":null}}),
                    "expected compiler list",
                ),
                (
                    json!({"x":{"version":"v","asset":"a","members":["B",1]}}),
                    "expected compiler name",
                ),
            ] {
                assert_eq!(
                    recovered_seeds(&plan, rows(&bad).unwrap())
                        .unwrap_err()
                        .to_string(),
                    reason
                );
            }
        }

        #[test]
        fn owner_map_keeps_borrowed_keys_and_stops_on_the_first_bad_row() {
            let units = json!({"b":{"members":["B","C"]},"a":{"members":["A"]},"z":{"members":[]}});
            assert_eq!(
                member_owners::<Value>(rows(&units).unwrap()).unwrap(),
                BTreeMap::from([("A", "a"), ("B", "b"), ("C", "b")])
            );
            for (bad, expected) in [
                (
                    json!({"a":{"members":["A","A"]}}),
                    "duplicate compiler owner",
                ),
                (
                    json!({"a":{"members":["A"]},"b":{"members":["A"]}}),
                    "duplicate compiler owner",
                ),
                (
                    json!({"a":{"members":["A","A",false]}}),
                    "expected compiler name",
                ),
                (
                    json!({"a":{"members":["A","A"]},"b":{"members":false}}),
                    "duplicate compiler owner",
                ),
                (json!({"a":{}}), "expected compiler list"),
            ] {
                assert_eq!(
                    member_owners::<Value>(rows(&bad).unwrap())
                        .unwrap_err()
                        .to_string(),
                    expected
                );
            }
            assert_eq!(
                rows(&json!([])).unwrap_err().to_string(),
                "expected compiler map"
            );
        }

        #[test]
        fn resumed_lanes_skip_completed_children_and_keep_every_cold_parent() {
            let dag = json!({"a":{"members":["A"],"deps":[]},"b":{"members":["B"],"deps":["a"]},"c":{"members":["C"],"deps":["b"]}});
            let plan = json!({"lanes":[["done"],["parent"],["late"]],"shards":{
                "left":{"members":["A"]},"right":{"members":["B","Seed"]},"late":{"members":["C"]}
            }});
            let splits = Splits::from([("parent".into(), json!({"left":{},"right":{}}))]);
            let done = json!({"done":{},"left":{}});
            let warm = json!({"B":"v/b"});
            for (resume, coherent, omitted) in [
                (false, false, false),
                (true, false, true),
                (true, true, false),
            ] {
                let remaining =
                    collapse::<Value>(rows(&dag).unwrap(), rows(&warm).unwrap(), resume, coherent)
                        .unwrap();
                assert_eq!(!remaining.contains_key("b"), omitted);
                let out = schedule(&plan, &remaining, &splits, rows(&done).unwrap()).unwrap();
                if omitted {
                    assert_eq!(
                        out,
                        json!({"lanes":[1,2],"units":["a","c"],"lane_units":{"1":[],"2":["a","c"]}})
                    );
                } else {
                    assert_eq!(
                        out,
                        json!({"lanes":[1,2],"units":["a","b","c"],"lane_units":{"1":["a","b"],"2":["a","b","c"]}})
                    );
                }
            }
        }
    }
}
