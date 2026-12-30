//! Pure shard planning shared by report and compiler publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(split => ensures
    split == (count > 1 && size > capacity)
))]
pub(crate) fn split_required(count: usize, size: u64, capacity: u64) -> bool {
    count > 1 && size > capacity
}

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    limit <= capacity,
    total == 0 ==> limit == 0,
    total > 0 ==> limit < total,
    total > capacity ==> limit == capacity,
    total > 0 && total <= capacity ==> limit == total - 1
))]
fn measured_limit(capacity: u64, total: u64) -> u64 {
    if total == 0 {
        0
    } else if total <= capacity {
        total - 1
    } else {
        capacity
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (child > 0 && child < parent)
))]
fn smaller_group(child: usize, parent: usize) -> bool {
    child > 0 && child < parent
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (length <= 512 && !duplicate && !empty)
))]
fn valid_group(length: usize, duplicate: bool, empty: bool) -> bool {
    length <= 512 && !duplicate && !empty
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (compiler && version && source@ == checkout@ && mathlib@ == revision@)
))]
fn same_compiler(
    compiler: bool,
    version: bool,
    source: &[u8],
    checkout: &[u8],
    mathlib: &[u8],
    revision: &[u8],
) -> bool {
    use crate::publication_policy::equal_bytes;
    compiler && version && equal_bytes(source, checkout) && equal_bytes(mathlib, revision)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (input@.len() > 0 && input@ == published@ && group@ == owner@)
))]
fn report_member(input: &[u8], published: &[u8], group: &[u8], owner: &[u8]) -> bool {
    use crate::publication_policy::equal_bytes;
    !input.is_empty() && equal_bytes(input, published) && equal_bytes(group, owner)
}

#[cfg_attr(verus_keep_ghost, verus_spec(best => requires loads@.len() > 0,
    ensures best < loads@.len(),
        forall|i: int| 0 <= i < loads@.len() ==> loads@[best as int] <= #[trigger] loads@[i],
        forall|i: int| 0 <= i < best ==> loads@[best as int] < #[trigger] loads@[i]
))]
fn lightest(loads: &[u64]) -> usize {
    let mut best = 0;
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant best < i, i <= loads@.len(),
            forall|j:int| 0 <= j < i ==> loads@[best as int] <= #[trigger] loads@[j],
            forall|j:int| 0 <= j < best ==> loads@[best as int] < #[trigger] loads@[j],
        decreases loads@.len() - i
    ))]
    while i < loads.len() {
        if loads[i] < loads[best] {
            best = i;
        }
        i += 1;
    }
    best
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
spec fn module_char(b:u8)->bool{
    48<=b<=57 || 65<=b<=90 || 97<=b<=122 || b==95 || b==45
}
spec fn good_position(s:Seq<u8>,i:int)->bool{
    module_char(s[i]) || (s[i]==46 && i>0 && i+1<s.len() && s[i-1]!=46)
}
pub(crate) closed spec fn module_name(s:Seq<u8>)->bool{
    s.len()>0 && forall|i:int|0<=i<s.len() ==> #[trigger] good_position(s,i)
}
}

// The planner and the assigned worker accept the same nonempty, dot-separated
// ASCII segments. Digits, hyphens and underscores may also start a segment.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==module_name(name.spec_bytes())))]
pub(crate) fn valid_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(),bytes@==name.spec_bytes(),
            forall|k:int|0<=k<i ==> #[trigger] good_position(bytes@,k),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        let ok = if b == b'.' {
            i > 0 && i + 1 < bytes.len() && bytes[i - 1] != b'.'
        } else {
            (b'0' <= b && b <= b'9')
                || (b'A' <= b && b <= b'Z')
                || (b'a' <= b && b <= b'z')
                || b == b'_'
                || b == b'-'
        };
        if !ok {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!good_position(bytes@,i as int));
                assert(!module_name(bytes@)) by {
                    if module_name(bytes@) { assert(good_position(bytes@,i as int)); }
                }
            }
            return false;
        }
        i += 1;
    }
    !bytes.is_empty()
}

#[cfg(test)]
#[test]
fn planned_and_assigned_names_keep_nonempty_ascii_segments() {
    for name in ["A", "A_b.Z-1", "2.0._.-", "3Foo.Bar", "A.-abc._1"] {
        assert!(valid_name(name), "{name}");
    }
    for name in [
        "", ".", ".A", "A.", "A..B", "A.B..C", "A B", "A/B", "A:B", "A\\B", "A\0B", "a.β", "A'",
        "B+2",
    ] {
        assert!(!valid_name(name), "{name:?}");
    }
    for byte in 0..=127u8 {
        let ch = char::from(byte);
        let name = format!("A{ch}B");
        assert_eq!(
            valid_name(&name),
            byte.is_ascii_alphanumeric() || matches!(ch, '-' | '_' | '.'),
            "{byte}"
        );
    }
}

use std::collections::BTreeMap;

type Sizes = BTreeMap<String, u64>;
type Check<T> = Result<T, &'static str>;
type Assignments = Vec<Vec<String>>;

#[cfg(verus_keep_ghost)]
verus! {
type Name = Seq<char>;
type Job = (u64,Name);
type Schedule = Seq<Seq<Name>>;

spec fn alphabetic(a:Name,b:Name)->bool {
    (a.len()<=b.len() && a==b.take(a.len() as int)) ||
    exists|k:int| 0<=k<a.len() && k<b.len() && #[trigger] a.take(k)==b.take(k) && (a[k] as int)<(b[k] as int)
}
spec fn precedes(a:Job,b:Job)->bool {
    a.0>b.0 || (a.0==b.0 && alphabetic(a.1,b.1))
}

trait Planner {
    type Work;
    type Queue;
    spec fn items(input:&Self::Work)->Seq<Job>;
    spec fn sorted(work:Seq<Job>)->Seq<Job>;
    spec fn rest(q:&Self::Queue)->Seq<Job>;
    fn sort(input:Self::Work)->(q:Self::Queue)
        ensures Self::rest(&q)==Self::sorted(Self::items(&input)),
            Self::rest(&q).len()==Self::items(&input).len()<=usize::MAX,
            Self::rest(&q).to_multiset()==Self::items(&input).to_multiset(),
            forall|i:int|0<i<Self::rest(&q).len() ==>
                precedes(Self::rest(&q)[i-1],#[trigger] Self::rest(&q)[i]);
    fn next(q:&mut Self::Queue)->(r:Option<(u64,String)>)
        ensures match r {
            None=>Self::rest(old(q)).len()==0,
            Some((n,k))=>Self::rest(old(q)).len()>0 && Self::rest(old(q))[0]==(n,k@)
                && Self::rest(final(q))==Self::rest(old(q)).drop_first(),
        };
    fn size(q:&Self::Queue)->(r:usize) ensures r==Self::rest(q).len();
    fn lookup(sizes:&Sizes,name:&String)->(r:Option<u64>)
        ensures r==if sizes.deep_view().contains_key(name@) {Some(sizes.deep_view()[name@])} else {None};
}

spec fn total_size(sizes:Map<Name,u64>,names:Seq<Name>,total:u64)->Check<u64>
    decreases names.len()
{
    if names.len()==0 {Ok(total)}
    else if !sizes.contains_key(names[0]) {Err("unknown module")}
    else if total+sizes[names[0]]>u64::MAX {Err("shard size overflow")}
    else {total_size(sizes,names.drop_first(),(total+sizes[names[0]]) as u64)}
}

spec fn first_minimum(loads:Seq<u64>,i:int)->bool {
    &&& 0<=i<loads.len()
    &&& forall|j:int|0<=j<loads.len() ==> loads[i] <= #[trigger] loads[j]
    &&& forall|j:int|0<=j<i ==> loads[i] < #[trigger] loads[j]
}
spec fn pick(loads:Seq<u64>)->int {
    choose|i:int|first_minimum(loads,i)
}
proof fn unique_minimum(loads:Seq<u64>,i:int)
    requires first_minimum(loads,i)
    ensures pick(loads)==i
{
    assert(exists|k:int|first_minimum(loads,k));
    let j=pick(loads);
    assert(first_minimum(loads,j));
    if i<j {assert(loads[j]<loads[i]);}
    if j<i {assert(loads[i]<loads[j]);}
}

spec fn allocated(todo:Seq<Job>,loads:Seq<u64>,lanes:Schedule)->Check<Schedule>
    decreases todo.len()
{
    if todo.len()==0 {Ok(lanes)}
    else {
        let i=pick(loads);
        let sum=loads[i]+todo[0].0;
        if sum>u64::MAX {Err("worker load overflow")}
        else {allocated(todo.drop_first(),loads.update(i,sum as u64),lanes.update(i,lanes[i].push(todo[0].1)))}
    }
}
spec fn distribution<T:Planner>(work:Seq<Job>,workers:usize)->Check<Schedule> {
    let n=if workers<work.len(){workers as nat}else{work.len()};
    if workers==0 {Err("missing workers")}
    else {allocated(T::sorted(work),Seq::new(n,|_|0u64),Seq::new(n,|_|Seq::empty()))}
}
}

#[cfg(not(verus_keep_ghost))]
trait Planner {
    type Work;
    type Queue;
    fn sort(input: Self::Work) -> Self::Queue;
    fn next(q: &mut Self::Queue) -> Option<(u64, String)>;
    fn size(q: &Self::Queue) -> usize;
    fn lookup(sizes: &Sizes, name: &String) -> Option<u64>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
    out==total_size(sizes.deep_view(),names.deep_view(),0),
))]
fn weight<T: Planner>(sizes: &Sizes, names: &[String]) -> Check<u64> {
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(names.deep_view().skip(0),names.deep_view()); }
    let mut total = 0u64;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=names.len(),
            total_size(sizes.deep_view(),names.deep_view().skip(i as int),total)
                ==total_size(sizes.deep_view(),names.deep_view(),0),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let tail=names.deep_view().skip(i as int);
            assert(tail[0]==names@[i as int]@);
            assert(tail.drop_first()==names.deep_view().skip(i+1));
        }
        let Some(bytes) = T::lookup(sizes, &names[i]) else {
            return Err("unknown module");
        };
        let Some(sum) = total.checked_add(bytes) else {
            return Err("shard size overflow");
        };
        total = sum;
        i += 1;
    }
    Ok(total)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
    distribution::<T>(T::items(&missing),workers)==match out {
        Ok(lanes)=>Ok(lanes.deep_view()), Err(e)=>Err(e),
    },
    out matches Ok(lanes) ==> lanes.len()==if workers<T::items(&missing).len(){workers as nat}else{T::items(&missing).len()},
))]
fn distribute<T: Planner>(missing: T::Work, workers: usize) -> Check<Assignments> {
    if workers == 0 {
        return Err("missing workers");
    }
    let mut jobs = T::sort(missing);
    let count = T::size(&jobs);
    let width = if workers < count { workers } else { count };
    let mut loads = Vec::with_capacity(width);
    let mut lanes = Vec::with_capacity(width);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant loads.len()==lanes.len()<=width,
            forall|i:int|0<=i<loads.len() ==> #[trigger] loads@[i]==0,
            forall|i:int|0<=i<lanes.len() ==> #[trigger] lanes@[i].len()==0,
        decreases width-loads.len(),
    ))]
    while loads.len() < width {
        loads.push(0u64);
        lanes.push(Vec::<String>::new());
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(loads@,Seq::new(width as nat,|_|0u64));
        assert forall|i:int|0<=i<width implies #[trigger] lanes.deep_view()[i]==Seq::<Name>::empty() by {
            assert(lanes@[i].len()==0);
            vstd::assert_seqs_equal!(lanes@[i].deep_view(),Seq::<Name>::empty());
        }
        vstd::assert_seqs_equal!(lanes.deep_view(),Seq::new(width as nat,|_|Seq::<Name>::empty()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant loads.len()==lanes.len()==width, T::rest(&jobs).len()<=count,
            count==T::items(&missing).len(),workers>0,
            width==if workers<count {workers}else{count},
            allocated(T::rest(&jobs),loads@,lanes.deep_view())==distribution::<T>(T::items(&missing),workers),
        decreases T::rest(&jobs).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<(Seq<Job>,Seq<u64>,Schedule)> =
            verus_exec_expr!(Ghost((T::rest(&jobs),loads@,lanes.deep_view())));
        let Some((size, name)) = T::next(&mut jobs) else {
            return Ok(lanes);
        };
        let lane = lightest(&loads);
        #[cfg(verus_keep_ghost)]
        proof! { unique_minimum(loads@,lane as int); }
        let Some(sum) = loads[lane].checked_add(size) else {
            return Err("worker load overflow");
        };
        loads[lane] = sum;
        #[cfg(verus_keep_ghost)]
        let old_lanes: Ghost<Seq<Vec<String>>> = verus_exec_expr!(Ghost(lanes@));
        lanes[lane].push(name);
        #[cfg(verus_keep_ghost)]
        proof! {
            let j=lane as int;
            assert(lanes@[j]@==old_lanes@[j]@.push(name));
            vstd::assert_seqs_equal!(lanes@[j].deep_view(),before@.2[j].push(name@));
            assert forall|i:int|0<=i<width && i!=j implies #[trigger] lanes.deep_view()[i]==before@.2[i] by {
                assert(lanes@[i]==old_lanes@[i]);
            }
            vstd::assert_seqs_equal!(lanes.deep_view(),before@.2.update(j,before@.2[j].push(name@)));
        }
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Previous {
    members: Vec<String>,
    bytes: u64,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    module_sizes: Sizes,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Target {
    key: String,
    compiler_input: Option<String>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct CompilerTarget {
    shard: String,
    key: String,
    compiler_input: Option<String>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct CompilerShard {
    key: String,
    members: Vec<String>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct CompilerIndex {
    schema: String,
    kind: Option<String>,
    version: String,
    source: String,
    mathlib: String,
    targets: BTreeMap<String, CompilerTarget>,
    shards: BTreeMap<String, CompilerShard>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct ReportRequest {
    source: String,
    compiler_index: CompilerIndex,
    #[cfg_attr(not(verus_keep_ghost), serde(flatten))]
    request: Request,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Measured {
    bytes: u64,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Legacy {
    targets: BTreeMap<String, Measured>,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Request {
    kind: String,
    capacity: u64,
    workers: usize,
    mathlib: String,
    mathlib_version: String,
    targets: BTreeMap<String, Target>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    previous: BTreeMap<String, Previous>,
    legacy: Option<Legacy>,
    groups: Option<Groups>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    compiler_keys: BTreeMap<String, String>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    confirmed: BTreeSet<String>,
}

#[cfg(verus_keep_ghost)]
use vstd::{std_specs::iter::IteratorSpec, map::assert_maps_equal_internal, assert_sets_equal_internal};
use std::collections::{btree_map::Iter, BTreeSet};

type Seen<'a> = BTreeSet<&'a String>;
type Groups = BTreeMap<String, Vec<String>>;

#[cfg(verus_keep_ghost)]
verus! {
type Entries<'a,V> = Seq<(&'a String,&'a V)>;
type Estimates = Map<Name,u64>;

spec fn prior_bytes(rows:&Legacy,name:Name)->Option<u64> {

    if exists|k:String|#[trigger] rows.targets@.contains_key(k) && k@==name {
        let k=choose|k:String|#[trigger] rows.targets@.contains_key(k) && k@==name;
        Some(rows.targets@[k].bytes)
    } else {None}
}

trait Measurements:Planner {
    spec fn entries<V>(rows:&BTreeMap<String,V>)->Entries<'_,V>;
    fn iter<V>(rows:&BTreeMap<String,V>)->(r:Iter<'_,String,V>)
        ensures r.remaining()==Self::entries(rows), r.remaining().unref().to_set()==rows@.kv_pairs(),
            r.remaining().len()==rows@.len(),
            forall|i:int|0<i<r.remaining().len() ==> alphabetic(r.remaining()[i-1].0@, (#[trigger] r.remaining()[i]).0@);
    fn measurement(rows:&Legacy,name:&String)->(out:Option<u64>)
        ensures out==prior_bytes(rows,name@);
    fn record(sizes:&mut Sizes,name:&str,value:u64)->(r:Option<u64>)
        ensures final(sizes).deep_view()==old(sizes).deep_view().insert(name@,value),
            r==if old(sizes).deep_view().contains_key(name@) {Some(old(sizes).deep_view()[name@])} else {None};
    fn entry<'a>(sizes:&'a mut Sizes,name:&String)->(out:Option<&'a mut u64>)
        ensures match out {
            None=> !old(sizes).deep_view().contains_key(name@) && final(sizes).deep_view()==old(sizes).deep_view(),
            Some(n)=>old(sizes).deep_view().contains_key(name@) && *n==old(sizes).deep_view()[name@]
                && final(sizes).deep_view()==old(sizes).deep_view().insert(name@,*final(n)),
        };
    fn remember<'a>(seen:&mut Seen<'a>,name:&'a String)->(ok:bool)
        ensures ok==!old(seen).deep_view().contains(name@),
            final(seen).deep_view()==old(seen).deep_view().insert(name@);
}

spec fn defaults<T:Measurements>(items:Entries<Target>,legacy:&Option<Legacy>,sizes:Estimates)
    ->Check<Estimates> decreases items.len()
{
    if items.len()==0 {Ok(sizes)} else {
        let name=items[0].0@;
        let old=match legacy {None=>None,Some(data)=>prior_bytes(data,name)};
        if !module_name(vstd::utf8::encode_utf8(name)) {Err("invalid module name")}
        else {defaults::<T>(items.drop_first(),legacy,sizes.insert(name,match old {Some(n)=>n,None=>712650}))}
    }
}

spec fn overlay(names:Seq<Name>,prior:Estimates,average:u64,sizes:Estimates,seen:Set<Name>)
    -> Check<(Estimates,Set<Name>)> decreases names.len()
{
    if names.len()==0 {Ok((sizes,seen))}
    else if !sizes.contains_key(names[0]) {overlay(names.drop_first(),prior,average,sizes,seen)}
    else if seen.contains(names[0]) {Err("overlapping prior shards")}
    else {
        let bytes=if prior.contains_key(names[0]) {prior[names[0]]} else {average};
        overlay(names.drop_first(),prior,average,sizes.insert(names[0],bytes),seen.insert(names[0]))
    }
}

spec fn estimate_rows(items:Entries<Previous>,sizes:Estimates,seen:Set<Name>)
    ->Check<Estimates> decreases items.len()
{
    if items.len()==0 {Ok(sizes)} else {
        let row=items[0].1;
        let count=row.members.len() as u64;
        if count==0 {Err("empty prior shard")} else {
            let avg=(row.bytes/count) as u64;
            match overlay(row.members.deep_view(),row.module_sizes.deep_view(),if avg==0{1}else{avg},sizes,seen){
                Err(e)=>Err(e),
                Ok((next,covered))=>estimate_rows(items.drop_first(),next,covered),
            }
        }
    }
}

spec fn estimated<T:Measurements>(req:&Request)->Check<Estimates> {
    match defaults::<T>(T::entries(&req.targets),&req.legacy,Map::empty()) {
        Err(e)=>Err(e),
        Ok(sizes)=>estimate_rows(T::entries(&req.previous),sizes,Set::empty()),
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Measurements: Planner {
    fn iter<V>(rows: &BTreeMap<String, V>) -> Iter<'_, String, V>;
    fn measurement(rows: &Legacy, name: &String) -> Option<u64>;
    fn record(sizes: &mut Sizes, name: &str, value: u64) -> Option<u64>;
    fn entry<'a>(sizes: &'a mut Sizes, name: &String) -> Option<&'a mut u64>;
    fn remember<'a>(seen: &mut Seen<'a>, name: &'a String) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    defaults::<T>(T::entries(&req.targets),&req.legacy,Map::empty())==
        match out {Ok(table)=>Ok(table.deep_view()),Err(e)=>Err(e)},
))]
fn initial_sizes<T: Measurements>(req: &Request) -> Check<Sizes> {
    let mut sizes = Sizes::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(sizes);
        vstd::assert_maps_equal!(sizes.deep_view(),Estimates::empty());
    }
    let mut targets = T::iter(&req.targets);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant defaults::<T>(targets.remaining(),&req.legacy,sizes.deep_view())==
            defaults::<T>(T::entries(&req.targets),&req.legacy,Map::empty()),
        decreases targets.remaining().len(),
    ))]
    loop {
        let Some((name, _)) = targets.next() else {
            return Ok(sizes);
        };
        if !valid_name(name) {
            return Err("invalid module name");
        }
        let measurement = match &req.legacy {
            None => None,
            Some(old) => T::measurement(old, name),
        };
        let bytes = match measurement { Some(n) => n, None => 712650 };
        T::record(&mut sizes, name, bytes);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    overlay(row.members.deep_view(),row.module_sizes.deep_view(),average,old(sizes).deep_view(),old(seen).deep_view())
        ==match out {Err(e)=>Err(e),Ok(())=>Ok((final(sizes).deep_view(),final(seen).deep_view()))},
))]
fn apply_previous<'a, T: Measurements>(
    row: &'a Previous, average: u64, sizes: &mut Sizes, seen: &mut Seen<'a>,
) -> Check<()> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(row.members.deep_view().skip(0),row.members.deep_view()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=row.members.len(),
            overlay(row.members.deep_view().skip(i as int),row.module_sizes.deep_view(),average,sizes.deep_view(),seen.deep_view())==
                overlay(row.members.deep_view(),row.module_sizes.deep_view(),average,old(sizes).deep_view(),old(seen).deep_view()),
        decreases row.members.len()-i,
    ))]
    while i < row.members.len() {
        let member = &row.members[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let tail=row.members.deep_view().skip(i as int);
            assert(tail[0]==member@);
            assert(tail.drop_first()==row.members.deep_view().skip(i+1));
        }
        if let Some(value) = T::entry(sizes, member) {
            if !T::remember(seen, member) {
                return Err("overlapping prior shards");
            }
            *value = match T::lookup(&row.module_sizes, member) {
                Some(n) => n,
                None => average,
            };
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    estimated::<T>(req)==match out {Err(e)=>Err(e),Ok(table)=>Ok(table.deep_view())},
))]
fn estimates<T: Measurements>(req: &Request) -> Check<Sizes> {
    let mut sizes = initial_sizes::<T>(req)?;
    let mut seen = Seen::new();
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_sets_equal!(seen.deep_view(),Set::<Name>::empty()); }
    let mut previous = T::iter(&req.previous);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant estimate_rows(previous.remaining(),sizes.deep_view(),seen.deep_view())==estimated::<T>(req),
        decreases previous.remaining().len(),
    ))]
    loop {
        let Some((_, row)) = previous.next() else { return Ok(sizes) };
        let n = row.members.len() as u64;
        if n == 0 {
            return Err("empty prior shard");
        }
        let average = row.bytes / n;
        apply_previous::<T>(row, if average == 0 { 1 } else { average }, &mut sizes, &mut seen)?;
    }
}

enum History<'a> {
    Owner(&'a str),
    Index(&'a BTreeMap<String, Previous>),
}

#[cfg(verus_keep_ghost)]
verus! {
type Layout = Map<Name,Seq<Name>>;

spec fn published(history:&History,prefix:Name)->bool {
    match history {
        History::Owner(owner)=>owner@==prefix,
        History::Index(rows)=>exists|k:String|#[trigger] rows@.contains_key(k) && k@==prefix,
    }
}

spec fn direct_parent(name:Name,prefix:Name)->bool {
    &&& prefix.len()<name.len()
    &&& name.take(prefix.len() as int)==prefix
    &&& name[prefix.len() as int]=='.'
    &&& forall|j:int|prefix.len()<j<name.len() ==> #[trigger] name[j]!='.'
}

spec fn appended(rows:Layout,key:Name,name:Name)->Layout {
    let prior=if rows.contains_key(key) {rows[key]}else{Seq::empty()};
    rows.insert(key,prior.push(name))
}

trait Namespaces:Measurements {
    spec fn parent_of(name:Name)->Option<Name>;
    fn parent(name:&str)->(out:Option<&str>)
        ensures match out {
            Some(prefix)=>Self::parent_of(name@)==Some(prefix@) && direct_parent(name@,prefix@),
            None=>Self::parent_of(name@)==None && !name@.contains('.'),
        };
    fn indexed(rows:&BTreeMap<String,Previous>,prefix:&str)->(yes:bool)
        ensures yes==published(&History::Index(rows),prefix@);
    fn append(groups:&mut Groups,prefix:&str,name:&String)
        ensures final(groups).deep_view()==appended(old(groups).deep_view(),prefix@,name@);
}

spec fn owned(groups:Layout)->bool {
    forall|k:Name|#[trigger] groups.contains_key(k) ==> {
        &&& groups[k].len()>0
        &&& forall|i:int|0<=i<groups[k].len() ==> under(k,#[trigger] groups[k][i])
    }
}

proof fn add_owner(groups:Layout,k:Name,name:Name)
    requires owned(groups),under(k,name)
    ensures owned(appended(groups,k,name))
{
    let rows=appended(groups,k,name);
    assert forall|p:Name|#[trigger] rows.contains_key(p) implies {
        &&& rows[p].len()>0
        &&& forall|i:int|0<=i<rows[p].len() ==> under(p,#[trigger] rows[p][i])
    } by {
        if k==p {
            assert forall|i:int|0<=i<rows[p].len() implies under(p,#[trigger] rows[p][i]) by {
                if i+1==rows[p].len() { assert(rows[p][i]==name); }
                else { assert(groups.contains_key(p));assert(rows[p][i]==groups[p][i]); }
            }
        } else { assert(groups.contains_key(p)); }
    }
}

spec fn starting_prefix<T:Namespaces>(past:&History,name:Name)->Name
    decreases name.len()
{
    if published(past,name) {name} else {
        match T::parent_of(name) {
            None=>name,
            Some(prefix)=>if prefix.len()<name.len() {starting_prefix::<T>(past,prefix)}else{name},
        }
    }
}
spec fn seeded<T:Namespaces>(items:Entries<u64>,previous:&History,groups:Layout)
    ->Layout decreases items.len()
{
    if items.len()==0 {groups}
    else {
        let name=items[0].0@;
        seeded::<T>(items.drop_first(),previous,appended(groups,starting_prefix::<T>(previous,name),name))
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Namespaces: Measurements {
    fn parent(name: &str) -> Option<&str>;
    fn indexed(rows: &BTreeMap<String, Previous>, prefix: &str) -> bool;
    fn append(groups: &mut Groups, prefix: &str, name: &String);
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
    out@==starting_prefix::<T>(past,name@), out@.len()<=name@.len(),
    out@==name@.take(out@.len() as int),
    out@.len()<name@.len() ==> name@[out@.len() as int]=='.',
    published(past,out@) || !out@.contains('.'),
))]
fn prefix_for<'a, T: Namespaces>(name: &'a str, past: &History) -> &'a str {
    let mut prefix = name;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant prefix@.len()<=name@.len(),
            prefix@==name@.take(prefix@.len() as int),
            prefix@.len()<name@.len() ==> name@[prefix@.len() as int]=='.',
            starting_prefix::<T>(past,prefix@)==starting_prefix::<T>(past,name@),
        decreases prefix@.len(),
    ))]
    loop {
        let known = match past {
            History::Owner(owner) => *owner == prefix,
            History::Index(rows) => T::indexed(rows, prefix),
        };
        if known {
            return prefix;
        }
        let Some(parent) = T::parent(prefix) else { return prefix };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(prefix@[parent@.len() as int]==name@[parent@.len() as int]);
            vstd::assert_seqs_equal!(parent@,name@.take(parent@.len() as int));
        }
        prefix = parent;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.deep_view()==seeded::<T>(T::entries(sizes),past,Map::empty()),owned(out.deep_view()),
))]
fn initial_groups<T: Namespaces>(sizes: &Sizes, past: &History) -> Groups {
    let mut groups = Groups::new();
    let mut rows = T::iter(sizes);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(groups);
        vstd::assert_maps_equal!(groups.deep_view(),Layout::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant owned(groups.deep_view()),seeded::<T>(rows.remaining(),past,groups.deep_view())==
            seeded::<T>(T::entries(sizes),past,Map::empty()),
        decreases rows.remaining().len(),
    ))]
    loop {
        let Some((name, _)) = rows.next() else { return groups };
        let prefix = prefix_for::<T>(name, past);
        #[cfg(verus_keep_ghost)]
        proof! { add_owner(groups.deep_view(),prefix@,name@); }
        T::append(&mut groups, prefix, name);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn under(prefix:Name,name:Name)->bool {
    prefix.len()<=name.len() && prefix==name.take(prefix.len() as int) &&
        (prefix.len()==name.len() || name[prefix.len() as int]=='.')
}
spec fn branch(prefix:Name,name:Name,child:Name)->bool {
    &&& prefix.len()<child.len()
    &&& under(child,name)
    &&& forall|j:int|prefix.len()<j<child.len() ==> #[trigger] name[j]!='.'
}

trait Branches:Namespaces {
    spec fn pairs(map:Layout)->Bins;
    fn empty()->(out:Groups) ensures out.deep_view()==Layout::empty(),Self::pairs(out.deep_view()).len()==0;
    spec fn direct(prefix:Name,name:Name)->Name;
    fn child(prefix:&str,name:&str)->(out:String)
        requires under(prefix@,name@),prefix@!=name@
        ensures out@==Self::direct(prefix@,name@), branch(prefix@,name@,out@);
    fn add(groups:&mut Groups,child:String,name:String)
        ensures final(groups).deep_view()==appended(old(groups).deep_view(),child@,name@),
            cardinality(Self::pairs(final(groups).deep_view()))==cardinality(Self::pairs(old(groups).deep_view()))+1,
            forall|m:Estimates|#[trigger] volume(Self::pairs(final(groups).deep_view()),m)==
                volume(Self::pairs(old(groups).deep_view()),m)+bytes_of(m,seq![name@]);
}

spec fn byte_sequence(names:Seq<String>,sizes:Estimates)->nat
    decreases names.len()
{
    if names.len()==0 {0}
    else {bytes_of(sizes,seq![names[0]@])+byte_sequence(names.drop_first(),sizes)}
}
proof fn same_volume(names:Seq<String>,keys:Seq<Name>,sizes:Estimates)
    requires names.len()==keys.len(),forall|i:int|0<=i<keys.len() ==> #[trigger] keys[i]==names[i]@
    ensures byte_sequence(names,sizes)==bytes_of(sizes,keys)
    decreases names.len()
{
    if names.len()>0 {
        assert(keys[0]==names[0]@);
        assert(seq![names[0]@].drop_first().len()==0);
        reveal_with_fuel(bytes_of,2);
        assert forall|i:int|0<=i<keys.drop_first().len() implies #[trigger] keys.drop_first()[i]==names.drop_first()[i]@ by {
            assert(keys[i+1]==names[i+1]@);
        }
        same_volume(names.drop_first(),keys.drop_first(),sizes);
    }
}

spec fn divided<T:Branches>(prefix:Name,names:Seq<String>,groups:Layout,keep:Seq<String>)
    -> (Layout,Seq<String>) decreases names.len()
{
    if names.len()==0 {(groups,keep)}
    else if names[0]@==prefix {divided::<T>(prefix,names.drop_first(),groups,keep.push(names[0]))}
    else {
        let child=T::direct(prefix,names[0]@);
        divided::<T>(prefix,names.drop_first(),appended(groups,child,names[0]@),keep)
    }
}

spec fn descendant_rows(prefix:Name,groups:Layout)->bool {
    forall|k:Name|#[trigger] groups.contains_key(k) ==> {
        &&& groups[k].len()>0
        &&& k.len()>prefix.len()
        &&& forall|i:int|0<=i<groups[k].len() ==> branch(prefix,#[trigger] groups[k][i],k)
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Branches: Namespaces {
    fn empty() -> Groups;
    fn child(prefix: &str, name: &str) -> String;
    fn add(groups: &mut Groups, child: String, name: String);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|i:int|0<=i<names.len() ==> under(prefix@,(#[trigger] names@[i])@),
    ensures (out.0.deep_view(),out.1@)==divided::<T>(prefix@,names@,Map::empty(),Seq::empty()),
        descendant_rows(prefix@,out.0.deep_view()),
        cardinality(T::pairs(out.0.deep_view()))<=names.len(),
        forall|m:Estimates|#[trigger] volume(T::pairs(out.0.deep_view()),m)<=byte_sequence(names@,m),
        forall|i:int|0<=i<out.1.len() ==> (#[trigger] out.1@[i])@==prefix@,
))]
fn divide<T: Branches>(prefix: &str, names: Vec<String>) -> (Groups, Vec<String>) {
    let mut branches = T::empty();
    let mut keep = Vec::new();
    let mut it = names.into_iter();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(branches);
        vstd::assert_maps_equal!(branches.deep_view(),Layout::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            forall|i:int|0<=i<it.remaining().len() ==> under(prefix@,(#[trigger] it.remaining()[i])@),
            divided::<T>(prefix@,it.remaining(),branches.deep_view(),keep@)==
                divided::<T>(prefix@,names@,Map::empty(),Seq::empty()),
            descendant_rows(prefix@,branches.deep_view()),
            cardinality(T::pairs(branches.deep_view()))+it.remaining().len()<=names.len(),
            forall|m:Estimates|#[trigger] volume(T::pairs(branches.deep_view()),m)+byte_sequence(it.remaining(),m)<=byte_sequence(names@,m),
            forall|i:int|0<=i<keep.len() ==> (#[trigger] keep@[i])@==prefix@,
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<(Layout,Seq<String>)> = verus_exec_expr!(Ghost((branches.deep_view(),it.remaining())));
        let Some(name) = it.next() else { return (branches, keep) };
        if name.as_str() == prefix {
            keep.push(name);
        } else {
            let child = T::child(prefix, &name);
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Layout> = verus_exec_expr!(Ghost(branches.deep_view()));
            T::add(&mut branches, child, name);
            #[cfg(verus_keep_ghost)]
            proof! {
                let rows=branches.deep_view();
                assert forall|m:Estimates|#[trigger] volume(T::pairs(rows),m)+byte_sequence(it.remaining(),m)<=byte_sequence(names@,m) by {
                    assert(volume(T::pairs(prior@.0),m)+byte_sequence(prior@.1,m)<=byte_sequence(names@,m));
                }
                assert forall|k:Name| #[trigger] rows.contains_key(k) implies {
                    &&& rows[k].len()>0
                    &&& k.len()>prefix@.len()
                    &&& forall|i:int|0<=i<rows[k].len() ==> branch(prefix@,#[trigger] rows[k][i],k)
                } by {
                    if k==child@ {
                        assert forall|i:int|0<=i<rows[k].len() implies branch(prefix@,#[trigger] rows[k][i],k) by {
                            if i+1==rows[k].len() {assert(rows[k][i]==name@);}
                            else {assert(before@.contains_key(k));assert(rows[k][i]==before@[k][i]);}
                        }
                    } else {assert(before@.contains_key(k));}
                }
            }
        }
    }
}

type Pending = Vec<(String, Vec<String>)>;
type Ranked = Vec<(u64, String, Vec<String>)>;

#[cfg(verus_keep_ghost)]
verus! {
type Bins = Seq<(String,Vec<String>)>;
type Jobs = Seq<(u64,String,Vec<String>)>;

spec fn bytes_of(sizes:Estimates,names:Seq<Name>)->nat decreases names.len() {
    if names.len()==0 {0} else {
        let bytes=if sizes.contains_key(names[0]) {sizes[names[0]]}else{0u64};
        bytes as nat+bytes_of(sizes,names.drop_first())
    }
}

proof fn total_correct(sizes:Estimates,names:Seq<Name>,start:u64,end:u64)
    requires total_size(sizes,names,start)==Ok::<u64,&str>(end)
    ensures bytes_of(sizes,names)+start==end
    decreases names.len()
{
    if names.len()>0 {
        total_correct(sizes,names.drop_first(),(start+sizes[names[0]]) as u64,end);
    }
}

spec fn volume(rows:Bins,sizes:Estimates)->nat decreases rows.len() {
    if rows.len()==0 {0}
    else {bytes_of(sizes,rows[0].1.deep_view())+volume(rows.drop_first(),sizes)}
}
spec fn cardinality(rows:Bins)->nat decreases rows.len() {
    if rows.len()==0 {0} else {rows[0].1@.len()+cardinality(rows.drop_first())}
}
spec fn ranked_bytes(rows:Jobs)->nat decreases rows.len() {
    if rows.len()==0 {0} else {rows[0].0 as nat+ranked_bytes(rows.drop_first())}
}
spec fn ranked_count(rows:Jobs)->nat decreases rows.len() {
    if rows.len()==0 {0} else {rows[0].2@.len()+ranked_count(rows.drop_first())}
}
spec fn proper(prefix:Name,names:Seq<String>)->bool {
    prefix.len()<=usize::MAX && names.len()>0 && forall|j:int|0<=j<names.len() ==> under(prefix,(#[trigger] names[j])@)
}
spec fn ready_groups(xs:Bins)->bool {
    forall|j:int|0<=j<xs.len() ==> proper((#[trigger] xs[j]).0@,xs[j].1@)
}
spec fn ranked_groups(xs:Jobs,parent:Name)->bool {
    forall|j:int|0<=j<xs.len() ==> {
        let row=#[trigger] xs[j];
        row.1@.len()>parent.len() && proper(row.1@,row.2@)
    }
}

// A pending member always advances to a strictly longer prefix. Even a
// single child with every member still has strictly less work remaining.
spec fn room(name:Name)->nat { (usize::MAX+1-name.len()) as nat }
spec fn todo_cost(xs:Bins)->nat decreases xs.len() {
    if xs.len()==0 {0}
    else {todo_cost(xs.drop_last())+room(xs.last().0@)*xs.last().1@.len()}
}

spec fn map_rows(rows:Bins,groups:Layout)->bool {
    &&& rows.len()==groups.len()
    &&& forall|i:int|0<=i<rows.len() ==> {
        let pair=#[trigger] rows[i];
        pair.0@.len()<=usize::MAX && groups.contains_key(pair.0@) && pair.1.deep_view()==groups[pair.0@]
    }
    &&& forall|i:int|0<i<rows.len() ==> alphabetic(rows[i-1].0@,(#[trigger] rows[i]).0@)
        && rows[i-1].0@!=rows[i].0@
}

trait Ranking:Branches {
    fn erase(sizes:&mut Sizes,name:&String)->(prior:Option<u64>)
        ensures prior.is_some()==old(sizes).deep_view().contains_key(name@),
            final(sizes).deep_view()==old(sizes).deep_view().remove(name@);
    fn length<V:DeepView>(rows:&BTreeMap<String,V>)->(n:usize)
        ensures n==rows.deep_view().len();

    spec fn alphabetized(names:Seq<String>)->Seq<Name>;
    fn alphabetize(names:&mut Vec<String>)
        ensures final(names).deep_view()==Self::alphabetized(old(names)@),
            final(names)@.to_multiset()==old(names)@.to_multiset(),
            forall|i:int|0<i<final(names).len() ==>
                alphabetic(final(names)@[i-1]@,(#[trigger] final(names)@[i])@);
    fn store(groups:&mut Groups,key:String,names:Vec<String>)->(prior:Option<Vec<String>>)
        ensures final(groups).deep_view()==old(groups).deep_view().insert(key@,names.deep_view()),
            prior.is_some()==old(groups).deep_view().contains_key(key@);
    type Children;
    spec fn left(it:&Self::Children)->Bins;
    fn children(groups:Groups)->(it:Self::Children)
        ensures Self::left(&it)==Self::pairs(groups.deep_view()),
            map_rows(Self::left(&it),groups.deep_view());
    fn take(it:&mut Self::Children)->(r:Option<(String,Vec<String>)>)
        ensures match r {
            Some(row)=>Self::left(old(it)).len()>0 && Self::left(old(it))[0]==row
                && Self::left(final(it))==Self::left(old(it)).drop_first(),
            None=>Self::left(old(it)).len()==0,
        };
    fn collect(map:Groups)->(out:Pending)
        ensures out@==Self::pairs(map.deep_view()),map_rows(out@,map.deep_view());
    spec fn ordered_branches(items:Jobs)->Jobs;
    fn order(items:&mut Ranked)
        ensures final(items)@==Self::ordered_branches(old(items)@),
            final(items)@.to_multiset()==old(items)@.to_multiset(),
            ranked_count(final(items)@)==ranked_count(old(items)@),
            ranked_bytes(final(items)@)==ranked_bytes(old(items)@),
            forall|p:Name|ranked_groups(old(items)@,p) ==> #[trigger] ranked_groups(final(items)@,p),
            forall|i:int|0<i<final(items).len() ==> {
                let item=#[trigger] final(items)@[i];
                let prev=final(items)@[i-1];
                precedes((prev.0,prev.1@),(item.0,item.1@))
            };
}
spec fn weighted(xs:Bins,sizes:Estimates,done:Jobs)->Check<Jobs>
    decreases xs.len()
{
    if xs.len()==0 {Ok(done)}
    else {
        let (key,members)=xs[0];
        match total_size(sizes,members.deep_view(),0) {
            Err(e)=>Err(e),
            Ok(bytes)=>weighted(xs.drop_first(),sizes,done.push((bytes,key,members))),
        }
    }
}

proof fn ranking_push(rows:Jobs,item:(u64,String,Vec<String>))
    ensures ranked_bytes(rows.push(item))==ranked_bytes(rows)+item.0,
        ranked_count(rows.push(item))==ranked_count(rows)+item.2@.len(),
    decreases rows.len()
{
    if rows.len()>0 {
        assert(rows.push(item).drop_first()==rows.drop_first().push(item));
        assert(rows.push(item)[0]==rows[0]);
        ranking_push(rows.drop_first(),item);
    } else {
        assert(rows.push(item).drop_first().len()==0);
        assert(rows.push(item)[0]==item);
        reveal_with_fuel(ranked_bytes,2);
        reveal_with_fuel(ranked_count,2);
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Ranking: Branches {
    fn erase(sizes: &mut Sizes, name: &String) -> Option<u64>;
    fn length<V>(rows: &BTreeMap<String, V>) -> usize;
    type Children;
    fn children(groups: Groups) -> Self::Children;
    fn take(it: &mut Self::Children) -> Option<(String, Vec<String>)>;
    fn alphabetize(names: &mut Vec<String>);
    fn store(groups: &mut Groups, key: String, names: Vec<String>) -> Option<Vec<String>>;
    fn collect(map: Groups) -> Pending;
    fn order(items: &mut Ranked);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires descendant_rows(_prefix@,branches.deep_view()),
    ensures match out {
        Err(e)=>weighted(T::pairs(branches.deep_view()),sizes.deep_view(),Seq::empty())==Err::<Jobs,&str>(e),
        Ok(rows)=> {
            &&& ranked_bytes(rows@)==volume(T::pairs(branches.deep_view()),sizes.deep_view())
            &&& ranked_count(rows@)==cardinality(T::pairs(branches.deep_view()))
            &&& ranked_groups(rows@,_prefix@)
            &&& weighted(T::pairs(branches.deep_view()),sizes.deep_view(),Seq::empty()) matches Ok(unsorted)
                && rows@==T::ordered_branches(unsorted)
        },
    },
))]
fn rank_children<T: Ranking>(sizes: &Sizes, _prefix: &str, branches: Groups) -> Check<Ranked> {
    let mut ranked = Vec::new();
    let mut it = T::children(branches);
    #[cfg(verus_keep_ghost)]
    let rows: Ghost<Bins> = verus_exec_expr!(Ghost(T::left(&it)));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i:int|0<=i<rows@.len() implies {
            let pair=#[trigger] rows@[i];
            pair.0@.len()>_prefix@.len() && proper(pair.0@,pair.1@)
        } by {
            let key=rows@[i].0@;
            let list=rows@[i].1;
            assert(branches.deep_view().contains_key(key));
            assert(branches.deep_view()[key]==list.deep_view());
            assert forall|j:int|0<=j<list.len() implies under(key,(#[trigger] list@[j])@) by {
                assert(branches.deep_view()[key][j]==list@[j]@);
                assert(branch(_prefix@,branches.deep_view()[key][j],key));
            }
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            weighted(T::left(&it),sizes.deep_view(),ranked@)==weighted(rows@,sizes.deep_view(),Seq::empty()),
            rows@==T::pairs(branches.deep_view()),
            ranked_bytes(ranked@)+volume(T::left(&it),sizes.deep_view())==volume(rows@,sizes.deep_view()),
            ranked_count(ranked@)+cardinality(T::left(&it))==cardinality(rows@),
            ranked_groups(ranked@,_prefix@),
            forall|i:int|0<=i<T::left(&it).len() ==> {
                let pair=#[trigger] T::left(&it)[i];
                pair.0@.len()>_prefix@.len() && proper(pair.0@,pair.1@)
            },
        decreases T::left(&it).len(),
    ))]
    loop {
        let Some((child, members)) = T::take(&mut it) else {
            T::order(&mut ranked);
            return Ok(ranked);
        };
        let size = weight::<T>(sizes, &members)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            total_correct(sizes.deep_view(),members.deep_view(),0,size);
            ranking_push(ranked@,(size,child,members));
        }
        ranked.push((size, child, members));
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn peeled(rows:Jobs,bytes:u64,limit:u64,pending:Bins,keep:Seq<String>)->(Bins,Seq<String>)
    decreases rows.len()
{
    if rows.len()==0 {(pending,keep)}
    else {
        let (weight,child,branch)=rows[0];
        if bytes>limit {
            peeled(rows.drop_first(),(bytes-weight) as u64,limit,pending.push((child,branch)),keep)
        } else {
            peeled(rows.drop_first(),bytes,limit,pending,keep+branch@)
        }
    }
}

proof fn push_cost(todo:Bins,child:String,branch:Vec<String>,max_room:nat,rest:nat)
    requires room(child@)<=max_room,ready_groups(todo),proper(child@,branch@)
    ensures ready_groups(todo.push((child,branch))),
        todo_cost(todo.push((child,branch)))+max_room*rest<=
            todo_cost(todo)+max_room*(branch.len()+rest)
{
    let next=todo.push((child,branch));
    assert(next.last()==(child,branch));
    assert(next.drop_last()==todo);
    assert forall|i:int|0<=i<next.len() implies proper((#[trigger] next[i]).0@,next[i].1@) by {
        if i<todo.len() {assert(next[i]==todo[i]);}
    }
    assert(room(child@)*branch.len()+max_room*rest<=max_room*(branch.len()+rest))
        by(nonlinear_arith) requires room(child@)<=max_room;
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires
        ready_groups(old(pending)@),ranked_groups(ranked@,_prefix@),ranked_bytes(ranked@)<=bytes,
    ensures
        (final(pending)@,out@)==peeled(ranked@,bytes,capacity,old(pending)@,keep@),
        ready_groups(final(pending)@),
        todo_cost(final(pending)@)<=todo_cost(old(pending)@)+
            ((room(_prefix@)-1) as nat)*ranked_count(ranked@),
))]
fn peel(
    _prefix: &str,
    ranked: Ranked,
    bytes: u64,
    capacity: u64,
    pending: &mut Pending,
    keep: Vec<String>,
) -> Vec<String> {
    let mut it = ranked.into_iter();
    let mut left = bytes;
    let mut retained = keep;
    #[cfg(verus_keep_ghost)]
    let allowance: Ghost<nat> = verus_exec_expr!(Ghost((room(_prefix@)-1) as nat));
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            allowance@==((room(_prefix@)-1) as nat),
            ready_groups(pending@),ranked_groups(it.remaining(),_prefix@),
            ranked_bytes(it.remaining())<=left,
            peeled(it.remaining(),left,capacity,pending@,retained@)==
                peeled(ranked@,bytes,capacity,old(pending)@,keep@),
            todo_cost(pending@)+allowance@*ranked_count(it.remaining())<=
                todo_cost(old(pending)@)+allowance@*ranked_count(ranked@),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((size, child, mut branch)) = it.next() else { return retained };
        if left > capacity {
            #[cfg(verus_keep_ghost)]
            proof! { push_cost(pending@,child,branch,allowance@,ranked_count(it.remaining())); }
            pending.push((child, branch));
            left -= size;
        } else {
            #[cfg(verus_keep_ghost)]
            proof! {
                let rest=ranked_count(it.remaining());
                assert(allowance@*rest<=allowance@*(branch.len()+rest)) by(nonlinear_arith);
            }
            retained.append(&mut branch);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Split = (Bins,Name,Seq<String>);

spec fn next_split<T:Ranking>(sizes:Estimates,prefix:Name,names:Vec<String>,capacity:u64,pending:Bins)
    ->Check<Split>
{
    match total_size(sizes,names.deep_view(),0) {
        Err(e)=>Err(e),
        Ok(bytes)=>if names.len()>1 && bytes>capacity {
            let (groups,keep)=divided::<T>(prefix,names@,Map::empty(),Seq::empty());
            match weighted(T::pairs(groups),sizes,Seq::empty()) {
                Err(e)=>Err(e),
                Ok(work)=>{
                    let (stack,retained)=peeled(T::ordered_branches(work),bytes,capacity,pending,keep);
                    Ok((stack,prefix,retained))
                },
            }
        } else {Ok((pending,if bytes>capacity {names@[0]@} else {prefix},names@))},
    }
}

proof fn advances(prefix:Name,n:nat,removed:nat)
    requires prefix.len()<=usize::MAX,0<n,removed<=n
    ensures ((room(prefix)-1) as nat)*removed<room(prefix)*n
{
    assert(room(prefix)>0);
    assert(((room(prefix)-1) as nat)*removed<room(prefix)*n) by(nonlinear_arith)
        requires room(prefix)>0,0<n,removed<=n;
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires proper(prefix@,names@),ready_groups(old(pending)@),
    ensures next_split::<T>(sizes.deep_view(),prefix@,names,capacity,old(pending)@)==match out {
        Ok((key,members))=>Ok((final(pending)@,key@,members@)), Err(e)=>Err(e),
    },
    out is Ok ==> ready_groups(final(pending)@) &&
        todo_cost(final(pending)@)<todo_cost(old(pending)@)+room(prefix@)*names.len(),
))]
fn split_next<T: Ranking>(
    sizes: &Sizes,
    prefix: String,
    names: Vec<String>,
    capacity: u64,
    pending: &mut Pending,
) -> Check<(String, Vec<String>)> {
    let bytes = weight::<T>(sizes, &names)?;
    #[cfg(verus_keep_ghost)]
    proof! { advances(prefix@,names@.len(),0); }
    if split_required(names.len(), bytes, capacity) {
        let (branches, keep) = divide::<T>(&prefix, names);
        let ranked = rank_children::<T>(sizes, &prefix, branches)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            total_correct(sizes.deep_view(),names.deep_view(),0,bytes);
            same_volume(names@,names.deep_view(),sizes.deep_view());
            assert(volume(T::pairs(branches.deep_view()),sizes.deep_view())<=
                byte_sequence(names@,sizes.deep_view()));
            advances(prefix@,names@.len(),ranked_count(ranked@));
        }
        let retained = peel(&prefix, ranked, bytes, capacity, pending, keep);
        Ok((prefix, retained))
    } else if bytes > capacity {
        Ok((names[0].clone(), names))
    } else {
        Ok((prefix, names))
    }
}

#[cfg(verus_keep_ghost)]
verus! {
// None denotes a non-progressing step. The implementation proves it cannot
// happen, including when a single deeper child retains every member.
spec fn partitioned<T:Ranking>(sizes:Estimates,capacity:u64,todo:Bins,groups:Layout)
    ->Option<Check<Layout>> decreases todo_cost(todo)
{
    if todo.len()==0 {Some(Ok(groups))}
    else {
        let (prefix,members)=todo.last();
        match next_split::<T>(sizes,prefix@,members,capacity,todo.drop_last()) {
            Err(e)=>Some(Err(e)),
            Ok((stack,key,keep))=>{
                if todo_cost(stack)>=todo_cost(todo) {None}
                else if keep.len()==0 {partitioned::<T>(sizes,capacity,stack,groups)}
                else if groups.contains_key(key) {Some(Err("colliding namespace groups"))}
                else {partitioned::<T>(sizes,capacity,stack,groups.insert(key,T::alphabetized(keep)))}
            },
        }
    }
}

spec fn layout_for<T:Ranking>(sizes:&Sizes,capacity:u64,previous:&History)->Option<Check<Layout>> {
    let initial=seeded::<T>(T::entries(sizes),previous,Map::empty());
    partitioned::<T>(sizes.deep_view(),capacity,T::pairs(initial),Map::empty())
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures layout_for::<T>(sizes,capacity,&previous)==Some(match out {
        Ok(groups)=>Ok(groups.deep_view()),Err(e)=>Err(e),
    }),
))]
fn partition<T: Ranking>(sizes: &Sizes, capacity: u64, previous: History) -> Check<Groups> {
    let initial = initial_groups::<T>(sizes, &previous);
    let mut pending = T::collect(initial);
    let mut groups = T::empty();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i:int|0<=i<pending.len() implies
            proper((#[trigger] pending@[i]).0@,pending@[i].1@) by {
            let k=pending@[i].0@;
            let names=pending@[i].1;
            assert(initial.deep_view().contains_key(k));
            assert(initial.deep_view()[k]==names.deep_view());
            assert forall|j:int|0<=j<names.len() implies under(k,(#[trigger] names@[j])@) by {
                assert(initial.deep_view()[k][j]==names@[j]@);
            }
        }
    }
    // Separate the heaviest children until the remainder fits its old prefix.
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant ready_groups(pending@),
            partitioned::<T>(sizes.deep_view(),capacity,pending@,groups.deep_view())==
                layout_for::<T>(sizes,capacity,&previous),
        decreases todo_cost(pending@),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Bins> = verus_exec_expr!(Ghost(pending@));
        let Some((prefix, names)) = pending.pop() else { return Ok(groups) };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(before@.last()==(prefix,names));
            assert(before@.drop_last()==pending@);
            assert(proper(prefix@,names@));
        }
        let (key, mut retained) = split_next::<T>(sizes, prefix, names, capacity, &mut pending)?;
        if !retained.is_empty() {
            T::alphabetize(&mut retained);
            if T::store(&mut groups, key, retained).is_some() {
                return Err("colliding namespace groups");
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Readings = Seq<(Name,u64)>;

// The iterator exposes the same slots in key order, once each. A returned
// mutable reference can only change the value of the slot just visited.
trait Slots<'a> {
    type Cursor;
    spec fn readings(sizes:Estimates)->Readings;
    spec fn remaining(it:&Self::Cursor)->Readings;
    spec fn current(it:&Self::Cursor)->Estimates;
    spec fn finished(it:&Self::Cursor)->Estimates;
    fn values(sizes:&'a mut Sizes)->(it:Self::Cursor)
        ensures Self::current(&it)==old(sizes).deep_view(),
            Self::finished(&it)==final(sizes).deep_view(),
            Self::remaining(&it)==Self::readings(old(sizes).deep_view()),
            Self::remaining(&it).len()==old(sizes).deep_view().len(),
            forall|i:int|0<=i<Self::remaining(&it).len() ==> {
                let row=#[trigger] Self::remaining(&it)[i];
                old(sizes).deep_view().contains_key(row.0) && old(sizes).deep_view()[row.0]==row.1
            },
            forall|i:int|0<i<Self::remaining(&it).len() ==> {
                let k=(#[trigger] Self::remaining(&it)[i]).0;
                let prior=Self::remaining(&it)[i-1].0;
                alphabetic(prior,k) && prior!=k
            };
    fn slot<'b>(it:&'b mut Self::Cursor)->(r:Option<&'b mut u64>)
        ensures Self::finished(final(it))==Self::finished(old(it)),match r {
            None=>Self::remaining(old(it)).len()==0 && Self::current(old(it))==Self::finished(old(it)),
            Some(value)=>{
                let input=Self::remaining(old(it));
                &&& input.len()>0 && *value==input[0].1
                &&& Self::remaining(final(it))==input.drop_first()
                &&& Self::current(final(it))==Self::current(old(it)).insert(input[0].0,*final(value))
            },
        };
}

spec fn normalized(rows:Readings,sizes:Estimates,total:u64)->Check<(u64,Estimates)>
    decreases rows.len()
{
    if rows.len()==0 {Ok((total,sizes))}
    else {
        let (key,size)=rows[0];
        let bytes=if size==0 {1u64}else{size};
        if total+bytes>u64::MAX {Err("measured size overflow")}
        else {normalized(rows.drop_first(),sizes.insert(key,bytes),(total+bytes) as u64)}
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Slots<'a> {
    type Cursor;
    fn values(sizes: &'a mut Sizes) -> Self::Cursor;
    fn slot(it: &mut Self::Cursor) -> Option<&mut u64>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures normalized(T::readings(old(sizes).deep_view()),old(sizes).deep_view(),0)==
        match out {Ok(n)=>Ok((n,final(sizes).deep_view())),Err(e)=>Err(e)},
))]
fn normalize<T: for<'a> Slots<'a>>(sizes: &mut Sizes) -> Check<u64> {
    sum_slots::<T>(T::values(sizes))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures normalized(T::remaining(&cursor),T::current(&cursor),0)==
        match out {Ok(n)=>Ok((n,T::finished(&cursor))),Err(e)=>Err(e)},
))]
fn sum_slots<'a, T: Slots<'a>>(cursor: T::Cursor) -> Check<u64> {
    let mut it = cursor;
    let mut total = 0u64;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            T::finished(&it)==T::finished(&cursor),
            normalized(T::remaining(&it),T::current(&it),total)==
                normalized(T::remaining(&cursor),T::current(&cursor),0),
        decreases T::remaining(&it).len(),
    ))]
    loop {
        let Some(bytes) = T::slot(&mut it) else { return Ok(total) };
        if *bytes == 0 {
            *bytes = 1;
        }
        let Some(next) = total.checked_add(*bytes) else { return Err("measured size overflow") };
        total = next;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn without(sizes:Estimates,names:Seq<Name>)->Option<Estimates>
    decreases names.len()
{
    if names.len()==0 {Some(sizes)}
    else if !sizes.contains_key(names[0]) {None}
    else {without(sizes.remove(names[0]),names.drop_first())}
}

spec fn checked_rows(rows:Entries<Vec<String>>,sizes:Estimates,count:usize)->Option<Estimates>
    decreases rows.len()
{
    if rows.len()==0 {Some(sizes)}
    else {
        let members=rows[0].1;
        if members.len()==0 || members.len()>=count {None}
        else {
            match without(sizes,members.deep_view()) {
                Some(rest)=>checked_rows(rows.drop_first(),rest,count),
                None=>None,
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures without(old(sizes).deep_view(),names.deep_view())==
        if out {Some(final(sizes).deep_view())}else{None},
))]
fn consume_members<T: Ranking>(sizes: &mut Sizes, names: &[String]) -> bool {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(names.deep_view().skip(0),names.deep_view()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(),
            without(sizes.deep_view(),names.deep_view().skip(i as int))==
                without(old(sizes).deep_view(),names.deep_view()),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let tail=names.deep_view().skip(i as int);
            assert(tail[0]==names@[i as int]@);
            assert(tail.drop_first()==names.deep_view().skip(i+1));
        }
        if T::erase(sizes, &names[i]).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures checked_rows(T::entries(groups),old(sizes).deep_view(),count)==
        if out {Some(final(sizes).deep_view())}else{None},
))]
fn check_children<T: Ranking>(groups: &Groups, sizes: &mut Sizes, count: usize) -> bool {
    let mut it = T::iter(groups);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant checked_rows(it.remaining(),sizes.deep_view(),count)==
            checked_rows(T::entries(groups),old(sizes).deep_view(),count),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((_, members)) = it.next() else { return true };
        if !smaller_group(members.len(), count) || !consume_members::<T>(sizes, members) {
            return false;
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn revised_limit(capacity:u64,total:u64)->u64 {
    if total==0 {0} else if total<=capacity {(total-1) as u64} else {capacity}
}

spec fn inspected<T:Ranking>(groups:&Groups,sizes:Estimates)->Check<Layout> {
    match checked_rows(T::entries(groups),sizes,sizes.len() as usize) {
        None=>Err("invalid measured compiler partition"),
        Some(left)=>if left.len()!=0 || groups.deep_view().len()==0 {
            Err("incomplete measured compiler partition")
        } else {Ok(groups.deep_view())},
    }
}

spec fn progress<T:Ranking>(parent:&str,sizes:&Sizes,limit:u64,out:Check<Layout>)->bool {
    match layout_for::<T>(sizes,limit,&History::Owner(parent)) {
        None=>false,
        Some(Err(e))=>out==Err::<Layout,&str>(e),
        Some(Ok(layout))=>exists|groups:Groups| #[trigger] groups.deep_view()==layout &&
            inspected::<T>(&groups,sizes.deep_view())==out,
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures progress::<T>(parent,&sizes,limit,match out {
        Ok(groups)=>Ok(groups.deep_view()),Err(e)=>Err(e),
    }),
))]
fn repartition<T: Ranking>(parent: &str, sizes: Sizes, limit: u64) -> Check<Groups> {
    let groups = partition::<T>(&sizes, limit, History::Owner(parent))?;
    let mut remaining = sizes;
    let count = T::length(&remaining);
    if !check_children::<T>(&groups, &mut remaining, count) {
        return Err("invalid measured compiler partition");
    }
    if T::length(&remaining) != 0 || T::length(&groups) == 0 {
        return Err("incomplete measured compiler partition");
    }
    Ok(groups)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures match normalized(T::readings(sizes.deep_view()),sizes.deep_view(),0) {
        Err(e)=>out==Err::<Groups,&str>(e),
        Ok((total,measurements))=>exists|adjusted:Sizes| #[trigger] adjusted.deep_view()==measurements &&
            progress::<T>(parent,&adjusted,revised_limit(capacity,total),match out {
                Ok(groups)=>Ok(groups.deep_view()),Err(e)=>Err(e),
            }),
    },
))]
fn measured<T: Ranking + for<'a> Slots<'a>>(
    parent: &str,
    sizes: Sizes,
    capacity: u64,
) -> Check<Groups> {
    let mut adjusted = sizes;
    let total = normalize::<T>(&mut adjusted)?;
    // The archive header can be the sole reason a shard exceeds capacity.
    repartition::<T>(parent, adjusted, measured_limit(capacity, total))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Member:Sized {
    spec fn name(&self)->Option<&str>;
    fn label(&self)->(r:Option<&str>) ensures r==self.name();
}

spec fn cold_sizes<V:Member>(members:Seq<V>,sizes:Estimates)->Check<Estimates>
    decreases members.len()
{
    if members.len()==0 {Ok(sizes)}
    else {
        match members[0].name() {
            None=>Err("invalid cold member"),
            Some(name)=>if sizes.contains_key(name@) {Err("duplicate cold member")}
                else {cold_sizes(members.drop_first(),sizes.insert(name@,1u64))},
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Member: Sized {
    fn label(&self) -> Option<&str>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures match cold_sizes(members@,Map::empty()) {
        Err(e)=>out==Err::<Groups,&str>(e),
        Ok(input)=>exists|sizes:Sizes| #[trigger] sizes.deep_view()==input &&
            layout_for::<T>(&sizes,capacity,&History::Owner(owner))==Some(match out {
                Ok(groups)=>Ok(groups.deep_view()),Err(e)=>Err(e),
            }),
    },
))]
fn cold<T: Ranking, V: Member>(owner: &str, members: &[V], capacity: u64) -> Check<Groups> {
    let mut sizes = Sizes::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(sizes);
        vstd::assert_maps_equal!(sizes.deep_view(),Estimates::empty());
        vstd::assert_seqs_equal!(members@.skip(0),members@);
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),
            cold_sizes(members@.skip(i as int),sizes.deep_view())==cold_sizes(members@,Map::empty()),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=members@.skip(i as int);
            assert(rest[0]==members@[i as int]);
            assert(rest.drop_first()==members@.skip(i+1));
        }
        let Some(name) = members[i].label() else { return Err("invalid cold member") };
        if T::record(&mut sizes, name, 1).is_some() {
            return Err("duplicate cold member");
        }
        i += 1;
    }
    partition::<T>(&sizes, capacity, History::Owner(owner))
}

#[cfg(verus_keep_ghost)]
verus! {
trait PlanMap:Ranking {
    spec fn confirmed(names:&BTreeSet<String>)->Seq<&String>;
    fn keys(names:&BTreeSet<String>)->(it:std::collections::btree_set::Iter<'_,String>)
        ensures it.remaining()==Self::confirmed(names),
            it.remaining().unref().to_set()==names@,it.remaining().len()==names@.len();
    fn has(groups:&Groups,name:&String)->(b:bool)
        ensures b==groups.deep_view().contains_key(name@);
}

spec fn header<T:Measurements>(req:&Request)->Check<(bool,Estimates)> {
    let report=req.kind@=="report"@;
    if !report && req.kind@!="compiler"@ {Err("invalid publication kind")}
    else if req.capacity==0 || req.workers==0 {Err("invalid planning limits")}
    else {
        match estimated::<T>(req) {
            Err(e)=>Err(e),
            Ok(rows)=>Ok((report,rows)),
        }
    }
}

spec fn recognized(names:Seq<&String>,groups:Layout)->bool decreases names.len() {
    names.len()==0 || (groups.contains_key(names[0]@) && recognized(names.drop_first(),groups))
}

spec fn selection<T:PlanMap>(req:&Request,sizes:&Sizes,saved:Option<Groups>,report:bool)
    ->Option<Check<Layout>>
{
    let decision=match saved {
        Some(g)=>Some(Ok(g.deep_view())),
        None=>if report {Some(Err("missing compiler groups"))}
            else {layout_for::<T>(sizes,req.capacity,&History::Index(&req.previous))},
    };
    match decision {
        Some(Ok(groups))=>if recognized(T::confirmed(&req.confirmed),groups) {decision}
            else {Some(Err("unknown confirmed group"))},
        _=>decision,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanMap: Ranking {
    fn keys(names: &BTreeSet<String>) -> std::collections::btree_set::Iter<'_, String>;
    fn has(groups: &Groups, name: &String) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures header::<T>(req)==match out {
        Ok((report,sizes))=>Ok((report,sizes.deep_view())),Err(e)=>Err(e),
    },
))]
fn planning_inputs<T: Measurements>(req: &Request) -> Check<(bool, Sizes)> {
    let report = if req.kind.as_str() == "compiler" {
        false
    } else if req.kind.as_str() == "report" {
        true
    } else {
        return Err("invalid publication kind");
    };
    if req.capacity == 0 || req.workers == 0 {
        return Err("invalid planning limits");
    }
    Ok((report, estimates::<T>(req)?))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures selection::<T>(req,sizes,saved,report)==Some(match out {
        Ok(groups)=>Ok(groups.deep_view()),Err(e)=>Err(e),
    }),
))]
fn select_groups<T: PlanMap>(
    req: &Request,
    sizes: &Sizes,
    saved: Option<Groups>,
    report: bool,
) -> Check<Groups> {
    let groups = match saved {
        Some(g) => g,
        None if report => return Err("missing compiler groups"),
        None => partition::<T>(sizes, req.capacity, History::Index(&req.previous))?,
    };
    let mut keys = T::keys(&req.confirmed);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            selection::<T>(req,sizes,saved,report)==Some(
                if recognized(keys.remaining(),groups.deep_view()) {Ok(groups.deep_view())}
                else {Err("unknown confirmed group")}),
        decreases keys.remaining().len(),
    ))]
    loop {
        let Some(key) = keys.next() else { return Ok(groups) };
        if !T::has(&groups, key) {
            return Err("unknown confirmed group");
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Assets:PlanMap {
    fn compiler_key<'a>(keys:&'a BTreeMap<String,String>,name:&String)->(out:Option<&'a String>)
        ensures match out {
            None=>!keys.deep_view().contains_key(name@),
            Some(key)=>keys.deep_view().contains_key(name@) && key@==keys.deep_view()[name@],
        };
    fn chars(key:&str)->(n:usize) ensures n==key@.len();
    fn include(covered:&mut BTreeSet<String>,member:&String)->(fresh:bool)
        ensures fresh==!old(covered).deep_view().contains(member@),
            final(covered).deep_view()==old(covered).deep_view().insert(member@);
}

spec fn asset_name(req:&Request,name:Name,report:bool)->Check<Name> {
    if report {
        let keys=req.compiler_keys.deep_view();
        if keys.contains_key(name) {Ok(keys[name]+"-report"@)}
        else {Err("missing compiler key")}
    } else {Ok(req.mathlib_version@+"-"@+name+".tar.gz"@)}
}

spec fn extend_coverage(rows:Seq<Name>,covered:Set<Name>)->(bool,Set<Name>)
    decreases rows.len()
{
    if rows.len()==0 {(true,covered)}
    else if covered.contains(rows[0]) {(false,covered)}
    else {extend_coverage(rows.drop_first(),covered.insert(rows[0]))}
}

spec fn described(req:&Request,name:&String,members:Seq<Name>,sizes:Estimates,covered:Set<Name>,report:bool)
    ->(Set<Name>,Check<(Name,u64)>)
{
    match asset_name(req,name@,report) {
        Err(e)=>(covered,Err(e)),
        Ok(key)=>{
            let (fresh,after)=extend_coverage(members,covered);
            if !module_name(vstd::utf8::encode_utf8(name@)) || key.len()>512 || !fresh || members.len()==0 {
                (after,Err("invalid shard group"))
            } else {
                match total_size(sizes,members,0) {
                    Err(e)=>(after,Err(e)),
                    Ok(size)=>(after,Ok((key,size))),
                }
            }
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Assets: PlanMap {
    fn compiler_key<'a>(keys: &'a BTreeMap<String, String>, name: &String) -> Option<&'a String>;
    fn chars(key: &str) -> usize;
    fn include(covered: &mut BTreeSet<String>, member: &String) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures asset_name(req,name@,report)==match out { Ok(key)=>Ok(key@),Err(e)=>Err(e) },
))]
fn asset_key<T: Assets>(req: &Request, name: &String, report: bool) -> Check<String> {
    let mut key = String::new();
    if report {
        let Some(base) = T::compiler_key(&req.compiler_keys, name) else {
            return Err("missing compiler key");
        };
        key.push_str(base.as_str());
        key.push_str("-report");
    } else {
        key.push_str(req.mathlib_version.as_str());
        key.push_str("-");
        key.push_str(name.as_str());
        key.push_str(".tar.gz");
    }
    Ok(key)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures extend_coverage(members.deep_view(),old(covered).deep_view())==(out,final(covered).deep_view()),
))]
fn cover<T: Assets>(members: &[String], covered: &mut BTreeSet<String>) -> bool {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(members.deep_view().skip(0),members.deep_view()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),
            extend_coverage(members.deep_view().skip(i as int),covered.deep_view())==
                extend_coverage(members.deep_view(),old(covered).deep_view()),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=members.deep_view().skip(i as int);
            assert(rest[0]==members@[i as int]@);
            assert(rest.drop_first()==members.deep_view().skip(i+1));
        }
        if !T::include(covered, &members[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures final(members).deep_view()==T::alphabetized(old(members)@),
        described(req,name,final(members).deep_view(),sizes.deep_view(),old(covered).deep_view(),report)==
            (final(covered).deep_view(),match out {Ok((key,n))=>Ok((key@,n)),Err(e)=>Err(e)}),
))]
fn describe<T: Assets>(
    req: &Request,
    name: &String,
    members: &mut Vec<String>,
    sizes: &Sizes,
    covered: &mut BTreeSet<String>,
    report: bool,
) -> Check<(String, u64)> {
    T::alphabetize(members);
    let key = asset_key::<T>(req, name, report)?;
    let duplicate = !cover::<T>(members, covered);
    if !valid_name(name) || !valid_group(T::chars(&key), duplicate, members.is_empty()) {
        return Err("invalid shard group");
    }
    let size = weight::<T>(sizes, members)?;
    Ok((key, size))
}

const SHARD_SCHEMA: &str = "lean-module-shards-v1";
type Published<T> = Result<<T as Output>::Value, <T as Output>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
trait Output:Assets {
    type Value;
    type Fault;
    spec fn error(msg:Name)->Self::Fault;
    fn invalid(msg:&'static str)->(e:Self::Fault) ensures e==Self::error(msg@);
    spec fn field(member:Name,key:Name)->Self::Value;
    spec fn input(rows:&BTreeMap<String,Target>,name:Name)->Option<Self::Value> {
        if exists|k:String|#[trigger] rows@.contains_key(k) && k@==name {
            let k=choose|k:String|#[trigger] rows@.contains_key(k) && k@==name;
            Some(Self::field(name,rows@[k].key@))
        } else {None}
    }
    fn pair(rows:&BTreeMap<String,Target>,member:&String)->(out:Option<Self::Value>)
        ensures out==Self::input(rows,member@);
    spec fn hashed(schema:Name,kind:Name,mathlib:Name,inputs:Seq<Self::Value>)->Result<String,Self::Fault>;
    fn digest(schema:&str,kind:&String,mathlib:&String,inputs:Vec<Self::Value>)->(out:Result<String,Self::Fault>)
        ensures out==Self::hashed(schema@,kind@,mathlib@,inputs@);
    fn queued()->(work:Self::Work) ensures Self::items(&work)==Seq::<Job>::empty();
    fn enqueue(work:&mut Self::Work,bytes:u64,name:&String)
        ensures Self::items(final(work))==Self::items(old(work)).push((bytes,name@));
    fn done(confirmed:&BTreeSet<String>,name:&String)->(ok:bool)
        ensures ok==confirmed.deep_view().contains(name@);
    fn count(covered:&BTreeSet<String>)->(n:usize)
        ensures n==covered.deep_view().len();
    spec fn row(key:Name,members:Seq<Name>,fingerprint:Name,kind:Name)->Self::Value;
    fn save(shards:&mut BTreeMap<String,Self::Value>,name:String,key:String,members:Vec<String>,digest:String,kind:&String)
        ensures final(shards)@==old(shards)@.insert(name,Self::row(key@,members.deep_view(),digest@,kind@));
    spec fn encoded(sizes:Estimates,shards:Map<String,Self::Value>,lanes:Schedule)->Self::Value;
    fn emit(sizes:Sizes,shards:BTreeMap<String,Self::Value>,lanes:Assignments)->(v:Self::Value)
        ensures v==Self::encoded(sizes.deep_view(),shards@,lanes.deep_view());
}
}

#[cfg(not(verus_keep_ghost))]
trait Output: Assets {
    type Value;
    type Fault;
    fn invalid(msg: &'static str) -> Self::Fault;
    fn pair(rows: &BTreeMap<String, Target>, member: &String) -> Option<Self::Value>;
    fn digest(schema: &str, kind: &String, mathlib: &String, inputs: Vec<Self::Value>) -> Result<String, Self::Fault>;
    fn queued() -> Self::Work;
    fn enqueue(work: &mut Self::Work, bytes: u64, name: &String);
    fn done(confirmed: &BTreeSet<String>, name: &String) -> bool;
    fn count(covered: &BTreeSet<String>) -> usize;
    fn save(shards: &mut BTreeMap<String, Self::Value>, name: String, key: String,
            members: Vec<String>, digest: String, kind: &String);
    fn emit(sizes: Sizes, shards: BTreeMap<String, Self::Value>, lanes: Assignments) -> Self::Value;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn shard_hash<T:Output>(req:&Request,members:Seq<Name>,inputs:Seq<T::Value>)
    ->Result<String,T::Fault> decreases members.len()
{
    if members.len()==0 { T::hashed(SHARD_SCHEMA@,req.kind@,req.mathlib@,inputs) }
    else {
        match T::input(&req.targets,members[0]) {
            None=>Err(T::error("unknown module"@)),
            Some(pair)=>shard_hash::<T>(req,members.drop_first(),inputs.push(pair)),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures out==shard_hash::<T>(req,members.deep_view(),Seq::empty()),
))]
fn shard_fingerprint<T: Output>(req: &Request, members: &[String]) -> Result<String, T::Fault> {
    let mut inputs = Vec::with_capacity(members.len());
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(members.deep_view().skip(0),members.deep_view()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),
            shard_hash::<T>(req,members.deep_view().skip(i as int),inputs@)==
                shard_hash::<T>(req,members.deep_view(),Seq::empty()),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let tail=members.deep_view().skip(i as int);
            assert(tail[0]==members@[i as int]@);
            assert(tail.drop_first()==members.deep_view().skip(i+1));
        }
        let Some(pair) = T::pair(&req.targets, &members[i]) else {
            return Err(T::invalid("unknown module"));
        };
        inputs.push(pair);
        i += 1;
    }
    T::digest(SHARD_SCHEMA, &req.kind, &req.mathlib, inputs)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn scheduled<T:Output>(req:&Request,sizes:Estimates,report:bool,rows:Bins,
    covered:Set<Name>,shards:Map<String,T::Value>,work:Seq<Job>)->Published<T>
    decreases rows.len()
{
    if rows.len()==0 {
        if covered.len()!=sizes.len() {Err(T::error("incomplete shard layout"@))}
        else {
            match distribution::<T>(work,req.workers) {
                Err(e)=>Err(T::error(e@)),
                Ok(lanes)=>Ok(T::encoded(sizes,shards,lanes)),
            }
        }
    } else {
        let (name,raw)=rows[0];
        let members=T::alphabetized(raw@);
        let (after,description)=described(req,&name,members,sizes,covered,report);
        match description {
            Err(e)=>Err(T::error(e@)),
            Ok((key,size))=>match shard_hash::<T>(req,members,Seq::empty()) {
                Err(e)=>Err(e),
                Ok(hash)=>{
                    let jobs=if req.confirmed.deep_view().contains(name@) {work} else {work.push((size,name@))};
                    let row=T::row(key,members,hash@,req.kind@);
                    scheduled::<T>(req,sizes,report,rows.drop_first(),after,shards.insert(name,row),jobs)
                }
            },
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures out==scheduled::<T>(req,sizes.deep_view(),report,T::pairs(groups.deep_view()),
        Set::empty(),Map::empty(),Seq::empty()),
))]
fn assemble<T: Output>(req: &Request, sizes: Sizes, groups: Groups, report: bool) -> Published<T> {
    let mut covered = BTreeSet::new();
    let mut shards = BTreeMap::new();
    let mut missing = T::queued();
    let mut it = T::children(groups);
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_sets_equal!(covered.deep_view(),Set::<Name>::empty()); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant scheduled::<T>(req,sizes.deep_view(),report,T::left(&it),
            covered.deep_view(),shards@,T::items(&missing))==
            scheduled::<T>(req,sizes.deep_view(),report,T::pairs(groups.deep_view()),
                Set::empty(),Map::empty(),Seq::empty()),
        decreases T::left(&it).len(),
    ))]
    loop {
        let Some((name, mut members)) = T::take(&mut it) else {
            if T::count(&covered) != T::length(&sizes) {
                return Err(T::invalid("incomplete shard layout"));
            }
            return match distribute::<T>(missing, req.workers) {
                Err(e) => Err(T::invalid(e)),
                Ok(lanes) => Ok(T::emit(sizes, shards, lanes)),
            };
        };
        let (key, size) = match describe::<T>(req, &name, &mut members, &sizes, &mut covered, report) {
            Err(e) => return Err(T::invalid(e)),
            Ok(v) => v,
        };
        let digest = shard_fingerprint::<T>(req, &members)?;
        if !T::done(&req.confirmed, &name) {
            T::enqueue(&mut missing, size, &name);
        }
        T::save(&mut shards, name, key, members, digest, &req.kind);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn planned<T:Output>(req:Request,out:Published<T>)->bool {
    match header::<T>(&req) {
        Err(msg)=>out==Err::<T::Value,T::Fault>(T::error(msg@)),
        Ok((report,values))=>{
            let view=Request{groups:None,..req};
            exists|sizes:Sizes| sizes.deep_view()==values && match #[trigger] selection::<T>(&view,&sizes,req.groups,report) {
                None=>false,
                Some(Err(e))=>out==Err::<T::Value,T::Fault>(T::error(e@)),
                Some(Ok(layout))=>out==scheduled::<T>(&view,values,report,T::pairs(layout),
                    Set::empty(),Map::empty(),Seq::empty()),
            }
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures planned::<T>(req,out)))]
fn plan<T: Output>(mut req: Request) -> Published<T> {
    let (report, sizes) = match planning_inputs::<T>(&req) {
        Ok(v) => v,
        Err(e) => return Err(T::invalid(e)),
    };
    let saved = req.groups.take();
    let groups = match select_groups::<T>(&req, &sizes, saved, report) {
        Ok(g) => g,
        Err(e) => return Err(T::invalid(e)),
    };
    assemble::<T>(&req, sizes, groups, report)
}

const WRONG_COMPILER: &str = "report requires the compiler publication for this checkout";
const AMBIGUOUS: &str = "ambiguous compiler shard membership";
type Owners<'a> = BTreeMap<&'a String, &'a String>;

#[cfg(verus_keep_ghost)]
verus! {
spec fn compiler_for(version:Seq<u8>,source:Seq<u8>)->bool {
    let prefix="lean-modules-".spec_bytes();
    let suffix="".spec_bytes();
    let rest=version.subrange(prefix.len() as int,version.len() as int);
    &&& source.len()==40
    &&& forall|i:int|0<=i<source.len() ==> 48<=(#[trigger] source[i])<=57 || 97<=source[i]<=102
    &&& prefix.len()<=version.len()
    &&& version.subrange(0,prefix.len() as int)==prefix
    &&& rest.len()==source.len()+suffix.len()
    &&& rest.subrange(0,source.len() as int)==source
    &&& rest.subrange(source.len() as int,rest.len() as int)==suffix
}

spec fn same_publication(req:&Request,index:&CompilerIndex,source:&String)->bool {
    &&& req.kind@=="report"@ && req.compiler_keys.deep_view().len()==0
    &&& index.schema@==SHARD_SCHEMA@
    &&& match index.kind {Some(k)=>k@=="compiler"@, None=>true}
    &&& compiler_for(vstd::utf8::encode_utf8(index.version@),vstd::utf8::encode_utf8(source@))
    &&& vstd::utf8::encode_utf8(index.source@)==vstd::utf8::encode_utf8(source@)
    &&& vstd::utf8::encode_utf8(index.mathlib@)==vstd::utf8::encode_utf8(req.mathlib@)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==same_publication(req,index,source)))]
fn accepts_compiler<T: Ranking>(req: &Request, index: &CompilerIndex, source: &String) -> bool {
    use crate::publication_policy::addressed_tag;
    if req.kind.as_str() != "report" || T::length(&req.compiler_keys) != 0
        || index.schema.as_str() != SHARD_SCHEMA
    {
        return false;
    }
    let compiler = match &index.kind {
        None => true,
        Some(kind) => kind.as_str() == "compiler",
    };
    same_compiler(
        compiler,
        addressed_tag(index.version.as_str().as_bytes(), source.as_str().as_bytes(), false),
        index.source.as_str().as_bytes(),
        source.as_str().as_bytes(),
        index.mathlib.as_str().as_bytes(),
        req.mathlib.as_str().as_bytes(),
    )
}

#[cfg(verus_keep_ghost)]
verus! {
trait Membership:Output {
    fn targeted(rows:&BTreeMap<String,Target>,name:&String)->(ok:bool)
        ensures ok==rows@.contains_key(*name);
    fn assign<'a>(owners:&mut Owners<'a>,member:&'a String,name:&'a String)->(duplicate:bool)
        ensures duplicate==old(owners).deep_view().contains_key(member@),
            final(owners).deep_view()==old(owners).deep_view().insert(member@,name@);
}

spec fn add_owners(rows:&BTreeMap<String,Target>,group:Name,members:Seq<String>,owners:Map<Name,Name>)
    ->Check<Map<Name,Name>> decreases members.len()
{
    if members.len()==0 {Ok(owners)}
    else if !rows@.contains_key(members[0]) {add_owners(rows,group,members.drop_first(),owners)}
    else if owners.contains_key(members[0]@) {Err(AMBIGUOUS)}
    else {add_owners(rows,group,members.drop_first(),owners.insert(members[0]@,group))}
}

spec fn indexed_owners(rows:&BTreeMap<String,Target>,groups:Entries<CompilerShard>,owners:Map<Name,Name>)
    ->Check<Map<Name,Name>> decreases groups.len()
{
    if groups.len()==0 {Ok(owners)}
    else {
        match add_owners(rows,groups[0].0@,groups[0].1.members@,owners) {
            Err(e)=>Err(e),
            Ok(next)=>indexed_owners(rows,groups.drop_first(),next),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Membership: Output {
    fn targeted(rows: &BTreeMap<String, Target>, name: &String) -> bool;
    fn assign<'a>(owners: &mut Owners<'a>, member: &'a String, name: &'a String) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures add_owners(rows,group@,members@,old(owners).deep_view())==match out {
        Err(e)=>Err(e),Ok(())=>Ok(final(owners).deep_view()),
    },
))]
fn record_owners<'a, T: Membership>(
    rows: &BTreeMap<String, Target>,
    group: &'a String,
    members: &'a [String],
    owners: &mut Owners<'a>,
) -> Check<()> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(members@.skip(0),members@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),
            add_owners(rows,group@,members@.skip(i as int),owners.deep_view())==
                add_owners(rows,group@,members@,old(owners).deep_view()),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let tail=members@.skip(i as int);
            assert(tail[0]==members@[i as int]);
            assert(tail.drop_first()==members@.skip(i+1));
        }
        let member = &members[i];
        if T::targeted(rows, member) && T::assign(owners, member, group) {
            return Err(AMBIGUOUS);
        }
        i += 1;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures indexed_owners(&req.targets,T::entries(&index.shards),Map::empty())==match out {
        Err(e)=>Err(e),Ok(map)=>Ok(map.deep_view()),
    },
))]
fn ownership<'a, T: Membership>(req: &Request, index: &'a CompilerIndex) -> Check<Owners<'a>> {
    let mut owners = Owners::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(owners);
        vstd::assert_maps_equal!(owners.deep_view(),Map::<Name,Name>::empty());
    }
    let mut it = T::iter(&index.shards);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant indexed_owners(&req.targets,it.remaining(),owners.deep_view())==
            indexed_owners(&req.targets,T::entries(&index.shards),Map::empty()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((name, shard)) = it.next() else { return Ok(owners) };
        record_owners::<T>(&req.targets, name, &shard.members, &mut owners)?;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Reports:Membership {
    fn published<'a>(rows:&'a BTreeMap<String,CompilerTarget>,name:&String)->(out:Option<&'a CompilerTarget>)
        ensures out==if rows@.contains_key(*name) {Some(&rows@[*name])} else {None};
    fn owner<'a>(rows:&Owners<'a>,name:&String)->(out:Option<&'a String>)
        ensures match out {
            Some(s)=>rows.deep_view().contains_key(name@) && rows.deep_view()[name@]==s@,
            None=>!rows.deep_view().contains_key(name@),
        };
    spec fn different(name:Name)->Self::Fault;
    fn mismatch(name:&String)->(e:Self::Fault) ensures e==Self::different(name@);
    fn same(saved:&Groups,groups:&Groups)->(eq:bool) ensures eq==(saved.deep_view()==groups.deep_view());
    fn asset<'a>(index:&'a CompilerIndex,name:&String)->(out:Option<&'a String>)
        ensures out==if index.shards@.contains_key(*name) {Some(&index.shards@[*name].key)} else {None};
    fn bind(keys:&mut BTreeMap<String,String>,name:&String,key:&String)
        ensures final(keys).deep_view()==old(keys).deep_view().insert(name@,key@);
    spec fn versioned(value:Self::Value,tag:Name)->Self::Value;
    fn tag(value:Self::Value,version:String)->(out:Self::Value)
        ensures out==Self::versioned(value,version@);
}
}
#[cfg(not(verus_keep_ghost))]
trait Reports: Membership {
    fn published<'a>(rows: &'a BTreeMap<String, CompilerTarget>, name: &String) -> Option<&'a CompilerTarget>;
    fn owner<'a>(rows: &Owners<'a>, name: &String) -> Option<&'a String>;
    fn mismatch(name: &String) -> Self::Fault;
    fn same(saved: &Groups, groups: &Groups) -> bool;
    fn asset<'a>(index: &'a CompilerIndex, name: &String) -> Option<&'a String>;
    fn bind(keys: &mut BTreeMap<String, String>, name: &String, key: &String);
    fn tag(value: Self::Value, version: String) -> Self::Value;
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn encoded_name(s:&String)->Seq<u8> {vstd::utf8::encode_utf8(s@)}

spec fn target_owner<T:Reports>(index:&CompilerIndex,owners:Map<Name,Name>,name:&String,row:&Target)
    ->Result<Name,T::Fault>
{
    if !index.targets@.contains_key(*name) {Err(T::error("missing compiler target"@))}
    else if !owners.contains_key(name@) {Err(T::error("missing compiler shard member"@))}
    else {
        let target=index.targets@[*name];
        let prior=match target.compiler_input {Some(s)=>s,None=>target.key};
        let group=owners[name@];
        match row.compiler_input {
            None=>Err(T::error("missing compiler input"@)),
            Some(input)=>if encoded_name(&input).len()>0 && encoded_name(&input)==encoded_name(&prior)
                && encoded_name(&target.shard)==vstd::utf8::encode_utf8(group) {
                Ok(group)
            } else {Err(T::different(name@))},
        }
    }
}

spec fn report_layout<T:Reports>(index:&CompilerIndex,owners:Map<Name,Name>,targets:Entries<Target>,groups:Layout)
    ->Result<Layout,T::Fault> decreases targets.len()
{
    if targets.len()==0 {Ok(groups)}
    else {
        let (name,row)=targets[0];
        match target_owner::<T>(index,owners,name,row) {
            Err(e)=>Err(e),
            Ok(group)=>report_layout::<T>(index,owners,targets.drop_first(),appended(groups,group,name@)),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures target_owner::<T>(index,owners.deep_view(),name,row)==match out {
        Ok(group)=>Ok(group@),Err(e)=>Err(e),
    },
))]
fn report_owner<'a, T: Reports>(
    index: &CompilerIndex, owners: &Owners<'a>, name: &String, row: &Target,
) -> Result<&'a String, T::Fault> {
    let Some(published) = T::published(&index.targets, name) else {
        return Err(T::invalid("missing compiler target"));
    };
    let Some(owner) = T::owner(owners, name) else {
        return Err(T::invalid("missing compiler shard member"));
    };
    let Some(input) = &row.compiler_input else {
        return Err(T::invalid("missing compiler input"));
    };
    let prior = match &published.compiler_input {
        Some(s) => s,
        None => &published.key,
    };
    if !report_member(
        input.as_str().as_bytes(), prior.as_str().as_bytes(),
        published.shard.as_str().as_bytes(), owner.as_str().as_bytes(),
    ) {
        return Err(T::mismatch(name));
    }
    Ok(owner)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures report_layout::<T>(index,owners.deep_view(),T::entries(&req.targets),Map::empty())==
        match out {Ok(groups)=>Ok(groups.deep_view()),Err(e)=>Err(e)},
))]
fn report_groups<T: Reports>(req: &Request, index: &CompilerIndex, owners: &Owners)
    -> Result<Groups, T::Fault>
{
    let mut groups = T::empty();
    let mut it = T::iter(&req.targets);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant report_layout::<T>(index,owners.deep_view(),it.remaining(),groups.deep_view())==
            report_layout::<T>(index,owners.deep_view(),T::entries(&req.targets),Map::empty()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((name, row)) = it.next() else { return Ok(groups) };
        let owner = report_owner::<T>(index, owners, name, row)?;
        T::append(&mut groups, owner, name);
    }
}

const SAVED_LAYOUT: &str = "saved report layout differs from compiler groups";
const NO_SHARD_KEY: &str = "missing compiler shard key";
type Keys = BTreeMap<String, String>;

#[cfg(verus_keep_ghost)]
verus! {
spec fn assigned_keys(index:&CompilerIndex,it:Entries<Vec<String>>,keys:Map<Name,Name>)->Check<Map<Name,Name>>
    decreases it.len()
{
    if it.len()==0 {Ok(keys)}
    else {
        let name=it[0].0;
        if !index.shards@.contains_key(*name) || index.shards@[*name].key@.len()==0 {
            Err(NO_SHARD_KEY)
        } else {
            assigned_keys(index,it.drop_first(),keys.insert(name@,index.shards@[*name].key@))
        }
    }
}

spec fn report_keys<T:Reports>(index:&CompilerIndex,saved:&Option<Groups>,groups:&Groups,keys:Map<Name,Name>)
    ->Check<Map<Name,Name>>
{
    if saved matches Some(prior) && prior.deep_view()!=groups.deep_view() {Err(SAVED_LAYOUT)}
    else {assigned_keys(index,T::entries(groups),keys)}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures report_keys::<T>(index,saved,groups,old(keys).deep_view())==
        match out {Ok(())=>Ok(final(keys).deep_view()),Err(e)=>Err(e)},
))]
fn match_keys<T: Reports>(
    index: &CompilerIndex, saved: &Option<Groups>, groups: &Groups, keys: &mut Keys,
) -> Check<()> {
    if let Some(prior) = saved {
        if !T::same(prior, groups) {
            return Err(SAVED_LAYOUT);
        }
    }
    let mut it = T::iter(groups);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant assigned_keys(index,it.remaining(),keys.deep_view())==
            report_keys::<T>(index,saved,groups,old(keys).deep_view()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((name, _)) = it.next() else { return Ok(()) };
        let Some(key) = T::asset(index, name) else { return Err(NO_SHARD_KEY) };
        if key.as_str().is_empty() {
            return Err(NO_SHARD_KEY);
        }
        T::bind(keys, name, key);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn target_groups<T:Reports>(req:&Request,index:&CompilerIndex,source:&String)->Result<Layout,T::Fault> {
    if !same_publication(req,index,source) {Err(T::error(WRONG_COMPILER@))}
    else {
        match indexed_owners(&req.targets,T::entries(&index.shards),Map::empty()) {
            Err(e)=>Err(T::error(e@)),
            Ok(owners)=>report_layout::<T>(index,owners,T::entries(&req.targets),Map::empty()),
        }
    }
}

spec fn stamped<T:Reports>(req:Request,version:Name,out:Published<T>)->bool {
    exists|result:Published<T>| #[trigger] planned::<T>(req,result) &&
        out==match result {
            Err(e)=>Err(e),
            Ok(v)=>Ok(T::versioned(v,version)),
        }
}

spec fn generated<T:Reports>(req:Request,index:&CompilerIndex,groups:Groups,out:Published<T>)->bool {
    match report_keys::<T>(index,&req.groups,&groups,req.compiler_keys.deep_view()) {
        Err(e)=>out==Err::<T::Value,T::Fault>(T::error(e@)),
        Ok(keys)=>exists|k:Keys| #[trigger] k.deep_view()==keys &&
            stamped::<T>(Request{groups:Some(groups),compiler_keys:k,..req},index.version@,out),
    }
}

spec fn report_result<T:Reports>(input:ReportRequest,out:Published<T>)->bool {
    let index=&input.compiler_index;
    match target_groups::<T>(&input.request,index,&input.source) {
        Err(e)=>out==Err::<T::Value,T::Fault>(e),
        Ok(layout)=>exists|g:Groups| #[trigger] g.deep_view()==layout &&
            generated::<T>(input.request,index,g,out),
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures target_groups::<T>(req,index,source)==match out {Ok(g)=>Ok(g.deep_view()),Err(e)=>Err(e)},
))]
fn select_report<T: Reports>(req: &Request, index: &CompilerIndex, source: &String)
    -> Result<Groups, T::Fault>
{
    if !accepts_compiler::<T>(req, index, source) {
        return Err(T::invalid(WRONG_COMPILER));
    }
    let owners = match ownership::<T>(req, index) {
        Err(e) => return Err(T::invalid(e)),
        Ok(owners) => owners,
    };
    report_groups::<T>(req, index, &owners)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures report_result::<T>(input,out)))]
fn report_plan<T: Reports>(input: ReportRequest) -> Published<T> {
    let ReportRequest { source, compiler_index: index, request: mut req } = input;
    let groups = select_report::<T>(&req, &index, &source)?;
    if let Err(e) = match_keys::<T>(&index, &req.groups, &groups, &mut req.compiler_keys) {
        return Err(T::invalid(e));
    }
    req.groups = Some(groups);
    let value = plan::<T>(req)?;
    Ok(T::tag(value, index.version))
}

#[cfg(verus_keep_ghost)]
verus! {
trait ShardCommand<T:Reports>:Sized {
    spec fn read_file(&self)->(Self,Result<Vec<u8>,T::Fault>);
    spec fn ordinary(bytes:Seq<u8>)->Result<Request,T::Fault>;
    spec fn linked(bytes:Seq<u8>)->Result<ReportRequest,T::Fault>;
    spec fn printed(&self,value:T::Value)->Self;
    spec fn warned(&self,e:T::Fault)->Self;
    fn read(&mut self)->(out:Result<Vec<u8>,T::Fault>) ensures (*final(self),out)==old(self).read_file();
    fn decode(bytes:&[u8])->(out:Result<Request,T::Fault>) ensures out==Self::ordinary(bytes@);
    fn report(bytes:&[u8])->(out:Result<ReportRequest,T::Fault>) ensures out==Self::linked(bytes@);
    fn print(&mut self,value:T::Value) ensures *final(self)==old(self).printed(value);
    fn warn(&mut self,error:T::Fault) ensures *final(self)==old(self).warned(error);
}
spec fn parsed<T:Reports,C:ShardCommand<T>>(data:Seq<u8>,bind:bool,out:Published<T>)->bool {
    if bind {
        match C::linked(data) {
            Err(e)=>out==Err::<T::Value,T::Fault>(e), Ok(input)=>report_result::<T>(input,out),
        }
    } else {
        match C::ordinary(data) {
            Err(e)=>out==Err::<T::Value,T::Fault>(e), Ok(input)=>planned::<T>(input,out),
        }
    }
}

spec fn command_result<T:Reports,C:ShardCommand<T>>(io:C,bind:bool,last:C,code:u8)->bool {
    let (next,read)=io.read_file();
    match read {
        Err(e)=>last==next.warned(e) && code==1,
        Ok(data)=>exists|out:Published<T>| #[trigger] parsed::<T,C>(data@,bind,out) &&
            match out {
                Ok(value)=>last==next.printed(value) && code==0,
                Err(e)=>last==next.warned(e) && code==1,
            },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait ShardCommand<T: Reports> {
    fn read(&mut self) -> Result<Vec<u8>, T::Fault>;
    fn decode(bytes: &[u8]) -> Result<Request, T::Fault>;
    fn report(bytes: &[u8]) -> Result<ReportRequest, T::Fault>;
    fn print(&mut self, value: T::Value);
    fn warn(&mut self, error: T::Fault);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures parsed::<T,C>(data@,bind,out)))]
fn from_bytes<T: Reports, C: ShardCommand<T>>(data: &[u8], bind: bool) -> Published<T> {
    if bind {
        report_plan::<T>(C::report(data)?)
    } else {
        plan::<T>(C::decode(data)?)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>
    ensures command_result::<T,C>(*old(io),bind,*final(io),code),
))]
fn plan_command<T: Reports, C: ShardCommand<T>>(io: &mut C, bind: bool) -> u8 {
    let data = match io.read() {
        Ok(data) => data,
        Err(e) => {
            io.warn(e);
            return 1;
        }
    };
    match from_bytes::<T,C>(&data, bind) {
        Ok(value) => {
            io.print(value);
            0
        }
        Err(e) => {
            io.warn(e);
            1
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Value, json};
    use std::{
        cmp::Reverse,
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    struct Native;

    impl Planner for Native {
        type Work = Vec<(Reverse<u64>, String)>;
        type Queue = std::vec::IntoIter<(Reverse<u64>, String)>;

        // verus-boundary 8ccdd5abde41a5cb51e3c11e5cd342b36d24fdfdb6fbbccbf507f3bc618a9c7d Use native tuple sort on (Reverse<u64>, String) to yield every item by descending load then ascending key.
        fn sort(mut input: Self::Work) -> Self::Queue {
            input.sort_unstable();
            input.into_iter()
        }

        // verus-boundary 2f388fa3d7f9d3be478a9ec0c0cac7d9a4052efef6d88848aa12c2bbf7b50e96 Consume one native IntoIter item and unwrap its Reverse weight without changing the string.
        fn next(q: &mut Self::Queue) -> Option<(u64, String)> {
            q.next().map(|(Reverse(n), name)| (n, name))
        }

        // verus-boundary e6a2b471236611f2ea6facdcf8c3ca8733f4a03f49db0d1247949f9260ed811c Read the exact remaining length from the native vector iterator.
        fn size(q: &Self::Queue) -> usize {
            q.len()
        }

        // verus-boundary cb60b43714e1705173ce0b11d89a02a112c8cbba6a5c2df6ff6c619acccb9291 Copy the optional byte count from the native ordered map with the original string key.
        fn lookup(sizes: &Sizes, name: &String) -> Option<u64> {
            sizes.get(name).copied()
        }
    }

    impl Measurements for Native {
        // verus-boundary 2b700520be1b55adc187e4058ce33d9042269e9ae4ea861f2de9532c6eafb028 Borrow native BTreeMap entries in key order without duplicating keys or values.
        fn iter<V>(rows: &BTreeMap<String, V>) -> Iter<'_, String, V> {
            rows.iter()
        }

        // verus-boundary 76423679a74cb93413db017fe6ac958bbee71c10db01189486693933b8ee0a53 Query the optional byte field in the legacy ordered target map with the unchanged module name.
        fn measurement(rows: &Legacy, name: &String) -> Option<u64> {
            rows.targets.get(name).map(|row| row.bytes)
        }

        // verus-boundary b00db87431e8ba286327cdca12a7e892c52e33d5fe8d33934fe3bb4aff8ad5d6 Insert the copied module key and byte count in the native ordered map, returning the replaced size if present.
        fn record(sizes: &mut Sizes, name: &str, value: u64) -> Option<u64> {
            sizes.insert(name.to_owned(), value)
        }

        // verus-boundary 1c033233b6d4b66f836bab0b65a7e3b112bdc89e0654d0d6a0703f1453286a90 Borrow the exact byte slot for an existing module by native BTreeMap lookup.
        fn entry<'a>(sizes: &'a mut Sizes, name: &String) -> Option<&'a mut u64> {
            sizes.get_mut(name)
        }

        // verus-boundary 60cd68829a326dbc0153ba1e47cfb55f1ff4d73488f86c592ec98744f9ceab67 Record a borrowed module name using BTreeSet insertion and return whether its contents are new.
        fn remember<'a>(seen: &mut Seen<'a>, name: &'a String) -> bool {
            seen.insert(name)
        }
    }

    pub(crate) use super::valid_name;

    #[test]
    fn weights_follow_member_order_and_stop_at_the_first_fault() {
        let sizes = Sizes::from([("A".into(), u64::MAX), ("B".into(), 1), ("C".into(), 0)]);
        let sum = |names: &[&str]| {
            weight::<Native>(&sizes, &names.iter().map(|s| s.to_string()).collect::<Vec<_>>())
        };
        assert_eq!(sum(&[]), Ok(0));
        assert_eq!(sum(&["B", "C", "B"]), Ok(2));
        assert_eq!(sum(&["C", "A"]), Ok(u64::MAX));
        assert_eq!(sum(&["A", "X", "B"]), Err("unknown module"));
        assert_eq!(sum(&["A", "B", "X"]), Err("shard size overflow"));
    }

    #[test]
    fn distribution_orders_heaviest_first_breaking_both_ties_deterministically() -> Result<()> {
        let jobs = [(1, "z"), (2, "b"), (3, "a"), (5, "B"), (5, "A"), (1, "y")];
        for offset in 0..jobs.len() {
            let mut input = jobs.map(|(n, k)| (Reverse(n), k.to_owned()));
            input.rotate_left(offset);
            let lanes = distribute(Vec::from(input), 2)?;
            assert_eq!(lanes, [["A", "a", "z"], ["B", "b", "y"]]);
        }
        Ok(())
    }

    #[test]
    fn distribution_respects_idle_workers_zero_sizes_and_the_worker_limit() -> Result<()> {
        assert_eq!(distribute(Vec::new(), 0).unwrap_err().to_string(), "missing workers");
        assert_eq!(distribute(vec![(Reverse(1), "A".into())], 0).unwrap_err().to_string(), "missing workers");
        assert!(distribute(Vec::new(), usize::MAX)?.is_empty());
        let jobs = [(0, "Z"), (0, "A"), (0, "A")].map(|(n, k)| (Reverse(n), k.to_owned()));
        let lanes = distribute(Vec::from(jobs), usize::MAX)?;
        assert_eq!(lanes.len(), 3);
        assert_eq!(lanes[0], ["A", "A", "Z"]);
        assert!(lanes[1].is_empty() && lanes[2].is_empty());
        Ok(())
    }

    #[test]
    fn distribution_accepts_full_workers_but_rejects_the_first_excess_byte() -> Result<()> {
        let input = [(u64::MAX, "B"), (u64::MAX, "A")].map(|(n, k)| (Reverse(n), k.to_owned()));
        assert_eq!(distribute(Vec::from(input.clone()), 2)?, [["A"], ["B"]]);
        let mut more = Vec::from(input);
        more.push((Reverse(1), "C".into()));
        assert_eq!(distribute(more, 2).unwrap_err().to_string(), "worker load overflow");
        Ok(())
    }

    #[cfg(test)]
    fn estimate_request(targets: Value, previous: Value, legacy: Value) -> Request {
        serde_json::from_value(json!({
            "kind":"compiler", "capacity":1, "workers":2, "mathlib":"m",
            "mathlib_version":"v", "targets":targets, "previous":previous, "legacy":legacy,
        })).unwrap()
    }

    #[test]
    fn estimates_prefer_explicit_prior_members_then_average_then_legacy_or_default() {
        let targets = json!({
            "A":{"key":"a"}, "B":{"key":"b"}, "C":{"key":"c"},
            "D":{"key":"d"}, "E":{"key":"e"}, "F":{"key":"f"},
        });
        let previous = json!({
            "first":{"members":["A","B","Gone"],"bytes":17,"module_sizes":{"A":0,"C":66}},
            "second":{"members":["C","Gone"],"bytes":0}
        });
        let legacy = json!({"targets":{
            "A":{"bytes":81}, "B":{"bytes":75}, "C":{"bytes":91},
            "D":{"bytes":0}, "E":{"bytes":u64::MAX}, "Old":{"bytes":1}
        }});
        let request = estimate_request(targets, previous, legacy);
        assert_eq!(estimates::<Native>(&request), Ok(Sizes::from([
            ("A".into(), 0), ("B".into(), 5), ("C".into(), 1),
            ("D".into(), 0), ("E".into(), u64::MAX), ("F".into(), 712650)
        ])));
    }

    #[test]
    fn estimates_check_names_before_empty_or_overlapping_history() {
        let groups = json!({
            "a":{"members":[],"bytes":0},
            "b":{"members":["Target","Target"],"bytes":42}
        });
        let bad = estimate_request(json!({"Bad..Name":{"key":"k"}}), groups.clone(), Value::Null);
        assert_eq!(estimates::<Native>(&bad), Err("invalid module name"));
        let empty = estimate_request(json!({"Target":{"key":"k"}}), groups, Value::Null);
        assert_eq!(estimates::<Native>(&empty), Err("empty prior shard"));
    }

    #[test]
    fn estimates_reject_overlap_only_for_current_members_in_prior_order() {
        let targets = json!({"A.B":{"key":"k"}});
        for first in [json!(["A.B","A.B"]), json!(["A.B","Old"])] {
            let groups = json!({
                "a":{"members":first,"bytes":10},
                "b":{"members":["A.B"],"bytes":12},
                "c":{"members":[],"bytes":99}
            });
            let req = estimate_request(targets.clone(), groups, Value::Null);
            assert_eq!(estimates::<Native>(&req), Err("overlapping prior shards"));
        }
        let req = estimate_request(targets, json!({"a":{"members":["Old","Old"],"bytes":7}}), Value::Null);
        assert_eq!(estimates::<Native>(&req), Ok(Sizes::from([("A.B".to_owned(),712650)])));
    }

    impl Namespaces for Native {
        // verus-boundary cb99849b8c327fe18468e45b2c6fcad4504a06da8aa0c275eb171fa8046796a3 Borrow the portion before the last literal dot using str::rsplit_once.
        fn parent(name: &str) -> Option<&str> {
            name.rsplit_once('.').map(|(parent, _)| parent)
        }

        // verus-boundary 2e6bc71369c3a8c0464f05eb29b5971ad67c152da750d53991d507c048e3a762 Query the previous native map with a borrowed namespace key.
        fn indexed(rows: &BTreeMap<String, Previous>, prefix: &str) -> bool {
            rows.contains_key(prefix)
        }

        // verus-boundary 12b672079f8f63ddd9d14d0bbf68a12da8e3e006daadef1cc600494196191544 Copy one key and append one member to a native ordered map entry.
        fn append(groups: &mut Groups, prefix: &str, name: &String) {
            groups.entry(prefix.to_owned()).or_default().push(name.clone());
        }
    }

    #[test]
    fn initial_layout_uses_the_nearest_previous_namespace_or_the_first_segment() {
        let request = estimate_request(json!({}), json!({
            "A":{"members":[],"bytes":8}, "A.B":{"members":[],"bytes":5},
            "A.B.C":{"members":[],"bytes":3}, "A.B.C.D":{"members":[],"bytes":1},
            "Other":{"members":[],"bytes":2}
        }), Value::Null);
        let sizes = ["A.B.C.D", "A.Beta.X", "A.B.C", "B.D.C", "B", "B.C", "A.B.X", "A.B.C.E"]
            .map(|s| (s.to_owned(), 1));
        let groups = initial_groups::<Native>(&Sizes::from(sizes), &History::Index(&request.previous));
        assert_eq!(groups.len(), 5);
        assert_eq!(groups["A"], ["A.Beta.X"]);
        assert_eq!(groups["A.B"], ["A.B.X"]);
        assert_eq!(groups["A.B.C"], ["A.B.C", "A.B.C.E"]);
        assert_eq!(groups["A.B.C.D"], ["A.B.C.D"]);
        assert_eq!(groups["B"], ["B", "B.C", "B.D.C"]);
    }

    #[test]
    fn initial_layout_checks_exact_owner_and_does_not_match_partial_segments() {
        let names = ["A.A.B", "A.A", "A.Aa", "A", "AB.A", "X.Y"];
        let sizes = Sizes::from(names.map(|s| (s.to_owned(), 1)));
        let groups = initial_groups::<Native>(&sizes, &History::Owner("A.A"));
        assert_eq!(groups.len(), 4);
        assert_eq!(groups["A.A"], ["A.A", "A.A.B"]);
        assert_eq!(groups["A"], ["A", "A.Aa"]);
        assert_eq!(groups["AB"], ["AB.A"]);
        assert_eq!(groups["X"], ["X.Y"]);
        assert!(initial_groups::<Native>(&Sizes::new(), &History::Owner("A")).is_empty());
    }

    impl Branches for Native {
        // verus-boundary d935ebb9e65bbcc69f63220c7912b795baf310b40d60b5456bb54fe471d69ebc Construct the native ordered map whose entry sequence is empty.
        fn empty() -> Groups { Groups::new() }

        // verus-boundary 56e3ee0e6af2f22e43d186bded61f51c8456e9c343711181585b8a7defb7a386 Slice at the proven dot after the prefix and use the native first-delimiter split to form the immediate child.
        fn child(prefix: &str, name: &str) -> String {
            let rest = &name[prefix.len() + 1..];
            let child = rest.split_once('.').map_or(rest, |(part, _)| part);
            format!("{prefix}.{child}")
        }

        // verus-boundary 0bb75fb4f02db6b167b3dc7041cc2aa297cee10dae187a893d6e4a2db92d33a9 Move the child key and module into the native ordered map entry preserving insertion order.
        fn add(groups: &mut Groups, child: String, name: String) {
            groups.entry(child).or_default().push(name);
        }
    }

    #[test]
    fn division_keeps_the_exact_prefix_and_separates_only_direct_children() {
        let names = ["A.B.Z", "A", "A.B", "A.B.C.D", "A.C", "A.Beta", "A.C.D"];
        let (children, retained) = divide::<Native>("A", names.map(str::to_owned).to_vec());
        assert_eq!(retained, ["A"]);
        assert_eq!(children.len(), 3);
        assert_eq!(children["A.B"], ["A.B.Z", "A.B", "A.B.C.D"]);
        assert_eq!(children["A.C"], ["A.C", "A.C.D"]);
        assert_eq!(children["A.Beta"], ["A.Beta"]);
        let (next, retained) = divide::<Native>("A.B", children["A.B"].clone());
        assert_eq!(retained, ["A.B"]);
        assert_eq!(next["A.B.C"], ["A.B.C.D"]);
        assert_eq!(next["A.B.Z"], ["A.B.Z"]);
    }

    impl Ranking for Native {
        // verus-boundary 0e4ae68d7764777a9fd81bdd4795e575e4fdda75908652201af57c1e5f09f8f1 Remove exactly the requested module from the native map and return its previous size.
        fn erase(sizes: &mut Sizes, name: &String) -> Option<u64> {
            sizes.remove(name)
        }

        // verus-boundary 809e1d6bd640cce832f55d5b8b6a1c34066f987dbc291c444dac24a518869191 Read the number of entries in the native map with distinct string keys.
        fn length<V>(rows: &BTreeMap<String, V>) -> usize {
            rows.len()
        }

        type Children = std::collections::btree_map::IntoIter<String, Vec<String>>;

        // verus-boundary e3ae294a3b5079f8e97f4cd894b72c4b48e604b39ab7cd0b3cb2e22656daab99 Consume native BTreeMap entries in ascending key order.
        fn children(groups: Groups) -> Self::Children {
            groups.into_iter()
        }

        // verus-boundary ce4aeb8fcf45f6e3bc4e9f24407cea7591beae7b38c157983cbafc95960842dd Move one native map iterator entry without copying its members.
        fn take(it: &mut Self::Children) -> Option<(String, Vec<String>)> {
            it.next()
        }

        // verus-boundary ba5ca7540bfed4b41ec6ad5fdb8a18d22932d223434232f5be476f9b928fe194 Native lexical sort, preserving the multiset of member strings.
        fn alphabetize(names: &mut Vec<String>) {
            names.sort_unstable();
        }

        // verus-boundary 081cf44380f75bddd0f8c7a5a5ae1dd44c3a14135401a374c19d088209548796 Move the sorted member list into the native BTreeMap and return any previous list.
        fn store(groups: &mut Groups, key: String, names: Vec<String>) -> Option<Vec<String>> {
            groups.insert(key, names)
        }

        // verus-boundary 5097101daa6778e861435ac516fe5fc0d97c953053fe5414f6cd2bf74e54c29d Consume the native BTreeMap in key order, moving every entry exactly once.
        fn collect(map: Groups) -> Pending {
            map.into_iter().collect()
        }

        // verus-boundary 0e144cf9376844d5db24b522bf2f5e4b9f87b59b3ee98cfcda0e960ef390b81b Native tuple sort by descending weight and ascending key then members.
        fn order(items: &mut Ranked) {
            items.sort_unstable_by(|a, b| (Reverse(a.0), &a.1, &a.2).cmp(&(Reverse(b.0), &b.1, &b.2)));
        }
    }

    #[test]
    fn rank_children_sorts_by_weight_then_by_full_child_name() {
        let sizes = Sizes::from([
            ("X.A".to_owned(), 2), ("X.B".to_owned(), 1), ("X.C".to_owned(), 3),
            ("X.B.D".to_owned(), 2), ("X.E".to_owned(), 0),
        ]);
        let input = initial_groups::<Native>(&sizes, &History::Owner("X"));
        let (groups, _) = divide::<Native>("X", input["X"].clone());
        let rows = rank_children::<Native>(&sizes, "X", groups).unwrap();
        assert_eq!(rows.iter().map(|v| (v.0, v.1.as_str())).collect::<Vec<_>>(),
            [(3,"X.B"),(3,"X.C"),(2,"X.A"),(0,"X.E")]);
        assert_eq!(rows[0].2, ["X.B", "X.B.D"]);
    }

    #[test]
    fn rank_children_reports_the_first_invalid_weight_before_reordering() {
        let sizes = Sizes::from([("X.B".to_owned(), u64::MAX), ("X.B.C".to_owned(), 1)]);
        let groups = Groups::from([
            ("X.A".into(), vec!["X.A".into()]),
            ("X.B".into(), vec!["X.B".into(), "X.B.C".into()]),
        ]);
        assert_eq!(rank_children::<Native>(&sizes, "X", groups.clone()).unwrap_err(), "unknown module");
        let mut sizes = sizes;
        sizes.insert("X.A".into(), 1);
        assert_eq!(rank_children::<Native>(&sizes, "X", groups).unwrap_err(), "shard size overflow");
    }

    #[test]
    fn partition_stops_at_capacity_and_breaks_equal_weights_by_namespace() -> Result<()> {
        let sizes = Sizes::from([
            ("A".into(), 2), ("A.B".into(), 4), ("A.C".into(), 4), ("A.D".into(), 5),
        ]);
        let split = |limit| partition::<Native>(&sizes, limit, History::Owner("A"));
        assert_eq!(json!(split(15)?), json!({"A":["A","A.B","A.C","A.D"]}));
        assert_eq!(json!(split(10)?), json!({"A":["A","A.B","A.C"],"A.D":["A.D"]}));
        assert_eq!(json!(split(9)?), json!({"A":["A","A.C"],"A.B":["A.B"],"A.D":["A.D"]}));
        Ok(())
    }

    #[test]
    fn partition_splits_a_heavy_descendant_and_keeps_the_oversized_leaf() -> Result<()> {
        let sizes = Sizes::from([
            ("A.B.X.D".into(), 9), ("A.B.Y".into(), 2), ("A.C".into(), 1),
        ]);
        let groups = partition::<Native>(&sizes, 3, History::Owner("A"))?;
        assert_eq!(json!(groups), json!({"A":["A.C"],"A.B":["A.B.Y"],"A.B.X.D":["A.B.X.D"]}));
        Ok(())
    }

    #[test]
    fn partition_drops_empty_parents_and_rejects_overflow_before_dividing() -> Result<()> {
        let mut sizes = Sizes::from([("A.B".into(),3), ("A.C".into(),4)]);
        assert_eq!(json!(partition::<Native>(&sizes, 1, History::Owner("A"))?),
            json!({"A.B":["A.B"],"A.C":["A.C"]}));
        sizes.insert("A.B".into(), u64::MAX);
        let error = partition::<Native>(&sizes, u64::MAX, History::Owner("A")).unwrap_err();
        assert_eq!(error, "shard size overflow");
        Ok(())
    }

    impl<'a> Slots<'a> for Native {
        type Cursor = std::collections::btree_map::ValuesMut<'a, String, u64>;

        // verus-boundary 0d18c33a582cf67ed51939434b99b0bf501e244709cde13c5f41f03991ff4647 Borrow the native values iterator over the same size entries in ascending map key order.
        fn values(sizes: &'a mut Sizes) -> Self::Cursor {
            sizes.values_mut()
        }

        // verus-boundary 7574ad37feed46d9d7cbf2afd5a10667e3b7a0f1b2d44e0a285b330037534585 Yield the next mutable size slot with the native iterator, shortening the borrow to one step.
        fn slot(it: &mut Self::Cursor) -> Option<&mut u64> {
            it.next()
        }
    }

    #[test]
    fn measured_check_stops_at_the_first_duplicate_unknown_or_oversized_set() {
        let original = Sizes::from([("A".into(), 2), ("B".into(), 3), ("C".into(), 4)]);
        for failed in ["A", "D"] {
            let groups = Groups::from([
                ("A".into(), vec!["A".into()]),
                ("B".into(), vec![failed.into(), "B".into()]),
            ]);
            let mut remaining = original.clone();
            assert!(!check_children::<Native>(&groups, &mut remaining, 3));
            assert_eq!(remaining, Sizes::from([("B".into(), 3), ("C".into(), 4)]));
        }
        for members in [vec![], vec!["A".into(), "B".into(), "C".into()]] {
            let groups = Groups::from([("A".into(), members)]);
            let mut remaining = original.clone();
            assert!(!check_children::<Native>(&groups, &mut remaining, 3));
            assert_eq!(remaining, original);
        }
    }

    #[test]
    fn measured_rejects_empty_and_singleton_results_with_distinct_errors() {
        let empty = measured_children("A", Sizes::new(), 10).unwrap_err();
        assert_eq!(empty.to_string(), "incomplete measured compiler partition");
        for size in [0, 1, u64::MAX] {
            let one = Sizes::from([("A.B".into(), size)]);
            let error = measured_children("A", one, 10).unwrap_err();
            assert_eq!(error.to_string(), "invalid measured compiler partition");
        }
    }

    #[test]
    fn measured_floors_zero_before_adding_and_allows_exact_maximum() -> Result<()> {
        let sizes = Sizes::from([("A".into(), 0), ("A.B".into(), u64::MAX - 1)]);
        assert_eq!(json!(measured_children("A", sizes, u64::MAX)?),
            json!({"A":["A"],"A.B":["A.B"]}));
        let sizes = Sizes::from([("A".into(), 0), ("A.B".into(), u64::MAX)]);
        assert_eq!(measured_children("A", sizes, u64::MAX).unwrap_err().to_string(),
            "measured size overflow");
        Ok(())
    }

    #[test]
    fn measured_preserves_every_member_when_only_the_header_is_too_large() -> Result<()> {
        let sizes = Sizes::from([
            ("A.A.X".into(), 0), ("A.A.Y".into(), 0), ("A.B".into(), 1), ("A.C".into(), 1),
        ]);
        assert_eq!(json!(measured_children("A", sizes, 4)?),
            json!({"A":["A.B","A.C"],"A.A":["A.A.X","A.A.Y"]}));
        Ok(())
    }

    // verus-boundary d17707d2d533b392edddc8f0fd2667f8372a297929fdd3e50d010d532ebdfa5e Forward the original owner, measurements and byte limit to the checked partitioner and box its static error.
    pub(crate) fn measured_children(
        parent: &str,
        sizes: Sizes,
        capacity: u64,
    ) -> Result<Groups> {
        Ok(measured::<Native>(parent, sizes, capacity)?)
    }

    #[test]
    fn measured_header_forces_progress() {
        let sizes = Sizes::from([("A".into(), 0), ("A.B".into(), 0), ("A.C".into(), 2)]);
        let children = measured_children("A", sizes, 1024).unwrap();
        assert_eq!(children["A"], ["A", "A.B"]);
        assert_eq!(children["A.C"], ["A.C"]);
        let overflow = Sizes::from([("A".into(), u64::MAX), ("A.B".into(), 0)]);
        assert!(measured_children("A", overflow, u64::MAX).is_err());
    }

    impl PlanMap for Native {
        // verus-boundary 9fc9fa5ce74921fbe7125a4cdf16a2ccc41685c1579dfe08148addaa943d4df1 Borrow the native confirmed key iterator in ascending order.
        fn keys(names: &BTreeSet<String>) -> std::collections::btree_set::Iter<'_, String> {
            names.iter()
        }

        // verus-boundary d02f735c870636138c0ffb4b1b4e21ed29165f9ed4fd1d183d7b9348291951bc Test exact group membership by native ordered map lookup.
        fn has(groups: &Groups, name: &String) -> bool {
            groups.contains_key(name)
        }
    }

    #[test]
    fn plan_validates_kind_and_limits_before_estimating_or_reading_saved_groups() {
        let mut input = json!({
            "kind":"invalid","capacity":0,"workers":0,"mathlib":"rev","mathlib_version":"v",
            "targets":{"A..B":{"key":"k"}}
        });
        let failure = |value: &Value| compiler_groups(value.clone()).unwrap_err().to_string();
        assert_eq!(failure(&input), "invalid publication kind");
        input["kind"] = json!("report");
        assert_eq!(failure(&input), "invalid planning limits");
        input["workers"] = json!(1);
        assert_eq!(failure(&input), "invalid planning limits");
        input["capacity"] = json!(1);
        assert_eq!(failure(&input), "invalid module name");
        input["targets"] = json!({});
        assert_eq!(failure(&input), "missing compiler groups");
    }

    #[test]
    fn plan_checks_all_confirmations_before_processing_group_members() -> Result<()> {
        let mut input = json!({
            "kind":"compiler","capacity":1,"workers":1,"mathlib":"rev","mathlib_version":"v",
            "targets":{"B.B":{"key":"b"},"A.A":{"key":"a"}},"groups":{"Chosen":[]},
            "confirmed":["Chosen","Z"]
        });
        assert_eq!(compiler_groups(input.clone()).unwrap_err().to_string(), "unknown confirmed group");
        input["confirmed"] = json!(["Chosen"]);
        assert_eq!(compiler_groups(input.clone()).unwrap_err().to_string(), "invalid shard group");
        input["groups"] = json!({"Chosen":["B.B","A.A"]});
        let saved = compiler_groups(input.clone())?;
        assert_eq!(saved["lanes"], json!([]));
        assert_eq!(saved["shards"]["Chosen"]["members"], json!(["A.A","B.B"]));
        input["groups"] = Value::Null;
        assert_eq!(compiler_groups(input).unwrap_err().to_string(), "unknown confirmed group");
        Ok(())
    }

    #[test]
    fn plan_reuses_report_layout_and_omits_only_confirmed_work() -> Result<()> {
        let input = json!({
            "kind":"report","capacity":2,"workers":4,"mathlib":"rev","mathlib_version":"v",
            "targets":{"A":{"key":"a"},"B":{"key":"b"}},
            "groups":{"X":["A"],"Y":["B"]},"confirmed":["X"],
            "compiler_keys":{"X":"first","Y":"second"}
        });
        let plan = compiler_groups(input)?;
        assert_eq!(plan["lanes"], json!([["Y"]]));
        assert_eq!(plan["shards"]["X"]["key"], "first-report");
        assert_eq!(plan["shards"]["Y"]["asset"], "second-report");
        Ok(())
    }

    impl Assets for Native {
        // verus-boundary 8d4520948bdddf17679561aa389b090f7e696fa316ce958e6131f36192c03575 Borrow the optional compiler key from the native ordered map using the exact group name.
        fn compiler_key<'a>(keys: &'a BTreeMap<String, String>, name: &String) -> Option<&'a String> {
            keys.get(name)
        }

        // verus-boundary 85730b93e88a150b1995c6869baa2815e2126a8d657b140582137a6227a348df Count Unicode scalar values with the standard str iterator, including all asset suffix characters.
        fn chars(key: &str) -> usize {
            key.chars().count()
        }

        // verus-boundary 7fef94a1f57a3d876c165300df1570f529f2653fb7d96f474134db027d7af234 Insert the owned member into the native ordered set and return its insertion status.
        fn include(covered: &mut BTreeSet<String>, member: &String) -> bool {
            covered.insert(member.clone())
        }
    }

    #[test]
    fn shard_key_checks_character_count_including_the_suffix() -> Result<()> {
        let mut req = json!({
            "kind":"compiler","workers":1,"capacity":32,"targets":{"A":{"key":"h"}},
            "mathlib":"r","mathlib_version":"Ω".repeat(503),"groups":{"A":["A"]}
        });
        let key = format!("{}-A.tar.gz", "Ω".repeat(503));
        let plan = compiler_groups(req.clone())?;
        assert_eq!(plan["shards"]["A"]["key"], key);
        assert_eq!(plan["shards"]["A"]["asset"], key);
        req["mathlib_version"] = json!("Ω".repeat(504));
        assert_eq!(compiler_groups(req).unwrap_err().to_string(), "invalid shard group");
        Ok(())
    }

    #[test]
    fn shard_report_key_error_precedes_name_members_and_weight_checks() {
        let mut req = json!({
            "kind":"report","workers":1,"capacity":32,"targets":{"A":{"key":"h"}},
            "mathlib":"r","mathlib_version":"v","groups":{"A..B":["missing","missing"]}
        });
        let error = |v: &Value| compiler_groups(v.clone()).unwrap_err().to_string();
        assert_eq!(error(&req), "missing compiler key");
        req["compiler_keys"] = json!({"A..B":"asset"});
        assert_eq!(error(&req), "invalid shard group");
        req["groups"] = json!({"A":["missing"]});
        req["compiler_keys"] = json!({"A":"asset"});
        assert_eq!(error(&req), "unknown module");
    }

    #[test]
    fn shard_group_rejects_repeated_members_across_confirmed_and_pending_work() {
        let mut req = json!({
            "kind":"compiler","workers":1,"capacity":32,"targets":{"A":{"key":"h"},"B":{"key":"i"}},
            "mathlib":"r","mathlib_version":"v","groups":{"G":["A"],"H":["A","B"]},
            "confirmed":["G"]
        });
        let error = |v: &Value| compiler_groups(v.clone()).unwrap_err().to_string();
        assert_eq!(error(&req), "invalid shard group");
        req["groups"] = json!({"G":["A","A","B"]});
        assert_eq!(error(&req), "invalid shard group");
        req["groups"] = json!({"G":["A"]});
        assert_eq!(error(&req), "incomplete shard layout");
    }

    impl Output for Native {
        type Value = Value;
        type Fault = Box<dyn Error>;

        // verus-boundary 4240cbe196c4e2febeee1d5da2f6a3cf425ed2c0f9f250acfaaece604871821c Box the selected static diagnostic with the standard error conversion.
        fn invalid(msg: &'static str) -> Self::Fault {
            msg.into()
        }

        // verus-boundary 289e342b877f845dabbad4db06d61003ae6888184980a2bd50ae09dece7bf410 Project the native ordered lookup as the original two-element JSON member and key pair.
        fn pair(rows: &BTreeMap<String, Target>, member: &String) -> Option<Value> {
            rows.get(member).map(|row| json!([member, row.key]))
        }

        // verus-boundary 8429050477b8d86eb93ccaea78ec76d15bb670dfd84a3297baeefa7a9193af44 Serialize the supplied schema, kind, mathlib and ordered input pairs for the staged compiler fingerprint codec.
        fn digest(schema: &str, kind: &String, mathlib: &String, inputs: Vec<Value>) -> Result<String> {
            fingerprint(&json!([[schema, kind], mathlib, inputs]))
        }

        // verus-boundary bccfc02f63734098bb7f1cb879b747406fd9c9edb9b58c54996d7b40b9b731cf Construct the empty native vector of reverse weights and group names.
        fn queued() -> Self::Work {
            Vec::new()
        }

        // verus-boundary cc97e6f890bce6a859a7150ba6e6630539340865c3af5d0980fb85517ab494be Wrap one weight in Reverse and append its owned group name to the native work vector.
        fn enqueue(work: &mut Self::Work, bytes: u64, name: &String) {
            work.push((Reverse(bytes), name.clone()));
        }

        // verus-boundary 83f5896e3c4ea43ff3f3b9fe827627bf787dccf6337e535d32d1c001b277d81b Query membership of the exact key in the native ordered confirmation set.
        fn done(confirmed: &BTreeSet<String>, name: &String) -> bool {
            confirmed.contains(name)
        }

        // verus-boundary bd6ea1a8e459acce41903ec8091fc77acc3e47c43b0fb65a3b066a0c209e325e Return the native ordered set cardinality.
        fn count(covered: &BTreeSet<String>) -> usize {
            covered.len()
        }

        // verus-boundary ca09b9da0971c1a1094fd16fed4a97d68d13bca2aa3bddb9cab8f1b17cc2bd7c Insert the JSON shard record with its original asset alias, ordered members, fingerprint and kind.
        fn save(shards: &mut BTreeMap<String, Value>, name: String, key: String,
                members: Vec<String>, digest: String, kind: &String) {
            shards.insert(name, json!({
                "key":key,"asset":key,"members":members,"fingerprint":digest,"artifact_kind":kind
            }));
        }

        // verus-boundary 439818c6492bec632b0123086570ed67c16da1228062db61d545bd17e19a68d3 Serialize the verified size map, shard records and worker lanes in the original JSON object.
        fn emit(sizes: Sizes, shards: BTreeMap<String, Value>, lanes: Assignments) -> Value {
            json!({"sizes":sizes,"shards":shards,"lanes":lanes})
        }
    }

    #[test]
    fn plan_fingerprints_sorted_keys_with_the_exact_publication_domain() -> Result<()> {
        let mut req = json!({
            "kind":"compiler","workers":2,"capacity":20,"mathlib":"math","mathlib_version":"v",
            "groups":{"G":["B","A"]},"targets":{"B":{"key":"b2"},"A":{"key":"a1"}},
            "compiler_keys":{"G":"base"},"confirmed":["G"]
        });
        let compiler = compiler_groups(req.clone())?;
        assert_eq!(compiler, json!({
            "sizes":{"A":712650,"B":712650},"lanes":[],
            "shards":{"G":{"members":["A","B"],"key":"v-G.tar.gz","asset":"v-G.tar.gz",
                "fingerprint":"d34d1fe970716715a958fb0c876928ac946b013dd3dc99326b1607d07ef8c385",
                "artifact_kind":"compiler"}}
        }));
        req["kind"] = json!("report");
        req["confirmed"] = json!([]);
        let report = compiler_groups(req)?;
        assert_eq!(report, json!({
            "sizes":{"A":712650,"B":712650},"lanes":[["G"]],
            "shards":{"G":{"members":["A","B"],"key":"base-report","asset":"base-report",
                "fingerprint":"6e2e51efccd49048698751c9741330c115a49e5ff6de02f8d221b5a3a5262928",
                "artifact_kind":"report"}}
        }));
        Ok(())
    }

    #[test]
    fn plan_finishes_coverage_before_scheduling_and_excludes_confirmed_loads() -> Result<()> {
        let mut req = json!({
            "kind":"compiler","workers":1,"capacity":19,"mathlib":"math","mathlib_version":"v",
            "targets":{"A":{"key":"x"},"B":{"key":"y"},"C":{"key":"z"}},
            "legacy":{"targets":{"A":{"bytes":u64::MAX},"B":{"bytes":1},"C":{"bytes":2}}},
            "groups":{"X":["A"],"Y":["B"]}
        });
        let failure = |v: &Value| compiler_groups(v.clone()).unwrap_err().to_string();
        assert_eq!(failure(&req), "incomplete shard layout");
        req["groups"]["Z"] = json!(["C"]);
        assert_eq!(failure(&req), "worker load overflow");
        req["confirmed"] = json!(["X"]);
        let result = compiler_groups(req)?;
        assert_eq!(result["lanes"], json!([["Z","Y"]]));
        assert_eq!(result["shards"]["X"]["members"], json!(["A"]));
        Ok(())
    }

    #[test]
    fn plan_rejects_ill_typed_requests_and_preserves_empty_publications() -> Result<()> {
        let mut req = json!({
            "kind":"compiler","workers":1,"capacity":1,"mathlib":"v","mathlib_version":"v",
            "targets":{},"groups":{},"confirmed":[]
        });
        assert_eq!(compiler_groups(req.clone())?, json!({"sizes":{},"shards":{},"lanes":[]}));
        req["confirmed"] = json!([42]);
        assert!(compiler_groups(req).unwrap_err().is::<serde_json::Error>());
        Ok(())
    }

    // verus-boundary b655f6924c298fbbb9e25fc0374500b10b5956590bc100a9d92c7fbed3e90bcb Forward weighted groups and the original worker count to the checked allocator and box its static error.
    pub(crate) fn distribute(
        missing: Vec<(Reverse<u64>, String)>,
        workers: usize,
    ) -> Result<Vec<Vec<String>>> {
        Ok(super::distribute::<Native>(missing, workers)?)
    }

    // verus-boundary ba109e82adb4e34202d04048cd8f926ee9be54e0f835b467d7c8d7e0c5078471 Deserialize the caller's serde_json value and forward the typed request to the checked planner.
    pub(crate) fn compiler_groups(request: Value) -> Result<Value> {
        plan::<Native>(serde_json::from_value(request)?)
    }

    #[test]
    fn cold_member_type_and_duplicate_errors_follow_original_order() {
        let run = |members: Value| cold_groups("A", members.as_array().unwrap(), 2)
            .unwrap_err().to_string();
        assert_eq!(run(json!(["A","A",false])), "duplicate cold member");
        assert_eq!(run(json!(["A",null,"A"])), "invalid cold member");
        assert_eq!(run(json!([7])), "invalid cold member");
    }

    #[test]
    fn cold_keeps_the_exact_owner_and_groups_siblings_by_their_first_segment() -> Result<()> {
        let members = json!(["A.Beta","A.B.Z","A.B","X.C","X.B"]);
        let rows = members.as_array().unwrap();
        assert_eq!(cold_groups("A.B", rows, 2)?,
            json!({"A":["A.Beta"],"A.B":["A.B","A.B.Z"],"X":["X.B","X.C"]}));
        assert_eq!(cold_groups("A.B", &[], 2)?, json!({}));
        Ok(())
    }

    #[test]
    fn cold_counts_one_per_member_and_does_not_expand_the_existing_limit() -> Result<()> {
        let members: Vec<_> = (0..251).map(|i| json!(format!("A.K{i:03}"))).collect();
        let full = cold_groups("A", &members[..250], 250)?;
        assert_eq!(full.as_object().unwrap().len(), 1);
        assert_eq!(full["A"].as_array().unwrap().len(), 250);
        assert_eq!(full, json!({"A":&members[..250]}));
        let split = cold_groups("A", &members, 250)?;
        assert_eq!(split, json!({"A":&members[1..],"A.K000":["A.K000"]}));
        Ok(())
    }

    impl Member for Value {
        // verus-boundary 992e5363afb70779e7ae78c487cbc49c329ce23f177366384740ef8ffdbcfbc2 Borrow a JSON string if present, without coercing other JSON values.
        fn label(&self) -> Option<&str> {
            self.as_str()
        }
    }

    // verus-boundary a88cefab0ea97d7cd14697eb406de1eca72de3210ac76433925b4a704ceb9915 Serialize the checked group map as JSON, boxing the original static error on failure.
    pub(crate) fn cold_groups(owner: &str, members: &[Value], capacity: u64) -> Result<Value> {
        Ok(json!(cold::<Native, Value>(owner, members, capacity)?))
    }

    impl Membership for Native {
        // verus-boundary 0d7f3102429383e13586d7dff2bf3ea466a439bd9e1dbd6917a52a1720e888bd Query the current target map by the original member string.
        fn targeted(rows: &BTreeMap<String, Target>, name: &String) -> bool {
            rows.contains_key(name)
        }

        // verus-boundary abba1373289ec48897c0e88bfef4b7d6246a3e511e2d366bf49ffd9050310a25 Insert the borrowed member and owner into the ordered map and return prior presence.
        fn assign<'a>(owners: &mut Owners<'a>, member: &'a String, name: &'a String) -> bool {
            owners.insert(member, name).is_some()
        }
    }

    #[cfg(test)]
    fn report_request() -> Value {
        let source = "a".repeat(40);
        json!({
            "kind":"report","source":source,"mathlib":"math","mathlib_version":"v",
            "workers":2,"capacity":32,
            "targets":{"A":{"key":"a1","compiler_input":"input-a"},"B":{"key":"b2","compiler_input":"input-b"}},
            "compiler_index":{
                "source":source,"schema":"lean-module-shards-v1","version":format!("lean-modules-{source}"),"mathlib":"math",
                "targets":{"A":{"key":"input-a","shard":"G"},"B":{"key":"old","compiler_input":"input-b","shard":"G"}},
                "shards":{"G":{"members":["B","A","Other"],"key":"base"},"H":{"members":["Other"],"key":""}}
            }
        })
    }

    #[test]
    fn report_accepts_only_the_exact_compiler_and_keeps_historical_key_fallback() -> Result<()> {
        let mut req = report_request();
        let bound = bind_report(req.clone())?;
        assert_eq!(bound["compiler_version"],req["compiler_index"]["version"]);
        assert_eq!(bound["lanes"],json!([["G"]]));
        assert_eq!(bound["shards"]["G"]["members"],json!(["A","B"]));
        assert_eq!(bound["shards"]["G"]["key"],"base-report");
        req["compiler_index"]["kind"] = json!("compiler");
        assert_eq!(bind_report(req.clone())?, bound);
        for (field, value) in [
            ("kind", json!("report")), ("schema", json!("legacy")),
            ("source", json!("b".repeat(40))), ("mathlib", json!("other")),
            ("version",json!(format!("lean-modules-{}-report","a".repeat(40)))),
        ] {
            let mut bad = req.clone();
            bad["compiler_index"][field] = value;
            assert_eq!(bind_report(bad).unwrap_err().to_string(),
                       "report requires the compiler publication for this checkout", "{field}");
        }
        req["compiler_keys"] = json!({"G":"base"});
        assert_eq!(bind_report(req).unwrap_err().to_string(),
                   "report requires the compiler publication for this checkout");
        Ok(())
    }

    #[test]
    fn report_rejects_duplicate_selected_members_before_missing_targets() {
        let mut req = report_request();
        req["compiler_index"]["targets"] = json!({});
        let error = |v: &Value| bind_report(v.clone()).unwrap_err().to_string();
        for names in [json!(["A","A"]),json!(["A","B","B"])] {
            req["compiler_index"]["shards"]["G"]["members"] = names;
            assert_eq!(error(&req),"ambiguous compiler shard membership");
        }
        req["compiler_index"]["shards"]["G"]["members"] = json!(["A","B"]);
        req["compiler_index"]["shards"]["H"]["members"] = json!(["A"]);
        assert_eq!(error(&req),"ambiguous compiler shard membership");
        req["compiler_index"]["shards"] = json!({});
        assert_eq!(error(&req),"missing compiler target");
    }

    #[test]
    fn report_checks_owner_then_input_and_only_then_the_saved_layout_and_keys() {
        let mut req = report_request();
        let error = |v: &Value| bind_report(v.clone()).unwrap_err().to_string();
        req["groups"] = json!({"G":["B","A"]});
        req["compiler_index"]["shards"]["G"]["key"] = json!("");
        req["compiler_index"]["shards"]["G"]["members"] = json!(["B"]);
        req["targets"]["A"]["compiler_input"] = Value::Null;
        assert_eq!(error(&req),"missing compiler shard member");
        req["compiler_index"]["shards"]["G"]["members"] = json!(["B","A"]);
        assert_eq!(error(&req),"missing compiler input");
        req["targets"]["A"]["compiler_input"] = json!("");
        assert_eq!(error(&req),"compiler publication differs from report target A");
        req["targets"]["A"]["compiler_input"] = json!("input-a");
        req["compiler_index"]["targets"]["B"]["shard"] = json!("H");
        assert_eq!(error(&req),"compiler publication differs from report target B");
        req["compiler_index"]["targets"]["B"]["shard"] = json!("G");
        assert_eq!(error(&req),"saved report layout differs from compiler groups");
        req["groups"] = json!({"G":["A","B"]});
        assert_eq!(error(&req),"missing compiler shard key");
    }

    impl Reports for Native {
        // verus-boundary dd5c60dc08f0c28a185d38f8656ca470c59ca0dd228ec1bb5bfc1aa9a956cbc1 Look up the published target by name without coercing absent rows.
        fn published<'a>(rows: &'a BTreeMap<String, CompilerTarget>, name: &String) -> Option<&'a CompilerTarget> {
            rows.get(name)
        }

        // verus-boundary 6694aceae227d724bafb4ed9b7c99c533f6d219c55ce486a4d0fae08694312f2 Copy the optional borrowed group name from the ordered membership map.
        fn owner<'a>(rows: &Owners<'a>, name: &String) -> Option<&'a String> {
            rows.get(name).copied()
        }

        // verus-boundary 8b4065fc0a8f51bc57a4855b6c75a80c92b2ea783efb253713b8c37df5009a76 Format the original target-specific mismatch diagnostic with its exact name.
        fn mismatch(name: &String) -> Self::Fault {
            format!("compiler publication differs from report target {name}").into()
        }

        // verus-boundary f8c575992bcc063a4c899fcd74b3d2b22df1e5561362ad36f7d4e4413dd0c4a8 Compare native ordered maps including the saved member vector order.
        fn same(saved: &Groups, groups: &Groups) -> bool {
            saved == groups
        }

        // verus-boundary a1f3650420c8f68bfbd840ed2a301648c8eec702fdcd13bcb7d16f0ff29f5b5e Borrow the corresponding shard key using a native ordered map lookup.
        fn asset<'a>(index: &'a CompilerIndex, name: &String) -> Option<&'a String> {
            index.shards.get(name).map(|row| &row.key)
        }

        // verus-boundary 40c613f27e44175caf60e8832309c30fa8a6a1176a67e850a28c878c47e0a89f Copy the group and key into the compiler key map.
        fn bind(keys: &mut BTreeMap<String, String>, name: &String, key: &String) {
            keys.insert(name.clone(), key.clone());
        }

        // verus-boundary d404b1c039b5f130f5d97cc38c94aa2a0c3ca4908abdc5bfb4dfbc681851f49b Set the original compiler_version JSON field from the supplied version string.
        fn tag(mut value: Value, version: String) -> Value {
            value["compiler_version"] = Value::String(version);
            value
        }
    }

    #[test]
    fn report_distinguishes_empty_compiler_input_from_absent_and_ignores_unselected_rows() -> Result<()> {
        let mut req = report_request();
        req["compiler_index"]["targets"]["A"]["compiler_input"] = json!("");
        assert_eq!(bind_report(req.clone()).unwrap_err().to_string(),
                   "compiler publication differs from report target A");
        req["compiler_index"]["targets"]["A"]["compiler_input"] = Value::Null;
        req["targets"].as_object_mut().unwrap().remove("B");
        req["compiler_index"]["shards"]["H"]["members"] = json!(["B","B","Other"]);
        req["groups"] = json!({"G":["A"]});
        let out = bind_report(req)?;
        assert_eq!(out["shards"]["G"]["members"],json!(["A"]));
        assert!(out["shards"].get("H").is_none());
        Ok(())
    }

    #[test]
    fn report_forwards_the_saved_layout_and_runs_planner_after_all_key_checks() -> Result<()> {
        let mut req = report_request();
        req["compiler_index"]["shards"]["G"]["members"] = json!(["A"]);
        req["compiler_index"]["shards"]["H"]["members"] = json!(["B"]);
        req["compiler_index"]["targets"]["B"]["shard"] = json!("H");
        req["groups"] = json!({"G":["A"],"H":["B"]});
        req["confirmed"] = json!(["G"]);
        req["workers"] = json!(0);
        assert_eq!(bind_report(req.clone()).unwrap_err().to_string(),"missing compiler shard key");
        req["compiler_index"]["shards"]["H"]["key"] = json!("second");
        assert_eq!(bind_report(req.clone()).unwrap_err().to_string(),"invalid planning limits");
        req["workers"] = json!(4);
        let out = bind_report(req)?;
        assert_eq!(out["lanes"],json!([["H"]]));
        assert_eq!(out["shards"]["G"]["asset"],"base-report");
        assert_eq!(out["shards"]["H"]["asset"],"second-report");
        Ok(())
    }

    #[test]
    fn report_decodes_before_validation_and_checks_each_target_in_key_order() {
        let mut req = report_request();
        req["kind"] = json!("compiler");
        req["compiler_index"]["targets"]["B"]["key"] = Value::Null;
        assert!(bind_report(req).unwrap_err().is::<serde_json::Error>());
        let mut req = report_request();
        req["compiler_index"]["targets"].as_object_mut().unwrap().remove("B");
        req["targets"]["A"]["compiler_input"] = json!("mismatch");
        assert_eq!(bind_report(req.clone()).unwrap_err().to_string(),
                   "compiler publication differs from report target A");
        req["targets"]["A"]["compiler_input"] = json!("input-a");
        assert_eq!(bind_report(req).unwrap_err().to_string(),"missing compiler target");
    }

    // verus-boundary faddc074063afc103a479959ebefaac7975f37f3d94942d7e925f877de1ab8d4 Deserialize the original report request and forward it to the verified report planner.
    pub(crate) fn bind_report(request: Value) -> Result<Value> {
        report_plan::<Native>(serde_json::from_value(request)?)
    }

    struct CommandFile<'a>(&'a OsStr);

    impl ShardCommand<Native> for CommandFile<'_> {
        // verus-boundary da4d28c9b3913d54451904084af1200774372e23654fe934f59552c035bba6cb Read the named OS path once and box a native filesystem error.
        fn read(&mut self) -> Result<Vec<u8>> {
            Ok(fs::read(self.0)?)
        }

        // verus-boundary e6bd92d1a5e9ebfe6f38925046aa1c94d2a6f043be4cba52cb3b4be0b44dfc81 Decode the supplied bytes directly as a serde_json planning request.
        fn decode(bytes: &[u8]) -> Result<Request> {
            Ok(serde_json::from_slice(bytes)?)
        }

        // verus-boundary 446ab10cfa4b49d7263e94695f5564bf0aead6568b0b6dedf1fbbc4de1c8023e Decode the supplied bytes directly as a serde_json report request.
        fn report(bytes: &[u8]) -> Result<ReportRequest> {
            Ok(serde_json::from_slice(bytes)?)
        }

        // verus-boundary f6a318252045ea93498d3344c0dae2a6f562a441fb27d557828c795f6a7bc221 Print the supplied JSON value to standard output with its original trailing newline.
        fn print(&mut self, value: Value) {
            println!("{value}");
        }

        // verus-boundary 8d15512c18cfde7f4272e360ca55983e45f0ad5fa8bb30a0e809d94e68f488d6 Write the selected diagnostic and newline to the standard error stream.
        fn warn(&mut self, error: Box<dyn Error>) {
            eprintln!("{error}");
        }
    }

    // verus-boundary 8d41868a45906639b1a325cf6b93f3f159ea0a7b96266ed667f9bda369582853 Wrap the borrowed OS path and convert the checked command's exact status into ExitCode.
    pub fn run(file: &OsStr, bind_report: bool) -> ExitCode {
        ExitCode::from(plan_command::<Native, _>(&mut CommandFile(file), bind_report))
    }

    #[cfg(test)]
    #[derive(Default)]
    struct Captured {
        input: Option<Result<Vec<u8>>>,
        stdout: Vec<String>,
        stderr: Vec<String>,
    }

    #[cfg(test)]
    impl ShardCommand<Native> for Captured {
        fn read(&mut self) -> Result<Vec<u8>> {
            self.input.take().expect("read once")
        }
        fn decode(bytes: &[u8]) -> Result<Request> {
            CommandFile::decode(bytes)
        }
        fn report(bytes: &[u8]) -> Result<ReportRequest> {
            CommandFile::report(bytes)
        }
        fn print(&mut self, value: Value) {
            self.stdout.push(format!("{value}\n"));
        }
        fn warn(&mut self, error: Box<dyn Error>) {
            self.stderr.push(format!("{error}\n"));
        }
    }

    #[cfg(test)]
    fn command(input: Result<Vec<u8>>, bind: bool) -> (u8, Vec<String>, Vec<String>) {
        let mut io = Captured { input: Some(input), ..Captured::default() };
        let code = plan_command::<Native, _>(&mut io, bind);
        assert!(io.input.is_none());
        (code, io.stdout, io.stderr)
    }

    #[test]
    fn command_preserves_read_and_json_diagnostics_for_either_route() {
        for bind in [false, true] {
            assert_eq!(command(Err("file unavailable".into()), bind),
                       (1, vec![], vec!["file unavailable\n".to_owned()]));
            assert_eq!(command(Ok(vec![b'{']), bind),
                       (1, vec![], vec!["EOF while parsing an object at line 1 column 1\n".to_owned()]));
        }
    }

    #[test]
    fn command_uses_only_the_selected_planner_and_its_stdout() -> Result<()> {
        let empty = json!({"kind":"compiler","capacity":1,"workers":1,
            "mathlib":"m","mathlib_version":"m","targets":{}});
        assert_eq!(command(Ok(serde_json::to_vec(&empty)?), false),
                   (0, vec!["{\"lanes\":[],\"shards\":{},\"sizes\":{}}\n".to_owned()], vec![]));
        let req = report_request();
        let data = serde_json::to_vec(&req)?;
        assert_eq!(command(Ok(data.clone()), false),
                   (1, vec![], vec!["missing compiler groups\n".to_owned()]));
        let (code, stdout, stderr) = command(Ok(data), true);
        assert_eq!(code, 0);
        assert!(stderr.is_empty());
        assert_eq!(stdout.len(), 1);
        assert!(stdout[0].ends_with('\n'));
        let value: Value = serde_json::from_str(&stdout[0])?;
        assert_eq!(value["compiler_version"], req["compiler_index"]["version"]);
        assert_eq!(value["shards"]["G"]["key"], "base-report");
        Ok(())
    }

    #[test]
    fn command_reports_the_first_planner_failure_once_without_stdout() -> Result<()> {
        let mut req = report_request();
        req["compiler_index"]["kind"] = json!("report");
        req["capacity"] = json!(0);
        let data = serde_json::to_vec(&req)?;
        assert_eq!(command(Ok(data.clone()), false),
                   (1, vec![], vec!["invalid planning limits\n".to_owned()]));
        assert_eq!(command(Ok(data), true),
                   (1, vec![], vec!["report requires the compiler publication for this checkout\n".to_owned()]));
        Ok(())
    }
}
