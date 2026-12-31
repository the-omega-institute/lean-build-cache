//! Select runnable batches from the controller's current receipt snapshot.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (units > 0 && shards > 0 && slots > 0 && limit > 0 && limit <= 256)
))]
fn valid_limits(units: usize, shards: usize, slots: usize, limit: usize) -> bool {
    units > 0 && shards > 0 && slots > 0 && (1 <= limit && limit <= 256)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (next > 0 && used + next <= cap && !parallel)
))]
fn can_extend(used: usize, next: usize, cap: usize, parallel: bool) -> bool {
    next > 0 && used <= cap && next <= cap - used && !parallel
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count <= cap,
    count <= desired || desired < 3 || desired < (cap as int + 1) / 2,
    cap > 0 ==> count > 0,
    desired >= cap ==> count == cap,
    cap >= 3 ==> count >= 3,
    count * 2 >= cap
))]
fn batch_target(cap: usize, desired: usize) -> usize {
    let half = cap / 2 + cap % 2;
    let minimum = if half > 3 { half } else { 3 };
    let target = if minimum > desired { minimum } else { desired };
    if target < cap { target } else { cap }
}

pub mod runtime {
    use super::*;
    #[cfg(not(verus_keep_ghost))]
    use serde::Deserialize;
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    #[cfg(not(verus_keep_ghost))]
    use std::{cmp::Reverse, error::Error, ffi::OsStr, fs, process::ExitCode};
    #[cfg(verus_keep_ghost)]
    use vstd::{
        assert_sets_equal_internal, map::assert_maps_equal_internal, std_specs::iter::IteratorSpec,
    };

    type Keys = BTreeSet<String>;
    type Units = BTreeMap<String, Unit>;
    type Lanes = BTreeMap<usize, Keys>;

    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
    struct Unit {
        rank: u64,
        deps: Keys,
    }

    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize, PartialEq))]
    #[cfg_attr(not(verus_keep_ghost), serde(rename_all = "lowercase"))]
    enum Mode {
        Dispatch,
        Omega,
    }

    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
    #[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
    struct Request {
        units: Units,
        waiting: Vec<String>,
        received: Keys,
        lanes: Lanes,
        mode: Mode,
        unit_size: usize,
        shard_size: usize,
        slots: Option<usize>,
        limit: usize,
    }

    struct Graph {
        units: Units,
        successors: Successors,
        cap: usize,
    }

    type Successors = BTreeMap<String, Vec<String>>;

    #[cfg(verus_keep_ghost)]
    verus! {
    type Name = Seq<char>;
    spec fn children(m: Map<Name,Seq<Name>>, p: Name) -> Seq<Name> {
        if m.contains_key(p) { m[p] } else { Seq::empty() }
    }

    spec fn known_key(units:&Units, name:Name) -> bool {
        exists|k:String| #[trigger] units@.contains_key(k) && k@ == name
    }

    spec fn members(keys:Seq<&String>) -> Set<Name>
        decreases keys.len()
    {
        if keys.len() == 0 { Set::empty() }
        else { members(keys.drop_first()).insert(keys[0]@) }
    }

    spec fn distinct(keys:Seq<&String>) -> bool
        decreases keys.len()
    {
        keys.len() == 0 || (!members(keys.drop_first()).contains(keys[0]@) && distinct(keys.drop_first()))
    }

    spec fn add(m:Map<Name,Seq<Name>>, deps:Set<Name>, child:Name) -> Map<Name,Seq<Name>> {
        Map::new(deps.union(m.dom()),
             |k:Name| if deps.contains(k) { children(m,k).push(child) } else { m[k] })
    }

    spec fn invert(rows:Seq<(&String,&Unit)>, m:Map<Name,Seq<Name>>) -> Map<Name,Seq<Name>>
        decreases rows.len()
    {
        if rows.len() == 0 { m } else {
            invert(rows.drop_first(), add(m,rows[0].1.deps.deep_view(),rows[0].0@))
        }
    }
    }

    // The verifier sees the same selection loops as Cargo. Observe only
    // std collections, arithmetic primitives, sorting, and JSON at this boundary.
    #[cfg(verus_keep_ghost)]
    verus! {
    trait Snapshot: Sized {
        type Error;
        spec fn diagnostic(message:Seq<char>) -> Self::Error;
        spec fn payload(&self) -> Group;

        spec fn lane_rows<'a>(rows:Map<usize,Keys>) -> LaneRows<'a>;
        spec fn rows(rows:&Units) -> Seq<(&String,&Unit)>;
        fn collect_keys(keys: Vec<String>) -> (r: Keys)
            ensures r.deep_view() == keys.deep_view().to_set(), r.len() == r.deep_view().len();
        fn disjoint(left: &Keys, right: &Keys) -> (r: bool)
            ensures r == left.deep_view().disjoint(right.deep_view());
        fn known(units: &Units, key: &String) -> (r: bool)
            ensures r == known_key(units, key@);
        fn append(rows: &mut Successors, parent: &String, child: &String) -> (r: ())
            ensures final(rows).deep_view() == old(rows).deep_view().insert(parent@, children(old(rows).deep_view(),parent@).push(child@));
        fn keys(keys: &Keys) -> (r: std::collections::btree_set::Iter<'_,String>)
            ensures members(r.remaining()) == keys.deep_view(), r.remaining().len() == keys.len(), distinct(r.remaining());
        fn entries(rows: &Units) -> (r: std::collections::btree_map::Iter<'_,String,Unit>)
            ensures r.remaining() == Self::rows(rows), r.remaining().unref().to_set() == rows@.kv_pairs();
        fn deps<'a>(units: &'a Units, key: &String) -> (r: &'a Keys)
            requires known_key(units,key@), ensures r.deep_view() == parents(units,key@);
        fn subset(left: &Keys, right: &Keys) -> (r: bool)
            ensures r == left.deep_view().subset_of(right.deep_view());
        fn order(units:&Units, keys:&mut Vec<&String>) -> (r: ())
            requires forall|i:int| 0 <= i < old(keys).len() ==> known_key(units, (#[trigger] old(keys)@[i])@),
            ensures final(keys).len() == old(keys).len(), roots(final(keys)@) == roots(old(keys)@),
                ordered(units,final(keys)@);
        fn copy_keys(keys:&Keys) -> (r: Keys)
            ensures r.deep_view() == keys.deep_view(), r.len() == keys.len();
        fn insert(keys:&mut Keys,key:&String) -> (r: ())
            ensures final(keys).deep_view() == old(keys).deep_view().insert(key@);
        fn contains(keys:&Keys,key:&String) -> (r: bool)
            ensures r == keys.deep_view().contains(key@);
        fn children<'a>(rows:&'a Successors,key:&String) -> (r: &'a [String])
            ensures r.deep_view() == children(rows.deep_view(),key@);
        fn ceil(total:usize,n:usize) -> (r: usize)
            requires n > 0, ensures r == (total as int + n - 1) / (n as int), (total > 0 ==> r > 0);
        fn remove(keys:&mut Keys,key:&String) -> (r: ())
            ensures final(keys).deep_view() == old(keys).deep_view().remove(key@), final(keys).len() == final(keys).deep_view().len();
        fn credit(keys:&mut Keys,batch:&[String]) -> (r: ())
            ensures final(keys).deep_view() == old(keys).deep_view().union(batch.deep_view().to_set());
        fn extend(prefix:&mut Vec<String>,batch:Vec<String>) -> (r: ())
            ensures final(prefix).deep_view() == old(prefix).deep_view() + batch.deep_view();
        fn unique(prefix:&[String]) -> (r: Keys)
            ensures r.deep_view() == prefix.deep_view().to_set();
        fn second<'a>(left:&'a Keys,right:&'a Keys) -> (r: Option<&'a String>)
            ensures (r is Some) == (left.deep_view().intersect(right.deep_view()).len() >= 2);
        fn lanes(rows:&Lanes) -> (r: std::collections::btree_map::Iter<'_,usize,Keys>)
            ensures r.remaining() == Self::lane_rows(rows@), r.remaining().len() == rows.len(),
                lane_order(rows@,r.remaining()), r.remaining().unref().to_set() == rows@.kv_pairs();
        fn remove_lane(lanes:&mut Lanes,id:usize) -> (r: ())
            ensures final(lanes)@ == old(lanes)@.remove(id);
        fn unit_group(group: Vec<String>) -> (r: Self)
            ensures r.payload()==Group::Units(group.deep_view());
        fn lane_group(ids:Vec<usize>) -> (r: Self)
            ensures r.payload()==Group::Shards(ids@);
        fn error(message:&'static str) -> (r: Self::Error)
            ensures r == Self::diagnostic(message@);
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Snapshot: Sized {
        type Error;
        fn collect_keys(keys: Vec<String>) -> Keys;
        fn disjoint(left: &Keys, right: &Keys) -> bool;
        fn known(units: &Units, key: &String) -> bool;
        fn append(rows: &mut Successors, parent: &String, child: &String) -> ();
        fn keys(keys: &Keys) -> std::collections::btree_set::Iter<'_, String>;
        fn entries(rows: &Units) -> std::collections::btree_map::Iter<'_, String, Unit>;
        fn deps<'a>(units: &'a Units, key: &String) -> &'a Keys;
        fn subset(left: &Keys, right: &Keys) -> bool;
        fn order(units: &Units, keys: &mut Vec<&String>) -> ();
        fn copy_keys(keys: &Keys) -> Keys;
        fn insert(keys: &mut Keys, key: &String) -> ();
        fn contains(keys: &Keys, key: &String) -> bool;
        fn children<'a>(rows: &'a Successors, key: &String) -> &'a [String];
        fn ceil(total: usize, n: usize) -> usize;
        fn remove(keys: &mut Keys, key: &String) -> ();
        fn credit(keys: &mut Keys, batch: &[String]) -> ();
        fn extend(prefix: &mut Vec<String>, batch: Vec<String>) -> ();
        fn unique(prefix: &[String]) -> Keys;
        fn second<'a>(left: &'a Keys, right: &'a Keys) -> Option<&'a String>;
        fn lanes(rows: &Lanes) -> std::collections::btree_map::Iter<'_, usize, Keys>;
        fn remove_lane(lanes: &mut Lanes, id: usize) -> ();
        fn unit_group(group: Vec<String>) -> Self;
        fn lane_group(ids: Vec<usize>) -> Self;
        fn error(message: &'static str) -> Self::Error;
    }

    #[cfg(not(verus_keep_ghost))]
    impl Snapshot for Value {
        type Error = Box<dyn Error>;
        // verus-boundary c4d8dfb75f14e95b3b20ed1b314dc99e2e4d7cbc3b82218ac4b8aaa78dd77107 Assume std collection of String keys retains distinct content and reports its cardinality.
        fn collect_keys(keys: Vec<String>) -> Keys {
            keys.into_iter().collect()
        }
        // verus-boundary 8315f489a549e17735ffa7ffb6e191c22dfa0b9cf719e4f73ec8a0fe9beb1345 Observe std BTreeSet disjointness by String content.
        fn disjoint(left: &Keys, right: &Keys) -> bool {
            left.is_disjoint(right)
        }
        // verus-boundary 97217215a9c6843a12024de622e787cce561499b799ac44d28496dc94f43ec01 Observe std BTreeMap membership by String content.
        fn known(units: &Units, key: &String) -> bool {
            units.contains_key(key)
        }
        // verus-boundary 9e6c2e53213bf247e77e182ab059a934c05b78c4b30348fce6422f8602357e3f Assume std entry/or_default appends one child to the specified key and preserves other rows.
        fn append(rows: &mut Successors, parent: &String, child: &String) -> () {
            rows.entry(parent.clone()).or_default().push(child.clone());
        }
        // verus-boundary 8f08516a3bef9f6a02d772abd90bc60b83870586628b81e4e3e80cec820fb42b Observe the unique String keys yielded by std BTreeSet iteration.
        fn keys(keys: &Keys) -> std::collections::btree_set::Iter<'_, String> {
            keys.iter()
        }
        // verus-boundary e00d42b87098d9176227d61231284238ebfd4e6f41231261407f7dc5d02882a9 Observe std BTreeMap entries in String order with their original borrowed rows.
        fn entries(rows: &Units) -> std::collections::btree_map::Iter<'_, String, Unit> {
            rows.iter()
        }
        // verus-boundary 2a2ebbb1b97f8c5bc456f4524649e2942f879a76737a82f715c60f866349d493 Borrow the std map dependency set under the proved existing String key.
        fn deps<'a>(units: &'a Units, key: &String) -> &'a Keys {
            &units[key].deps
        }
        // verus-boundary 33232796d17d1ec6792b19eb8ce7a6175b297b23e8df00f03ca5b9940ecc2f97 Observe std BTreeSet subset inclusion by String content.
        fn subset(left: &Keys, right: &Keys) -> bool {
            left.is_subset(right)
        }
        // verus-boundary c1ef27567f11682e136d5cc734f1a7cb0bc42a28e8ebee94b4e157e96d0cb4ec Assume std sort_unstable_by_key preserves entries and orders by (Reverse(rank), String).
        fn order(units: &Units, keys: &mut Vec<&String>) -> () {
            keys.sort_unstable_by_key(|k| (Reverse(units[*k].rank), *k));
        }
        // verus-boundary 305f887d3b51053c3df0196bf1d264e8e43bad62e9da2c0a5708474d87ca822c Clone a std BTreeSet preserving its String keys.
        fn copy_keys(keys: &Keys) -> Keys {
            keys.clone()
        }
        // verus-boundary eaa6b4523094e7edc4f855ab84b6c66b239833eec31a8cd9770e7ad614953843 Assume std BTreeSet insertion adds exactly one String value to the set.
        fn insert(keys: &mut Keys, key: &String) -> () {
            keys.insert(key.clone());
        }
        // verus-boundary 1885fadffecb21caacb8b2bd9ce8790d38eebd2dc9bf678cb66607fad37d1cff Observe std BTreeSet membership by String content.
        fn contains(keys: &Keys, key: &String) -> bool {
            keys.contains(key)
        }
        // verus-boundary 5cd3ab533f2f62d4e6344803bde7a5bdd378ffa4dabd94e119583966ee0a21a0 Observe a std map row as a slice or the empty slice for a missing key.
        fn children<'a>(rows: &'a Successors, key: &String) -> &'a [String] {
            rows.get(key).map(Vec::as_slice).unwrap_or_default()
        }
        // verus-boundary d78a766bd5f36f3c2c0f274615da6f5e8778e69df5a658903607fcf218c23d17 Use usize::div_ceil with a positive divisor checked by the caller.
        fn ceil(total: usize, n: usize) -> usize {
            total.div_ceil(n)
        }
        // verus-boundary e9da31e6acea7caab3951099838bf251cca7ebd5337a01bfdc62a55048bbfa0a Assume std BTreeSet removal subtracts that String key and preserves all others.
        fn remove(keys: &mut Keys, key: &String) -> () {
            keys.remove(key);
        }
        // verus-boundary f9184e23dc39a85c0623bf818c67123b866462717e738c72dd50bc787dffde7a Assume std BTreeSet extension computes the union of String keys.
        fn credit(keys: &mut Keys, batch: &[String]) -> () {
            keys.extend(batch.iter().cloned());
        }
        // verus-boundary 92a7e6d979f3e4d8ed394475bed4e1f6b75e02019432ddc6869bd1df3d570927 Assume std Vec extension appends every supplied String in order.
        fn extend(prefix: &mut Vec<String>, batch: Vec<String>) -> () {
            prefix.extend(batch);
        }
        // verus-boundary a4fa67d4ec7dfe016b8f2ab38b01e4647eb29aa74f526279c07f42439644ead2 Observe the std set collected from the sequence by String content.
        fn unique(prefix: &[String]) -> Keys {
            prefix.iter().cloned().collect()
        }
        // verus-boundary ec4b2963d2f7370b1e51329863d538f9b8dbf81463d46a10a382d22fbb1d1f9c Observe the second item of std BTreeSet intersection, if present.
        fn second<'a>(left: &'a Keys, right: &'a Keys) -> Option<&'a String> {
            left.intersection(right).nth(1)
        }
        // verus-boundary d4c43fd7d17cb16ddfa079490aff9399396418c2140471de19c727f6be2a69ca Observe std BTreeMap iteration in increasing numeric lane order.
        fn lanes(rows: &Lanes) -> std::collections::btree_map::Iter<'_, usize, Keys> {
            rows.iter()
        }
        // verus-boundary 79dbaa3d4830ef7cafce9716c87aa00f052aa8043ccd5ec5f2a1d4c7734f0ed1 Assume std BTreeMap removal subtracts the given numeric key only.
        fn remove_lane(lanes: &mut Lanes, id: usize) -> () {
            lanes.remove(&id);
        }
        // verus-boundary fd6b915393aed5ce192db7c58fd36930148fc44b7d03da8fae9ad89dab443159 Serialize the verified ordered String group to the original serde_json units tuple.
        fn unit_group(group: Vec<String>) -> Self {
            json!(["units", group])
        }
        // verus-boundary cb2c359bcbb18d70d15f1fef97301027d06beec46271384d7b54d7fbd99785eb Serialize the verified numeric IDs to the original serde_json shards tuple.
        fn lane_group(ids: Vec<usize>) -> Self {
            json!(["shards", ids])
        }
        // verus-boundary 1bc6a257f94b6d766ac17cc6dfd00d3adf49749a30cbdf56ac6dc73fdf1499e5 Box the original static error text as a std error.
        fn error(message: &'static str) -> Self::Error {
            message.into()
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
        ok == (forall |k:Name| #[trigger] waiting.deep_view().contains(k) ==> known_key(units,k)),
    ))]
    fn all_known<T: Snapshot>(units: &Units, waiting: &Keys) -> bool {
        let mut it = T::keys(waiting);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                members(it.remaining()).subset_of(waiting.deep_view()),
                forall |k:Name| #[trigger] waiting.deep_view().contains(k) ==>
                    known_key(units,k) || members(it.remaining()).contains(k),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
            let Some(key) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! { assert(members(before@) == Set::<Name>::empty()); }
                return true;
            };
            #[cfg(verus_keep_ghost)]
            proof! { assert(members(before@) == members(it.remaining()).insert(key@)); }
            if !T::known(units, key) {
                #[cfg(verus_keep_ghost)]
                proof! { assert(waiting.deep_view().contains(key@)); }
                return false;
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn admitted(req: &Request) -> Result<(Set<Name>,usize,bool), &'static str> {
        let slots = match req.slots { Some(n) => n, None => usize::MAX };
        let keys = req.waiting.deep_view().to_set();
        let omega = req.mode is Omega;
        if req.unit_size == 0 || req.shard_size == 0 || slots == 0 || req.limit == 0 || req.limit > 256 {
            Err("invalid compiler batch limits")
        } else if keys.len() != req.waiting.len() || !keys.disjoint(req.received.deep_view()) ||
            !(forall|k:Name| #[trigger] keys.contains(k) ==> known_key(&req.units,k)) {
            Err("invalid pending compiler units")
        } else if omega && (slots != 1 || req.lanes.len() != 0) {
            Err("expected one serial Omega worker")
        } else { Ok((keys,slots,omega)) }
    }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
        match out {
            Err(e) => admitted(&req) == Err::<(Set<Name>,usize,bool),&str>(e),
            Ok((graph,waiting,received,lanes,slots,omega)) =>
                admitted(&req) == Ok((waiting.deep_view(),slots,omega))
                && graph.units == req.units && graph.cap == req.unit_size && graph.cap > 0
                && graph.successors.deep_view() == invert(T::rows(&req.units),Map::empty())
                && received == req.received && lanes == req.lanes && slots > 0
                && req.shard_size > 0 && 0 < req.limit <= 256
                && waiting.len() == waiting.deep_view().len() && waiting.deep_view().disjoint(received.deep_view())
                && (forall |k:Name| #[trigger] waiting.deep_view().contains(k) ==> known_key(&graph.units,k))
                && (omega ==> slots == 1 && lanes.len() == 0),
        },
    ))]
    fn admit<T: Snapshot>(
        req: Request,
    ) -> Result<(Graph, Keys, Keys, Lanes, usize, bool), &'static str> {
        let slots = match req.slots {
            Some(n) => n,
            None => usize::MAX,
        };
        if !valid_limits(req.unit_size, req.shard_size, slots, req.limit) {
            return Err("invalid compiler batch limits");
        }
        let count = req.waiting.len();
        let waiting = T::collect_keys(req.waiting);
        if waiting.len() != count
            || !T::disjoint(&waiting, &req.received)
            || !all_known::<T>(&req.units, &waiting)
        {
            return Err("invalid pending compiler units");
        }
        let omega = matches!(req.mode, Mode::Omega);
        if omega && (slots != 1 || !req.lanes.is_empty()) {
            return Err("expected one serial Omega worker");
        }
        let graph = Graph::new::<T>(req.units, req.unit_size);
        Ok((graph, waiting, req.received, req.lanes, slots, omega))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn unit(units:&Units,name:Name) -> Unit {
        let key = choose|k:String| #[trigger] units@.contains_key(k) && k@ == name;
        units@[key]
    }

    spec fn parents(units:&Units,name:Name) -> Set<Name> { unit(units,name).deps.deep_view() }

    spec fn known(units:&Units, waiting:Set<Name>) -> bool {
        forall|k:Name| #[trigger] waiting.contains(k) ==> known_key(units,k)
    }

    spec fn roots(keys:Seq<&String>) -> Set<Name> {
        keys.map_values(|k:&String| k@).to_set()
    }

    spec fn eligible(units:&Units, keys:Set<Name>, receipts:Set<Name>) -> Set<Name> {
        keys.filter(|k:Name| parents(units,k).subset_of(receipts))
    }

    spec fn first_or_equal(units:&Units,left:Name,right:Name) -> bool {
        let a=unit(units,left).rank;
        let b=unit(units,right).rank;
        a>b || (a==b && (
            (left.len() <= right.len() && left == right.take(left.len() as int)) ||
            exists|i:int| 0 <= i < left.len() && i < right.len() && left.take(i)==right.take(i)
                && (#[trigger] left[i] as int) < (right[i] as int)))
    }

    spec fn ordered(units:&Units,keys:Seq<&String>) -> bool {
        forall|i:int,j:int| 0 <= i < j < keys.len() ==> {
            let left = (#[trigger] keys[i])@;
            let right = (#[trigger] keys[j])@;
            first_or_equal(units,left,right)
        }
    }

    proof fn first_root(units:&Units, keys:Seq<&String>)
        requires keys.len()>0, ordered(units,keys),
        ensures forall|k:Name| #[trigger] roots(keys).contains(k) ==> first_or_equal(units,keys[0]@,k),
    {
        assert forall|k:Name| #[trigger] roots(keys).contains(k) implies first_or_equal(units,keys[0]@,k) by {
            let names=keys.map_values(|k:&String| k@);
            let i=choose |i:int| 0<=i<keys.len() && #[trigger] names[i]==k;
            assert(keys[i]@==k);
            if i==0 { assert(k.take(k.len() as int)==k); }
        }
    }

    spec fn runnable(units:&Units,waiting:Set<Name>,received:Set<Name>,selected:Seq<Name>) -> bool {
        forall|i:int| 0 <= i < selected.len() ==> {
            let k = #[trigger] selected[i];
            waiting.contains(k) && parents(units,k).subset_of(received.union(selected.take(i).to_set()))
        }
    }

    proof fn append_ready(units:&Units,waiting:Set<Name>,received:Set<Name>,selected:Seq<Name>,k:Name)
        requires runnable(units,waiting,received,selected),
            waiting.contains(k), parents(units,k).subset_of(received.union(selected.to_set())),
        ensures runnable(units,waiting,received,selected.push(k)),
            received.union(selected.to_set()).insert(k) == received.union(selected.push(k).to_set()),
    {
        assert forall|i:int| 0 <= i < selected.push(k).len() implies {
            let name = #[trigger] selected.push(k)[i];
            waiting.contains(name) && parents(units,name).subset_of(received.union(selected.push(k).take(i).to_set()))
        } by {
            if i == selected.len() { assert(selected.push(k).take(i) == selected); }
            else { assert(selected.push(k).take(i) == selected.take(i)); }
        }
        selected.lemma_push_to_set_commute(k);
        vstd::assert_sets_equal!(received.union(selected.to_set()).insert(k),received.union(selected.push(k).to_set()));
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ready =>
        requires known(units,waiting.deep_view()),
        ensures roots(ready@) == eligible(units,waiting.deep_view(),receipts.deep_view()),
            ready.len() <= waiting.len(), ordered(units,ready@),
            ready.len() == 0 <==> eligible(units,waiting.deep_view(),receipts.deep_view()).is_empty(),
    ))]
    fn ready_roots<'a, T: Snapshot>(
        units: &Units,
        waiting: &'a Keys,
        receipts: &Keys,
    ) -> Vec<&'a String> {
        let mut ready = Vec::new();
        let mut it = T::keys(waiting);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant known(units,waiting.deep_view()),
                members(it.remaining()).subset_of(waiting.deep_view()),
                ready.len() + it.remaining().len() <= waiting.len(),
                roots(ready@).union(eligible(units,members(it.remaining()),receipts.deep_view())) ==
                    eligible(units,waiting.deep_view(),receipts.deep_view()),
            ensures roots(ready@) == eligible(units,waiting.deep_view(),receipts.deep_view()),
                ready.len() <= waiting.len(),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Seq<&String>, Seq<&String>)> =
                verus_exec_expr!(Ghost((it.remaining(),ready@)));
            let Some(key) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! { vstd::assert_sets_equal!(roots(ready@),eligible(units,waiting.deep_view(),receipts.deep_view())); }
                break;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(members(before@.0) == members(it.remaining()).insert(key@));
                assert(waiting.deep_view().contains(key@));
            }
            if T::subset(T::deps(units, key), receipts) {
                ready.push(key);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let ns = before@.1.map_values(|k:&String| k@);
                    assert(ready@.map_values(|k:&String| k@) == ns.push(key@));
                    ns.lemma_push_to_set_commute(key@);
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(roots(ready@).union(eligible(units,members(it.remaining()),receipts.deep_view())),
                    roots(before@.1).union(eligible(units,members(before@.0),receipts.deep_view())));
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let names = ready@.map_values(|k:&String| k@);
            assert forall |i:int| 0 <= i < ready.len() implies known_key(units,(#[trigger] ready@[i])@) by {
                assert(names[i] == ready@[i]@);
                assert(roots(ready@).contains(ready@[i]@));
                assert(waiting.deep_view().contains(ready@[i]@));
            }
            if ready.len() > 0 { assert(names[0] == ready@[0]@); assert(roots(ready@).contains(ready@[0]@)); }
        }
        if !ready.is_empty() {
            T::order(units, &mut ready);
        }
        ready
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    // A batch starts at ready roots. Between roots it must exhaust each
    // enabled unique-successor chain unless the batch reaches capacity.
    struct Wave {
        units: Units,
        successors: Map<Name,Seq<Name>>,
        cap: usize,
        waiting: Set<Name>,
        received: Set<Name>,
    }

    impl Graph {
        spec fn wave(&self, waiting:Set<Name>, received:Set<Name>) -> Wave {
            Wave { units:self.units, successors:self.successors.deep_view(), cap:self.cap, waiting, received }
        }
    }

    impl Wave {
        spec fn successor(&self, keys:Seq<Name>) -> Option<Name> {
            if keys.len() == 0 || keys.len() >= self.cap { None }
            else {
                let next = children(self.successors,keys.last());
                let done = self.received.union(keys.to_set());
                if next.len() == 1 && self.waiting.contains(next[0]) && !done.contains(next[0])
                    && parents(&self.units,next[0]).subset_of(done) {
                    Some(next[0])
                } else { None }
            }
        }

        spec fn allows(&self, keys:Seq<Name>, k:Name) -> bool {
            match self.successor(keys) {
                Some(child) => k == child,
                None => eligible(&self.units,self.waiting,self.received).contains(k),
            }
        }

        spec fn prefix(&self, keys:Seq<Name>) -> bool
            decreases keys.len()
        {
            keys.len() == 0 || (self.prefix(keys.drop_last()) && self.allows(keys.drop_last(),keys.last()))
        }

        proof fn append(&self, keys:Seq<Name>, k:Name)
            requires self.prefix(keys), self.allows(keys,k),
            ensures self.prefix(keys.push(k)),
        {
            assert(keys.push(k).drop_last() == keys);
        }

        spec fn batch(&self, keys:Seq<Name>) -> bool {
            self.prefix(keys) && self.successor(keys) is None
        }

        spec fn after(&self, prior:Seq<Name>) -> Wave {
            Wave {
                waiting: self.waiting.difference(prior.to_set()),
                received: self.received.union(prior.to_set()),
                .. *self
            }
        }

        // Only combine whole waves. Once a physical lane is ready at a
        // boundary, the following wave must await a new dispatch.
        spec fn serial(&self, rows:Seq<(&usize,&Keys)>, keys:Seq<Name>) -> bool
            decreases keys.len()
        {
            keys.len() == 0 || exists |i:int| 0 <= i < keys.len() && {
                let prior = #[trigger] keys.take(i);
                let wave = self.after(prior);
                self.serial(rows,prior)
                && (i == 0 || !lane_ready(rows,wave.received))
                && wave.batch(keys.skip(i))
                && eligible(&self.units,wave.waiting.difference(keys.skip(i).to_set()),wave.received).is_empty()
            }
        }

        proof fn extend(&self, rows:Seq<(&usize,&Keys)>, prior:Seq<Name>, batch:Seq<Name>)
            requires
                self.serial(rows,prior),
                prior.len() == 0 || !lane_ready(rows,self.after(prior).received),
                batch.len()>0, self.after(prior).batch(batch),
                eligible(&self.units,self.after(prior).waiting.difference(batch.to_set()),self.after(prior).received).is_empty(),
            ensures self.serial(rows,prior + batch),
        {
            assert((prior + batch).take(prior.len() as int) == prior);
            assert((prior + batch).skip(prior.len() as int) == batch);
        }
    }

    spec fn joined(units:&Units, group:Seq<Name>, n:int) -> bool {
        exists |i:int| 0 <= i < n && parents(units, #[trigger] group[i]).intersect(group.to_set()).len() >= 2
    }

    spec fn lane_ready(rows:Seq<(&usize,&Keys)>,received:Set<Name>) -> bool
        decreases rows.len()
    {
        rows.len() > 0 && (rows[0].1.deep_view().subset_of(received)
            || lane_ready(rows.drop_first(),received))
    }

    proof fn combine(units:&Units, waiting:Set<Name>, received:Set<Name>, left:Seq<Name>, right:Seq<Name>)
        requires runnable(units,waiting,received,left),
            runnable(units,waiting.difference(left.to_set()),received.union(left.to_set()),right),
        ensures runnable(units,waiting,received,left+right),
            (left+right).to_set() == left.to_set().union(right.to_set()),
            waiting.difference((left+right).to_set()) == waiting.difference(left.to_set()).difference(right.to_set()),
            received.union((left+right).to_set()) == received.union(left.to_set()).union(right.to_set()),
    {
        broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
        vstd::assert_sets_equal!((left+right).to_set(),left.to_set().union(right.to_set()));
        vstd::assert_sets_equal!(waiting.difference((left+right).to_set()),waiting.difference(left.to_set()).difference(right.to_set()));
        vstd::assert_sets_equal!(received.union((left+right).to_set()),received.union(left.to_set()).union(right.to_set()));
        assert forall|i:int| 0 <= i < (left+right).len() implies {
            let name = #[trigger] (left+right)[i];
            waiting.contains(name) && parents(units,name).subset_of(received.union((left+right).take(i).to_set()))
        } by {
            if i < left.len() { assert((left+right).take(i) == left.take(i)); }
            else {
                let j = i-left.len();
                assert((left+right)[i] == right[j]);
                assert((left+right).take(i) == left+right.take(j));
                vstd::assert_sets_equal!((left+right).take(i).to_set(),left.to_set().union(right.take(j).to_set()));
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        final(waiting).deep_view() == old(waiting).deep_view().difference(batch.deep_view().to_set()),
        batch.len()>0 ==> final(waiting).len() == final(waiting).deep_view().len(),
    ))]
    fn consume<T: Snapshot>(waiting: &mut Keys, batch: &[String]) {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i <= batch.len(),
                waiting.deep_view() == old(waiting).deep_view().difference(batch.deep_view().take(i as int).to_set()),
                i>0 ==> waiting.len() == waiting.deep_view().len(),
            decreases batch.len()-i,
        ))]
        while i < batch.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                let s=batch.deep_view();
                s.lemma_take_succ_push(i as int);
                s.take(i as int).lemma_push_to_set_commute(s[i as int]);
                vstd::assert_sets_equal!(old(waiting).deep_view().difference(s.take(i+1).to_set()),waiting.deep_view().remove(s[i as int]));
            }
            T::remove(waiting, &batch[i]);
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(batch.deep_view().take(i as int) == batch.deep_view()); }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(found =>
        requires known(units,waiting.deep_view()),
        ensures found == !eligible(units,waiting.deep_view(),received.deep_view()).is_empty(),
    ))]
    fn parallel_ready<T: Snapshot>(units: &Units, waiting: &Keys, received: &Keys) -> bool {
        let mut it = T::keys(waiting);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant known(units,waiting.deep_view()),
                members(it.remaining()).subset_of(waiting.deep_view()),
                eligible(units,members(it.remaining()),received.deep_view()) == eligible(units,waiting.deep_view(),received.deep_view()),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
            let Some(key) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! { vstd::assert_sets_equal!(eligible(units,members(before@),received.deep_view()),Set::<Name>::empty()); }
                return false;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(members(before@) == members(it.remaining()).insert(key@));
                assert(waiting.deep_view().contains(key@));
            }
            if T::subset(T::deps(units, key), received) {
                #[cfg(verus_keep_ghost)]
                proof! { assert(eligible(units,waiting.deep_view(),received.deep_view()).contains(key@)); }
                return true;
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(eligible(units,members(before@),received.deep_view()),eligible(units,members(it.remaining()),received.deep_view()));
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(found => ensures
        found == lane_ready(T::lane_rows(lanes@),received.deep_view()),
    ))]
    fn any_lane<T: Snapshot>(lanes: &Lanes, received: &Keys) -> bool {
        let mut it = T::lanes(lanes);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant lane_ready(T::lane_rows(lanes@),received.deep_view()) == lane_ready(it.remaining(),received.deep_view()),
            decreases it.remaining().len(),
        ))]
        loop {
            let Some((_, deps)) = it.next() else {
                return false;
            };
            if T::subset(deps, received) {
                return true;
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(found =>
        requires known(units,prefix.deep_view().to_set()),
        ensures found == joined(units,prefix.deep_view(),prefix.len() as int),
    ))]
    fn has_join<T: Snapshot>(units: &Units, prefix: &[String]) -> bool {
        let keys = T::unique(prefix);
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant known(units,prefix.deep_view().to_set()), keys.deep_view()==prefix.deep_view().to_set(),
                i <= prefix.len(), !joined(units,prefix.deep_view(),i as int),
            decreases prefix.len()-i,
        ))]
        while i < prefix.len() {
            #[cfg(verus_keep_ghost)]
            proof! { assert(keys.deep_view().contains(prefix.deep_view()[i as int])); }
            if T::second(T::deps(units, &prefix[i]), &keys).is_some() {
                return true;
            }
            i += 1;
        }
        false
    }

    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl Graph {
        #[cfg_attr(verus_keep_ghost,verus_spec(g => ensures
            g.units == units, g.cap == cap,
            g.successors.deep_view() == invert(T::rows(&units),Map::empty()),
        ))]
        fn new<T: Snapshot>(units: Units, cap: usize) -> Self {
            let mut successors = Successors::new();
            let mut rows = T::entries(&units);
            #[cfg(verus_keep_ghost)]
            proof! { vstd::std_specs::btree::lemma_btree_map_deepview_dom(successors); vstd::assert_maps_equal!(successors.deep_view(),Map::<Name,Seq<Name>>::empty()); }
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant
                    invert(rows.remaining(),successors.deep_view()) == invert(T::rows(&units),Map::empty()),
                ensures successors.deep_view() == invert(T::rows(&units),Map::empty()),
                decreases rows.remaining().len(),
            ))]
            loop {
                #[cfg(verus_keep_ghost)]
                let before: Ghost<Seq<(&String, &Unit)>> =
                    verus_exec_expr!(Ghost(rows.remaining()));
                let Some((child, row)) = rows.next() else {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(invert(before@,successors.deep_view()) == successors.deep_view()); }
                    break;
                };
                let mut parents = T::keys(&row.deps);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(invert(before@,successors.deep_view()) == invert(rows.remaining(),add(successors.deep_view(),row.deps.deep_view(),child@)));
                }
                #[cfg_attr(verus_keep_ghost,verus_spec(
                    invariant
                        distinct(parents.remaining()),
                        invert(rows.remaining(),add(successors.deep_view(),members(parents.remaining()),child@)) == invert(T::rows(&units),Map::empty()),
                    ensures invert(rows.remaining(),successors.deep_view()) == invert(T::rows(&units),Map::empty()),
                    decreases parents.remaining().len(),
                ))]
                loop {
                    #[cfg(verus_keep_ghost)]
                    let prev: Ghost<(Seq<&String>, Map<Name, Seq<Name>>)> =
                        verus_exec_expr!(Ghost((parents.remaining(), successors.deep_view())));
                    let Some(parent) = parents.next() else {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(members(prev@.0) == Set::<Name>::empty());
                            vstd::assert_maps_equal!(add(successors.deep_view(),members(prev@.0),child@),successors.deep_view());
                        }
                        break;
                    };
                    T::append(&mut successors, parent, child);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(!members(parents.remaining()).contains(parent@));
                        assert(members(prev@.0) == members(parents.remaining()).insert(parent@));
                        assert(add(successors.deep_view(),members(parents.remaining()),child@)
                            == add(prev@.1,members(prev@.0),child@)) by {
                            vstd::assert_maps_equal!(add(successors.deep_view(),members(parents.remaining()),child@),add(prev@.1,members(prev@.0),child@));
                        }
                    }
                }
            }
            Self {
                units,
                successors,
                cap,
            }
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(group =>
            requires self.cap > 0, slots > 0, known(&self.units,waiting.deep_view()),
            ensures
                self.wave(waiting.deep_view(),receipts.deep_view()).batch(group.deep_view()),
                group.len() <= self.cap,
                group.len()>0 ==> forall|k:Name| #[trigger] eligible(&self.units,waiting.deep_view(),receipts.deep_view()).contains(k)
                    ==> first_or_equal(&self.units,group.deep_view()[0],k),
                (group.len() == 0) == eligible(&self.units,waiting.deep_view(),receipts.deep_view()).is_empty(),
                runnable(&self.units,waiting.deep_view(),receipts.deep_view(),group.deep_view()),
        ))]
        fn batch<T: Snapshot>(&self, waiting: &Keys, receipts: &Keys, slots: usize) -> Vec<String> {
            let ready = ready_roots::<T>(&self.units, waiting, receipts);
            if ready.is_empty() {
                return Vec::new();
            }
            #[cfg(verus_keep_ghost)]
            proof! { first_root(&self.units,ready@); }
            let runners = T::ceil(waiting.len(), self.cap).min(slots);
            let target = batch_target(self.cap, T::ceil(ready.len(), runners));
            let mut selected: Vec<String> = Vec::new();
            let mut available = T::copy_keys(receipts);
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant_except_break
                    known(&self.units,waiting.deep_view()),
                    roots(ready@) == eligible(&self.units,waiting.deep_view(),receipts.deep_view()),
                    0 < target <= self.cap, 0 < ready.len(), i <= ready.len(),
                    self.wave(waiting.deep_view(),receipts.deep_view()).batch(selected.deep_view()),
                    selected.len() < target, i <= selected.len(),
                    selected.len() > 0 ==> selected.deep_view()[0] == ready@[0]@,
                    available.deep_view() == receipts.deep_view().union(selected.deep_view().to_set()),
                    runnable(&self.units,waiting.deep_view(),receipts.deep_view(),selected.deep_view()),
                ensures
                    self.wave(waiting.deep_view(),receipts.deep_view()).batch(selected.deep_view()),
                    0 < selected.len() <= self.cap, selected.deep_view()[0] == ready@[0]@,
                    runnable(&self.units,waiting.deep_view(),receipts.deep_view(),selected.deep_view()),
                decreases ready.len() - i,
            ))]
            while i < ready.len() {
                let mut key = ready[i];
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(ready@.map_values(|k:&String| k@)[i as int] == key@);
                    assert(roots(ready@).contains(key@));
                }
                #[cfg_attr(verus_keep_ghost,verus_spec(
                    invariant_except_break
                        known(&self.units,waiting.deep_view()), waiting.deep_view().contains(key@),
                        parents(&self.units,key@).subset_of(available.deep_view()),
                        self.wave(waiting.deep_view(),receipts.deep_view()).prefix(selected.deep_view()),
                        self.wave(waiting.deep_view(),receipts.deep_view()).allows(selected.deep_view(),key@),
                        i <= selected.len() < self.cap,
                        selected.len()==0 ==> key@ == ready@[0]@,
                        selected.len()>0 ==> selected.deep_view()[0] == ready@[0]@,
                        available.deep_view() == receipts.deep_view().union(selected.deep_view().to_set()),
                        runnable(&self.units,waiting.deep_view(),receipts.deep_view(),selected.deep_view()),
                    ensures
                        self.wave(waiting.deep_view(),receipts.deep_view()).batch(selected.deep_view()),
                        i < selected.len() <= self.cap, selected.deep_view()[0] == ready@[0]@,
                        available.deep_view() == receipts.deep_view().union(selected.deep_view().to_set()),
                        runnable(&self.units,waiting.deep_view(),receipts.deep_view(),selected.deep_view()),
                    decreases self.cap - selected.len(),
                ))]
                loop {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        append_ready(&self.units,waiting.deep_view(),receipts.deep_view(),selected.deep_view(),key@);
                    }
                    #[cfg(verus_keep_ghost)]
                    let prev: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(selected.deep_view()));
                    selected.push(key.clone());
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(selected.deep_view() == prev@.push(key@));
                        self.wave(waiting.deep_view(),receipts.deep_view()).append(prev@,key@);
                    }
                    T::insert(&mut available, key);
                    if selected.len() == self.cap {
                        break;
                    }
                    let children = T::children(&self.successors, key);
                    if children.len() != 1 {
                        break;
                    }
                    let child = &children[0];
                    if !T::contains(waiting, child)
                        || T::contains(&available, child)
                        || !T::subset(T::deps(&self.units, child), &available)
                    {
                        break;
                    }
                    key = child;
                }
                if selected.len() >= target {
                    break;
                }
                i += 1;
            }
            selected
        }

        // Coalesce whole waves only until another worker or a physical lane can start.
        #[cfg_attr(verus_keep_ghost,verus_spec(group =>
            requires self.cap > 0, slots > 0, known(&self.units,waiting.deep_view()),
            ensures group.len() <= self.cap,
                runnable(&self.units,waiting.deep_view(),received.deep_view(),group.deep_view()),
                self.wave(waiting.deep_view(),received.deep_view()).serial(T::lane_rows(lanes@),group.deep_view()),
                group.len()>0 ==> joined(&self.units,group.deep_view(),group.len() as int),
        ))]
        fn serial_prefix<T: Snapshot>(
            &self,
            waiting: Keys,
            received: Keys,
            slots: usize,
            lanes: &Lanes,
        ) -> Vec<String> {
            #[cfg(verus_keep_ghost)]
            let initial: Ghost<(Set<Name>, Set<Name>)> =
                verus_exec_expr!(Ghost((waiting.deep_view(), received.deep_view())));
            let mut waiting = waiting;
            let mut received = received;
            let mut prefix: Vec<String> = Vec::new();
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant_except_break self.cap>0, slots>0, known(&self.units,initial@.0),
                    waiting.deep_view()==initial@.0.difference(prefix.deep_view().to_set()),
                    received.deep_view()==initial@.1.union(prefix.deep_view().to_set()),
                    self.wave(initial@.0,initial@.1).serial(T::lane_rows(lanes@),prefix.deep_view()),
                    prefix.len()==0 || !lane_ready(T::lane_rows(lanes@),received.deep_view()),
                    prefix.len() <= self.cap,
                    runnable(&self.units,initial@.0,initial@.1,prefix.deep_view()),
                ensures prefix.len() <= self.cap,
                    self.wave(initial@.0,initial@.1).serial(T::lane_rows(lanes@),prefix.deep_view()),
                    runnable(&self.units,initial@.0,initial@.1,prefix.deep_view()),
                decreases self.cap-prefix.len(),
            ))]
            while !waiting.is_empty() && prefix.len() < self.cap {
                let batch = self.batch::<T>(&waiting, &received, slots);
                consume::<T>(&mut waiting, &batch);
                let parallel = parallel_ready::<T>(&self.units, &waiting, &received);
                if !can_extend(prefix.len(), batch.len(), self.cap, parallel) {
                    break;
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    combine(&self.units,initial@.0,initial@.1,prefix.deep_view(),batch.deep_view());
                    self.wave(initial@.0,initial@.1).extend(
                        T::lane_rows(lanes@),prefix.deep_view(),batch.deep_view());
                }
                T::credit(&mut received, &batch);
                T::extend(&mut prefix, batch);
                if any_lane::<T>(lanes, &received) {
                    break;
                }
            }
            if has_join::<T>(&self.units, &prefix) {
                prefix
            } else {
                Vec::new()
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type LaneRows<'a> = Seq<(&'a usize,&'a Keys)>;

    spec fn lane_order(lanes:Map<usize,Keys>,rows:LaneRows) -> bool {
        (forall|i:int| 0 <= i < rows.len() ==> {
            let id = *(#[trigger] rows[i]).0;
            lanes.contains_key(id) && lanes[id] == *rows[i].1
        }) &&
        (forall|i:int,j:int| 0 <= i < j < rows.len() ==>
            *(#[trigger] rows[i]).0 < *(#[trigger] rows[j]).0)
    }

    spec fn ready_ids(lanes:Map<usize,Keys>,receipts:Set<Name>,ids:Seq<usize>) -> bool {
        (forall|i:int| 0 <= i < ids.len() ==> lanes.contains_key(#[trigger] ids[i]) &&
            lanes[ids[i]].deep_view().subset_of(receipts)) &&
        (forall|i:int,j:int| 0 <= i < j < ids.len() ==> (#[trigger] ids[i]) < (#[trigger] ids[j]))
    }

    proof fn picked(lanes:Map<usize,Keys>, rows:LaneRows, receipts:Set<Name>, max:int)
        requires lane_order(lanes,rows),
        ensures ready_ids(lanes,receipts,pick(rows,receipts,max)),
            forall|i:int| 0 <= i < pick(rows,receipts,max).len() ==>
                (#[trigger] pick(rows,receipts,max)[i]) >= *rows[0].0,
        decreases rows.len()
    {
        if max<=0 || rows.len()==0 { return; }
        let tail=rows.drop_first();
        assert forall|i:int| 0 <= i < tail.len() implies #[trigger] tail[i] == rows[i+1] by {}
        assert(lane_order(lanes,tail));
        if rows[0].1.deep_view().subset_of(receipts) {
            picked(lanes,tail,receipts,max-1);
            let ids=pick(rows,receipts,max);
            let rest=pick(tail,receipts,max-1);
            if rest.len() > 0 { assert(tail.len()>0); assert(*tail[0].0 > *rows[0].0); }
            assert forall|i:int| 1 <= i < ids.len() implies
                (#[trigger] ids[i]) == rest[i-1] && ids[i] > *rows[0].0 by {}
            assert(ready_ids(lanes,receipts,ids));
        } else {
            picked(lanes,tail,receipts,max);
            if pick(tail,receipts,max).len() > 0 { assert(tail.len()>0); assert(*tail[0].0 > *rows[0].0); }
        }
    }

    spec fn pick(rows:LaneRows, receipts:Set<Name>, max:int) -> Seq<usize>
        decreases rows.len()
    {
        if max <= 0 || rows.len() == 0 { Seq::empty() }
        else if rows[0].1.deep_view().subset_of(receipts) {
            seq![*rows[0].0]+pick(rows.drop_first(),receipts,max-1)
        } else { pick(rows.drop_first(),receipts,max) }
    }

    spec fn without(lanes:Map<usize,Keys>, ids:Seq<usize>) -> Map<usize,Keys>
        decreases ids.len()
    {
        if ids.len() == 0 { lanes } else { without(lanes.remove(ids[0]), ids.drop_first()) }
    }

    spec fn covered(rows:Seq<(&String,&Unit)>,waiting:Set<Name>,received:Set<Name>) -> bool
        decreases rows.len()
    {
        rows.len() == 0 || ((waiting.contains(rows[0].0@) || received.contains(rows[0].0@))
            && covered(rows.drop_first(),waiting,received))
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ids =>
        ensures ready_ids(lanes@,received.deep_view(),ids@), ids@ == pick(T::lane_rows(lanes@),received.deep_view(),cap as int), ids.len() <= cap, lanes.len()==0 ==> ids.len()==0,
    ))]
    fn ready_lanes<T: Snapshot>(lanes: &Lanes, received: &Keys, cap: usize) -> Vec<usize> {
        let mut it = T::lanes(lanes);
        #[cfg(verus_keep_ghost)]
        proof! { picked(lanes@,it.remaining(),received.deep_view(),cap as int); }
        let mut ready = Vec::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant ready_ids(lanes@,received.deep_view(),pick(T::lane_rows(lanes@),received.deep_view(),cap as int)),
                ready.len() <= cap, ready.len()+it.remaining().len() <= lanes.len(),
                ready@ + pick(it.remaining(),received.deep_view(),cap - ready.len()) ==
                    pick(T::lane_rows(lanes@),received.deep_view(),cap as int),
            decreases it.remaining().len(),
        ))]
        while ready.len() < cap {
            let Some((id, deps)) = it.next() else {
                return ready;
            };
            if T::subset(deps, received) {
                ready.push(*id);
            }
        }
        ready
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        ensures final(lanes)@ == without(old(lanes)@,ready@),
    ))]
    fn consume_lanes<T: Snapshot>(lanes: &mut Lanes, ready: &[usize]) {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! { assert(ready@.skip(0) == ready@); }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i <= ready.len(), without(lanes@,ready@.skip(i as int)) == without(old(lanes)@,ready@),
            decreases ready.len()-i,
        ))]
        while i < ready.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ready@.skip(i as int)[0] == ready@[i as int]);
                assert(ready@.skip(i as int).drop_first() == ready@.skip(i+1));
            }
            T::remove_lane(lanes, ready[i]);
            i += 1;
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok =>
        ensures ok == covered(T::rows(units), waiting.deep_view(),received.deep_view()),
    ))]
    fn complete<T: Snapshot>(units: &Units, waiting: &Keys, received: &Keys) -> bool {
        let mut rows = T::entries(units);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant covered(T::rows(units),waiting.deep_view(),received.deep_view())
                == covered(rows.remaining(),waiting.deep_view(),received.deep_view()),
            decreases rows.remaining().len(),
        ))]
        loop {
            let Some((key, _)) = rows.next() else {
                return true;
            };
            if !T::contains(received, key) && !T::contains(waiting, key) {
                return false;
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    enum Group {
        Units(Seq<Name>),
        Shards(Seq<usize>),
    }
    type State = (Set<Name>, Set<Name>, Map<usize,Keys>);

    // Interpret each actual wire group against the state left by its predecessors.
    // The second component only advances in serial Omega mode.
    spec fn step<T: Snapshot>(req:&Request, s:State, group:T) -> Option<State> {
        let (waiting,received,lanes)=s;
        let ready=pick(T::lane_rows(lanes),received,req.shard_size as int);
        match group.payload() {
            Group::Units(keys) => {
                let wave = Wave { units:req.units, successors:invert(T::rows(&req.units),Map::empty()),
                    cap:req.unit_size, waiting, received };
                let coalesced = !(req.mode is Omega) && covered(T::rows(&req.units),waiting,received)
                    && joined(&req.units,keys,keys.len() as int)
                    && wave.serial(T::lane_rows(lanes),keys);
                if ready.len() != 0 || keys.len() == 0 || keys.len() > req.unit_size ||
                    (!wave.batch(keys) && !coalesced) ||
                    !runnable(&req.units,waiting,received,keys) { None }
                else { Some((waiting.difference(keys.to_set()),
                    if req.mode is Omega { received.union(keys.to_set()) } else { received }, lanes)) }
            },
            Group::Shards(ids) => {
                if req.mode is Omega || ids.len() == 0 || ids != ready || !ready_ids(lanes,received,ids) || ids.len() > req.shard_size { None }
                else { Some((waiting,received,without(lanes,ids))) }
            },
        }
    }

    spec fn replay<T:Snapshot>(req:&Request, groups:Seq<T>) -> Option<State>
        decreases groups.len()
    {
        if groups.len()==0 {Some((req.waiting.deep_view().to_set(),req.received.deep_view(),req.lanes@))}
        else {
            match replay(req,groups.drop_last()) {
                Some(s) => step(req,s,groups.last()),
                None => None,
            }
        }
    }

    proof fn next<T:Snapshot>(req:&Request, groups:Seq<T>, group:T)
        requires replay(req,groups) is Some,
        ensures replay(req,groups.push(group)) == step(req,replay(req,groups)->Some_0,group),
    {
        assert(groups.push(group).drop_last() == groups);
    }

    spec fn stopped<T:Snapshot>(req:&Request, groups:Seq<T>, slots:usize) -> bool {
        match replay(req,groups) {
            None => false,
            Some((waiting,received,lanes)) => {
                if req.mode is Omega { waiting.is_empty() }
                else {
                    groups.len() <= req.limit && groups.len() <= slots &&
                    received == req.received.deep_view() &&
                    (groups.len()==req.limit || groups.len()==slots ||
                        (pick(T::lane_rows(lanes),received,req.shard_size as int).len()==0 &&
                         eligible(&req.units,waiting,received).is_empty()))
                }
            },
        }
    }

    spec fn selection<T:Snapshot>(req:&Request,out:Result<Vec<T>,&'static str>)->bool {
        match admitted(req) {
            Err(e) => out == Err::<Vec<T>,&str>(e),
            Ok((_,slots,omega)) => match out {
                Err(e) => omega && e == "Omega assignment lacks prerequisite receipts" &&
                    exists |prefix:Seq<T>| match #[trigger] replay(req,prefix) {
                        Some((waiting,received,_)) => !waiting.is_empty() && eligible(&req.units,waiting,received).is_empty(),
                        None => false,
                    },
                Ok(groups) => stopped(req,groups@,slots),
            },
        }
    }

    proof fn progress(units:&Units,waiting:Set<Name>,received:Set<Name>,keys:Seq<Name>)
        requires keys.len()>0, runnable(units,waiting,received,keys),
        ensures waiting.difference(keys.to_set()).len() < waiting.len(),
    {
        let rest=waiting.difference(keys.to_set());
        assert(waiting.contains(keys[0]));
        assert(!rest.contains(keys[0]));
        assert(rest.subset_of(waiting));
        assert(rest != waiting);
        rest.lemma_subset_not_in_lt(waiting,keys[0]);
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures selection(&req,out)))]
    fn select<T: Snapshot>(req: Request) -> Result<Vec<T>, &'static str> {
        let (shard_size, limit) = (req.shard_size, req.limit);
        let (graph, mut waiting, mut received, mut lanes, mut slots, omega) = admit::<T>(req)?;
        let mut result: Vec<T> = Vec::new();
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                admitted(&req) is Ok, graph.units == req.units, graph.cap == req.unit_size, graph.cap>0,
                graph.successors.deep_view() == invert(T::rows(&req.units),Map::empty()),
                shard_size == req.shard_size, limit == req.limit, shard_size>0, 0 < limit <= 256,
                omega == (req.mode is Omega),
                omega ==> slots==1 && lanes.len()==0,
                !omega ==> result.len() + slots == admitted(&req)->Ok_0.1 && result.len()<=limit
                    && received.deep_view() == req.received.deep_view(),
                known(&graph.units,waiting.deep_view()), waiting.len() == waiting.deep_view().len(),
                replay(&req,result@) == Some((waiting.deep_view(),received.deep_view(),lanes@)),
            decreases if omega { waiting.len() as int } else { slots as int },
        ))]
        while omega || (result.len() < limit && slots > 0) {
            let ready = ready_lanes::<T>(&lanes, &received, shard_size);
            if ready.is_empty() {
                if waiting.len() == 0 {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(waiting.deep_view().is_empty());
                        assert(eligible(&graph.units,waiting.deep_view(),received.deep_view()).is_empty());
                    }
                    return Ok(result);
                }
                let mut group = Vec::new();
                if !omega && complete::<T>(&graph.units, &waiting, &received) {
                    group = graph.serial_prefix::<T>(
                        T::copy_keys(&waiting),
                        T::copy_keys(&received),
                        slots,
                        &lanes,
                    );
                }
                if group.is_empty() {
                    group = graph.batch::<T>(&waiting, &received, slots);
                }
                if group.is_empty() {
                    if omega {
                        #[cfg(verus_keep_ghost)]
                        proof! {
                            assert(!waiting.deep_view().is_empty());
                            assert(replay(&req,result@) == Some((waiting.deep_view(),received.deep_view(),lanes@)));
                        }
                        return Err("Omega assignment lacks prerequisite receipts");
                    }
                    return Ok(result);
                }
                #[cfg(verus_keep_ghost)]
                proof! { progress(&graph.units,waiting.deep_view(),received.deep_view(),group.deep_view()); }
                consume::<T>(&mut waiting, &group);
                if omega {
                    T::credit(&mut received, &group);
                }
                let encoded = T::unit_group(group);
                #[cfg(verus_keep_ghost)]
                proof! { next(&req,result@,encoded); }
                result.push(encoded);
            } else {
                consume_lanes::<T>(&mut lanes, &ready);
                let encoded = T::lane_group(ready);
                #[cfg(verus_keep_ghost)]
                proof! { next(&req,result@,encoded); }
                result.push(encoded);
            }
            if !omega {
                slots -= 1;
            }
        }
        Ok(result)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn issued<T:Snapshot>(input: Result<Request,T::Error>, output: Result<Vec<T>,T::Error>) -> bool {
        match input {
            Err(e) => output == Err::<Vec<T>,T::Error>(e),
            Ok(req) => match output {
                Ok(groups) => selection(&req,Ok(groups)),
                Err(e) => exists|message:&'static str| e == #[trigger] T::diagnostic(message@)
                    && selection(&req,Err::<Vec<T>,&str>(message)),
            },
        }
    }

    trait Console<T:Snapshot> {
        spec fn writes(&self) -> Seq<Result<Vec<T>,T::Error>>;
        fn stdout(&mut self, groups: Vec<T>)
            ensures final(self).writes() == old(self).writes().push(Ok(groups));
        fn stderr(&mut self, error: T::Error)
            ensures final(self).writes() == old(self).writes().push(Err(error));
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Console<T: Snapshot> {
        fn stdout(&mut self, groups: Vec<T>);
        fn stderr(&mut self, error: T::Error);
    }

    #[cfg(not(verus_keep_ghost))]
    impl Console<Value> for () {
        // verus-boundary 836a6d6ef19becaba167adfc5ff00b2ca8239a1fe3fd9f16b1628d3d921b8c51 Write one serde_json array with its trailing newline on stdout.
        fn stdout(&mut self, groups: Vec<Value>) {
            println!("{}", Value::Array(groups));
        }
        // verus-boundary 9021a98bbbcf03bf3fc06e6ad04e8fffdd162f06c25566d43c03d1e24f62189f Display the original error on stderr with its trailing newline.
        fn stderr(&mut self, error: Box<dyn Error>) {
            eprintln!("{error}");
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(result => ensures issued(input,result)))]
    fn issue<T: Snapshot>(input: Result<Request, T::Error>) -> Result<Vec<T>, T::Error> {
        match select::<T>(input?) {
            Ok(groups) => Ok(groups),
            Err(message) => Err(T::error(message)),
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
        final(console).writes() == old(console).writes().push(result),
        code == if result.is_ok() { 0u8 } else { 1u8 },
    ))]
    fn emit<T: Snapshot, C: Console<T>>(result: Result<Vec<T>, T::Error>, console: &mut C) -> u8 {
        match result {
            Ok(groups) => {
                console.stdout(groups);
                0
            }
            Err(error) => {
                console.stderr(error);
                1
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary d0b38b5547b4ff5d593dfdf399ddc30b41693c9f550054d06ce2ec9c0a0704aa Decode the caller's serde_json value and forward its result to verified issue.
    pub(crate) fn dispatch(graph: Value) -> Result<Vec<Value>, Box<dyn Error>> {
        issue::<Value>(serde_json::from_value(graph).map_err(Into::into))
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary be6e4112ea6ec9f833dba186844e509b0d0934c11f433fb188a86869bf447913 Read the OS file and decode the original serde_json request, propagating either external error.
    fn request(input: &OsStr) -> Result<Request, Box<dyn Error>> {
        Ok(serde_json::from_slice(&fs::read(input)?)?)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 7ea9c6d15fbd83ec1c843d2ed8a307925dd3729b8713c635707a9696fc8b8ab7 Bind the OS path and console to verified issue and emit, converting the returned byte to ExitCode.
    pub fn run(input: &OsStr) -> ExitCode {
        ExitCode::from(emit(issue::<Value>(request(input)), &mut ()))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn groups(req: &Value) -> Value {
            Value::Array(dispatch(req.clone()).unwrap())
        }

        fn chain() -> Value {
            json!({
                "units":{"a":{"rank":2,"deps":[]},"b":{"rank":1,"deps":["a"]},
                         "c":{"rank":0,"deps":["b"]}},
                "waiting":["c","b","a"],"received":[],"lanes":{},
                "mode":"dispatch","unit_size":1,"shard_size":1,"slots":3,"limit":3
            })
        }

        #[test]
        fn only_success_emits_assignments_and_input_errors_survive() {
            #[derive(Default)]
            struct Streams(Vec<Vec<Value>>, Vec<String>);
            impl Console<Value> for Streams {
                fn stdout(&mut self, groups: Vec<Value>) {
                    self.0.push(groups);
                }
                fn stderr(&mut self, error: Box<dyn Error>) {
                    self.1.push(error.to_string());
                }
            }
            let mut streams = Streams::default();
            let mut req = chain();
            req["extra"] = json!(false);
            let error = dispatch(req).unwrap_err();
            assert!(error.is::<serde_json::Error>());
            let message = error.to_string();
            assert_eq!(emit::<Value, _>(Err(error), &mut streams), 1);
            let mut bad = chain();
            bad["waiting"] = json!(["a", "a"]);
            assert_eq!(emit(dispatch(bad), &mut streams), 1);
            assert!(streams.0.is_empty());
            assert_eq!(
                streams.1,
                [message, "invalid pending compiler units".to_owned()]
            );
            assert_eq!(emit(dispatch(chain()), &mut streams), 0);
            assert_eq!(streams.1.len(), 2);
            assert_eq!(streams.0, vec![vec![json!(["units", ["a"]])]]);
        }

        #[test]
        fn independent_units_cover_the_next_matrix_without_crediting_inflight_work() {
            let keys: Vec<_> = (0..257).map(|n| format!("{n:03}")).collect();
            let mut units: serde_json::Map<_, _> = keys
                .iter()
                .map(|k| (k.clone(), json!({"rank":1,"deps":[]})))
                .collect();
            units.insert("tail".into(), json!({"rank":0,"deps":["000","256"]}));
            let mut waiting = keys.clone();
            waiting.push("tail".to_string());
            let mut req = json!({"units":units,"waiting":waiting,"received":[],"lanes":{},
                "mode":"dispatch","unit_size":1,"shard_size":4,"slots":null,"limit":256});
            let first = groups(&req);
            assert_eq!(first.as_array().unwrap().len(), 256);
            for (i, k) in keys[..256].iter().enumerate() {
                assert_eq!(first[i], json!(["units", [k]]));
            }
            req["waiting"] = json!(["256", "tail"]);
            assert_eq!(groups(&req), json!([["units", ["256"]]]));
            req["waiting"] = json!(["tail"]);
            req["received"] = json!(["256"]);
            assert_eq!(groups(&req), json!([]));
            req["received"] = json!(["256", "000"]);
            assert_eq!(groups(&req), json!([["units", ["tail"]]]));
        }

        #[test]
        fn dispatch_does_not_credit_its_own_assignments() {
            let mut req = chain();
            assert_eq!(groups(&req), json!([["units", ["a"]]]));
            req["waiting"] = json!(["c", "b"]);
            assert_eq!(groups(&req), json!([]));
            req["received"] = json!(["a"]);
            assert_eq!(groups(&req), json!([["units", ["b"]]]));
            req["waiting"] = json!(["c"]);
            req["received"] = json!(["b", "a"]);
            assert_eq!(groups(&req), json!([["units", ["c"]]]));
            req["waiting"] = json!([]);
            assert_eq!(groups(&req), json!([]));
        }

        #[test]
        fn omega_advances_past_one_group_or_rejects_the_whole_result() {
            let mut req = chain();
            req["mode"] = json!("omega");
            req["slots"] = json!(1);
            req["limit"] = json!(1);
            assert_eq!(
                groups(&req),
                json!([["units", ["a"]], ["units", ["b"]], ["units", ["c"]]])
            );
            req["waiting"] = json!(["a", "c"]);
            assert_eq!(
                dispatch(req).unwrap_err().to_string(),
                "Omega assignment lacks prerequisite receipts"
            );
        }

        #[test]
        fn admission_reports_the_first_error_before_building_the_graph() {
            let mut req = chain();
            req["mode"] = json!("omega");
            req["limit"] = json!(257);
            req["waiting"] = json!(["a", "a"]);
            let error = |r: &Value| dispatch(r.clone()).unwrap_err().to_string();
            assert_eq!(error(&req), "invalid compiler batch limits");
            req["limit"] = json!(256);
            for bad in [json!(["a", "a"]), json!(["unknown"]), json!(["c"])] {
                req["waiting"] = bad;
                req["received"] = json!(["c"]);
                assert_eq!(error(&req), "invalid pending compiler units");
            }
            req["waiting"] = json!([]);
            assert_eq!(error(&req), "expected one serial Omega worker");
            req["slots"] = json!(1);
            req["lanes"] = json!({"1":[]});
            assert_eq!(error(&req), "expected one serial Omega worker");
            req["lanes"] = json!({});
            assert_eq!(groups(&req), json!([]));
        }

        #[test]
        fn only_complete_snapshots_can_coalesce_a_join() {
            let mut req = chain();
            req["unit_size"] = json!(4);
            req["units"]["c"]["deps"] = json!(["a"]);
            req["units"]["d"] = json!({"rank":0,"deps":["c","b"]});
            req["waiting"] = json!(["d", "b", "c", "a"]);
            assert_eq!(groups(&req), json!([["units", ["a", "b", "c", "d"]]]));
            req["units"]["e"] = json!({"rank":0,"deps":[]});
            assert_eq!(groups(&req), json!([["units", ["a"]]]));
            req["received"] = json!(["e"]);
            assert_eq!(groups(&req), json!([["units", ["a", "b", "c", "d"]]]));
            req["unit_size"] = json!(3);
            assert_eq!(groups(&req), json!([["units", ["a"]]]));
            req["unit_size"] = json!(4);
            req["lanes"] = json!({"0":["a"]});
            assert_eq!(groups(&req), json!([["units", ["a"]]]));
        }

        #[test]
        fn lanes_use_numeric_order_then_units_use_rank_and_key() {
            let mut req = chain();
            req["lanes"] = json!({"10":[],"2":[],"1":["a"],"7":[]});
            req["shard_size"] = json!(2);
            req["units"]["b"] = json!({"rank":3,"deps":[]});
            req["units"]["c"] = json!({"rank":3,"deps":[]});
            req["slots"] = json!(2);
            assert_eq!(groups(&req), json!([["shards", [2, 7]], ["shards", [10]]]));
            req["slots"] = Value::Null;
            assert_eq!(
                groups(&req),
                json!([["shards", [2, 7]], ["shards", [10]], ["units", ["b"]]])
            );
            req["limit"] = json!(256);
            assert_eq!(
                groups(&req),
                json!([
                    ["shards", [2, 7]],
                    ["shards", [10]],
                    ["units", ["b"]],
                    ["units", ["c"]],
                    ["units", ["a"]]
                ])
            );
        }

        #[test]
        fn target_splits_roots_but_the_cap_limits_a_single_successor_chain() {
            let mut req = json!({
                "units":{"a":{"rank":7,"deps":[]},"b":{"rank":6,"deps":[]},
                         "c":{"rank":5,"deps":[]},"d":{"rank":4,"deps":["c"]},
                         "e":{"rank":3,"deps":["d"]},"f":{"rank":2,"deps":[]},
                         "g":{"rank":1,"deps":[]}},
                "waiting":["g","f","e","d","c","b","a"],"received":[],"lanes":{},
                "mode":"dispatch","unit_size":6,"shard_size":1,"slots":2,"limit":2
            });
            // Five roots, two workers, target three. The unique chain can cross the target.
            assert_eq!(
                groups(&req),
                json!([["units", ["a", "b", "c", "d", "e"]], ["units", ["f", "g"]]])
            );
            req["unit_size"] = json!(4);
            assert_eq!(
                groups(&req),
                json!([["units", ["a", "b", "c", "d"]], ["units", ["f", "g"]]])
            );
            req["waiting"] = json!(["e"]);
            assert_eq!(groups(&req), json!([]));
            req["received"] = json!(["d"]);
            assert_eq!(groups(&req), json!([["units", ["e"]]]));
        }

        #[test]
        fn sixty_four_and_four_limit_distinct_kinds_of_work() {
            let keys: Vec<_> = (0..65).map(|n| format!("{n:02}")).collect();
            let units = Value::Object(
                keys.iter()
                    .map(|k| (k.clone(), json!({"rank":1,"deps":[]})))
                    .collect(),
            );
            let req = json!({"units":units,"waiting":keys,"received":[],
                "lanes":{"0":[],"1":[],"2":[],"3":[],"4":[],"5":["00"]},
                "mode":"dispatch","unit_size":64,"shard_size":4,"slots":4,"limit":256});
            assert_eq!(
                groups(&req),
                json!([
                    ["shards", [0, 1, 2, 3]],
                    ["shards", [4]],
                    ["units", &keys[..33]],
                    ["units", &keys[33..]]
                ])
            );
        }

        #[test]
        fn matrix_boundary_leaves_the_next_wave_to_cover_the_tail() {
            let mut req = chain();
            req["slots"] = Value::Null;
            req["limit"] = json!(256);
            req["lanes"] = Value::Object((0..257).map(|i| (i.to_string(), json!([]))).collect());
            let first = groups(&req);
            assert_eq!(first.as_array().unwrap().len(), 256);
            for i in 0..256 {
                assert_eq!(first[i], json!(["shards", [i]]));
            }
            req["lanes"] = json!({"256":[]});
            assert_eq!(groups(&req), json!([["shards", [256]], ["units", ["a"]]]));
        }

        // Schedule.take cases and the joined-tail projection from test-compiler-release-coordinator.py
        // at 22368a348c494f2659568ee1ad264788e1609cbf. A dispatch reserves work.
        // Only an explicit completion puts its keys in the next request's receipts.
        fn key(i: usize) -> String {
            format!("{i:064x}")
        }

        fn ids(indices: &[usize]) -> Vec<String> {
            indices.iter().copied().map(key).collect()
        }

        fn example(deps: &[&[usize]], lanes: &[&[usize]]) -> Value {
            let mut graph = json!({
                "mode":"dispatch", "units":{}, "waiting":[], "received":[], "lanes":{},
                "unit_size":1, "shard_size":1, "limit":1, "slots":null
            });
            for (i, parents) in deps.iter().enumerate() {
                graph["units"][key(i)] = json!({"rank":parents.len(),"deps":ids(parents)});
            }
            graph["waiting"] = json!((0..deps.len()).map(key).collect::<Vec<_>>());
            for (i, members) in lanes.iter().enumerate() {
                graph["lanes"][i.to_string()] = json!(ids(members));
            }
            graph
        }

        fn take(graph: &mut Value, cap: usize, slots: Option<usize>) -> Value {
            graph["unit_size"] = json!(cap);
            graph["slots"] = json!(slots);
            let mut wave = dispatch(graph.clone()).unwrap();
            assert!(wave.len() <= 1);
            let Some(group) = wave.pop() else {
                return Value::Null;
            };
            let batch = group[1].as_array().unwrap();
            assert!(!batch.is_empty());
            if group[0] == "units" {
                let waiting = graph["waiting"].as_array_mut().unwrap();
                let before = waiting.len();
                waiting.retain(|k| !batch.contains(k));
                assert_eq!(before - waiting.len(), batch.len());
            } else {
                assert_eq!(group[0], "shards");
                for lane in batch {
                    assert!(
                        graph["lanes"]
                            .as_object_mut()
                            .unwrap()
                            .remove(&lane.to_string())
                            .is_some()
                    );
                }
            }
            group
        }

        #[test]
        fn receipts_release_only_ready_dependents_and_physical_shards() {
            let mut graph = example(&[&[], &[0], &[], &[1, 2]], &[&[0], &[0, 1, 2, 3]]);
            graph["waiting"] = json!(ids(&[1, 2, 3]));
            graph["received"] = json!(ids(&[0]));
            assert_eq!(take(&mut graph, 2, None), json!(["shards", [0]]));
            assert_eq!(take(&mut graph, 2, Some(1)), json!(["units", ids(&[1, 2])]));
            assert_eq!(take(&mut graph, 2, None), Value::Null);
            graph["received"] = json!(ids(&[0, 1, 2]));
            assert_eq!(take(&mut graph, 2, None), json!(["units", ids(&[3])]));
            graph["received"] = json!(ids(&[0, 1, 2, 3]));
            assert_eq!(take(&mut graph, 2, None), json!(["shards", [1]]));
        }

        #[test]
        fn chains_share_setup_and_forks_release_work_to_other_runners() {
            let mut graph = example(&[&[], &[0], &[1], &[2], &[2], &[3], &[4]], &[]);
            assert_eq!(take(&mut graph, 8, None), json!(["units", ids(&[0, 1, 2])]));
            assert_eq!(take(&mut graph, 8, None), Value::Null);
            graph["received"] = json!(ids(&[0, 1, 2]));
            assert_eq!(take(&mut graph, 2, None), json!(["units", ids(&[3, 5])]));
            assert_eq!(take(&mut graph, 2, None), json!(["units", ids(&[4, 6])]));
        }

        #[test]
        fn narrow_joined_tail_projection_stops_when_a_shard_can_start() {
            let deps: &[&[usize]] = &[&[], &[0], &[0], &[1, 2], &[1], &[3, 4], &[4], &[5, 6]];
            let mut graph = example(deps, &[&[3], &[7]]);
            let mut done = Keys::new();
            let mut submitted = Vec::new();
            loop {
                let group = take(&mut graph, 8, None);
                if group.is_null() {
                    break;
                }
                if group[0] == "units" {
                    for k in group[1].as_array().unwrap() {
                        let name = k.as_str().unwrap();
                        for parent in graph["units"][name]["deps"].as_array().unwrap() {
                            assert!(done.contains(parent.as_str().unwrap()));
                        }
                        assert!(done.insert(name.to_owned()));
                    }
                    graph["received"] = json!(done);
                }
                submitted.push(group);
            }
            assert_eq!(submitted[0], json!(["units", ids(&[0, 1, 2, 3])]));
            assert_eq!(submitted[1], json!(["shards", [0]]));
            assert_eq!(submitted.last().unwrap(), &json!(["shards", [1]]));
            assert_eq!(done, (0..8).map(key).collect::<Keys>());
        }

        #[test]
        fn serial_prefix_larger_plan_preserves_batch_cap_and_shard_boundary() {
            let mut deps: Vec<&[usize]> = vec![&[], &[0], &[0], &[1, 2], &[3], &[3], &[4, 5]];
            deps.extend([&[6][..]; 10]);
            for cap in [5, 8] {
                let mut graph = example(&deps, if cap == 5 { &[] } else { &[&[3]] });
                assert_eq!(
                    take(&mut graph, cap, None),
                    json!(["units", ids(&[0, 1, 2, 3])])
                );
                graph["received"] = json!(ids(&[0, 1, 2, 3]));
                if cap == 8 {
                    assert_eq!(take(&mut graph, cap, None), json!(["shards", [0]]));
                }
                assert_eq!(
                    take(&mut graph, cap, None),
                    json!(["units", ids(&[4, 5, 6])])
                );
            }
        }

        #[test]
        fn narrow_tail_waits_for_active_units_and_keeps_parallel_batches() {
            let mut deps: Vec<&[usize]> = vec![&[], &[0], &[0], &[1, 2]];
            deps.extend([&[3][..]; 6]);
            let next = [4, 5, 6, 7, 8, 9];
            deps.extend(next.chunks(1));
            deps.push(&[]);
            let mut busy = example(&deps, &[]);
            assert_eq!(
                busy["waiting"].as_array_mut().unwrap().pop(),
                Some(json!(key(16)))
            );
            assert_eq!(take(&mut busy, 16, None), json!(["units", ids(&[0])]));
            let mut graph = example(&deps[..16], &[]);
            assert_eq!(
                take(&mut graph, 16, None),
                json!(["units", ids(&[0, 1, 2, 3])])
            );
            graph["received"] = json!(ids(&[0, 1, 2, 3]));
            let mut rest = Keys::new();
            for _ in 0..2 {
                let group = take(&mut graph, 16, None);
                assert_eq!(group[0], "units");
                for k in group[1].as_array().unwrap() {
                    assert!(rest.insert(k.as_str().unwrap().to_owned()));
                }
            }
            assert_eq!(rest, (4..16).map(key).collect::<Keys>());
        }

        #[test]
        fn wide_batches_share_setup_across_more_than_64_children() {
            let mut graph = example(&[&[][..]; 600], &[]);
            let mut taken = Keys::new();
            for n in 0..75 {
                let group = take(&mut graph, 8, Some(500 - n));
                assert_eq!(group[0], "units");
                let batch = group[1].as_array().unwrap();
                assert_eq!(batch.len(), 8);
                for k in batch {
                    assert!(taken.insert(k.as_str().unwrap().to_owned()));
                }
            }
            assert_eq!(taken, (0..600).map(key).collect::<Keys>());
            assert_eq!(take(&mut graph, 8, Some(425)), Value::Null);
        }

        fn blocked(roots: usize, children: usize) -> Value {
            let parents: Vec<_> = (0..children).map(|i| i % roots).collect();
            let mut deps: Vec<&[usize]> = vec![&[]; roots];
            deps.extend(parents.chunks(1));
            example(&deps, &[])
        }

        #[test]
        fn many_waiting_successors_do_not_force_single_unit_runners() {
            let mut graph = blocked(12, 120);
            for first in [0, 4, 8] {
                let expected: Vec<_> = (first..first + 4).map(key).collect();
                assert_eq!(take(&mut graph, 8, Some(500)), json!(["units", expected]));
            }
            assert_eq!(take(&mut graph, 8, None), Value::Null);
        }
        #[test]
        fn three_unit_batches_fill_before_dispatch_without_waiting_for_blocked_work() {
            let mut graph = blocked(8, 32);
            for batch in [&[0, 1, 2][..], &[3, 4, 5], &[6, 7]] {
                assert_eq!(take(&mut graph, 3, None), json!(["units", ids(batch)]));
            }
            assert_eq!(take(&mut graph, 3, None), Value::Null);
        }
    }
}
