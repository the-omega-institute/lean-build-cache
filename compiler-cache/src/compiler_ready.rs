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
    use vstd::{map::assert_maps_equal_internal, std_specs::iter::IteratorSpec};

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

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Snapshot: Sized {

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
            ensures r.remaining() == Self::rows(rows);
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Snapshot: Sized {
        fn collect_keys(keys: Vec<String>) -> Keys;
        fn disjoint(left: &Keys, right: &Keys) -> bool;
        fn known(units: &Units, key: &String) -> bool;
        fn append(rows: &mut Successors, parent: &String, child: &String) -> ();
        fn keys(keys: &Keys) -> std::collections::btree_set::Iter<'_, String>;
        fn entries(rows: &Units) -> std::collections::btree_map::Iter<'_, String, Unit>;
    }

    #[cfg(not(verus_keep_ghost))]
    impl Snapshot for Value {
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
                && waiting.deep_view().disjoint(received.deep_view())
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

        #[cfg(not(verus_keep_ghost))]
        fn batch(&self, waiting: &Keys, receipts: &Keys, slots: usize) -> Vec<String> {
            let mut ready: Vec<_> = waiting
                .iter()
                .filter(|key| self.units[*key].deps.is_subset(receipts))
                .collect();
            if ready.is_empty() {
                return Vec::new();
            }
            ready.sort_unstable_by_key(|k| (Reverse(self.units[*k].rank), *k));
            let runners = waiting.len().div_ceil(self.cap).min(slots);
            let target = batch_target(self.cap, ready.len().div_ceil(runners));
            let mut selected = Vec::new();
            let mut available = receipts.clone();
            for root in ready {
                let mut key = root;
                loop {
                    selected.push(key.clone());
                    available.insert(key.clone());
                    if selected.len() == self.cap {
                        break;
                    }
                    let Some([child]) = self.successors.get(key).map(Vec::as_slice) else {
                        break;
                    };
                    if !waiting.contains(child)
                        || available.contains(child)
                        || !self.units[child].deps.is_subset(&available)
                    {
                        break;
                    }
                    key = child;
                }
                if selected.len() >= target {
                    break;
                }
            }
            selected
        }

        // Coalesce whole waves only until another worker or a physical lane can start.
        #[cfg(not(verus_keep_ghost))]
        fn serial_prefix(
            &self,
            mut waiting: Keys,
            mut received: Keys,
            slots: usize,
            lanes: &Lanes,
        ) -> Vec<String> {
            let mut prefix = Vec::new();
            while !waiting.is_empty() && prefix.len() < self.cap {
                let batch = self.batch(&waiting, &received, slots);
                for key in &batch {
                    waiting.remove(key);
                }
                let parallel = waiting
                    .iter()
                    .any(|key| self.units[key].deps.is_subset(&received));
                if !can_extend(prefix.len(), batch.len(), self.cap, parallel) {
                    break;
                }
                received.extend(batch.iter().cloned());
                prefix.extend(batch);
                if lanes.values().any(|deps| deps.is_subset(&received)) {
                    break;
                }
            }
            let keys: Keys = prefix.iter().cloned().collect();
            if prefix
                .iter()
                .any(|k| self.units[k].deps.intersection(&keys).nth(1).is_some())
            {
                prefix
            } else {
                Vec::new()
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    fn select(req: Request) -> Result<Vec<Value>, Box<dyn Error>> {
        let (shard_size, limit) = (req.shard_size, req.limit);
        let (graph, mut waiting, mut received, mut lanes, mut slots, omega) = admit::<Value>(req)?;
        let mut result = Vec::new();
        while omega || (result.len() < limit && slots > 0) {
            let ready: Vec<_> = lanes
                .iter()
                .filter(|(_, deps)| deps.is_subset(&received))
                .take(shard_size)
                .map(|(id, _)| *id)
                .collect();
            if ready.is_empty() {
                if waiting.is_empty() {
                    break;
                }
                let mut group = Vec::new();
                if !omega
                    && graph
                        .units
                        .keys()
                        .all(|k| received.contains(k) || waiting.contains(k))
                {
                    group = graph.serial_prefix(waiting.clone(), received.clone(), slots, &lanes);
                }
                if group.is_empty() {
                    group = graph.batch(&waiting, &received, slots);
                }
                if group.is_empty() {
                    if omega {
                        return Err("Omega assignment lacks prerequisite receipts".into());
                    }
                    break;
                }
                for key in &group {
                    waiting.remove(key);
                }
                if omega {
                    received.extend(group.iter().cloned());
                }
                result.push(json!(["units", group]));
            } else {
                for lane in &ready {
                    lanes.remove(lane);
                }
                result.push(json!(["shards", ready]));
            }
            if !omega {
                slots -= 1;
            }
        }
        Ok(result)
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn dispatch(graph: Value) -> Result<Vec<Value>, Box<dyn Error>> {
        select(serde_json::from_value(graph)?)
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(input: &OsStr) -> ExitCode {
        let batches =
            || -> Result<_, Box<dyn Error>> { select(serde_json::from_slice(&fs::read(input)?)?) };
        match batches() {
            Ok(groups) => {
                println!("{}", Value::Array(groups));
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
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
    }
}
