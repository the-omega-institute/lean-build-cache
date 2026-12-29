//! Build compiler units and immutable checkpoint addresses before worker recovery.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(available => ensures
    available >= 1,
    workers > 1 && reserved ==> available == workers - 1,
    workers > 0 && !reserved ==> available == workers,
    workers <= 1 ==> available == 1
))]
fn slots(workers: usize, reserved: bool) -> usize {
    if workers <= 1 {
        1
    } else if reserved {
        workers - 1
    } else {
        workers
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(keep => ensures
    keep == (!same && !indirect)
))]
fn direct_edge(same: bool, indirect: bool) -> bool {
    !same && !indirect
}

#[cfg_attr(verus_keep_ghost,verus_spec(flush => ensures flush == (count >= 32)))]
fn full(count: usize) -> bool {
    count >= 32
}

pub mod runtime {
    use super::*;
    #[cfg(not(verus_keep_ghost))]
    use crate::staged_compiler::runtime::fingerprint;
    #[cfg(not(verus_keep_ghost))]
    use base64::{Engine, engine::general_purpose::STANDARD};
    #[cfg(not(verus_keep_ghost))]
    use flate2::{Compression, write::ZlibEncoder};
    #[cfg(not(verus_keep_ghost))]
    use serde::Deserialize;
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use std::{error::Error, ffi::OsStr, fs, io::Write, process::ExitCode};

    #[cfg(not(verus_keep_ghost))]
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    #[cfg(not(verus_keep_ghost))]
    type Rows = BTreeMap<String, Value>;
    use std::collections::{BTreeMap, BTreeSet};
    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;

    #[cfg(not(verus_keep_ghost))]
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Selection {
        plan: Value,
        graph: Graph,
        cold: Names,
        seeds: Value,
        foundation: Names,
        basis: Names,
    }
    #[cfg(not(verus_keep_ghost))]
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        selection: Selection,
        modules: Rows,
        workers: usize,
    }

    #[cfg(not(verus_keep_ghost))]
    fn fronts(graph: &Graph) -> Result<Vec<Names>> {
        let mut counts = BTreeMap::new();
        let mut children: BTreeMap<_, Vec<_>> = BTreeMap::new();
        let mut ready = Names::new();
        for (n, deps) in graph {
            counts.insert(n, deps.len());
            if deps.is_empty() {
                ready.insert(n.clone());
            }
            for dep in deps {
                if !graph.contains_key(dep) {
                    return Err("unknown compiler dependency".into());
                }
                children.entry(dep).or_default().push(n);
            }
        }
        let mut levels = Vec::new();
        let mut visited = 0;
        while !ready.is_empty() {
            let level = std::mem::take(&mut ready);
            visited += level.len();
            for n in &level {
                if let Some(next) = children.get(n) {
                    for child in next {
                        let count = counts.get_mut(child).ok_or("missing child")?;
                        *count -= 1;
                        if *count == 0 {
                            ready.insert((*child).clone());
                        }
                    }
                }
            }
            levels.push(level);
        }
        if visited != graph.len() {
            return Err("cyclic compiler schedule".into());
        }
        Ok(levels)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait ScheduleOps: Sized {


        fn ceil(n:usize,d:usize) -> (r: usize)
            requires d>0, ensures r==(n+d-1)/(d as int);
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait ScheduleOps: Sized {
        fn ceil(n: usize, d: usize) -> usize;
    }

    #[cfg(not(verus_keep_ghost))]
    impl ScheduleOps for Graph {
        // verus-boundary 56966a350d08548ee661a70a513399daf5fdbed306ff8f85dbe53b5e4e65533f Use std usize::div_ceil with a verified positive divisor.
        fn ceil(n: usize, d: usize) -> usize {
            n.div_ceil(d)
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn split_count(width:int, workers:usize, reserved:bool) -> int {
        let capacity = if workers <= 1 {1int} else if reserved {workers-1} else {workers as int};
        let allocated = if width < capacity {width} else {capacity};
        let minimum = (width + 31) / 32;
        if allocated < minimum {minimum} else {allocated}
    }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(count =>
        requires width>0,
        ensures count == split_count(width as int,workers,reserved),
            1<=count<=width, width<=32*count,
    ))]
    fn parts<T: ScheduleOps>(width: usize, workers: usize, reserved: bool) -> usize {
        width.min(slots(workers, reserved)).max(T::ceil(width, 32))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(pair =>
        requires 1<=count<=width, width<=32*count,
        ensures
            pair.0 == width/count, pair.1 == width%count,
            count*pair.0 + pair.1 == width, pair.1<count,
            1<=pair.0<=32, pair.1>0 ==> pair.0<32,
    ))]
    fn sizes(width: usize, count: usize) -> (usize, usize) {
        #[cfg(verus_keep_ghost)]
        proof! {
            use vstd::arithmetic::div_mod::*;
            let n=width as int;
            let d=count as int;
            lemma_div_non_zero(n,d);
            lemma_div_is_ordered(n,d*32,d);
            lemma_div_multiples_vanish(32,d);
            lemma_fundamental_div_mod(n,d);
            if n/d==32 {assert(n%d==0);}
        }
        (width / count, width % count)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(size =>
        requires 1<=base<=32, extra>0 ==> base<32,
        ensures 1<=size<=32, size==if i<extra {base+1} else {base as int},
    ))]
    fn group_size(base: usize, extra: usize, i: usize) -> usize {
        base + if i < extra { 1 } else { 0 }
    }

    #[cfg(not(verus_keep_ghost))]
    fn groups(sel: &Selection, parents: &Graph, workers: usize) -> Result<Vec<Names>> {
        let foundation: Names = sel.foundation.intersection(&sel.cold).cloned().collect();
        let anchor = foundation.first();
        let owner = |n: &String| {
            if foundation.contains(n) {
                anchor.unwrap().clone()
            } else {
                n.clone()
            }
        };
        let mut edges = Graph::new();
        for n in &sel.cold {
            let key = owner(n);
            edges
                .entry(key.clone())
                .or_default()
                .extend(parents[n].iter().map(owner).filter(|d| d != &key));
        }
        let mut result = Vec::new();
        let mut narrow = Names::new();
        for mut ready in fronts(&edges)? {
            let reserved = anchor.is_some_and(|n| ready.remove(n));
            if reserved {
                if !narrow.is_empty() {
                    result.push(std::mem::take(&mut narrow));
                }
                result.push(foundation.clone());
            }
            if ready.len() == 1 {
                narrow.extend(ready);
                if full(narrow.len()) {
                    result.push(std::mem::take(&mut narrow));
                }
                continue;
            }
            if !narrow.is_empty() {
                result.push(std::mem::take(&mut narrow));
            }
            if ready.is_empty() {
                continue;
            }
            let count = parts::<Graph>(ready.len(), workers, reserved);
            let (size, extra) = sizes(ready.len(), count);
            let mut it = ready.into_iter();
            for i in 0..count {
                result.push(it.by_ref().take(group_size(size, extra, i)).collect());
            }
        }
        if !narrow.is_empty() {
            result.push(narrow);
        }
        Ok(result)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn byte_at(bytes:Seq<u8>, j:int)->u8 {
        if 0 <= j < bytes.len() {bytes[j]} else {0}
    }

    spec fn flag(i:usize)->u8 { 1u8 << (i%8) }
    }

    #[derive(Default)]
    struct Mask(Vec<u8>);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl Mask {
        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            final(self).0.len() == if old(self).0.len() < len {len} else {old(self).0.len()},
            forall|j:int| 0<=j<final(self).0.len() ==> (#[trigger] final(self).0@[j]) == byte_at(old(self).0@,j),
        ))]
        fn grow(&mut self, len: usize) {
            if self.0.len() < len {
                self.0.resize(len, 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j:int| 0<=j<self.0.len() implies (#[trigger] self.0@[j]) == byte_at(old(self).0@,j) by {
                        if j<old(self).0.len() {assert(self.0@.take(old(self).0.len() as int)[j] == self.0@[j]);}
                    }
                }
            }
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            final(self).0.len() == if old(self).0.len() <= i/8 {i/8+1} else {old(self).0.len() as int},
            forall |j:int| 0<=j<final(self).0.len() ==> (#[trigger] final(self).0@[j]) ==
                if j==i/8 {byte_at(old(self).0@,j) | flag(i)} else {byte_at(old(self).0@,j)},
        ))]
        fn add(&mut self, i: usize) {
            self.grow(i / 8 + 1);
            self.0[i / 8] |= 1u8 << (i % 8);
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(present => ensures
            present == (i/8<self.0.len() && self.0@[(i/8) as int] & flag(i) != 0),
        ))]
        fn contains(&self, i: usize) -> bool {
            i / 8 < self.0.len() && self.0[i / 8] & (1u8 << (i % 8)) != 0
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            final(self).0.len() == if old(self).0.len() < other.0.len() {other.0.len()} else {old(self).0.len()},
            forall |j:int| 0<=j<final(self).0.len() ==> (#[trigger] final(self).0@[j]) ==
                if j<other.0.len() {byte_at(old(self).0@,j) | other.0@[j]} else {old(self).0@[j]},
        ))]
        fn merge(&mut self, other: &Self) {
            self.grow(other.0.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant i<=other.0.len()<=self.0.len(),
                    self.0.len() == if old(self).0.len() < other.0.len() {other.0.len()} else {old(self).0.len()},
                    forall |j:int| 0<=j<self.0.len() ==> (#[trigger] self.0@[j]) ==
                        if j<i {byte_at(old(self).0@,j) | other.0@[j]} else {byte_at(old(self).0@,j)},
                decreases other.0.len()-i,
            ))]
            while i < other.0.len() {
                self.0[i] |= other.0[i];
                i += 1;
            }
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            final(self).0.len()<=old(self).0.len(),
            final(self).0@ == old(self).0@.take(final(self).0.len() as int),
            final(self).0.len()>0 ==> final(self).0@.last()!=0,
            forall|j:int| final(self).0.len()<=j<old(self).0.len() ==> (#[trigger] old(self).0@[j])==0,
        ))]
        fn trim(&mut self) {
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant self.0.len()<=old(self).0.len(),
                    self.0@ == old(self).0@.take(self.0.len() as int),
                    forall|j:int| self.0.len()<=j<old(self).0.len() ==> (#[trigger] old(self).0@[j])==0,
                decreases self.0.len(),
            ))]
            while !self.0.is_empty() && self.0[self.0.len() - 1] == 0 {
                self.0.pop();
            }
        }

        #[cfg(not(verus_keep_ghost))]
        // verus-boundary 42e352e766ea0124171efdeff88e6caef3d624e84c06859d7d3a8c8d881a2b4a After verified trailing-zero removal, apply flate2 zlib fast and standard base64, propagating I/O errors.
        fn encode(mut self) -> Result<String> {
            self.trim();
            let mut z = ZlibEncoder::new(Vec::new(), Compression::fast());
            z.write_all(&self.0)?;
            Ok(STANDARD.encode(z.finish()?))
        }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn scheduled(selection: Value, modules: &Value, workers: usize) -> Result<Value> {
        schedule(Request {
            selection: serde_json::from_value(selection)?,
            modules: serde_json::from_value(modules.clone())?,
            workers,
        })
    }

    #[cfg(not(verus_keep_ghost))]
    fn schedule(req: Request) -> Result<Value> {
        let Request {
            selection: sel,
            modules,
            workers,
        } = req;
        let targets = sel.plan["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        let mathlib = sel.plan["mathlib"].as_str().ok_or("missing mathlib")?;
        let names: Vec<_> = sel.graph.keys().collect();
        if workers == 0
            || sel.plan["kind"] != "compiler"
            || !targets.keys().eq(sel.graph.keys())
            || names
                .iter()
                .any(|n| !modules.contains_key(*n) || !targets[*n]["key"].is_string())
            || !sel.basis.is_subset(&sel.foundation)
            || sel.cold.iter().any(|n| !sel.graph.contains_key(n))
        {
            return Err("invalid compiler schedule inputs".into());
        }
        let ordinal: BTreeMap<_, _> = names.iter().enumerate().map(|(i, n)| (*n, i)).collect();
        let mut closure = BTreeMap::<String, Mask>::new();
        let mut parents = Graph::new();
        let mut identities = BTreeMap::<String, String>::new();
        let mut foundation = Names::new();
        let mut scope = Mask::default();
        for n in fronts(&sel.graph)?.into_iter().flatten() {
            let mut mask = Mask::default();
            mask.add(ordinal[&n]);
            let mut cold = Names::new();
            for d in &sel.graph[&n] {
                mask.merge(&closure[d]);
                if sel.cold.contains(d) {
                    cold.insert(d.clone());
                } else {
                    cold.extend(parents[d].iter().cloned());
                }
            }
            let archive = if let Some(addr) = sel.seeds["owners"].get(&n) {
                let addr = addr.as_str().ok_or("invalid seed address")?;
                Some(
                    sel.seeds["rows"][addr]["sha256"]
                        .as_str()
                        .ok_or("missing seed archive digest")?,
                )
            } else {
                None
            };
            let inputs: Vec<_> = sel.graph[&n].iter().map(|d| (d, &identities[d])).collect();
            let identity = fingerprint(&json!([targets[&n]["key"], archive, inputs]))?;
            identities.insert(n.clone(), identity);
            if sel.basis.contains(&n) {
                scope.merge(&mask);
            }
            closure.insert(n.clone(), mask);
            parents.insert(n, cold);
        }
        for n in &names {
            if scope.contains(ordinal[n]) {
                foundation.insert((*n).clone());
            }
        }
        if foundation != sel.foundation {
            return Err("compiler foundation differs from closure".into());
        }
        let basis_context = fingerprint(&json!(
            foundation
                .iter()
                .map(|n| (n, &identities[n]))
                .collect::<Vec<_>>()
        ))?;
        let groups = groups(&sel, &parents, workers)?;
        let mut units = Rows::new();
        let mut catalog = Rows::new();
        let mut keys = Vec::<String>::new();
        let mut owners = BTreeMap::<&String, usize>::new();
        let mut ancestors = Vec::<Mask>::new();
        let mut successors = vec![Names::new(); groups.len()];
        for (i, members) in groups.iter().enumerate() {
            let include_basis = !sel.basis.is_disjoint(members);
            let inputs: BTreeMap<_, _> = members.iter().map(|n| (n, &targets[n]["key"])).collect();
            let context = fingerprint(&json!([
                members
                    .iter()
                    .map(|n| (n, &identities[n]))
                    .collect::<Vec<_>>(),
                include_basis.then_some(&basis_context)
            ]))?;
            let key = fingerprint(&json!([
                "lean-compiler-unit-v3",
                mathlib,
                inputs.iter().collect::<Vec<_>>(),
                context
            ]))?;
            let asset = format!("compiler-unit-{key}.tar.gz");
            let mut restore = Mask::default();
            if include_basis {
                restore.merge(&scope);
            }
            let mut roots = members.clone();
            let extra = members.iter().any(|n| {
                modules[n]["extra_builds"]
                    .as_array()
                    .is_some_and(|a| !a.is_empty())
            });
            for n in members {
                owners.insert(n, i);
                restore.merge(&closure[n]);
                if !extra {
                    for d in &sel.graph[n] {
                        roots.remove(d);
                    }
                }
            }
            let mut candidates = BTreeSet::new();
            for n in members {
                let j = ordinal[n];
                restore.0[j / 8] &= !(1 << (j % 8));
                for d in &parents[n] {
                    candidates.insert(
                        *owners
                            .get(d)
                            .ok_or("compiler prerequisite scheduled too late")?,
                    );
                }
            }
            let mut indirect = Mask::default();
            for &d in &candidates {
                if d != i {
                    indirect.merge(&ancestors[d]);
                }
            }
            let mut deps = Names::new();
            for &d in &candidates {
                if direct_edge(d == i, indirect.contains(d)) {
                    deps.insert(keys[d].clone());
                    successors[d].insert(key.clone());
                }
            }
            for d in candidates {
                if d != i {
                    indirect.add(d);
                }
            }
            ancestors.push(indirect);
            units.insert(key.clone(),json!({"key":asset,"asset":asset,"fingerprint":key,"members":members,
                "artifact_kind":"compiler","context":context,"restore":restore.encode()?,"deps":deps,"roots":roots}));
            catalog.insert(
                key.clone(),
                json!({"inputs":inputs,"context":context,"deps":deps}),
            );
            keys.push(key);
        }
        for (key, next) in keys.into_iter().zip(successors).rev() {
            let rank = 1 + next
                .iter()
                .filter_map(|k| units[k]["rank"].as_u64())
                .max()
                .unwrap_or(0);
            let unit = units.get_mut(&key).ok_or("missing compiler unit")?;
            unit["rank"] = json!(rank);
            unit["next"] = json!(next);
        }
        let checkpoint = (!catalog.is_empty())
            .then(|| json!({"format":"compiler-checkpoints-v3","mathlib":mathlib,"units":catalog}));
        Ok(
            json!({"coherent":true,"names":names,"units":units,"seeds":sel.seeds,"catalog":checkpoint}),
        )
    }
    #[cfg(not(verus_keep_ghost))]
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { schedule(serde_json::from_slice(&fs::read(path)?)?) };
        match request() {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler schedule: {e}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::io::Read;

        fn names(xs: &[&str]) -> Names {
            xs.iter().map(|s| s.to_string()).collect()
        }

        fn layers(rows: Value) -> std::result::Result<Vec<Names>, String> {
            let graph: Graph = serde_json::from_value(rows).unwrap();
            fronts(&graph).map_err(|e| e.to_string())
        }

        #[test]
        fn missing_edges_win_over_cycles_and_levels_wait_for_every_parent() {
            assert_eq!(layers(json!({})), Ok(vec![]));
            assert_eq!(
                layers(json!({"C":["A","B","A"],"A":[],"B":["A"],"D":[]})),
                Ok(vec![names(&["A", "D"]), names(&["B"]), names(&["C"])])
            );
            for g in [json!({"A":["A"]}), json!({"A":[],"B":["C"],"C":["B"]})] {
                assert_eq!(layers(g).unwrap_err(), "cyclic compiler schedule");
            }
            assert_eq!(
                layers(json!({"A":["A"],"B":["missing"]})).unwrap_err(),
                "unknown compiler dependency"
            );
        }

        fn grouped(parents: &Graph, foundation: Names, workers: usize) -> Vec<Names> {
            let sel = Selection {
                plan: Value::Null,
                graph: Graph::new(),
                cold: parents.keys().cloned().collect(),
                seeds: Value::Null,
                foundation,
                basis: Names::new(),
            };
            groups(&sel, parents, workers).unwrap()
        }

        #[test]
        fn a_reserved_front_removes_only_its_anchor_and_rebalances_the_rest() {
            let parents: Graph = serde_json::from_value(
                json!({"F":[],"G":["F"],"A":[],"B":[],"C":[],"D":[],"E":[],"Z":["G","E"]}),
            )
            .unwrap();
            let foundation = names(&["F", "G", "warm"]);
            assert_eq!(
                grouped(&parents, foundation.clone(), 3),
                [
                    names(&["F", "G"]),
                    names(&["A", "B", "C"]),
                    names(&["D", "E"]),
                    names(&["Z"])
                ]
            );
            assert_eq!(
                grouped(&parents, foundation, 1),
                [
                    names(&["F", "G"]),
                    names(&["A", "B", "C", "D", "E"]),
                    names(&["Z"])
                ]
            );
        }

        #[test]
        fn narrow_runs_flush_before_parallel_work_and_at_32() {
            let mut parents = Graph::new();
            let mut prev = Names::new();
            for i in 0..33 {
                let key = format!("M{i:02}");
                parents.insert(key.clone(), prev);
                prev = Names::from([key]);
            }
            parents.insert("X".into(), prev.clone());
            parents.insert("Y".into(), prev);
            assert_eq!(
                grouped(&parents, Names::new(), 2),
                [
                    (0..32).map(|i| format!("M{i:02}")).collect(),
                    names(&["M32"]),
                    names(&["X"]),
                    names(&["Y"])
                ]
            );
        }

        #[test]
        fn wide_fronts_split_in_key_order_even_with_one_worker() {
            let rows: Graph = (0..65)
                .map(|i| (format!("M{i:02}"), Names::new()))
                .collect();
            assert_eq!(
                grouped(&rows, Names::new(), 1),
                [0..22, 22..44, 44..65].map(|r| r.map(|i| format!("M{i:02}")).collect::<Names>())
            );
            assert_eq!(grouped(&rows, Names::new(), usize::MAX).len(), 65);
            assert_eq!(
                grouped(&rows, rows.keys().cloned().collect(), 4),
                [rows.keys().cloned().collect::<Names>()]
            );
        }

        #[test]
        fn masks_preserve_all_other_bits_and_strip_only_trailing_zero_bytes() {
            let mut mask = Mask::default();
            for i in [0, 7, 8, 31, 32, 64, 7] {
                mask.add(i);
            }
            assert_eq!(mask.0, [129, 1, 0, 128, 1, 0, 0, 0, 1]);
            for i in 0..80 {
                assert_eq!(mask.contains(i), [0, 7, 8, 31, 32, 64].contains(&i));
            }
            assert!(!mask.contains(usize::MAX));
            let mut other = Mask(vec![2, 4, 0]);
            other.merge(&mask);
            mask.merge(&other);
            assert_eq!(mask.0, [131, 5, 0, 128, 1, 0, 0, 0, 1]);
            assert_eq!(mask.0, other.0);
            mask.0.extend([0, 0]);
            let wire = STANDARD.decode(mask.encode().unwrap()).unwrap();
            let mut restored = Vec::new();
            flate2::read::ZlibDecoder::new(wire.as_slice())
                .read_to_end(&mut restored)
                .unwrap();
            assert_eq!(restored, other.0);
            assert_eq!(
                Mask(vec![0; 8]).encode().unwrap(),
                Mask::default().encode().unwrap()
            );
        }
    }
}
