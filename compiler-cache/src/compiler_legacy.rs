//! Select rows from previously validated generation checkpoint indexes.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (key@==expected@ && same_deps)
))]
fn matches(key: &[u8], expected: &[u8], same_deps: bool) -> bool {
    same_deps && equal_bytes(key, expected)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (digest@==prior@ && same_paths)
))]
fn consistent(digest: &[u8], prior: &[u8], same_paths: bool) -> bool {
    same_paths && equal_bytes(digest, prior)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (available && prerequisites==selected)
))]
fn usable(available: bool, prerequisites: usize, selected: usize) -> bool {
    available && prerequisites == selected
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!plugin && extra==0)
))]
fn compatible(plugin: bool, extra: usize) -> bool {
    !plugin && extra == 0
}

#[cfg(verus_keep_ghost)]
use crate::compiler_keys::runtime::KeyGraph;
use crate::compiler_keys::runtime::{ReadyGraph, dependency_order};
use crate::publication_policy::lowercase_hex;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

type Table<V> = BTreeMap<String, V>;
type Volumes = Table<u64>;
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Snapshot<V> {
    targets: Table<V>,
    volumes: Volumes,
}

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
type Edges=Map<Text,Seq<Text>>;
type Sizes=Map<Text,u64>;
type State<V>=(Map<Text,V>,Sizes);
trait Record:Sized{
    type Fault;
    type Graph:ReadyGraph<Fault=Self::Fault>;
    spec fn fields<T>(m:&Table<T>)->Map<Text,T>;
    spec fn item(&self,k:Text)->Self;
    spec fn text(&self)->Option<&str>;
    spec fn bad(k:Text)->Self::Fault;
    fn string(&self,k:&str)->(v:Option<&str>) ensures v==self.item(k@).text();
    fn invalid(k:&str)->(e:Self::Fault) ensures e==Self::bad(k@);
    fn empty<T>()->(m:Table<T>) ensures Self::fields(&m)==Map::empty();
    fn take(m:&mut Table<Self>,k:&str)->(v:Option<Self>)
        ensures v==lookup(Self::fields(old(m)),k@), Self::fields(final(m))==Self::fields(old(m)).remove(k@);
    fn put<T>(m:&mut Table<T>,k:&str,v:T)->(old_value:Option<T>)
        ensures old_value==lookup(Self::fields(old(m)),k@), Self::fields(final(m))==Self::fields(old(m)).insert(k@,v);
    fn size(m:&Volumes,k:&str)->(n:Option<u64>) ensures n==lookup(Self::fields(m),k@);
    fn has(m:&Table<Self>,k:&String)->(r:bool) ensures r==Self::fields(m).contains_key(k@);
    fn dependencies<'a>(g:&'a Self::Graph,k:&str)->(d:&'a Vec<String>)
        requires g.imports().contains_key(k@), ensures d.deep_view()==g.imports()[k@];
    fn error(msg:&'static str)->(e:Self::Fault) ensures e==Self::failure(msg@);
    spec fn failure(s:Text)->Self::Fault;
}
spec fn lookup<T>(m:Map<Text,T>,k:Text)->Option<T>{
    if m.contains_key(k){Some(m[k])}else{None}
}
spec fn hexadecimal(s:&str,n:int)->bool{
    s.spec_bytes().len()==n && forall |i:int|0<=i<n==>
        (48<=#[trigger] s.spec_bytes()[i]<=57 || 97<=s.spec_bytes()[i]<=102)
}
spec fn hash<V:Record>(v:&V,k:Text)->Result<&str,V::Fault>{
    match v.item(k).text(){Some(s) if hexadecimal(s,64)=>Ok(s),_=>Err(V::bad(k))}
}
spec fn view<V:Record>(s:&Snapshot<V>)->State<V>{
    (V::fields(&s.targets),V::fields(&s.volumes))
}
spec fn output<V:Record>(r:Result<Snapshot<V>,V::Fault>)->Result<State<V>,V::Fault>{
    match r{Ok(s)=>Ok(view(&s)),Err(e)=>Err(e)}
}
spec fn blank<V>()->State<V>{(Map::empty(),Map::empty())}
spec fn all_present<V>(d:Seq<Text>,selected:Map<Text,V>,n:int)->bool{
    forall|i:int|0<=i<n ==> selected.contains_key(#[trigger] d[i])
}
spec fn include<V>(s:State<V>,k:Text,row:V,v:Text,n:u64)->State<V>{
    (s.0.insert(k,row),s.1.insert(v,n))
}
spec fn closed_rows<V:Record>(xs:Seq<Text>,g:Edges,rows:Map<Text,V>,sizes:Sizes,s:State<V>)->Result<State<V>,V::Fault>
    decreases xs.len()
{
    if xs.len()==0 {Ok(s)} else {
        let k=xs[0];
        match lookup(rows,k){
            None=>closed_rows(xs.drop_first(),g,rows.remove(k),sizes,s),
            Some(row)=>match hash(&row,"volume"@){
                Err(e)=>Err(e),
                Ok(v)=>{
                    let next=if sizes.contains_key(v@) && all_present(g[k],s.0,g[k].len() as int)
                        {include(s,k,row,v@,sizes[v@])}else{s};
                    closed_rows(xs.drop_first(),g,rows.remove(k),sizes,next)
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Record: Sized {
    type Fault;
    type Graph: ReadyGraph<Fault = Self::Fault>;
    fn string(&self, k: &str) -> Option<&str>;
    fn invalid(k: &str) -> Self::Fault;
    fn empty<T>() -> Table<T>;
    fn take(m: &mut Table<Self>, k: &str) -> Option<Self>;
    fn put<T>(m: &mut Table<T>, k: &str, v: T) -> Option<T>;
    fn size(m: &Volumes, k: &str) -> Option<u64>;
    fn has(m: &Table<Self>, k: &String) -> bool;
    fn dependencies<'a>(g: &'a Self::Graph, k: &str) -> &'a Vec<String>;
    fn error(msg: &'static str) -> Self::Fault;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==hash(row,key@)))]
fn digest<'a, V: Record>(row: &'a V, key: &str) -> Result<&'a str, V::Fault> {
    if let Some(s) = row.string(key) {
        if lowercase_hex(s.as_bytes(), 64) {
            return Ok(s);
        }
    }
    Err(V::invalid(key))
}

// Count every occurrence, including repeated imports of the same name.
#[cfg_attr(verus_keep_ghost,verus_spec(n=>ensures
    n<=deps.len(), (n==deps.len())==all_present(deps.deep_view(),V::fields(selected),deps.len() as int),
))]
fn prerequisites<V: Record>(deps: &Vec<String>, selected: &Table<V>) -> usize {
    let mut i = 0;
    let mut n = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant n<=i<=deps.len(),(n==i)==all_present(deps.deep_view(),V::fields(selected),i as int),
        decreases deps.len()-i,
    ))]
    while i < deps.len() {
        if V::has(selected, &deps[i]) {
            n += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(deps.deep_view()[i as int]==deps@[i as int]@);
            assert(all_present(deps.deep_view(),V::fields(selected),i+1) == (n==i+1));
        }
        i += 1;
    }
    n
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires order.deep_view().to_set()==graph.imports().dom(),
    ensures output(out)==closed_rows(order.deep_view(),graph.imports(),V::fields(&rows),V::fields(volumes),blank()),
))]
fn closure<V: Record>(
    order: &[&str],
    graph: &V::Graph,
    rows: Table<V>,
    volumes: &Volumes,
) -> Result<Snapshot<V>, V::Fault> {
    let mut done = Snapshot {
        targets: V::empty(),
        volumes: V::empty(),
    };
    let mut left = rows;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(order.deep_view().skip(0),order.deep_view());}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=order.len(),order.deep_view().to_set()==graph.imports().dom(),
            closed_rows(order.deep_view().skip(i as int),graph.imports(),V::fields(&left),V::fields(volumes),view(&done))
            ==closed_rows(order.deep_view(),graph.imports(),V::fields(&rows),V::fields(volumes),blank()),
        decreases order.len()-i,
    ))]
    while i < order.len() {
        let name = order[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let xs=order.deep_view();
            assert(xs[i as int]==name@);
            assert(xs.to_set().contains(xs[i as int]));
            vstd::assert_seqs_equal!(xs.skip(i as int).drop_first(),xs.skip(i+1));
        }
        if let Some(row) = V::take(&mut left, name) {
            let volume = digest(&row, "volume")?;
            let deps = V::dependencies(graph, name);
            let complete = prerequisites(deps, &done.targets);
            let size = V::size(volumes, volume);
            if usable(size.is_some(), deps.len(), complete) {
                let Some(n) = size else {
                    return Err(V::error("missing selected volume"));
                };
                V::put(&mut done.volumes, volume, n);
                V::put(&mut done.targets, name, row);
            }
        }
        i += 1;
    }
    Ok(done)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::publication_policy::commit_id;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, ffi::OsStr, fs, process::ExitCode};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Rows = BTreeMap<String, Value>;
    impl Record for Value {
        type Fault = Box<dyn std::error::Error>;
        type Graph = Table<Vec<String>>;
        // verus-boundary 4c56b5dff8d757bc2e510029126a1c946a51328f1220bc8d76fc8893e691310a Observe serde_json string indexing and the original as_str projection.
        fn string(&self, k: &str) -> Option<&str> {
            self[k].as_str()
        }
        // verus-boundary 854f0e021bee7ab008a86db0c6da0b116e9ec82a368f2ce71c470f1453c4a8b2 Format the original digest error using the supplied field name.
        fn invalid(k: &str) -> Self::Fault {
            format!("invalid legacy {k}").into()
        }
        // verus-boundary f06fa5551ac6e7e946900ac46cf979bc4807d09e7ba883fb5dd9fc8fd366f484 Allocate an empty native BTreeMap.
        fn empty<T>() -> Table<T> {
            Table::new()
        }
        // verus-boundary a655cf82048e5d7a55185f236ca7d5716c6a775e522fbf7a5573108e31861842 Remove one native map entry by borrowed string content.
        fn take(m: &mut Table<Self>, k: &str) -> Option<Self> {
            m.remove(k)
        }
        // verus-boundary 9f788c3c51d5ab87d2f9494f2416b83efd0f46bef80d314202eba7b92297d9d5 Store a native entry by string content and return the displaced value.
        fn put<T>(m: &mut Table<T>, k: &str, v: T) -> Option<T> {
            m.insert(k.to_owned(), v)
        }
        // verus-boundary 8890f5b58110aa488fabda5aad686d9d0a63c7b8583522c5ac688d45790925df Read and copy a native map size by borrowed volume name.
        fn size(m: &Volumes, k: &str) -> Option<u64> {
            m.get(k).copied()
        }
        // verus-boundary dd9bb51264e6b536a0d45827b8c23d0addfa01381a14f876a47b89e61de3accd Observe native string-key membership without consuming the row.
        fn has(m: &Table<Self>, k: &String) -> bool {
            m.contains_key(k)
        }
        // verus-boundary 2134c395510a2a5bfde5d7b2a1676a9b616974c322eeb3d354b908ea4c1571c4 Borrow the dependency vector at a key covered by the graph order.
        fn dependencies<'a>(g: &'a Self::Graph, k: &str) -> &'a Vec<String> {
            &g[k]
        }
        // verus-boundary d343ca18d69f9efc3928ccc7d1747c595c4870e81a59475412e0ce2cba16b5e0 Box the original static diagnostic without changing it.
        fn error(msg: &'static str) -> Self::Fault {
            msg.into()
        }
    }
    #[derive(Deserialize)]
    pub(crate) struct Request {
        source: String,
        targets: Rows,
        modules: Rows,
        snapshots: Vec<Snapshot<Value>>,
        confirmed: Volumes,
    }
    // Check all matching receipts before consulting remote presence. Eviction
    // cannot resolve a contradiction between two recorded outputs.
    pub(crate) fn select(
        req: Request,
        confirm: impl FnOnce(&Volumes) -> Result<Volumes>,
    ) -> Result<Value> {
        let Request {
            source,
            targets,
            modules,
            snapshots,
            ..
        } = req;
        if !commit_id(source.as_bytes()) {
            return Err("invalid legacy source".into());
        }
        let mut graph = BTreeMap::new();
        for (name, row) in &targets {
            digest(row, "key")?;
            let deps: Vec<String> = serde_json::from_value(row["deps"].clone())?;
            graph.insert(name.clone(), deps);
        }
        let order = dependency_order(&graph)?;
        let mut rows = Rows::new();
        let mut sizes = Volumes::new();
        for snapshot in snapshots {
            for (name, row) in snapshot.targets {
                let Some(expected) = targets.get(&name) else {
                    continue;
                };
                if !matches(
                    digest(&row, "key")?.as_bytes(),
                    digest(expected, "key")?.as_bytes(),
                    row["deps"] == expected["deps"],
                ) {
                    continue;
                }
                let sha = digest(&row, "sha256")?;
                if !row["paths"]
                    .as_array()
                    .is_some_and(|a| !a.is_empty() && a.iter().all(Value::is_string))
                {
                    return Err("missing legacy artifact paths".into());
                }
                if let Some(previous) = rows.get(&name) {
                    if !consistent(
                        sha.as_bytes(),
                        digest(previous, "sha256")?.as_bytes(),
                        row["paths"] == previous["paths"],
                    ) {
                        return Err("conflicting legacy payloads".into());
                    }
                }
                let volume = digest(&row, "volume")?;
                let size = *snapshot
                    .volumes
                    .get(volume)
                    .ok_or("missing legacy volume")?;
                if !(1..=1536 * 1024 * 1024).contains(&size)
                    || sizes
                        .insert(volume.to_owned(), size)
                        .is_some_and(|old| old != size)
                {
                    return Err("invalid or conflicting volume size".into());
                }
                rows.insert(name, row);
            }
        }
        let first = closure(&order, &graph, rows, &sizes)?;
        let mut confirmed = confirm(&first.volumes)?;
        confirmed.retain(|v, size| first.volumes.get(v) == Some(size));
        let checked = closure(&order, &graph, first.targets, &confirmed)?;
        let mut selected = Rows::new();
        let mut used = Volumes::new();
        for (name, row) in checked.targets {
            let m = modules.get(&name).ok_or("missing legacy module")?;
            if compatible(
                m["plugin_input"].as_bool().ok_or("missing plugin flag")?,
                m["extra_builds"]
                    .as_array()
                    .ok_or("missing extra builds")?
                    .len(),
            ) {
                let volume = digest(&row, "volume")?;
                used.insert(volume.to_owned(), checked.volumes[volume]);
                selected.insert(name, row);
            }
        }
        Ok(json!({"source":source,"targets":selected,"volumes":used}))
    }

    pub fn run(path: &OsStr) -> ExitCode {
        let execute = || -> Result<Value> {
            let mut req: Request = serde_json::from_slice(&fs::read(path)?)?;
            let confirmed = std::mem::take(&mut req.confirmed);
            select(req, |_| Ok(confirmed))
        };
        match execute() {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("legacy compiler inputs: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        fn row(k: &str, volume: &str, deps: Value) -> Value {
            json!({"key":k.repeat(64),"sha256":k.repeat(64),"volume":volume.repeat(64),"deps":deps,"paths":[format!("{k}.olean")],"bytes":3,"offset":0})
        }
        fn sample() -> Value {
            let a = row("a", "c", json!([]));
            let b = row("b", "d", json!(["A"]));
            let volumes = json!({("c".repeat(64)):3,("d".repeat(64)):4});
            let module = json!({"plugin_input":false,"extra_builds":[]});
            json!({"source":"f".repeat(40),"targets":{"A":{"key":a["key"],"deps":[]},"B":{"key":b["key"],"deps":["A"]}},
                "snapshots":[{"targets":{"A":a,"B":b},"volumes":volumes}],"modules":{"A":module,"B":module},"confirmed":volumes})
        }
        fn request(v: Value) -> Request {
            serde_json::from_value(v).unwrap()
        }
        fn local(v: Value) -> Result<Value> {
            let req = request(v);
            let sizes = req.confirmed.clone();
            select(req, |_| Ok(sizes))
        }
        #[test]
        fn closure_drops_evicted_parents_and_counts_repeated_prerequisites() {
            let mut v = sample();
            v["targets"]["B"]["deps"] = json!(["A", "A"]);
            v["snapshots"][0]["targets"]["B"]["deps"] = json!(["A", "A"]);
            let all = local(v.clone()).unwrap();
            assert_eq!(all["targets"], v["snapshots"][0]["targets"]);
            assert_eq!(all["volumes"], v["confirmed"]);
            assert_eq!(all["source"], v["source"]);
            v["confirmed"] = json!({("d".repeat(64)):4});
            assert_eq!(local(v.clone()).unwrap()["targets"], json!({}));
            v["confirmed"] = json!({("c".repeat(64)):3});
            let found = local(v.clone()).unwrap();
            assert_eq!(
                found["targets"],
                json!({"A":v["snapshots"][0]["targets"]["A"]})
            );
            assert_eq!(found["volumes"], v["confirmed"]);
        }
        #[test]
        fn closure_validates_volume_text_before_unavailable_rows_and_skips_missing_names() {
            let mut v = sample();
            v["snapshots"][0]["targets"]
                .as_object_mut()
                .unwrap()
                .remove("A");
            let req = request(v);
            let graph: Table<Vec<String>> =
                BTreeMap::from([("A".into(), vec![]), ("B".into(), vec!["A".to_owned()])]);
            let order = dependency_order(&graph).unwrap();
            let mut rows = req.snapshots.into_iter().next().unwrap().targets;
            assert!(
                closure(&order, &graph, rows.clone(), &req.confirmed)
                    .unwrap()
                    .targets
                    .is_empty()
            );
            for bad in [
                Value::Null,
                json!("e".repeat(63)),
                json!("E".repeat(64)),
                json!("z".repeat(64)),
            ] {
                rows.get_mut("B").unwrap()["volume"] = bad;
                assert_eq!(
                    closure(&order, &graph, rows.clone(), &Volumes::new())
                        .err()
                        .unwrap()
                        .to_string(),
                    "invalid legacy volume"
                );
            }
        }
        #[test]
        fn legacy_digest_reports_the_first_invalid_field_without_confirming() {
            for (k, msg) in [
                ("key", "invalid legacy key"),
                ("sha256", "invalid legacy sha256"),
                ("volume", "invalid legacy volume"),
            ] {
                let mut v = sample();
                v["snapshots"][0]["targets"]["A"][k] = json!("A".repeat(64));
                let r = select(request(v), |_| panic!("unexpected volume query"));
                assert_eq!(r.unwrap_err().to_string(), msg);
            }
        }
    }
}
