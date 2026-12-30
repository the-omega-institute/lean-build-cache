//! Compare archived compiler import traces against the current project graph.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(conflict => ensures
    conflict == (observed != exported || (known && recorded != expected))
))]
fn conflicts(observed: u64, exported: u64, known: bool, recorded: u64, expected: u64) -> bool {
    observed != exported || (known && recorded != expected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(review => ensures
    review == (!mismatch && (native || !same_edges || incomplete))
))]
fn needs_lake(mismatch: bool, native: bool, same_edges: bool, incomplete: bool) -> bool {
    !mismatch && (native || !same_edges || incomplete)
}

pub mod runtime {
    use super::*;
    #[cfg(not(verus_keep_ghost))]
    use serde::Deserialize;
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    const NIL: u64 = 0x6bb;

    const M: u64 = 0xc6a4a7935bd1e995;
    type Import = (String, Mode, Hash, Hash);
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn mixed(h:u64,item:u64)->u64{
        let k=vstd::wrapping::u64_specs::wrapping_mul(item,M);
        vstd::wrapping::u64_specs::wrapping_mul(h ^ k ^ (k >> 47) ^ M,M)
    }
    spec fn folded(parts:Seq<Hash>,meta:bool,n:nat)->u64
        decreases n
    {
        if n==0{NIL}else{
            let prev=folded(parts,meta,(n-1) as nat);
            if !meta || n==1 || n>=4 { mixed(prev,parts[n-1].0) }else{prev}
        }
    }
    spec fn import_trace(imports:Seq<Import>,n:nat)->u64
        decreases n
    {
        if n==0{NIL}else{mixed(mixed(import_trace(imports,(n-1) as nat),imports[n-1].2.0),imports[n-1].3.0)}
    }
    spec fn only_meta(imports:Seq<Import>)->bool{
        forall|i:int| 0<=i<imports.len() ==> (#[trigger] imports[i]).1==Mode::Meta
    }
    }
    // Lake.Hash.nil and lean_uint64_mix_hash, preserving import order.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==mixed(h,item)))]
    fn mix(h: u64, item: u64) -> u64 {
        let k = item.wrapping_mul(M);
        (h ^ k ^ (k >> 47) ^ M).wrapping_mul(M)
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==folded(parts@,meta,parts@.len())))]
    fn fold(parts: &[Hash], meta: bool) -> u64 {
        let mut h = NIL;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=parts.len(),h==folded(parts@,meta,i as nat),
            decreases parts.len()-i,
        ))]
        while i < parts.len() {
            if !meta || i == 0 || i >= 3 {
                h = mix(h, parts[i].0);
            }
            i += 1;
        }
        h
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==import_trace(imports@,imports@.len())))]
    fn trace_hash(imports: &[Import]) -> u64 {
        let mut h = NIL;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=imports.len(),h==import_trace(imports@,i as nat),
            decreases imports.len()-i,
        ))]
        while i < imports.len() {
            let (_, _, trace, artifact) = &imports[i];
            h = mix(mix(h, trace.0), artifact.0);
            i += 1;
        }
        h
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==only_meta(imports@)))]
    fn meta_only(imports: &[Import]) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=imports.len(),forall|j:int|0<=j<i ==> (#[trigger] imports@[j]).1==Mode::Meta,
            decreases imports.len()-i,
        ))]
        while i < imports.len() {
            if !matches!(imports[i].1, Mode::Meta) {
                return false;
            }
            i += 1;
        }
        true
    }
    #[derive(Clone, Copy)]
    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize, PartialEq, Eq))]
    #[cfg_attr(not(verus_keep_ghost), serde(try_from = "String"))]
    enum Mode {
        Public,
        Meta,
        All,
        Legacy,
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
            out==if value@=="public"@{Ok(Mode::Public)}else if value@=="meta"@{Ok(Mode::Meta)}
                else if value@=="all"@{Ok(Mode::All)}else if value@=="legacy"@{Ok(Mode::Legacy)}
                else{Err("invalid import mode")},
        ))]
    fn parse_mode(value: &str) -> Result<Mode, &'static str> {
        if value == "public" {
            Ok(Mode::Public)
        } else if value == "meta" {
            Ok(Mode::Meta)
        } else if value == "all" {
            Ok(Mode::All)
        } else if value == "legacy" {
            Ok(Mode::Legacy)
        } else {
            Err("invalid import mode")
        }
    }
    #[cfg(not(verus_keep_ghost))]
    impl TryFrom<String> for Mode {
        type Error = &'static str;
        // verus-boundary c7898f22a365ddf13a5fc19e3848d42ee99e140815d6538ea59596c883998e33 Serde string conversion directly forwards the borrowed string to verified parse_mode.
        fn try_from(value: String) -> Result<Self, Self::Error> {
            parse_mode(value.as_str())
        }
    }
    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
    struct Hash(#[cfg_attr(not(verus_keep_ghost), serde(deserialize_with = "read_hash"))] u64);

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==if bytes@.len()==16 && (forall|i:int|0<=i<bytes@.len()==>
            (48<=(#[trigger] bytes@[i])<=57 || 97<=bytes@[i]<=102)){Ok(())}else{Err("invalid Lake hash")},
    ))]
    fn hash_text(bytes: &[u8]) -> Result<(), &'static str> {
        if crate::publication_policy::lowercase_hex(bytes, 16) {
            Ok(())
        } else {
            Err("invalid Lake hash")
        }
    }
    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 6bbc8f74dd311637c34d39d14872121c5deae2fb2fc19f6fdf8865a941b68665 Serde deserializes the string and maps errors from verified hash_text and standard u64 radix conversion.
    fn read_hash<'de, D: serde::Deserializer<'de>>(de: D) -> Result<u64, D::Error> {
        let s = String::deserialize(de)?;
        hash_text(s.as_bytes()).map_err(serde::de::Error::custom)?;
        u64::from_str_radix(&s, 16).map_err(serde::de::Error::custom)
    }
    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
    #[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
    pub(crate) struct Record {
        parts: Vec<Hash>,
        imports: Vec<Import>,
        native: bool,
    }

    struct Exports {
        outputs: [u64; 4],
        transitive: [Option<u64>; 4],
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    pub(crate) trait Evidence:Sized{
        spec fn is_object_value(&self)->bool;
        spec fn decoded(&self)->Option<Record>;
        fn object(&self)->(b:bool) ensures b==self.is_object_value();
        fn record(self)->(r:Option<Record>) ensures r==self.decoded();
        fn duplicate(&self)->(r:Self) ensures r==*self;
    }
    spec fn valid_edges(edges:Seq<Import>,n:nat)->bool{
        forall|i:int| 0<=i<edges.len()==>{
            let e=#[trigger] edges[i];
            e.0@.len()>0 && (e.1==Mode::Legacy)==(n==1)
        }
    }
    spec fn usable(r:Record)->bool{
        (r.parts@.len()==1 || r.parts@.len()==5) && valid_edges(r.imports@,r.parts@.len())
    }
    pub(crate) closed spec fn parsed<V:Evidence>(v:V)->Option<Record>{
        if !v.is_object_value(){None}else{match v.decoded(){
            None=>None,Some(r)=>if usable(r){Some(r)}else{None},
        }}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait Evidence: Sized {
        fn object(&self) -> bool;
        fn record(self) -> Option<Record>;
        fn duplicate(&self) -> Self;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Evidence for Value {
        // verus-boundary 9b103649b18fe67c7ab23afdb2e6a2aef08d6a574d11105498070553c300188f Observe the native serde_json value variant.
        fn object(&self) -> bool {
            self.is_object()
        }
        // verus-boundary e0f56e37b28a72a018869f7e8edd13d47cdb1caa0770ac05b5d9ebe3010c5111 Deserialize the original record with serde_json and expose success as an option.
        fn record(self) -> Option<Record> {
            serde_json::from_value(self).ok()
        }
        // verus-boundary d0167c310d430f32986591b9849e784e4634f359e15b84d27477622326c9cf9d Clone the serde_json value before consuming it in the decoder.
        fn duplicate(&self) -> Self {
            self.clone()
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==parsed(value),out matches Some(row) ==> usable(row)))]
    fn parse_record<V: Evidence>(value: V) -> Option<Record> {
        if !value.object() {
            return None;
        }
        let r = value.record()?;
        if !matches!(r.parts.len(), 1 | 5) {
            return None;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant value.is_object_value(),value.decoded()==Some(r),r.parts.len()==1 || r.parts.len()==5,
                    i<=r.imports.len(),forall|j:int|0<=j<i ==> {
                    let e=#[trigger] r.imports@[j];
                    e.0@.len()>0 && (e.1==Mode::Legacy)==(r.parts.len()==1)
                },
                decreases r.imports.len()-i,
            ))]
        while i < r.imports.len() {
            let (name, mode, _, _) = &r.imports[i];
            if name.as_str().is_empty() || matches!(mode, Mode::Legacy) != (r.parts.len() == 1) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let e=r.imports@[i as int];
                    assert(e.0@.len()==0 || (e.1==Mode::Legacy)!=(r.parts.len()==1));
                    assert(!valid_edges(r.imports@,r.parts@.len()));
                    assert(!usable(r));
                    assert(parsed(value)==None);
                }
                return None;
            }
            i += 1;
        }
        Some(r)
    }
    impl Record {
        #[cfg_attr(verus_keep_ghost,verus_spec(out=>
            requires usable(*self),
            ensures out==exported(*self),
        ))]
        fn exports(&self) -> Exports {
            let public = mix(NIL, self.parts[0].0);
            let meta = fold(&self.parts, true);
            let all = fold(&self.parts, false);
            let mut transitive = [None; 4];
            if self.imports.is_empty() {
                transitive = [Some(NIL); 4];
            } else {
                let h = trace_hash(&self.imports);
                if self.parts.len() == 1 {
                    transitive[3] = Some(h);
                } else {
                    transitive[2] = Some(h);
                }
                if meta_only(&self.imports) {
                    transitive[1] = Some(h);
                }
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let t=exported(*self).transitive;
                assert(transitive[0]==t[0]);
                assert(transitive[1]==t[1]);
                assert(transitive[2]==t[2]);
                assert(transitive[3]==t[3]);
                assert(transitive==t);
            }
            Exports {
                outputs: [public, meta, all, all],
                transitive,
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn exported(r:Record)->Exports{
        let n=r.parts@.len();
        let all=folded(r.parts@,false,n);
        let h=Some(import_trace(r.imports@,r.imports@.len()));
        Exports{
            outputs:[mixed(NIL,r.parts@[0].0),folded(r.parts@,true,n),all,all],
            transitive:if r.imports@.len()==0{[Some(NIL),Some(NIL),Some(NIL),Some(NIL)]}else{[None,if only_meta(r.imports@){h}else{None},
                 if n==1{None}else{h},if n==1{h}else{None}]},
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==parsed(*record).is_some()))]
    pub(crate) fn valid_record<V: Evidence>(record: &V) -> bool {
        parse_record(record.duplicate()).is_some()
    }

    #[cfg(not(verus_keep_ghost))]
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        graph: BTreeMap<String, BTreeSet<String>>,
        records: BTreeMap<String, Value>,
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn classify_graph(
        graph: &BTreeMap<String, BTreeSet<String>>,
        records: BTreeMap<String, Value>,
    ) -> Value {
        classify(Request {
            graph: graph.clone(),
            records,
        })
    }

    #[cfg(not(verus_keep_ghost))]
    fn classify(req: Request) -> Value {
        let records: BTreeMap<_, _> = req
            .records
            .into_iter()
            .filter_map(|(name, v)| parse_record(v).map(|r| (name, (r.exports(), r))))
            .collect();
        let mut mismatch = Vec::new();
        let mut unknown = Vec::new();
        for (name, deps) in &req.graph {
            let Some((_, row)) = records.get(name) else {
                unknown.push(name);
                continue;
            };
            let mut project = BTreeSet::new();
            let mut bad = false;
            let mut incomplete = false;
            for (dep, mode, trace, artifact) in &row.imports {
                if !req.graph.contains_key(dep) {
                    continue;
                }
                project.insert(dep);
                let Some((exports, _)) = records.get(dep) else {
                    incomplete = true;
                    continue;
                };
                let i = *mode as usize;
                let expected = exports.transitive[i];
                bad |= conflicts(
                    artifact.0,
                    exports.outputs[i],
                    expected.is_some(),
                    trace.0,
                    expected.unwrap_or_default(),
                );
                incomplete |= expected.is_none();
            }
            if bad {
                mismatch.push(name);
            }
            let same_edges = project.iter().copied().eq(deps.iter());
            if needs_lake(bad, row.native, same_edges, incomplete) {
                unknown.push(name);
            }
        }
        json!({"mismatch":mismatch,"unknown":unknown})
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(path: &OsStr) -> ExitCode {
        let input =
            || -> Result<Request, Box<dyn Error>> { Ok(serde_json::from_slice(&fs::read(path)?)?) };
        match input() {
            Ok(req) => {
                println!("{}", classify(req));
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("compiler imports: {err}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        fn classified_fixture() -> Value {
            let nil = "00000000000006bb";
            let public = "d636c7f9afd7b5da";
            let all = "762e33ecd399e114";
            let old = json!(["0000000000000001"]);
            let modern = json!([
                "0000000000000001",
                "0000000000000002",
                "0000000000000003",
                "0000000000000004",
                "0000000000000005"
            ]);
            json!({
                "graph":{"A":[],"B":["A"],"C":["A"],"D":["A"],"E":["A"],"F":[],"G":["B"],"H":["A","F"],"I":[]},
                "records":{
                    "A":{"parts":modern,"imports":[],"native":false},
                    "B":{"parts":modern,"imports":[["A","public",nil,public]],"native":false},
                    "C":{"parts":modern,"imports":[["A","all",nil,all]],"native":false},
                    "D":{"parts":modern,"imports":[["A","all",public,all]],"native":true},
                    "E":{"parts":old,"imports":[["A","legacy",nil,all]],"native":false},
                    "F":null,
                    "G":{"parts":modern,"imports":[["B","public",nil,public]],"native":false},
                    "H":{"parts":modern,"imports":[["F","public",nil,public],["A","all",nil,public]],"native":false},
                    "I":{"parts":modern,"imports":[],"native":true}
                }
            })
        }
        #[test]
        fn classify_compiler_imports() {
            let mut req = classified_fixture();
            let run = |v: &Value| {
                let parsed: Request = serde_json::from_value(v.clone()).unwrap();
                classify_graph(&parsed.graph, parsed.records)
            };
            assert_eq!(
                run(&req),
                json!({"mismatch":["D","H"],"unknown":["F","G","I"]})
            );
            req["records"]["C"]["imports"][0][1] = json!({"all":null});
            assert_eq!(run(&req)["unknown"], json!(["C", "F", "G", "I"]));
            req["records"]["C"]["imports"][0][1] = json!("all");
            req["records"]["C"]["native"] = json!(1);
            req["records"]["E"]["imports"][0][1] = json!("all");
            req["records"]["B"]["imports"] = json!([]);
            req["records"]["I"]["parts"][0] = json!("FFFFFFFFFFFFFFFF");
            assert_eq!(
                run(&req),
                json!({"mismatch":["D","H"],"unknown":["B","C","E","F","I"]})
            );
        }

        #[test]
        fn record_checks_lake_hash_width_modes_and_field_types() {
            let req = classified_fixture();
            let modern = &req["records"]["B"];
            let old = &req["records"]["E"];
            assert!(valid_record(modern) && valid_record(old));
            for invalid in [
                json!(null),
                json!([]),
                json!([old["parts"], old["imports"], false]),
            ] {
                assert!(!valid_record(&invalid));
            }
            for bad in [
                "",
                "FFFFFFFFFFFFFFFF",
                "000000000000000",
                "00000000000000000",
                "000000000000000g",
                "00000000000000α",
            ] {
                let mut row = modern.clone();
                row["imports"][0][2] = json!(bad);
                assert!(!valid_record(&row));
                assert_eq!(
                    serde_json::from_value::<Hash>(json!(bad))
                        .err()
                        .unwrap()
                        .to_string(),
                    "invalid Lake hash"
                );
            }
            assert_eq!(
                serde_json::from_value::<Hash>(json!("ffffffffffffffff"))
                    .unwrap()
                    .0,
                u64::MAX
            );
            assert_eq!(
                serde_json::from_value::<Mode>(json!("Meta"))
                    .err()
                    .unwrap()
                    .to_string(),
                "invalid import mode"
            );
            for mode in ["public", "meta", "all", "legacy", "Meta", ""] {
                for row in [modern, old] {
                    let mut changed = row.clone();
                    changed["imports"][0][1] = json!(mode);
                    assert_eq!(
                        valid_record(&changed),
                        if row == old {
                            mode == "legacy"
                        } else {
                            matches!(mode, "public" | "meta" | "all")
                        }
                    );
                }
            }
            for (pointer, v) in [
                ("/native", json!(1)),
                ("/imports/0/0", json!("")),
                ("/imports/0/1", json!({"public":null})),
                ("/imports/0/3", json!(1)),
            ] {
                let mut row = modern.clone();
                *row.pointer_mut(pointer).unwrap() = v;
                assert!(!valid_record(&row));
            }
            let mut row = modern.clone();
            row["extra"] = json!(false);
            assert!(!valid_record(&row));
            for n in 0..=6 {
                let candidate =
                    json!({"parts":vec!["0000000000000001";n],"native":false,"imports":[]});
                assert_eq!(valid_record(&candidate), n == 1 || n == 5);
            }
        }
        #[test]
        fn exports_preserve_lake_order_mode_visibility_and_empty_transitives() {
            // Compare the slices selected by each mode with the original ordered Lake fold.
            let ordered = |words: &[u64]| {
                words.iter().fold(0x6bb_u64, |h, item| {
                    const MULTIPLIER: u64 = 0xc6a4a7935bd1e995;
                    let k = item.wrapping_mul(MULTIPLIER);
                    (h ^ k ^ (k >> 47) ^ MULTIPLIER).wrapping_mul(MULTIPLIER)
                })
            };
            let req = classified_fixture();
            let exports = |v: &Value| parse_record(v.clone()).unwrap().exports();
            let a = exports(&req["records"]["A"]);
            assert_eq!(a.outputs[0], 0xd636c7f9afd7b5da);
            assert_eq!(a.outputs[1], ordered(&[1, 4, 5]));
            assert_eq!(a.outputs[2], 0x762e33ecd399e114);
            assert_eq!(a.outputs[2], a.outputs[3]);
            assert_eq!(a.transitive, [Some(0x6bb); 4]);
            let mut row = req["records"]["B"].clone();
            let b = exports(&row);
            let e = exports(&req["records"]["E"]);
            assert_eq!(e.outputs, [a.outputs[0]; 4]);
            let trace = b.transitive[2].unwrap();
            assert_eq!(trace, ordered(&[0x6bb, 0xd636c7f9afd7b5da]));
            assert_eq!(b.transitive, [None, None, Some(trace), None]);
            assert_eq!(e.transitive[0..3], [None; 3]);
            assert!(e.transitive[3].is_some());
            row["imports"][0][1] = json!("meta");
            assert_eq!(
                exports(&row).transitive,
                [None, Some(trace), Some(trace), None]
            );
            row["parts"][1] = json!("ffffffffffffffff");
            row["parts"][2] = json!("0000000000000000");
            let changed = exports(&row);
            assert_eq!(changed.outputs[1], a.outputs[1]);
            assert_ne!(changed.outputs[2], a.outputs[2]);
            row["parts"][3] = json!("0000000000000000");
            assert_ne!(exports(&row).outputs[1], a.outputs[1]);
            let two = json!(["B", "all", "0000000000000003", "0000000000000004"]);
            let one = row["imports"][0].clone();
            row["imports"] = json!([one, two]);
            let first = exports(&row);
            assert_eq!(first.transitive[1], None);
            assert_eq!(
                first.transitive[2],
                Some(ordered(&[0x6bb, 0xd636c7f9afd7b5da, 3, 4]))
            );
            row["imports"] = json!([two, one]);
            assert_ne!(exports(&row).transitive[2], first.transitive[2]);
        }
    }
}
