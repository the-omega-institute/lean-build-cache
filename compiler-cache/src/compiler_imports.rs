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
    use std::{error::Error, ffi::OsStr, fs, process::ExitCode};
    #[cfg(verus_keep_ghost)]
    use vstd::map::assert_maps_equal_internal;

    use std::collections::{BTreeMap, BTreeSet};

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

    pub(crate) struct Exports {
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

    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;
    type Rows<V> = BTreeMap<String, V>;
    type Index = Rows<(Exports, Record)>;
    type Nodes<'a> = std::collections::btree_map::Iter<'a, String, Names>;

    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
    #[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
    struct Request<V> {
        graph: Graph,
        records: Rows<V>,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Name=Seq<char>;
    type Project=Map<Name,Set<Name>>;
    type Table=Map<Name,(Exports,Record)>;
    type NodeRows<'a>=Seq<(&'a String,&'a Names)>;
    type Lists<'a>=(Seq<&'a String>,Seq<&'a String>);

    impl DeepView for Record {
        type V=Self;
        closed spec fn deep_view(&self)->Self{*self}
    }
    impl DeepView for Exports {
        type V=Self;
        closed spec fn deep_view(&self)->Self{*self}
    }

    pub(crate) trait Archive:Evidence{
        type Entries;
        spec fn raw(rows:&Rows<Self>)->Seq<(String,Self)>;
        spec fn remaining(it:&Self::Entries)->Seq<(String,Self)>;
        spec fn ordered(graph:&Graph)->NodeRows;
        spec fn left<'a>(it:&Nodes<'a>)->NodeRows<'a>;
        spec fn report(mismatch:Seq<&String>,unknown:Seq<&String>)->Self;
        fn entries(rows:Rows<Self>)->(it:Self::Entries)
            ensures Self::remaining(&it)==Self::raw(&rows),
                Self::raw(&rows).map_values(|p:(String,Self)|p.0).to_set()==rows@.dom(),
                Self::raw(&rows).map_values(|p:(String,Self)|p.0).no_duplicates(),
                forall|i:int|0<=i<Self::raw(&rows).len()==>
                    rows@[(#[trigger] Self::raw(&rows)[i]).0]==Self::raw(&rows)[i].1;
        fn next(it:&mut Self::Entries)->(r:Option<(String,Self)>)
            ensures match r{
                None=>Self::remaining(old(it)).len()==0,
                Some(item)=>Self::remaining(old(it)).len()>0 && item==Self::remaining(old(it))[0] &&
                    Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
            };
        fn insert(index:&mut Index,name:String,row:(Exports,Record))
            ensures final(index).deep_view()==old(index).deep_view().insert(name@,row);
        fn get<'a>(index:&'a Index,key:&String)->(r:Option<&'a (Exports,Record)>)
            ensures match r{
                None=>!index.deep_view().contains_key(key@),
                Some(pair)=>index.deep_view().contains_key(key@) && *pair==index.deep_view()[key@],
            };
        fn nodes(graph:&Graph)->(it:Nodes<'_>)
            ensures Self::left(&it)==Self::ordered(graph),
                Self::ordered(graph).map_values(|p:(&String,&Names)|p.0@).to_set()==graph.deep_view().dom(),
                Self::ordered(graph).map_values(|p:(&String,&Names)|p.0@).no_duplicates(),
                forall|i:int|0<=i<Self::ordered(graph).len() ==>
                    graph.deep_view()[(#[trigger] Self::ordered(graph)[i]).0@]==Self::ordered(graph)[i].1.deep_view();
        fn advance<'a>(it:&mut Nodes<'a>)->(r:Option<(&'a String,&'a Names)>)
            ensures match r{
                None=>Self::left(old(it)).len()==0,
                Some(item)=>Self::left(old(it)).len()>0 && item==Self::left(old(it))[0] &&
                    Self::left(final(it))==Self::left(old(it)).drop_first(),
            };
        fn contains(graph:&Graph,key:&String)->(b:bool)
            ensures b==graph.deep_view().contains_key(key@);
        fn include<'a>(names:&mut BTreeSet<&'a String>,key:&'a String)
            ensures final(names).deep_view()==old(names).deep_view().insert(key@);
        fn same(project:&BTreeSet<&String>,deps:&Names)->(b:bool)
            ensures b==(project.deep_view()==deps.deep_view());
        fn copy_graph(graph:&Graph)->(g:Graph)
            ensures g.deep_view()==graph.deep_view(),Self::ordered(&g)==Self::ordered(graph);
        fn json(mismatch:Vec<&String>,unknown:Vec<&String>)->(v:Self)
            ensures v==Self::report(mismatch@,unknown@);
    }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait Archive: Evidence {
        type Entries;
        fn entries(rows: Rows<Self>) -> Self::Entries;
        fn next(it: &mut Self::Entries) -> Option<(String, Self)>;
        fn insert(index: &mut Index, name: String, row: (Exports, Record));
        fn get<'a>(index: &'a Index, key: &String) -> Option<&'a (Exports, Record)>;
        fn nodes(graph: &Graph) -> Nodes<'_>;
        fn advance<'a>(it: &mut Nodes<'a>) -> Option<(&'a String, &'a Names)>;
        fn contains(graph: &Graph, key: &String) -> bool;
        fn include<'a>(names: &mut BTreeSet<&'a String>, key: &'a String);
        fn same(project: &BTreeSet<&String>, deps: &Names) -> bool;
        fn copy_graph(graph: &Graph) -> Graph;
        fn json(mismatch: Vec<&String>, unknown: Vec<&String>) -> Self;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Archive for Value {
        type Entries = std::collections::btree_map::IntoIter<String, Self>;
        // verus-boundary dc49969b93bc7ed6bd9937b6cbd411257c5d9456d5604747d58c61304716de38 Consume the native BTreeMap as its key-ordered iterator without filtering.
        fn entries(rows: Rows<Self>) -> Self::Entries {
            rows.into_iter()
        }
        // verus-boundary 8380ffe244291d2478f83b77f53cd1f2544b35eb82075739efca252f891b64a9 Observe the next owned record and advance the standard BTreeMap iterator.
        fn next(it: &mut Self::Entries) -> Option<(String, Self)> {
            it.next()
        }
        // verus-boundary a3213d9a5742f125fa9b1821be2e8447fe7442e5364705d0fb9ef7f5f6fe210d Insert the supplied export and record pair under the original String key.
        fn insert(index: &mut Index, name: String, row: (Exports, Record)) {
            index.insert(name, row);
        }
        // verus-boundary 2d368eb99ae6935f37e4ee473e54a39f3bc37c2c9fa3b8549834ee5c097510d7 Borrow one native BTreeMap entry by its String key.
        fn get<'a>(index: &'a Index, key: &String) -> Option<&'a (Exports, Record)> {
            index.get(key)
        }
        // verus-boundary 45a8256791aae3d4aef87838e33105969d38d2d4ca73e9d56a91455bd45738f9 Borrow the graph in native BTreeMap iteration order with its original dependency sets.
        fn nodes(graph: &Graph) -> Nodes<'_> {
            graph.iter()
        }
        // verus-boundary 303c1d5d4f05d98f9edfdcab0fc4ad5272478d695238c696b6f7b35fa567bef9 Take one borrowed node from the native graph iterator.
        fn advance<'a>(it: &mut Nodes<'a>) -> Option<(&'a String, &'a Names)> {
            it.next()
        }
        // verus-boundary 2c92b0da3b28f57e450afb80c809478043e8cbaaf547c3eb5941a833a2c34c08 Observe native BTreeMap membership by String content.
        fn contains(graph: &Graph, key: &String) -> bool {
            graph.contains_key(key)
        }
        // verus-boundary 10e9d8cb647b507ca30341bb8c5af720282f386ccbcec3abb3404f99de77f8b6 Insert a borrowed dependency into the native BTreeSet by string content.
        fn include<'a>(names: &mut BTreeSet<&'a String>, key: &'a String) {
            names.insert(key);
        }
        // verus-boundary ec1f03de4b4d11de5b9fd2db3637ad9710800466976bf4e30df7736c7a7aa5f2 Observe equality of the standard sorted set iterators over borrowed and owned string keys.
        fn same(project: &BTreeSet<&String>, deps: &Names) -> bool {
            project.iter().copied().eq(deps.iter())
        }
        // verus-boundary 4cdfce3584e29ee9b90a1ec355293f84821d5e311032121b8f6e4bfd5ce55785 Clone the native BTreeMap and preserve all dependency sets and iteration order.
        fn copy_graph(graph: &Graph) -> Graph {
            graph.clone()
        }
        // verus-boundary 1a96486a7fabbe8512fd9c34683625bbb30d1ea345d7b48d39ec449aba3f87d0 Encode the two supplied vectors directly under the original serde_json keys.
        fn json(mismatch: Vec<&String>, unknown: Vec<&String>) -> Self {
            json!({"mismatch":mismatch,"unknown":unknown})
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn collected<V:Evidence>(rows:Seq<(String,V)>,table:Table)->Table
        decreases rows.len()
    {
        if rows.len()==0 {table} else {
            let next=match parsed(rows[0].1){
                Some(row)=>table.insert(rows[0].0@,(exported(row),row)),
                None=>table,
            };
            collected(rows.drop_first(),next)
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out.deep_view()==collected(V::raw(&rows),Map::empty()),
    ))]
    fn collect_records<V: Archive>(rows: Rows<V>) -> Index {
        let mut records = Index::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(records);
            vstd::assert_maps_equal!(records.deep_view(),Table::empty());
        }
        let mut it = V::entries(rows);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant collected(V::remaining(&it),records.deep_view())==collected(V::raw(&rows),Map::empty()),
            decreases V::remaining(&it).len(),
        ))]
        loop {
            let Some((name, v)) = V::next(&mut it) else {
                return records;
            };
            if let Some(row) = parse_record(v) {
                V::insert(&mut records, name, (row.exports(), row));
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn slot(mode:Mode)->int{
        match mode{Mode::Public=>0,Mode::Meta=>1,Mode::All=>2,Mode::Legacy=>3}
    }
    spec fn compared(edge:Import,table:Table)->(bool,bool){
        let k=edge.0@;
        if !table.contains_key(k) {(false,true)} else {
            let x=table[k].0;
            let i=slot(edge.1);
            let t=x.transitive[i];
            (edge.3.0!=x.outputs[i] || (t.is_some() && edge.2.0!=t->Some_0),t.is_none())
        }
    }
    type Observed=(Set<Name>,bool,bool);
    spec fn examined(edges:Seq<Import>,n:nat,g:Project,table:Table)->Observed
        decreases n
    {
        if n==0 {(Set::empty(),false,false)} else {
            let prior=examined(edges,(n-1) as nat,g,table);
            let edge=edges[n-1];
            let k=edge.0@;
            if !g.contains_key(k) {prior} else {
                let pair=compared(edge,table);
                (prior.0.insert(k),prior.1 || pair.0,prior.2 || pair.1)
            }
        }
    }
    spec fn decision(name:Name,deps:Set<Name>,g:Project,table:Table)->(bool,bool){
        if !table.contains_key(name){(false,true)}else{
            let row=table[name].1;
            let check=examined(row.imports@,row.imports@.len(),g,table);
            (check.1,!check.1 && (row.native || check.0!=deps || check.2))
        }
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(i=>ensures i==slot(mode),i<4))]
    fn mode_index(mode: Mode) -> usize {
        match mode {
            Mode::Public => 0,
            Mode::Meta => 1,
            Mode::All => 2,
            Mode::Legacy => 3,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==decision(name@,deps.deep_view(),graph.deep_view(),records.deep_view()),
        !out.0 || !out.1,
    ))]
    fn classify_row<V: Archive>(
        graph: &Graph,
        records: &Index,
        name: &String,
        deps: &Names,
    ) -> (bool, bool) {
        let Some((_, row)) = V::get(records, name) else {
            return (false, true);
        };
        let mut project = BTreeSet::new();
        let mut bad = false;
        let mut incomplete = false;
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant j<=row.imports.len(),records.deep_view().contains_key(name@),*row==records.deep_view()[name@].1,
                (project.deep_view(),bad,incomplete)==examined(row.imports@,j as nat,graph.deep_view(),records.deep_view()),
            decreases row.imports.len()-j,
        ))]
        while j < row.imports.len() {
            let (dep, mode, trace, artifact) = &row.imports[j];
            j += 1;
            if !V::contains(graph, dep) {
                continue;
            }
            V::include(&mut project, dep);
            let Some((exports, _)) = V::get(records, dep) else {
                incomplete = true;
                continue;
            };
            let i = mode_index(*mode);
            let expected = exports.transitive[i];
            bad |= conflicts(
                artifact.0,
                exports.outputs[i],
                expected.is_some(),
                trace.0,
                expected.unwrap_or(0),
            );
            incomplete |= expected.is_none();
        }
        let same_edges = V::same(&project, deps);
        (bad, needs_lake(bad, row.native, same_edges, incomplete))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn scan<'a>(nodes:NodeRows<'a>,g:Project,table:Table,seen:Lists<'a>)->Lists<'a>
        decreases nodes.len()
    {
        if nodes.len()==0{seen}else{
            let name=nodes[0].0;
            let d=decision(name@,nodes[0].1.deep_view(),g,table);
            scan(nodes.drop_first(),g,table,
                (if d.0{seen.0.push(name)}else{seen.0},if d.1{seen.1.push(name)}else{seen.1}))
        }
    }
    pub(crate) closed spec fn classified<V:Archive>(graph:&Graph,rows:&Rows<V>)->V{
        let table=collected(V::raw(rows),Map::empty());
        let lists=scan(V::ordered(graph),graph.deep_view(),table,(Seq::empty(),Seq::empty()));
        V::report(lists.0,lists.1)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==classified(graph,&records)))]
    pub(crate) fn classify_graph<V: Archive>(graph: &Graph, records: Rows<V>) -> V {
        classify(Request {
            graph: V::copy_graph(graph),
            records,
        })
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==classified(&req.graph,&req.records)))]
    fn classify<V: Archive>(req: Request<V>) -> V {
        let records = collect_records(req.records);
        let mut mismatch = Vec::new();
        let mut unknown = Vec::new();
        let mut it = V::nodes(&req.graph);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant records.deep_view()==collected(V::raw(&req.records),Map::empty()),
                scan(V::left(&it),req.graph.deep_view(),records.deep_view(),(mismatch@,unknown@))
                  ==scan(V::ordered(&req.graph),req.graph.deep_view(),records.deep_view(),(Seq::empty(),Seq::empty())),
            decreases V::left(&it).len(),
        ))]
        loop {
            let Some((name, deps)) = V::advance(&mut it) else {
                return V::json(mismatch, unknown);
            };
            let (bad, review) = classify_row::<V>(&req.graph, &records, name, deps);
            if bad {
                mismatch.push(name);
            }
            if review {
                unknown.push(name);
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    enum Event<P,V,E>{
        Read(P,Result<Vec<u8>,E>),
        Decode(Seq<u8>,Result<Request<V>,E>),
        Output(V),
        Diagnostic(Name,E),
    }
    trait Console<P,V,E>{
        spec fn events(&self)->Seq<Event<P,V,E>>;
        fn read(&mut self,path:P)->(r:Result<Vec<u8>,E>)
            ensures final(self).events()==old(self).events().push(Event::Read(path,r));
        fn decode(&mut self,bytes:&[u8])->(r:Result<Request<V>,E>)
            ensures final(self).events()==old(self).events().push(Event::Decode(bytes@,r));
        fn stdout(&mut self,value:V)
            ensures final(self).events()==old(self).events().push(Event::Output(value));
        fn stderr(&mut self,prefix:&str,error:E)
            ensures final(self).events()==old(self).events().push(Event::Diagnostic(prefix@,error));
    }
    spec fn finished<P,V:Archive,E>(path:P,log:Seq<Event<P,V,E>>,i:int,code:u8)->bool{
        match log[i] {
            Event::Read(p,r)=>p==path && match r{
                Err(e)=>log.len()==i+2 && code==1 && log[i+1]==Event::<P,V,E>::Diagnostic("compiler imports: "@,e),
                Ok(bytes)=>log.len()==i+3 && match log[i+1] {
                    Event::Decode(b,input)=>b==bytes@ && match input{
                        Err(e)=>code==1 && log[i+2]==Event::<P,V,E>::Diagnostic("compiler imports: "@,e),
                        Ok(req)=>code==0 && log[i+2]==Event::<P,V,E>::Output(classified(&req.graph,&req.records)),
                    },
                    _=>false,
                },
            },
            _=>false,
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Console<P, V, E> {
        fn read(&mut self, path: P) -> Result<Vec<u8>, E>;
        fn decode(&mut self, bytes: &[u8]) -> Result<Request<V>, E>;
        fn stdout(&mut self, value: V);
        fn stderr(&mut self, prefix: &str, error: E);
    }
    #[cfg(not(verus_keep_ghost))]
    impl Console<&OsStr, Value, Box<dyn Error>> for () {
        // verus-boundary 56a7e41657fdbb8d5c7073775c25b3148f8268e91ef3e12231126481c1ae11d6 Expose the bytes or native I/O error from fs::read at the supplied OS path.
        fn read(&mut self, path: &OsStr) -> Result<Vec<u8>, Box<dyn Error>> {
            Ok(fs::read(path)?)
        }
        // verus-boundary 9d1f92100112eec3d1b60e5114294a22cbc70ece741c5b824cdde4b451c7994a Deserialize exactly the supplied request bytes through serde_json and box its original error.
        fn decode(&mut self, bytes: &[u8]) -> Result<Request<Value>, Box<dyn Error>> {
            Ok(serde_json::from_slice(bytes)?)
        }
        // verus-boundary 224b966c2f6c7702608cfba4c59b9445c36bde6a9d020c68b71466ca3ce7d431 Print the supplied JSON value using its native Display implementation and one newline.
        fn stdout(&mut self, value: Value) {
            println!("{value}");
        }
        // verus-boundary aca1d054c4783387b89bb75d8a5e55057d35a6ea40aefeb0e071703b3e891768 Display the supplied prefix and original error on stderr followed by one newline.
        fn stderr(&mut self, prefix: &str, error: Box<dyn Error>) {
            eprintln!("{prefix}{error}");
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
        old(io).events().is_prefix_of(final(io).events()),
        finished(path,final(io).events(),old(io).events().len() as int,code),
    ))]
    fn run_imports<P, V: Archive, E, C: Console<P, V, E>>(path: P, io: &mut C) -> u8 {
        let input = match io.read(path) {
            Ok(bytes) => io.decode(&bytes),
            Err(error) => Err(error),
        };
        match input {
            Ok(req) => {
                io.stdout(classify(req));
                0
            }
            Err(error) => {
                io.stderr("compiler imports: ", error);
                1
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary e33d414390445f0a00b45d10f1dbe4ab4fb1f5c812d47f6ec9399acbda4322bc Bind the OS path and standard streams to run_imports and convert its verified byte to ExitCode.
    pub fn run(path: &OsStr) -> ExitCode {
        ExitCode::from(run_imports(path, &mut ()))
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[derive(Debug, PartialEq)]
        enum Call {
            Read(std::ffi::OsString),
            Decode(Vec<u8>),
            Stdout(String),
            Stderr(String),
        }
        struct Streams {
            bytes: Option<Result<Vec<u8>, Box<dyn Error>>>,
            calls: Vec<Call>,
        }
        impl Console<&OsStr, Value, Box<dyn Error>> for Streams {
            fn read(&mut self, path: &OsStr) -> Result<Vec<u8>, Box<dyn Error>> {
                self.calls.push(Call::Read(path.to_owned()));
                self.bytes.take().expect("unexpected second read")
            }
            fn decode(&mut self, bytes: &[u8]) -> Result<Request<Value>, Box<dyn Error>> {
                self.calls.push(Call::Decode(bytes.to_vec()));
                ().decode(bytes)
            }
            fn stdout(&mut self, value: Value) {
                self.calls.push(Call::Stdout(format!("{value}\n")));
            }
            fn stderr(&mut self, prefix: &str, error: Box<dyn Error>) {
                self.calls.push(Call::Stderr(format!("{prefix}{error}\n")));
            }
        }

        #[test]
        fn command_classifies_the_original_request_and_prints_one_json_line() {
            let path = OsStr::new("input with spaces/imports.json");
            for (req, out) in [
                (
                    classified_fixture(),
                    "{\"mismatch\":[\"D\",\"H\"],\"unknown\":[\"F\",\"G\",\"I\"]}\n",
                ),
                (
                    json!({"graph":{},"records":{}}),
                    "{\"mismatch\":[],\"unknown\":[]}\n",
                ),
                (
                    json!({"graph":{"B":[],"A":[]},"records":{"A":false,"B":null}}),
                    "{\"mismatch\":[],\"unknown\":[\"A\",\"B\"]}\n",
                ),
            ] {
                let bytes = format!("  {req}\n").into_bytes();
                let mut io = Streams {
                    bytes: Some(Ok(bytes.clone())),
                    calls: Vec::new(),
                };
                assert_eq!(run_imports(path, &mut io), 0);
                assert_eq!(
                    io.calls,
                    [
                        Call::Read(path.to_owned()),
                        Call::Decode(bytes),
                        Call::Stdout(out.into())
                    ]
                );
            }
        }
        #[test]
        fn command_stops_at_read_or_decode_error_and_keeps_the_original_diagnostic() {
            let path = OsStr::new("imports.json");
            let mut io = Streams {
                bytes: Some(Err("unreadable".into())),
                calls: Vec::new(),
            };
            assert_eq!(run_imports(path, &mut io), 1);
            assert_eq!(
                io.calls,
                [
                    Call::Read(path.to_owned()),
                    Call::Stderr("compiler imports: unreadable\n".into())
                ]
            );
            for input in [
                "{",
                r#"{"graph":{}}"#,
                r#"{"graph":{},"records":{},"extra":1}"#,
                r#"{"graph":{"M":42},"records":{}}"#,
                r#"{"graph":{},"records":{}} trailing"#,
            ] {
                let error = serde_json::from_str::<Request<Value>>(input).err().unwrap();
                let bytes = input.as_bytes().to_vec();
                let mut io = Streams {
                    bytes: Some(Ok(bytes.clone())),
                    calls: Vec::new(),
                };
                assert_eq!(run_imports(path, &mut io), 1);
                assert_eq!(
                    io.calls,
                    [
                        Call::Read(path.to_owned()),
                        Call::Decode(bytes),
                        Call::Stderr(format!("compiler imports: {error}\n"))
                    ]
                );
            }
        }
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
                let parsed: Request<Value> = serde_json::from_value(v.clone()).unwrap();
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
        fn duplicate_edges_check_every_trace_and_ignore_nonproject_names() {
            let req = classified_fixture();
            let a = &req["records"]["A"];
            let mut b = req["records"]["B"].clone();
            let edge = b["imports"][0].clone();
            let external = json!([
                "NotInGraph",
                "public",
                "ffffffffffffffff",
                "ffffffffffffffff"
            ]);
            let mut data =
                json!({"graph":{"B":["A"],"A":[]},"records":{"B":b,"A":a,"NotInGraph":a}});
            let classify_rows = |input: &Value| {
                classify(serde_json::from_value::<Request<Value>>(input.clone()).unwrap())
            };
            b["imports"] = json!([edge, external, edge]);
            data["records"]["B"] = b;
            assert_eq!(classify_rows(&data), json!({"mismatch":[],"unknown":[]}));
            // Duplicate edges collapse only for the dependency set comparison.
            for i in [0, 2] {
                let mut changed = data.clone();
                changed["records"]["B"]["imports"][i][2] = json!("0000000000000000");
                assert_eq!(
                    classify_rows(&changed),
                    json!({"mismatch":["B"],"unknown":[]})
                );
            }
            data["graph"]["B"] = json!([]);
            assert_eq!(classify_rows(&data), json!({"mismatch":[],"unknown":["B"]}));
            data["records"]["B"]["imports"][2][3] = json!("0000000000000000");
            assert_eq!(classify_rows(&data), json!({"mismatch":["B"],"unknown":[]}));
        }

        #[test]
        fn unknown_trace_still_checks_artifact_and_preserves_graph_order() {
            let req = classified_fixture();
            let mut data = json!({
                "graph":{"Ω":["B"],"A":[],"Z":["B"],"B":["A"],"X":["B"],"a":["B"],"missing":[]},
                "records":{"A":req["records"]["A"],"B":req["records"]["B"]}
            });
            for name in ["Ω", "Z", "X", "a"] {
                data["records"][name] = req["records"]["G"].clone();
                data["records"][name]["imports"][0][2] = json!("ffffffffffffffff");
            }
            for name in ["Ω", "Z"] {
                data["records"][name]["imports"][0][3] = json!("0000000000000000");
                data["records"][name]["native"] = json!(true);
            }
            let input: Request<Value> = serde_json::from_value(data).unwrap();
            assert_eq!(
                classify_graph(&input.graph, input.records),
                json!({"mismatch":["Z","Ω"],"unknown":["X","a","missing"]})
            );
        }
        #[test]
        fn modes_use_distinct_exports_and_known_transitive_hashes() {
            let data = classified_fixture();
            let hash = |n: u64| format!("{n:016x}");
            let row = &data["records"]["B"];
            let a = parse_record(data["records"]["A"].clone())
                .unwrap()
                .exports();
            let mut b = row.clone();
            b["imports"][0][1] = json!("meta");
            b["imports"][0][3] = json!(hash(a.outputs[1]));
            let exports = parse_record(b.clone()).unwrap().exports();
            for (mode, i) in [("public", 0), ("meta", 1), ("all", 2), ("legacy", 3)] {
                let mut child = if i == 3 {
                    data["records"]["E"].clone()
                } else {
                    row.clone()
                };
                child["imports"] = json!([[
                    "B",
                    mode,
                    hash(exports.transitive[i].unwrap_or(0)),
                    hash(exports.outputs[i])
                ]]);
                let mut v = json!({"graph":{"A":[],"B":["A"],"child":["B"]},
                               "records":{"A":data["records"]["A"],"B":b,"child":child}});
                let run = |input: &Value| {
                    classify(serde_json::from_value::<Request<Value>>(input.clone()).unwrap())
                };
                let expected = if i == 0 || i == 3 {
                    json!(["child"])
                } else {
                    json!([])
                };
                assert_eq!(run(&v), json!({"unknown":expected,"mismatch":[]}));
                v["records"]["child"]["imports"][0][2] =
                    json!(hash(exports.transitive[i].unwrap_or(0) ^ 1));
                if i == 1 || i == 2 {
                    assert_eq!(run(&v), json!({"unknown":[],"mismatch":["child"]}));
                } else {
                    assert_eq!(run(&v), json!({"unknown":["child"],"mismatch":[]}));
                }
            }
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
