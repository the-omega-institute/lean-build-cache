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
spec fn covered<V:Record>(s:State<V>)->bool{
    forall|k:Text| #[trigger] s.0.contains_key(k) ==> match hash(&s.0[k],"volume"@){
        Ok(v)=>s.1.contains_key(v@),Err(_)=>false,
    }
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
    ensures out matches Ok(s) ==> covered(view(&s)), output(out)==closed_rows(order.deep_view(),graph.imports(),V::fields(&rows),V::fields(volumes),blank()),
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
        invariant i<=order.len(),covered(view(&done)),order.deep_view().to_set()==graph.imports().dom(),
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

type RefRows<'a, V> = std::collections::btree_map::Iter<'a, String, V>;
const NO_PATHS: &str = "missing legacy artifact paths";
const CONFLICT: &str = "conflicting legacy payloads";
const NO_VOLUME: &str = "missing legacy volume";
const BAD_SIZE: &str = "invalid or conflicting volume size";

#[cfg(verus_keep_ghost)]
verus! {
type Pairs<V>=Seq<(String,V)>;
trait Receipt:Record{
    type Rows;
    type Snapshots;
    spec fn ordered(rows:Map<Text,Self>)->Pairs<Self>;
    spec fn borrowed(it:&RefRows<Self>)->Pairs<Self>;
    spec fn owned(it:&Self::Rows)->Pairs<Self>;
    spec fn left(it:&Self::Snapshots)->Seq<Snapshot<Self>>;
    spec fn deps(&self)->Result<Seq<Text>,Self::Fault>;
    spec fn array(&self)->Option<Seq<Self>>;
    fn graph()->(g:Self::Graph) ensures g.imports()==Map::empty();
    fn decode(&self)->(r:Result<Vec<String>,Self::Fault>) ensures self.item("deps"@).deps()==match r{
        Err(e)=>Err(e),Ok(xs)=>Ok(xs.deep_view()),
    };
    fn link(g:&mut Self::Graph,k:&String,d:Vec<String>) ensures final(g).imports()==old(g).imports().insert(k@,d.deep_view());
    fn entries(m:&Table<Self>)->(it:RefRows<'_,Self>) ensures Self::borrowed(&it)==Self::ordered(Self::fields(m));
    fn entry<'a>(it:&mut RefRows<'a,Self>)->(r:Option<(&'a String,&'a Self)>) ensures match r{
        None=>Self::borrowed(old(it)).len()==0,
        Some((k,v))=>Self::borrowed(old(it)).len()>0 && Self::borrowed(old(it))[0]==(*k,*v)
            && Self::borrowed(final(it))==Self::borrowed(old(it)).drop_first(),
    };
    fn consume(m:Table<Self>)->(it:Self::Rows) ensures Self::owned(&it)==Self::ordered(Self::fields(&m)),
        forall|i:int|0<=i<Self::owned(&it).len() ==> lookup(Self::fields(&m),(#[trigger] Self::owned(&it)[i]).0@)==Some(Self::owned(&it)[i].1);
    fn next_row(it:&mut Self::Rows)->(r:Option<(String,Self)>) ensures match r{
        None=>Self::owned(old(it)).len()==0,
        Some(p)=>Self::owned(old(it)).len()>0 && Self::owned(old(it))[0]==p && Self::owned(final(it))==Self::owned(old(it)).drop_first(),
    };
    fn snapshots(xs:Vec<Snapshot<Self>>)->(it:Self::Snapshots) ensures Self::left(&it)==xs@;
    fn next_snapshot(it:&mut Self::Snapshots)->(r:Option<Snapshot<Self>>) ensures match r{
        None=>Self::left(old(it)).len()==0,
        Some(p)=>Self::left(old(it)).len()>0 && Self::left(old(it))[0]==p && Self::left(final(it))==Self::left(old(it)).drop_first(),
    };
    fn get<'a>(m:&'a Table<Self>,k:&String)->(r:Option<&'a Self>) ensures lookup(Self::fields(m),k@)==match r{None=>None,Some(v)=>Some(*v)};
    fn store(m:&mut Table<Self>,k:String,v:Self) ensures Self::fields(final(m))==Self::fields(old(m)).insert(k@,v);
    fn same(&self,other:&Self,k:&str)->(b:bool) ensures b==(self.item(k@)==other.item(k@));
    fn list(&self,k:&str)->(r:Option<&[Self]>) ensures self.item(k@).array()==match r{None=>None,Some(a)=>Some(a@)};
    fn is_text(&self)->(r:bool) ensures r==self.text().is_some();
}
spec fn links<V:Receipt>(xs:Pairs<V>,g:Edges)->Result<Edges,V::Fault> decreases xs.len(){
    if xs.len()==0{Ok(g)}else{
        let (k,t)=xs[0];
        match hash(&t,"key"@){
            Err(e)=>Err(e),Ok(_)=>match t.item("deps"@).deps(){
                Err(e)=>Err(e),Ok(ds)=>links(xs.drop_first(),g.insert(k@,ds)),
            }
        }
    }
}
spec fn paths<V:Receipt>(v:V)->bool{
    match v.item("paths"@).array(){
        None=>false,Some(a)=>a.len()>0 && forall|i:int|0<=i<a.len() ==> (#[trigger] a[i].text()).is_some(),
    }
}
spec fn same_payload<V:Receipt>(row:V,prior:Option<V>)->Result<(),V::Fault>{
    match hash(&row,"sha256"@){
        Err(e)=>Err(e),
        Ok(sha)=>if !paths(row){Err(V::failure(NO_PATHS@))}else{match prior{
            None=>Ok(()),Some(p)=>match hash(&p,"sha256"@){
                Err(e)=>Err(e),
                Ok(s)=>if sha.spec_bytes()==s.spec_bytes() && row.item("paths"@)==p.item("paths"@){Ok(())}else{Err(V::failure(CONFLICT@))},
            }
        }}
    }
}
spec fn wanted<V:Receipt>(row:V,t:Option<V>)->Result<bool,V::Fault>{
    match t{
        None=>Ok(false),
        Some(target)=>match hash(&row,"key"@){
            Err(e)=>Err(e),Ok(key)=>match hash(&target,"key"@){
                Err(e)=>Err(e),Ok(expected)=>Ok(key.spec_bytes()==expected.spec_bytes() && row.item("deps"@)==target.item("deps"@)),
            }
        }
    }
}
spec fn record<V:Receipt>(k:Text,row:V,t:Map<Text,V>,volumes:Sizes,s:State<V>)->Result<State<V>,V::Fault>{
    match wanted(row,lookup(t,k)){
        Err(e)=>Err(e),Ok(false)=>Ok(s),
        Ok(true)=>match same_payload(row,lookup(s.0,k)){
            Err(e)=>Err(e),Ok(())=>match hash(&row,"volume"@){
                Err(e)=>Err(e),Ok(v)=>match lookup(volumes,v@){
                    None=>Err(V::failure(NO_VOLUME@)),
                    Some(n)=>if n==0 || n>1610612736 || (s.1.contains_key(v@) && s.1[v@]!=n){
                        Err(V::failure(BAD_SIZE@))
                    }else{Ok(include(s,k,row,v@,n))},
                }
            }
        }
    }
}
spec fn merge<V:Receipt>(xs:Pairs<V>,t:Map<Text,V>,volumes:Sizes,s:State<V>)->Result<State<V>,V::Fault>
    decreases xs.len()
{
    if xs.len()==0{Ok(s)}else{match record(xs[0].0@,xs[0].1,t,volumes,s){
        Err(e)=>Err(e),Ok(next)=>merge(xs.drop_first(),t,volumes,next),
    }}
}
spec fn gathered<V:Receipt>(xs:Seq<Snapshot<V>>,t:Map<Text,V>,s:State<V>)->Result<State<V>,V::Fault>
    decreases xs.len()
{
    if xs.len()==0{Ok(s)}else{
        let (rows,volumes)=view(&xs[0]);
        match merge(V::ordered(rows),t,volumes,s){
            Err(e)=>Err(e),Ok(next)=>gathered(xs.drop_first(),t,next),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Receipt: Record {
    type Rows;
    type Snapshots;
    fn graph() -> Self::Graph;
    fn decode(&self) -> Result<Vec<String>, Self::Fault>;
    fn link(g: &mut Self::Graph, k: &String, d: Vec<String>);
    fn entries(m: &Table<Self>) -> RefRows<'_, Self>;
    fn entry<'a>(it: &mut RefRows<'a, Self>) -> Option<(&'a String, &'a Self)>;
    fn consume(m: Table<Self>) -> Self::Rows;
    fn next_row(it: &mut Self::Rows) -> Option<(String, Self)>;
    fn snapshots(xs: Vec<Snapshot<Self>>) -> Self::Snapshots;
    fn next_snapshot(it: &mut Self::Snapshots) -> Option<Snapshot<Self>>;
    fn get<'a>(m: &'a Table<Self>, k: &String) -> Option<&'a Self>;
    fn store(m: &mut Table<Self>, k: String, v: Self);
    fn same(&self, other: &Self, k: &str) -> bool;
    fn list(&self, k: &str) -> Option<&[Self]>;
    fn is_text(&self) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    links(V::ordered(V::fields(targets)),Map::empty())==match out{Err(e)=>Err(e),Ok(g)=>Ok(g.imports())},
))]
fn target_graph<V: Receipt>(targets: &Table<V>) -> Result<V::Graph, V::Fault> {
    let mut g = V::graph();
    let mut it = V::entries(targets);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant links(V::borrowed(&it),g.imports())==links(V::ordered(V::fields(targets)),Map::empty()),
        decreases V::borrowed(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::entry(&mut it) else {
            return Ok(g);
        };
        digest(row, "key")?;
        let deps = row.decode()?;
        V::link(&mut g, name, deps);
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==paths(*row)))]
fn valid_paths<V: Receipt>(row: &V) -> bool {
    let Some(paths) = row.list("paths") else {
        return false;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=paths.len(),row.item("paths"@).array()==Some(paths@),forall|j:int|0<=j<i ==> (#[trigger] paths@[j].text()).is_some(),
        decreases paths.len()-i,
    ))]
    while i < paths.len() {
        if !paths[i].is_text() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!paths@[i as int].text().is_some());}
            return false;
        }
        i += 1;
    }
    !paths.is_empty()
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==same_payload(*row,lookup(V::fields(rows),name@))))]
fn payload<V: Receipt>(name: &String, row: &V, rows: &Table<V>) -> Result<(), V::Fault> {
    let sha = digest(row, "sha256")?;
    if !valid_paths(row) {
        return Err(V::error(NO_PATHS));
    }
    if let Some(prior) = V::get(rows, name) {
        if !consistent(
            sha.as_bytes(),
            digest(prior, "sha256")?.as_bytes(),
            row.same(prior, "paths"),
        ) {
            return Err(V::error(CONFLICT));
        }
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    record(name@,row,V::fields(targets),V::fields(volumes),view(old(s)))==match out{Err(e)=>Err(e),Ok(())=>Ok(view(final(s)))},
))]
fn receive<V: Receipt>(
    name: String,
    row: V,
    targets: &Table<V>,
    volumes: &Volumes,
    s: &mut Snapshot<V>,
) -> Result<(), V::Fault> {
    let Some(expected) = V::get(targets, &name) else {
        return Ok(());
    };
    if !matches(
        digest(&row, "key")?.as_bytes(),
        digest(expected, "key")?.as_bytes(),
        row.same(expected, "deps"),
    ) {
        return Ok(());
    }
    payload(&name, &row, &s.targets)?;
    let volume = digest(&row, "volume")?;
    let Some(size) = V::size(volumes, volume) else {
        return Err(V::error(NO_VOLUME));
    };
    if size == 0 || size > 1536 * 1024 * 1024 {
        return Err(V::error(BAD_SIZE));
    }
    if let Some(old_size) = V::put(&mut s.volumes, volume, size) {
        if old_size != size {
            return Err(V::error(BAD_SIZE));
        }
    }
    V::store(&mut s.targets, name, row);
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    merge(V::ordered(V::fields(&snapshot.targets)),V::fields(targets),V::fields(&snapshot.volumes),view(old(s)))
      ==match out{Err(e)=>Err(e),Ok(())=>Ok(view(final(s)))},
))]
fn absorb<V: Receipt>(
    snapshot: Snapshot<V>,
    targets: &Table<V>,
    s: &mut Snapshot<V>,
) -> Result<(), V::Fault> {
    let mut it = V::consume(snapshot.targets);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant merge(V::owned(&it),V::fields(targets),V::fields(&snapshot.volumes),view(s))==
            merge(V::ordered(V::fields(&snapshot.targets)),V::fields(targets),V::fields(&snapshot.volumes),view(old(s))),
        decreases V::owned(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::next_row(&mut it) else {
            return Ok(());
        };
        receive(name, row, targets, &snapshot.volumes, s)?;
    }
}

// Contradictions must be rejected even when a later query would evict the volume.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    output(out)==gathered(snapshots@,V::fields(targets),blank()),
))]
fn gather<V: Receipt>(
    targets: &Table<V>,
    snapshots: Vec<Snapshot<V>>,
) -> Result<Snapshot<V>, V::Fault> {
    let mut it = V::snapshots(snapshots);
    let mut s = Snapshot {
        targets: V::empty(),
        volumes: V::empty(),
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant gathered(V::left(&it),V::fields(targets),view(&s))==gathered(snapshots@,V::fields(targets),blank()),
        decreases V::left(&it).len(),
    ))]
    loop {
        let Some(snapshot) = V::next_snapshot(&mut it) else {
            return Ok(s);
        };
        absorb(snapshot, targets, &mut s)?;
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
pub(crate) struct Input<V> {
    source: String,
    targets: Table<V>,
    modules: Table<V>,
    snapshots: Vec<Snapshot<V>>,
    confirmed: Volumes,
}
const NO_MODULE: &str = "missing legacy module";
const NO_FLAG: &str = "missing plugin flag";
const NO_EXTRAS: &str = "missing extra builds";
const BAD_SOURCE: &str = "invalid legacy source";
#[cfg(verus_keep_ghost)]
verus! {
trait Projection:Receipt{
    spec fn boolean(&self)->Option<bool>;
    spec fn result(source:Text,state:State<Self>)->Self;
    fn flag(&self,k:&str)->(r:Option<bool>) ensures r==self.item(k@).boolean();
    fn encode(source:String,s:Snapshot<Self>)->(v:Self) ensures v==Self::result(source@,view(&s));
    fn retain(m:&mut Volumes,offered:&Volumes)
        ensures Self::fields(final(m))==intersection(Self::fields(old(m)),Self::fields(offered));
    fn checked_size(m:&Volumes,k:&str)->(r:u64) requires Self::fields(m).contains_key(k@),ensures r==Self::fields(m)[k@];
}
trait Confirm<V:Record>:Sized{
    spec fn query(callback:Self,offered:Sizes)->Result<Sizes,V::Fault>;
    fn confirm(self,m:&Volumes)->(r:Result<Volumes,V::Fault>)
        ensures Self::query(self,V::fields(m))==match r{Ok(q)=>Ok(V::fields(&q)),Err(e)=>Err(e)};
}
spec fn intersection(q:Sizes,m:Sizes)->Sizes{
    q.restrict(q.dom().filter(|k:Text|lookup(m,k)==Some(q[k])))
}
spec fn allowed<V:Projection>(m:Option<V>)->Result<bool,V::Fault>{
    match m{
        None=>Err(V::failure(NO_MODULE@)),Some(module)=>match module.item("plugin_input"@).boolean(){
            None=>Err(V::failure(NO_FLAG@)),Some(flag)=>match module.item("extra_builds"@).array(){
                None=>Err(V::failure(NO_EXTRAS@)),Some(a)=>Ok(!flag && a.len()==0),
            }
        }
    }
}
spec fn filtered<V:Projection>(xs:Pairs<V>,modules:Map<Text,V>,sizes:Sizes,s:State<V>)->Result<State<V>,V::Fault>
    decreases xs.len()
{
    if xs.len()==0{Ok(s)}else{
        let (k,row)=xs[0];
        match allowed(lookup(modules,k@)){
            Err(e)=>Err(e),Ok(false)=>filtered(xs.drop_first(),modules,sizes,s),
            Ok(true)=>match hash(&row,"volume"@){
                Err(e)=>Err(e),Ok(v)=>filtered(xs.drop_first(),modules,sizes,include(s,k@,row,v@,sizes[v@])),
            }
        }
    }
}
spec fn selected<V:Projection,C:Confirm<V>>(req:Input<V>,g:&V::Graph,c:C)->Result<V,V::Fault>{
    let targets=V::fields(&req.targets);
    let modules=V::fields(&req.modules);
    match crate::compiler_keys::runtime::derived(g){
        Err(e)=>Err(e),Ok(xs)=>match gathered(req.snapshots@,targets,blank()){
            Err(e)=>Err(e),Ok((rows,sizes))=>match closed_rows(xs,g.imports(),rows,sizes,blank()){
                Err(e)=>Err(e),Ok(first)=>match C::query(c,first.1){
                    Err(e)=>Err(e),Ok(q)=>match closed_rows(xs,g.imports(),first.0,intersection(q,first.1),blank()){
                        Err(e)=>Err(e),Ok((checked,volumes))=>match filtered(V::ordered(checked),modules,volumes,blank()){
                            Err(e)=>Err(e),Ok(s)=>Ok(V::result(req.source@,s)),
                        }
                    }
                }
            }
        }
    }
}
spec fn decision<V:Projection,C:Confirm<V>>(req:Input<V>,c:C,out:Result<V,V::Fault>)->bool{
    let b=vstd::utf8::encode_utf8(req.source@);
    if !(b.len()==40 && forall |i:int|0<=i<40==>(48<=#[trigger] b[i]<=57 || 97<=b[i]<=102)){out==Err(V::failure(BAD_SOURCE@))}
    else{match links(V::ordered(V::fields(&req.targets)),Map::empty()){
        Err(e)=>out==Err(e),
        Ok(edges)=>exists|g:V::Graph|g.imports()==edges && out==#[trigger] selected(req,&g,c),
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait Projection: Receipt {
    fn flag(&self, k: &str) -> Option<bool>;
    fn encode(source: String, s: Snapshot<Self>) -> Self;
    fn retain(m: &mut Volumes, offered: &Volumes);
    fn checked_size(m: &Volumes, k: &str) -> u64;
}
#[cfg(not(verus_keep_ghost))]
trait Confirm<V: Record>: Sized {
    fn confirm(self, m: &Volumes) -> Result<Volumes, V::Fault>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(offered==Some(size))))]
fn keep(offered: Option<u64>, size: u64) -> bool {
    match offered {
        None => false,
        Some(n) => n == size,
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==allowed(lookup(V::fields(modules),name@))))]
fn passes<V: Projection>(modules: &Table<V>, name: &String) -> Result<bool, V::Fault> {
    let Some(m) = V::get(modules, name) else {
        return Err(V::error(NO_MODULE));
    };
    let Some(plugin) = m.flag("plugin_input") else {
        return Err(V::error(NO_FLAG));
    };
    let Some(extra) = m.list("extra_builds") else {
        return Err(V::error(NO_EXTRAS));
    };
    Ok(compatible(plugin, extra.len()))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires covered(view(&checked)),
    ensures output(out)==filtered(V::ordered(view(&checked).0),V::fields(modules),view(&checked).1,blank()),
))]
fn project<V: Projection>(
    modules: &Table<V>,
    checked: Snapshot<V>,
) -> Result<Snapshot<V>, V::Fault> {
    let mut it = V::consume(checked.targets);
    let mut s = Snapshot {
        targets: V::empty(),
        volumes: V::empty(),
    };
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant covered(view(&checked)),
            forall|i:int|0<=i<V::owned(&it).len() ==> lookup(view(&checked).0,(#[trigger] V::owned(&it)[i]).0@)==Some(V::owned(&it)[i].1),
            filtered(V::owned(&it),V::fields(modules),view(&checked).1,view(&s))
              ==filtered(V::ordered(view(&checked).0),V::fields(modules),view(&checked).1,blank()),
        decreases V::owned(&it).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Pairs<V>> = verus_exec_expr!(Ghost(V::owned(&it)));
        let Some((name, row)) = V::next_row(&mut it) else {
            return Ok(s);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(lookup(view(&checked).0,before@[0].0@)==Some(row));
            assert forall |i:int|0<=i<V::owned(&it).len() implies lookup(view(&checked).0,(#[trigger] V::owned(&it)[i]).0@)==Some(V::owned(&it)[i].1) by{
                assert(before@[i+1]==V::owned(&it)[i]);
            }
        }
        if passes(modules, &name)? {
            let v = digest(&row, "volume")?;
            let size = V::checked_size(&checked.volumes, v);
            V::put(&mut s.volumes, v, size);
            V::store(&mut s.targets, name, row);
        }
    }
}

// Check all matching receipts before consulting remote presence. Eviction
// cannot resolve a contradiction between two recorded outputs.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures decision(req,confirm,out)))]
fn select<V: Projection, C: Confirm<V>>(req: Input<V>, confirm: C) -> Result<V, V::Fault> {
    if !crate::publication_policy::commit_id(req.source.as_str().as_bytes()) {
        return Err(V::error(BAD_SOURCE));
    }
    let graph = target_graph(&req.targets)?;
    let out = ordered_selection(req, &graph, confirm);
    #[cfg(verus_keep_ghost)]
    proof! {assert(out==selected(req,&graph,confirm));}
    out
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==selected(req,graph,confirm)))]
fn ordered_selection<V: Projection, C: Confirm<V>>(
    req: Input<V>,
    graph: &V::Graph,
    confirm: C,
) -> Result<V, V::Fault> {
    let order = dependency_order(graph)?;
    let collected = gather(&req.targets, req.snapshots)?;
    let first = closure(&order, graph, collected.targets, &collected.volumes)?;
    let mut confirmed = confirm.confirm(&first.volumes)?;
    V::retain(&mut confirmed, &first.volumes);
    let checked = closure(&order, graph, first.targets, &confirmed)?;
    let selected = project(&req.modules, checked)?;
    Ok(V::encode(req.source, selected))
}

const DIAGNOSTIC: &str = "legacy compiler inputs: ";
type Failure<C, P> = <<C as Console<P>>::Value as Record>::Fault;
#[cfg(verus_keep_ghost)]
verus! {
trait Console<P>:Sized{
    type Value:Projection;
    spec fn read(self,p:P)->(Self,Result<Vec<u8>,Failure<Self,P>>);
    spec fn decoded(b:Seq<u8>)->Result<Input<Self::Value>,Failure<Self,P>>;
    spec fn printed(self,v:Self::Value)->Self;
    spec fn failure(self,prefix:Text,e:Failure<Self,P>)->Self;
    fn file(&mut self,p:P)->(r:Result<Vec<u8>,Failure<Self,P>>) ensures (*final(self),r)==old(self).read(p);
    fn parse(b:&[u8])->(r:Result<Input<Self::Value>,Failure<Self,P>>) ensures r==Self::decoded(b@);
    fn stdout(&mut self,v:Self::Value) ensures *final(self)==old(self).printed(v);
    fn stderr(&mut self,prefix:&str,e:Failure<Self,P>) ensures *final(self)==old(self).failure(prefix@,e);
}
spec fn dispatched<P,C:Console<P>>(c:C,path:P,out:Result<C::Value,Failure<C,P>>)->bool{
    match c.read(path).1{
        Err(e)=>out==Err(e),
        Ok(b)=>match C::decoded(b@){
            Err(e)=>out==Err(e),
            Ok(req)=>exists|empty:Volumes| C::Value::fields(&empty)==Map::empty() &&
                #[trigger] decision(Input{confirmed:empty,..req},req.confirmed,out),
        }
    }
}
spec fn console_result<P,C:Console<P>>(c:C,r:Result<C::Value,Failure<C,P>>)->(C,u8){
    match r{Ok(v)=>(c.printed(v),0u8),Err(e)=>(c.failure(DIAGNOSTIC@,e),1u8)}
}
}
#[cfg(not(verus_keep_ghost))]
trait Console<P>: Sized {
    type Value: Projection;
    fn file(&mut self, p: P) -> Result<Vec<u8>, Failure<Self, P>>;
    fn parse(b: &[u8]) -> Result<Input<Self::Value>, Failure<Self, P>>;
    fn stdout(&mut self, v: Self::Value);
    fn stderr(&mut self, prefix: &str, e: Failure<Self, P>);
}
#[cfg(verus_keep_ghost)]
verus! {
impl<V: Record> Confirm<V> for Volumes {
    spec fn query(callback:Self,offered:Sizes)->Result<Sizes,V::Fault>{Ok(V::fields(&callback))}
    fn confirm(self, _offered:&Volumes)->Result<Volumes,V::Fault>{Ok(self)}
}
}
#[cfg(not(verus_keep_ghost))]
impl<V: Record> Confirm<V> for Volumes {
    // verus-boundary 3376e2725e92c5da77eec4ff4b6613f08134d59b4a85ff07658b37ae8350b82b Forward the local saved sizes unchanged. The strict root checks the inherited Confirm::confirm postcondition.
    fn confirm(self, _offered: &Volumes) -> Result<Volumes, V::Fault> {
        Ok(self)
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures *final(c)==old(c).read(path).0,dispatched(*old(c),path,out)))]
fn execute<P, C: Console<P>>(path: P, c: &mut C) -> Result<C::Value, Failure<C, P>> {
    let bytes = c.file(path)?;
    let mut req = C::parse(&bytes)?;
    let mut saved = C::Value::empty();
    std::mem::swap(&mut req.confirmed, &mut saved);
    let result = select(req, saved);
    #[cfg(verus_keep_ghost)]
    proof! {assert(decision(req,saved,result));}
    result
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
    exists |r:Result<C::Value,Failure<C,P>>| #[trigger] dispatched(*old(c),path,r) &&
        (*final(c),code)==console_result(old(c).read(path).0,r),
))]
fn run<P, C: Console<P>>(path: P, c: &mut C) -> u8 {
    let r = execute(path, c);
    #[cfg(verus_keep_ghost)]
    proof! {assert(dispatched(*old(c),path,r));}
    match r {
        Ok(v) => {
            c.stdout(v);
            0
        }
        Err(e) => {
            c.stderr(DIAGNOSTIC, e);
            1
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use serde_json::{Value, json};
    use std::{ffi::OsStr, fs, process::ExitCode};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    impl Receipt for Value {
        type Rows = std::collections::btree_map::IntoIter<String, Self>;
        type Snapshots = std::vec::IntoIter<Snapshot<Self>>;
        // verus-boundary 520cd8f9dfb5de4998a1662d930a8d28a5e36ff0ec3dbd3f6b046855aac3d70f Create an empty native dependency map.
        fn graph() -> Self::Graph {
            Table::new()
        }
        // verus-boundary de0d57baf46b736963ea6838bd9d68e1dffc62c6de8228e2d8f2e6b7a692be16 Use serde_json to deserialize the original deps value as Vec<String> and box its error.
        fn decode(&self) -> Result<Vec<String>> {
            Ok(serde_json::from_value(self["deps"].clone())?)
        }
        // verus-boundary 1a5bccdce5a7c2bc24d7b3c08fbba5b43cbcefdf0457278ba18aeb3adca497f8 Insert the original dependency vector keyed by the native string clone.
        fn link(g: &mut Self::Graph, k: &String, d: Vec<String>) {
            g.insert(k.clone(), d);
        }
        // verus-boundary 73f273bbeaa4daeaea6540b90ed01eba98fc1b1a9cc291d45e5769157f46432c Borrow BTreeMap entries in native key order.
        fn entries(m: &Table<Self>) -> RefRows<'_, Self> {
            m.iter()
        }
        // verus-boundary 21d3e5459f2c2e91d8a5db2ac64050d4ebba48120e5c5b37b4203aec4d2474fb Advance the borrowed native map iterator by at most one entry.
        fn entry<'a>(it: &mut RefRows<'a, Self>) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
        // verus-boundary 2bae80d184c9d1b659f78d09ab0295822f3e0a7298888b701a517f27a5b6ee6c Consume a BTreeMap in native key order without cloning its values.
        fn consume(m: Table<Self>) -> Self::Rows {
            m.into_iter()
        }
        // verus-boundary 45fc6b3f0603f1495b0eda385f6848c0e9cd961c91bf8ce38896642e57fee0cd Advance the owned map iterator by at most one row.
        fn next_row(it: &mut Self::Rows) -> Option<(String, Self)> {
            it.next()
        }
        // verus-boundary ae81d69dc0736d2c2adac1992948db6fd2f7df0cca47d141c88e82fd09cdc921 Consume the snapshot vector in its original order.
        fn snapshots(xs: Vec<Snapshot<Self>>) -> Self::Snapshots {
            xs.into_iter()
        }
        // verus-boundary 395b913c4ccb953ebdd71912468077cf868eca36c35cc6bee41d9d0efd1c00c7 Advance the native vector iterator by at most one snapshot.
        fn next_snapshot(it: &mut Self::Snapshots) -> Option<Snapshot<Self>> {
            it.next()
        }
        // verus-boundary cd49aab9e512280ddcc7d1138a060ded24dc6fded4b2e6d800b5f538297b78d4 Observe a BTreeMap row by its string key.
        fn get<'a>(m: &'a Table<Self>, k: &String) -> Option<&'a Self> {
            m.get(k)
        }
        // verus-boundary e51e44bacaeff0918fbb3aed868c845d4bfa60de356a7646fa2199a8b8108a91 Replace the native map value at the supplied owned key.
        fn store(m: &mut Table<Self>, k: String, v: Self) {
            m.insert(k, v);
        }
        // verus-boundary 3f8343899109fd00b244093c4d8a1a40e203a28e5f8d00d1bcfe24f134bc22cf Observe equality of two serde_json fields including array order.
        fn same(&self, other: &Self, k: &str) -> bool {
            self[k] == other[k]
        }
        // verus-boundary 2b5227c0fd91d2b27485d73382203fa2490760fe1229c1ba926c79406117b994 Borrow an array slice at the supplied serde_json field.
        fn list(&self, k: &str) -> Option<&[Self]> {
            self[k].as_array().map(Vec::as_slice)
        }
        // verus-boundary 73f045d1b8acc0d3aec56004b0947af317e9823eef5f924109ecb2d9c1ff1c2e Observe the serde_json string variant.
        fn is_text(&self) -> bool {
            self.is_string()
        }
    }
    impl Projection for Value {
        // verus-boundary 78850f4cfb864cb6c590c143e39dc4565582a9051a2a5a09b3ddb3608ea9c942 Observe the boolean field through serde_json::Value.
        fn flag(&self, k: &str) -> Option<bool> {
            self[k].as_bool()
        }
        // verus-boundary 91717821e84608aea875ce133bd7b0e1930c13d662966c7b6d1142fd1bd5b9fe Serialize exactly source, targets and volumes with the original json macro.
        fn encode(source: String, s: Snapshot<Self>) -> Self {
            json!({"source":source,"targets":s.targets,"volumes":s.volumes})
        }
        // verus-boundary fa0de58eb959a626dbd4d6ccd689a44fcec5ae851b882d723d82b60d24c33650 Apply the verified keep predicate via native BTreeMap::retain to every returned size.
        fn retain(m: &mut Volumes, offered: &Volumes) {
            m.retain(|v, n| keep(offered.get(v).copied(), *n));
        }
        // verus-boundary 660ffda55d6d7487d549110734cee1f90eb328d5122c7e54391121cd36dafb8f Index a native volume key covered by the second closure.
        fn checked_size(m: &Volumes, k: &str) -> u64 {
            m[k]
        }
    }
    struct Query<F>(F);
    impl<F: FnOnce(&Volumes) -> Result<Volumes>> Confirm<Value> for Query<F> {
        // verus-boundary 9cb45a3787db10378fd00ebf283f10e12ad83889a7471d9f4d4eb258d132c412 Forward the exact volume map to the caller's one-shot confirmation callback.
        fn confirm(self, m: &Volumes) -> Result<Volumes> {
            (self.0)(m)
        }
    }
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
    pub(crate) type Request = Input<Value>;
    // verus-boundary 04aaaed344e9dc4069e7c92a428a47974a80b70b84851ddbe67bed9743bc3100 Pass the deserialized request and the native callback to the verified selector.
    pub(crate) fn select(
        req: Request,
        confirm: impl FnOnce(&Volumes) -> Result<Volumes>,
    ) -> Result<Value> {
        super::select(req, Query(confirm))
    }
    struct Native;
    impl Console<&OsStr> for Native {
        type Value = Value;
        // verus-boundary 11a4a83a0e887eea130edc9619334533b9929d8c2e11fc77abafec032f58f036 Read the requested local file and preserve its native I/O error.
        fn file(&mut self, p: &OsStr) -> Result<Vec<u8>> {
            Ok(fs::read(p)?)
        }
        // verus-boundary e25f1dc729f84853c239e705a5ab4830a771bb64e6f24d49c4b06e05c2ee9bad Deserialize the supplied request bytes through the original serde_json codec.
        fn parse(b: &[u8]) -> Result<Request> {
            Ok(serde_json::from_slice(b)?)
        }
        // verus-boundary 2fa45ab9dbf79d5db644ea31e97b8bb64407d06737974f16b17b1f9e415f7b43 Print the native JSON display on stdout with one newline.
        fn stdout(&mut self, v: Value) {
            println!("{v}");
        }
        // verus-boundary 7b9f64fd209b6a697b7653af540ed8eccad453215c10c5bebcfc67b77fe104eb Print the supplied prefix and native error on stderr with one newline.
        fn stderr(&mut self, prefix: &str, e: Box<dyn std::error::Error>) {
            eprintln!("{prefix}{e}");
        }
    }
    // verus-boundary 63caed1975760ae627f12a93c49850bcb633eb636b82b4d710a78e7563d6656f Bind the native path and streams and convert the verified exit byte to ExitCode.
    pub fn run(path: &OsStr) -> ExitCode {
        ExitCode::from(super::run(path, &mut Native))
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

        #[test]
        fn source_graph_and_cycles_stop_before_receipt_parsing() {
            let mut v = sample();
            v["snapshots"][0]["targets"]["A"]["key"] = Value::Null;
            v["targets"]["B"]["deps"] = json!(["X"]);
            v["targets"]["A"]["deps"] = json!(["A"]);
            let fail = |v| {
                select(request(v), |_| panic!("confirmed bad graph"))
                    .unwrap_err()
                    .to_string()
            };
            assert_eq!(fail(v.clone()), "missing dependency: X");
            v["targets"]["B"]["deps"] = json!([]);
            assert_eq!(fail(v.clone()), "cycle in compiler dependencies");
            v["targets"]["B"]["deps"] = json!(false);
            assert!(fail(v.clone()).contains("expected a sequence"));
            v["targets"]["A"]["key"] = Value::Null;
            assert_eq!(fail(v.clone()), "invalid legacy key");
            v["source"] = json!("A".repeat(40));
            assert_eq!(fail(v), "invalid legacy source");
        }
        #[test]
        fn matching_conflicts_precede_missing_volumes_and_remote_observation() {
            let mut v = sample();
            v["snapshots"][0]["targets"]["A"]["paths"] = json!(["first", "second"]);
            let mut next = v["snapshots"][0].clone();
            next["targets"]["A"]["volume"] = Value::Null;
            v["snapshots"].as_array_mut().unwrap().push(next);
            let fail = |v| {
                select(request(v), |_| panic!("confirmed conflicting payloads"))
                    .unwrap_err()
                    .to_string()
            };
            for paths in [json!([]), Value::Null, json!(["p", 1])] {
                v["snapshots"][1]["targets"]["A"]["paths"] = paths;
                assert_eq!(fail(v.clone()), "missing legacy artifact paths");
            }
            v["snapshots"][1]["targets"]["A"]["paths"] = json!(["second", "first"]);
            assert_eq!(fail(v.clone()), "conflicting legacy payloads");
            v["snapshots"][1]["targets"]["A"]["paths"] = json!(["first", "second"]);
            v["snapshots"][1]["targets"]["A"]["sha256"] = json!("e".repeat(64));
            assert_eq!(fail(v.clone()), "conflicting legacy payloads");
            v["snapshots"][1]["targets"]["A"]["deps"] = json!(["B"]);
            v["snapshots"][1]["targets"]["B"]["key"] = json!("a".repeat(64));
            v["snapshots"][1]["targets"]["B"]["sha256"] = Value::Null;
            v["snapshots"][1]["targets"]["unknown"] = Value::Null;
            assert_eq!(
                local(v.clone()).unwrap()["targets"],
                v["snapshots"][0]["targets"]
            );
        }
        #[test]
        fn volume_extent_includes_limit_and_rejects_inconsistent_duplicates() {
            let mut v = sample();
            let key = "c".repeat(64);
            v["snapshots"][0]["volumes"][&key] = json!(1610612736u64);
            v["confirmed"][&key] = json!(1610612736u64);
            assert_eq!(local(v.clone()).unwrap()["volumes"], v["confirmed"]);
            let mut next = v["snapshots"][0].clone();
            next["targets"]["A"]["offset"] = json!(1);
            v["snapshots"].as_array_mut().unwrap().push(next);
            assert_eq!(local(v.clone()).unwrap()["targets"]["A"]["offset"], 1);
            for size in [0u64, 1, 1610612737] {
                v["snapshots"][1]["volumes"][&key] = json!(size);
                assert_eq!(
                    local(v.clone()).unwrap_err().to_string(),
                    "invalid or conflicting volume size"
                );
            }
            v["snapshots"][1]["volumes"] = json!({});
            assert_eq!(local(v).unwrap_err().to_string(), "missing legacy volume");
        }
        #[test]
        fn confirmation_intersects_sizes_and_precedes_module_checks() {
            let mut v = sample();
            let expected = request(v.clone()).confirmed;
            v["modules"] = json!({});
            let r = select(request(v.clone()), |volumes| {
                assert_eq!(*volumes, expected);
                Err("query failed".into())
            });
            assert_eq!(r.unwrap_err().to_string(), "query failed");
            let mut calls = 0;
            let r = select(request(v.clone()), |volumes| {
                calls += 1;
                assert_eq!(*volumes, expected);
                Ok(Volumes::from([
                    ("c".repeat(64), 2),
                    ("d".repeat(64), 4),
                    ("f".repeat(64), 5),
                ]))
            })
            .unwrap();
            assert_eq!(calls, 1);
            assert_eq!(r["targets"], json!({}));
            assert_eq!(r["volumes"], json!({}));
            v["snapshots"] = json!([]);
            let r = select(request(v), |volumes| {
                assert!(volumes.is_empty());
                Err("empty query".into())
            });
            assert_eq!(r.unwrap_err().to_string(), "empty query");
        }
        #[test]
        fn module_filter_is_last_and_preserves_first_field_failure() {
            let mut v = sample();
            v["modules"] = json!({});
            assert_eq!(
                local(v.clone()).unwrap_err().to_string(),
                "missing legacy module"
            );
            v["modules"]["A"] = json!({});
            assert_eq!(
                local(v.clone()).unwrap_err().to_string(),
                "missing plugin flag"
            );
            v["modules"]["A"]["plugin_input"] = json!(true);
            assert_eq!(
                local(v.clone()).unwrap_err().to_string(),
                "missing extra builds"
            );
            v["modules"]["A"]["extra_builds"] = json!([]);
            v["modules"]["B"] = json!({"plugin_input":false,"extra_builds":[]});
            let got = local(v.clone()).unwrap();
            assert_eq!(
                got["targets"],
                json!({"B":v["snapshots"][0]["targets"]["B"]})
            );
            assert_eq!(got["volumes"], json!({("d".repeat(64)):4}));
            v["modules"]["B"]["extra_builds"] = json!(["obj"]);
            assert_eq!(local(v).unwrap()["targets"], json!({}));
        }
        #[derive(Default)]
        struct Terminal {
            input: Option<Vec<u8>>,
            out: String,
            err: String,
        }
        impl Console<&OsStr> for Terminal {
            fn parse(b: &[u8]) -> Result<Request> {
                Native::parse(b)
            }
            type Value = Value;
            fn file(&mut self, path: &OsStr) -> Result<Vec<u8>> {
                assert_eq!(path, OsStr::new("input"));
                self.input.take().ok_or_else(|| "read failure".into())
            }
            fn stdout(&mut self, v: Value) {
                self.out.push_str(&format!("{v}\n"));
            }
            fn stderr(&mut self, prefix: &str, e: Box<dyn std::error::Error>) {
                self.err.push_str(&format!("{prefix}{e}\n"));
            }
        }
        fn cli(input: Option<Vec<u8>>) -> (u8, String, String) {
            let mut t = Terminal {
                input,
                ..Default::default()
            };
            let code = super::super::run(OsStr::new("input"), &mut t);
            assert!(t.input.is_none());
            (code, t.out, t.err)
        }
        #[test]
        fn local_request_uses_saved_confirmation_and_exact_json_stdout() {
            let mut v = sample();
            v["confirmed"] = json!({("c".repeat(64)):3});
            let wanted = json!({"source":v["source"],"targets":{"A":v["snapshots"][0]["targets"]["A"]},"volumes":v["confirmed"]});
            assert_eq!(
                cli(Some(serde_json::to_vec(&v).unwrap())),
                (0, format!("{wanted}\n"), String::new())
            );
        }
        #[test]
        fn local_request_reports_read_parse_and_selection_errors_once() {
            let mut v = sample();
            v["source"] = json!("bad");
            for (data, message) in [
                (None, "read failure"),
                (
                    Some(b"{".to_vec()),
                    "EOF while parsing an object at line 1 column 1",
                ),
                (
                    Some(serde_json::to_vec(&v).unwrap()),
                    "invalid legacy source",
                ),
            ] {
                assert_eq!(
                    cli(data),
                    (
                        1,
                        String::new(),
                        format!("legacy compiler inputs: {message}\n")
                    )
                );
            }
        }
    }
}
