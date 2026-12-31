//! Historical generation keys use the entire lock set and retain Lake requirements.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (owner@ == registered@ && !duplicate)
))]
fn package(owner: &[u8], registered: &[u8], duplicate: bool) -> bool {
    !duplicate && equal_bytes(owner, registered)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected == derived && distinct)
))]
fn complete(expected: usize, derived: usize, distinct: bool) -> bool {
    expected == derived && distinct
}

type Env = (String, Vec<String>, String);
type Read<V, T> = Result<T, <V as Codec>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Codec:Sized{
    type Fault;
    spec fn failure(msg:Text)->Self::Fault;
    fn error(msg:&'static str)->(e:Self::Fault) ensures e==Self::failure(msg@);
    spec fn slash(s:Text)->Option<(Text,Text)>;
    fn split(s:&str)->(out:Option<(&str,&str)>) ensures Self::slash(s@)==match out{Some((l,r))=>Some((l@,r@)),None=>None};
    spec fn execution(tool:Text,hosts:Seq<Text>,sep:Text,elan:Text)->Self;
    fn profile(tool:&str,hosts:&[&str],sep:&str,elan:&str)->(v:Self)
        ensures v==Self::execution(tool@,hosts.deep_view(),sep@,elan@);
    spec fn digest(&self)->Read<Self,String>;
    fn hash(&self)->(out:Read<Self,String>) ensures out==self.digest();
}
trait Inputs<V:Codec>:Sized{
    spec fn authorized(self)->(Self,Read<V,()>);
    fn require(&mut self)->(out:Read<V,()>) ensures (*final(self),out)==old(self).authorized();
    spec fn observed(self)->(Self,Read<V,Env>);
    fn environment(&mut self)->(out:Read<V,Env>) ensures (*final(self),out)==old(self).observed();
}
spec fn platforms<V:Codec>(xs:Seq<String>,hosts:Seq<Text>)->Read<V,Seq<Text>>
    decreases xs.len()
{
    if xs.len()==0{Ok(hosts)}
    else{match V::slash(xs[0]@){
        None=>Err(V::failure("missing host"@)),
        Some((_,host))=>platforms::<V>(xs.drop_first(),hosts.push(host)),
    }}
}
spec fn binding<V:Codec,S:Inputs<V>>(s:S)->(S,Read<V,String>){
    let (s,r)=s.authorized();
    match r{
        Err(e)=>(s,Err(e)),
        Ok(())=>{
            let (s,r)=s.observed();
            (s,match r{
                Err(e)=>Err(e),
                Ok((tool,xs,elan))=>match platforms::<V>(xs@,Seq::empty()){
                    Err(e)=>Err(e),
                    Ok(hosts)=>V::execution(tool@,hosts,"+"@,elan@).digest(),
                }
            })
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Codec: Sized {
    type Fault;
    fn error(msg: &'static str) -> Self::Fault;
    fn split(s: &str) -> Option<(&str, &str)>;
    fn profile(tool: &str, hosts: &[&str], sep: &str, elan: &str) -> Self;
    fn hash(&self) -> Read<Self, String>;
}
#[cfg(not(verus_keep_ghost))]
trait Inputs<V: Codec>: Sized {
    fn require(&mut self) -> Read<V, ()>;
    fn environment(&mut self) -> Read<V, Env>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    platforms::<V>(xs@,Seq::empty())==match out{Err(e)=>Err(e),Ok(v)=>Ok(v.deep_view())},
))]
fn hosts<V: Codec>(xs: &[String]) -> Read<V, Vec<&str>> {
    let mut parts = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(parts.deep_view()==Seq::<Text>::empty());assert(xs@.skip(0)==xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(), platforms::<V>(xs@,Seq::empty())==platforms::<V>(xs@.skip(i as int),parts.deep_view()),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        let Some((_, host)) = V::split(xs[i].as_str()) else {
            return Err(V::error("missing host"));
        };
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<Text>> = verus_exec_expr!(Ghost(parts.deep_view()));
        parts.push(host);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(parts.deep_view(),prior@.push(host@));assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));}
        i += 1;
    }
    Ok(parts)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==binding::<V,S>(*old(s))))]
fn execution<V: Codec, S: Inputs<V>>(s: &mut S) -> Read<V, String> {
    s.require()?;
    let (tool, xs, elan) = s.environment()?;
    let platforms = hosts::<V>(&xs)?;
    V::profile(tool.as_str(), &platforms, "+", elan.as_str()).hash()
}

#[cfg(not(verus_keep_ghost))]
use crate::source_graph::runtime::{INSPECTOR, REG};
#[cfg(verus_keep_ghost)]
use crate::source_graph::{INSPECTOR, REG};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
type Table<V> = BTreeMap<String, V>;
type Loaded<V> = (String, Table<V>);

#[cfg(verus_keep_ghost)]
verus! {
type Entries<V>=Map<Text,V>;
trait Config:Codec{
    spec fn entries(t:&Table<Self>)->Entries<Self>;
    fn empty()->(t:Table<Self>) ensures Self::entries(&t)==Map::empty();
    fn insert(t:&mut Table<Self>,k:&str,v:Self) ensures Self::entries(final(t))==Self::entries(old(t)).insert(k@,v);
    fn lookup<'a>(t:&'a Table<Self>,k:&str)->(out:Option<&'a Self>) ensures match out{
        Some(v)=>Self::entries(t).contains_key(k@) && *v==Self::entries(t)[k@],
        None=>!Self::entries(t).contains_key(k@),
    };
    spec fn string(&self,k:Text)->Option<&str>;
    fn text<'a>(&'a self,k:&str)->(v:Option<&'a str>) ensures v==self.string(k@);
    spec fn registration(n:Text)->Self::Fault;
    fn unexpected(n:&str)->(e:Self::Fault) ensures e==Self::registration(n@);
    spec fn lock_input(tag:Text,execution:Text,pins:Entries<Self>)->Self;
    fn locked(tag:&str,execution:&str,pins:&Table<Self>)->(v:Self)
        ensures v==Self::lock_input(tag@,execution@,Self::entries(pins));
}
trait Files<V:Config>:Inputs<V>{
    type Dir:?Sized;
    spec fn rooted(p:&str)->&Self::Dir;
    fn root(p:&str)->(d:&Self::Dir) ensures d==Self::rooted(p);
    spec fn spelling(d:&Self::Dir)->Option<&str>;
    fn name(d:&Self::Dir)->(n:Option<&str>) ensures n==Self::spelling(d);
    spec fn regular(self,d:&Self::Dir,k:Text)->(Self,bool);
    fn file(&mut self,d:&Self::Dir,k:&str)->(r:bool) ensures (*final(self),r)==old(self).regular(d,k@);
    spec fn present(self,d:&Self::Dir,k:Text)->(Self,Read<V,bool>);
    fn exists(&mut self,d:&Self::Dir,k:&str)->(r:Read<V,bool>) ensures (*final(self),r)==old(self).present(d,k@);
    spec fn manifest(self,d:&Self::Dir,k:Text)->(Self,Read<V,V>);
    fn json(&mut self,d:&Self::Dir,k:&str)->(r:Read<V,V>) ensures (*final(self),r)==old(self).manifest(d,k@);
    spec fn script(self,d:&Self::Dir,k:Text)->(Self,Read<V,V>);
    fn lean(&mut self,d:&Self::Dir,k:&str)->(r:Read<V,V>) ensures (*final(self),r)==old(self).script(d,k@);
    spec fn package_toml(self,d:&Self::Dir,k:Text)->(Self,Read<V,V>);
    fn toml(&mut self,d:&Self::Dir,k:&str)->(r:Read<V,V>) ensures (*final(self),r)==old(self).package_toml(d,k@);
}
spec fn accepted<V:Config>(config:V,owner:&str,prior:Entries<V>)->Read<V,V>{
    match config.string("name"@){
        None=>Err(V::failure("missing package name"@)),
        Some(n)=>if n.spec_bytes()==owner.spec_bytes() && !prior.contains_key(n@){Ok(config)}else{Err(V::registration(n@))}
    }
}
spec fn configured<V:Config,S:Files<V>>(s:S,d:&S::Dir,owner:&str,prior:Entries<V>)->(S,Read<V,V>){
    let (s,found)=s.present(d,"lakefile.lean"@);
    match found{
        Err(e)=>(s,Err(e)),
        Ok(true)=>s.script(d,"lakefile.lean"@),
        Ok(false)=>{
            let (s,c)=s.package_toml(d,"lakefile.toml"@);
            (s,match c{Err(e)=>Err(e),Ok(c)=>accepted(c,owner,prior)})
        }
    }
}
spec fn pinned<V:Config,S:Files<V>>(s:S,d:&S::Dir,pins:Entries<V>)->(S,Read<V,Entries<V>>){
    let (s,yes)=s.regular(d,"lake-manifest.json"@);
    if !yes{(s,Ok(pins))}
    else{match S::spelling(d){
        None=>(s,Err(V::failure("invalid manifest path"@))),
        Some(p)=>{
            let (s,v)=s.manifest(d,"lake-manifest.json"@);
            (s,match v{Err(e)=>Err(e),Ok(v)=>Ok(pins.insert(p@,v))})
        }
    }}
}
type Catalog<V>=Read<V,(String,Entries<V>)>;
spec fn built<V:Config>(r:Read<V,Loaded<V>>)->Catalog<V>{
    match r{Err(e)=>Err(e),Ok((h,t))=>Ok((h,V::entries(&t)))}
}
spec fn scanned<V:Config,S:Files<V>>(s:S,xs:Seq<(&S::Dir,&str)>,exec:Text,pins:Entries<V>,configs:Entries<V>)->(S,Catalog<V>)
    decreases xs.len()
{
    if xs.len()==0{
        (s,match V::lock_input("lean-olean-v1"@,exec,pins).digest(){Err(e)=>Err(e),Ok(h)=>Ok((h,configs))})
    }else{
        let (d,owner)=xs[0];
        let (s,p)=pinned::<V,S>(s,d,pins);
        match p{
            Err(e)=>(s,Err(e)),
            Ok(pins)=>{
                let (s,c)=configured::<V,S>(s,d,owner,configs);
                match c{
                    Err(e)=>(s,Err(e)),
                    Ok(v)=>scanned::<V,S>(s,xs.drop_first(),exec,pins,configs.insert(owner@,v)),
                }
            }
        }
    }
}
spec fn loaded<V:Config,S:Files<V>>(s:S,interface:&S::Dir)->(S,Catalog<V>){
    let (s,h)=binding::<V,S>(s);
    match h{
        Err(e)=>(s,Err(e)),
        Ok(h)=>scanned::<V,S>(s,seq![
            (S::rooted("."),"trureturing"),(S::rooted("Reg"),"reg"),
            (S::rooted(INSPECTOR),"leanInspector"),(S::rooted(REG),"regInspector"),
            (interface,"leanInspectorInterface")
        ],h@,Map::empty(),Map::empty()),
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Config: Codec {
    fn empty() -> Table<Self>;
    fn insert(t: &mut Table<Self>, k: &str, v: Self);
    fn lookup<'a>(t: &'a Table<Self>, k: &str) -> Option<&'a Self>;
    fn text<'a>(&'a self, k: &str) -> Option<&'a str>;
    fn unexpected(n: &str) -> Self::Fault;
    fn locked(tag: &str, execution: &str, pins: &Table<Self>) -> Self;
}
#[cfg(not(verus_keep_ghost))]
trait Files<V: Config>: Inputs<V> {
    type Dir: ?Sized;
    fn root(p: &str) -> &Self::Dir;
    fn name(d: &Self::Dir) -> Option<&str>;
    fn file(&mut self, d: &Self::Dir, k: &str) -> bool;
    fn exists(&mut self, d: &Self::Dir, k: &str) -> Read<V, bool>;
    fn json(&mut self, d: &Self::Dir, k: &str) -> Read<V, V>;
    fn lean(&mut self, d: &Self::Dir, k: &str) -> Read<V, V>;
    fn toml(&mut self, d: &Self::Dir, k: &str) -> Read<V, V>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==configured::<V,S>(*old(s),d,owner,V::entries(configs))))]
fn configuration<V: Config, S: Files<V>>(
    s: &mut S,
    d: &S::Dir,
    owner: &str,
    configs: &Table<V>,
) -> Read<V, V> {
    if s.exists(d, "lakefile.lean")? {
        return s.lean(d, "lakefile.lean");
    }
    let value = s.toml(d, "lakefile.toml")?;
    let Some(name) = value.text("name") else {
        return Err(V::error("missing package name"));
    };
    if !package(
        owner.as_bytes(),
        name.as_bytes(),
        V::lookup(configs, name).is_some(),
    ) {
        return Err(V::unexpected(name));
    }
    Ok(value)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),match out{Err(e)=>Err(e),Ok(())=>Ok(V::entries(final(pins)))})==pinned::<V,S>(*old(s),d,V::entries(old(pins))),
    out is Err ==> V::entries(final(pins))==V::entries(old(pins)),
))]
fn collect_lock<V: Config, S: Files<V>>(s: &mut S, d: &S::Dir, pins: &mut Table<V>) -> Read<V, ()> {
    if s.file(d, "lake-manifest.json") {
        let Some(p) = S::name(d) else {
            return Err(V::error("invalid manifest path"));
        };
        V::insert(pins, p, s.json(d, "lake-manifest.json")?);
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),built(out))==scanned::<V,S>(*old(s),roots@,exec@,Map::empty(),Map::empty()),
))]
fn scan<V: Config, S: Files<V>>(
    s: &mut S,
    roots: &[(&S::Dir, &str)],
    exec: &str,
) -> Read<V, Loaded<V>> {
    let mut pins = V::empty();
    let mut configs = V::empty();
    #[cfg(verus_keep_ghost)]
    proof! {assert(roots@.skip(0)==roots@);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=roots.len(),
            scanned::<V,S>(*old(s),roots@,exec@,Map::empty(),Map::empty())==
            scanned::<V,S>(*s,roots@.skip(i as int),exec@,V::entries(&pins),V::entries(&configs)),
        decreases roots.len()-i,
    ))]
    while i < roots.len() {
        let (dir, owner) = roots[i];
        #[cfg(verus_keep_ghost)]
        proof! {assert(roots@.skip(i as int).drop_first()==roots@.skip(i+1));}
        collect_lock(s, dir, &mut pins)?;
        let config = configuration(s, dir, owner, &configs)?;
        V::insert(&mut configs, owner, config);
        i += 1;
    }
    Ok((V::locked("lean-olean-v1", exec, &pins).hash()?, configs))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),built(out))==loaded::<V,S>(*old(s),interface)))]
fn packages<V: Config, S: Files<V>>(s: &mut S, interface: &S::Dir) -> Read<V, Loaded<V>> {
    let exec = execution::<V, S>(s)?;
    let dirs: &[(&S::Dir, &str)] = &[
        (S::root("."), "trureturing"),
        (S::root("Reg"), "reg"),
        (S::root(INSPECTOR), "leanInspector"),
        (S::root(REG), "regInspector"),
        (interface, "leanInspectorInterface"),
    ];
    scan(s, dirs, exec.as_str())
}

type Targets<'a, V> = BTreeMap<&'a str, V>;
#[cfg(verus_keep_ghost)]
use crate::compiler_keys::runtime::before;
#[cfg(verus_keep_ghost)]
verus! {
trait Row:Config{
    spec fn rows(t:&Targets<'_,Self>)->Entries<Self>;
    fn get<'a>(t:&'a Targets<'_,Self>,k:&str)->(r:Option<&'a Self>) ensures match r{
        Some(v)=>Self::rows(t).contains_key(k@) && *v==Self::rows(t)[k@],
        None=>!Self::rows(t).contains_key(k@),
    };
    spec fn at(&self,k:Text)->&Self;
    fn field<'a>(&'a self,k:&str)->(v:&'a Self) ensures v==self.at(k@);
    fn less(a:&str,b:&str)->(ok:bool) ensures ok==(a@!=b@ && before(a@,b@));
}
spec fn ascending(xs:Seq<Text>,n:int)->bool{
    forall|i:int| 1<=i<n ==> (xs[i-1]!=#[trigger] xs[i] && before(xs[i-1],xs[i]))
}
spec fn available<V>(xs:Seq<Text>,t:Entries<V>,n:int)->bool{
    forall|i:int|0<=i<n ==> t.contains_key(#[trigger] xs[i])
}
spec fn pairs<V>(xs:Seq<(&String,&V)>)->Seq<(Text,V)>{
    xs.map_values(|p:(&String,&V)|(p.0@,*p.1))
}
spec fn inputs<V:Row>(xs:Seq<Text>,t:Entries<V>)->Seq<(Text,V)>{
    xs.map_values(|k:Text|(k,*t[k].at("key"@)))
}
spec fn required<V:Row>(xs:Seq<Text>,t:Entries<V>)->Read<V,Seq<(Text,V)>>{
    if available(xs,t,xs.len() as int) && ascending(xs,xs.len() as int) {Ok(inputs(xs,t))}
    else {Err(V::failure("incomplete or unordered legacy prerequisites"@))}
}
}
#[cfg(not(verus_keep_ghost))]
trait Row: Config {
    fn get<'a>(t: &'a Targets<'_, Self>, k: &str) -> Option<&'a Self>;
    fn field<'a>(&'a self, k: &str) -> &'a Self;
    fn less(a: &str, b: &str) -> bool;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ascending(deps.deep_view(),deps@.len() as int)))]
fn ordered<V: Row>(deps: &[String]) -> bool {
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 1<=i,ascending(deps.deep_view(),i as int),
        decreases deps.len()-i,
    ))]
    while i < deps.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let xs=deps.deep_view();
            assert(xs[i as int]==deps@[i as int]@);
            assert(xs[i-1]==deps@[i-1]@);
        }
        if !V::less(deps[i - 1].as_str(), deps[i].as_str()) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!ascending(deps.deep_view(),deps@.len() as int));}
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    required::<V>(deps.deep_view(),V::rows(t))==match out{Err(e)=>Err(e),Ok(v)=>Ok(pairs(v@))},
))]
fn prerequisites<'a, 'b, V: Row>(
    deps: &'a [String],
    t: &'b Targets<'_, V>,
) -> Read<V, Vec<(&'a String, &'b V)>> {
    let mut keys = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant keys.len()<=i,i<=deps.len(),
            (keys.len()==i)==available(deps.deep_view(),V::rows(t),i as int),
            keys.len()==i ==> pairs(keys@)==inputs(deps.deep_view(),V::rows(t)).take(i as int),
        decreases deps.len()-i,
    ))]
    while i < deps.len() {
        let d = &deps[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let xs=deps.deep_view();
            assert(xs[i as int]==d@);
            assert(available(xs,V::rows(t),i+1)==(available(xs,V::rows(t),i as int) && V::rows(t).contains_key(d@)));
        }
        if let Some(target) = V::get(t, d.as_str()) {
            let value = target.field("key");
            #[cfg(verus_keep_ghost)]
            let previous: Ghost<Seq<(&String, &V)>> = verus_exec_expr!(Ghost(keys@));
            keys.push((d, value));
            #[cfg(verus_keep_ghost)]
            proof! {if keys.len()==i+1{
                let all=inputs(deps.deep_view(),V::rows(t));
                assert(all[i as int]==(d@,*value));
                vstd::assert_seqs_equal!(pairs(keys@),all.take(i+1),j=>{
                    if j<i {assert(keys@[j]==previous@[j]);assert(pairs(previous@)[j]==all[j]);}
                    else {assert(j==i);assert(keys@[j]==(d,value));}
                });
            }}
        }
        i += 1;
    }
    if !complete(deps.len(), keys.len(), ordered::<V>(deps)) {
        return Err(V::error("incomplete or unordered legacy prerequisites"));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let all=inputs(deps.deep_view(),V::rows(t));
        assert(all.len()==i);
        assert(all.take(i as int)==all);
    }
    Ok(keys)
}
#[cfg(verus_keep_ghost)]
use crate::compiler_keys::runtime::KeyGraph;
use crate::compiler_keys::runtime::ReadyGraph;
#[cfg(verus_keep_ghost)]
verus! {
trait Module:Row{
    type Graph:ReadyGraph<Fault=Self::Fault>;
    spec fn project(&self,n:Text)->Read<Self,(Self,bool)>;
    fn settings(&self,n:&str)->(r:Read<Self,(Self,bool)>) ensures r==self.project(n@);
    spec fn member(&self,k:Text)->Option<&Self>;
    fn entry<'a>(&'a self,k:&str)->(v:Option<&'a Self>) ensures v==self.member(k@);
    spec fn set(self,k:Text,v:Self)->Self;
    fn assign(&mut self,k:&str,v:&Self) ensures *final(self)==old(self).set(k@,*v);
    fn imports<'a>(g:&'a Self::Graph,n:&str)->(d:&'a Vec<String>)
        requires g.imports().contains_key(n@),
        ensures d.deep_view()==g.imports()[n@];
    spec fn wire(domain:Text,owner:Text,source:Text,build:Self,profile:Text,sha:Text,keys:Seq<(Text,Self)>)->Self;
    fn input(domain:&str,owner:&str,source:&str,build:&Self,profile:&str,sha:&str,keys:&[(&String,&Self)])->(v:Self)
        ensures v==Self::wire(domain@,owner@,source@,*build,profile@,sha@,pairs(keys@));
    spec fn row(key:Text,deps:Seq<Text>)->Self;
    fn target(key:&str,deps:&Vec<String>)->(v:Self) ensures v==Self::row(key@,deps.deep_view());
}
trait Sources<V:Module>:Files<V>{
    spec fn content(self,path:Text)->(Self,Read<V,String>);
    fn sha(&mut self,path:&str)->(r:Read<V,String>) ensures (*final(self),r)==old(self).content(path@);
}
spec fn prepared<V:Module>(row:&V,n:Text,c:Entries<V>)->Read<V,(&str,&str,V)>{
    match row.string("package"@){
        None=>Err(V::failure("missing module owner"@)),
        Some(o)=>match row.string("source"@){
            None=>Err(V::failure("missing source"@)),
            Some(p)=>if !c.contains_key(o@){Err(V::failure("unknown module owner"@))}
            else{match c[o@].project(n){
                Err(e)=>Err(e),
                Ok((v,_))=>{
                    let legacy=match c[o@].member("version"@){
                        None=>v,Some(version)=>v.set("version"@,*version),
                    };
                    Ok((o,p,match c[o@].member("require"@){
                        None=>legacy,Some(r)=>legacy.set("require"@,*r),
                    }))
                },
            }}
        }
    }
}
spec fn keyed<V:Module,S:Sources<V>>(s:S,row:&V,n:Text,d:Text,c:Entries<V>,deps:Seq<Text>,t:Entries<V>)->(S,Read<V,V>){
    match prepared(row,n,c){
        Err(e)=>(s,Err(e)),
        Ok((o,p,v))=>match required(deps,t){
            Err(e)=>(s,Err(e)),
            Ok(keys)=>match v.digest(){
                Err(e)=>(s,Err(e)),
                Ok(h)=>{
                    let (s,r)=s.content(p@);
                    (s,match r{
                        Err(e)=>Err(e),
                        Ok(f)=>match V::wire(d,o@,p@,*row.at("build"@),h@,f@,keys).digest(){
                            Err(e)=>Err(e),Ok(k)=>Ok(V::row(k@,deps)),
                        }
                    })
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Module: Row {
    type Graph: ReadyGraph<Fault = Self::Fault>;
    fn settings(&self, n: &str) -> Read<Self, (Self, bool)>;
    fn entry<'a>(&'a self, k: &str) -> Option<&'a Self>;
    fn assign(&mut self, k: &str, v: &Self);
    fn imports<'a>(g: &'a Self::Graph, n: &str) -> &'a Vec<String>;
    fn input(
        domain: &str,
        owner: &str,
        source: &str,
        build: &Self,
        profile: &str,
        sha: &str,
        keys: &[(&String, &Self)],
    ) -> Self;
    fn target(key: &str, deps: &Vec<String>) -> Self;
}
#[cfg(not(verus_keep_ghost))]
trait Sources<V: Module>: Files<V> {
    fn sha(&mut self, path: &str) -> Read<V, String>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==prepared(row,name@,V::entries(configs))))]
fn prepare<'a, V: Module>(
    row: &'a V,
    name: &str,
    configs: &Table<V>,
) -> Read<V, (&'a str, &'a str, V)> {
    let Some(owner) = row.text("package") else {
        return Err(V::error("missing module owner"));
    };
    let Some(source) = row.text("source") else {
        return Err(V::error("missing source"));
    };
    let Some(config) = V::lookup(configs, owner) else {
        return Err(V::error("unknown module owner"));
    };
    let (mut settings, _) = config.settings(name)?;
    // Historical checkpoint writers included the package version, even when null.
    if let Some(version) = config.entry("version") {
        settings.assign("version", version);
    }
    if let Some(require) = config.entry("require") {
        settings.assign("require", require);
    }
    Ok((owner, source, settings))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires graph.imports().contains_key(name@),
    ensures (*final(s),out)==keyed::<V,S>(*old(s),row,name@,domain@,V::entries(configs),graph.imports()[name@],V::rows(targets)),
))]
fn module<V: Module, S: Sources<V>>(
    s: &mut S,
    row: &V,
    name: &str,
    domain: &str,
    configs: &Table<V>,
    graph: &V::Graph,
    targets: &Targets<'_, V>,
) -> Read<V, V> {
    let (owner, source, settings) = prepare(row, name, configs)?;
    let deps = V::imports(graph, name);
    let keys = prerequisites(deps, targets)?;
    let build = row.field("build");
    let profile = settings.hash()?;
    let file = s.sha(source)?;
    let key = V::input(
        domain,
        owner,
        source,
        build,
        profile.as_str(),
        file.as_str(),
        &keys,
    )
    .hash()?;
    Ok(V::target(key.as_str(), deps))
}

use crate::compiler_keys::runtime::dependency_order;
#[cfg(verus_keep_ghost)]
use crate::compiler_keys::runtime::derived;
#[cfg(verus_keep_ghost)]
verus! {
trait Request:Module{
    spec fn decoded(&self)->Read<Self,Self::Graph>;
    fn graph(&self)->(g:Read<Self,Self::Graph>) ensures g==self.decoded();
    fn targets<'a>()->(t:Targets<'a,Self>) ensures Self::rows(&t)==Map::empty();
    fn put<'a>(t:&mut Targets<'a,Self>,n:&'a str,row:Self)
        ensures Self::rows(final(t))==Self::rows(old(t)).insert(n@,row);
    spec fn response(d:Text,t:Entries<Self>)->Self;
    fn finish(domain:&str,t:&Targets<'_,Self>)->(v:Self)
        ensures v==Self::response(domain@,Self::rows(t));
}
spec fn generated<V:Request,S:Sources<V>>(s:S,data:&V,domain:Text,c:Entries<V>,
    g:Map<Text,Seq<Text>>,xs:Seq<Text>,t:Entries<V>)->(S,Read<V,V>)
    decreases xs.len()
{
    if xs.len()==0{(s,Ok(V::response(domain,t)))}
    else{
        let n=xs[0];
        let row=data.at("modules"@).at(n);
        let (s,r)=keyed::<V,S>(s,row,n,domain,c,g[n],t);
        match r{
            Err(e)=>(s,Err(e)),
            Ok(v)=>generated::<V,S>(s,data,domain,c,g,xs.drop_first(),t.insert(n,v)),
        }
    }
}
spec fn calculated<V:Request,S:Sources<V>>(s:S,data:&V,interface:&S::Dir)->(S,Read<V,V>){
    match data.at("graph"@).decoded(){
        Err(e)=>(s,Err(e)),
        Ok(g)=>{
            let (s,r)=loaded::<V,S>(s,interface);
            match r{
                Err(e)=>(s,Err(e)),
                Ok((d,c))=>match derived(&g){
                    Err(e)=>(s,Err(e)),
                    Ok(xs)=>generated::<V,S>(s,data,d@,c,g.imports(),xs,Map::empty()),
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Request: Module {
    fn graph(&self) -> Read<Self, Self::Graph>;
    fn targets<'a>() -> Targets<'a, Self>;
    fn put<'a>(t: &mut Targets<'a, Self>, n: &'a str, row: Self);
    fn finish(domain: &str, t: &Targets<'_, Self>) -> Self;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==calculated::<V,S>(*old(s),data,interface)))]
fn derive<V: Request, S: Sources<V>>(s: &mut S, data: &V, interface: &S::Dir) -> Read<V, V> {
    let graph = data.field("graph").graph()?;
    let (domain, configs) = packages(s, interface)?;
    let mut targets = V::targets();
    let names = dependency_order(&graph)?;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(names.deep_view().skip(0)==names.deep_view());}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(),names.deep_view().to_set()==graph.imports().dom(),
            calculated::<V,S>(*old(s),data,interface)==generated::<V,S>(*s,data,domain@,V::entries(&configs),
                graph.imports(),names.deep_view().skip(i as int),V::rows(&targets)),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        let name = names[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let xs=names.deep_view();
            assert(xs[i as int]==name@);
            assert(xs.to_set().contains(name@));
            assert(xs.skip(i as int).drop_first()==xs.skip(i+1));
        }
        let row = data.field("modules").field(name);
        let target = module(s, row, name, domain.as_str(), &configs, &graph, &targets)?;
        V::put(&mut targets, name, target);
        i += 1;
    }
    Ok(V::finish(domain.as_str(), &targets))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Console<V:Request>:Sources<V>{
    type Arg;
    type Path;
    spec fn directory(p:&Self::Path)->&Self::Dir;
    fn path(p:&Self::Path)->(d:&Self::Dir) ensures d==Self::directory(p);
    spec fn observed_graph(self,args:Seq<Self::Arg>)->(Self,Read<V,(V,Self::Path)>);
    fn read(&mut self,args:&[Self::Arg])->(r:Read<V,(V,Self::Path)>)
        ensures (*final(self),r)==old(self).observed_graph(args@);
    spec fn printed(self,v:V)->Self;
    fn stdout(&mut self,v:V) ensures *final(self)==old(self).printed(v);
    spec fn diagnostic(self,prefix:Text,e:V::Fault)->Self;
    fn stderr(&mut self,prefix:&str,e:V::Fault) ensures *final(self)==old(self).diagnostic(prefix@,e);
}
spec fn dispatched<V:Request,S:Console<V>>(s:S,args:Seq<S::Arg>)->(S,u8){
    let (s,g)=s.observed_graph(args);
    let (s,r)=match g{
        Err(e)=>(s,Err(e)),
        Ok((data,path))=>calculated::<V,S>(s,&data,S::directory(&path)),
    };
    match r{
        Ok(v)=>(s.printed(v),0u8),
        Err(e)=>(s.diagnostic("legacy checkpoint keys: "@,e),1u8),
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Console<V: Request>: Sources<V> {
    type Arg;
    type Path;
    fn path(p: &Self::Path) -> &Self::Dir;
    fn read(&mut self, args: &[Self::Arg]) -> Read<V, (V, Self::Path)>;
    fn stdout(&mut self, v: V);
    fn stderr(&mut self, prefix: &str, e: V::Fault);
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures (*final(s),code)==dispatched::<V,S>(*old(s),args@)))]
fn run<V: Request, S: Console<V>>(s: &mut S, args: &[S::Arg]) -> u8 {
    let result = match s.read(args) {
        Ok((data, path)) => derive(s, &data, S::path(&path)),
        Err(e) => Err(e),
    };
    match result {
        Ok(v) => {
            s.stdout(v);
            0
        }
        Err(e) => {
            s.stderr("legacy checkpoint keys: ", e);
            1
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_keys::runtime::{current_environment, file_sha};
    use crate::source_graph::runtime::graph;
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Value, json};
    use std::{ffi::OsString, fs, path::Path, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    struct Native;
    impl Inputs<Value> for Native {
        // verus-boundary 4a3d3163e5e24e6a97ee5385f65b9cd9b6c391fd1ad19fc5e96325d135cb622d Forward to the existing report execution requirement with the original error.
        fn require(&mut self) -> Result<()> {
            crate::report_selection::runtime::require_execution()
        }
        // verus-boundary d4136b3385ce73f3dbbd5c2006852025a13a0959c7ec704388a355f5e0f134c6 Forward the original host toolchain, partitions and elan setting from current_environment.
        fn environment(&mut self) -> Result<Env> {
            current_environment()
        }
    }
    impl Codec for Value {
        type Fault = Box<dyn std::error::Error>;
        // verus-boundary d343ca18d69f9efc3928ccc7d1747c595c4870e81a59475412e0ce2cba16b5e0 Convert the original static diagnostic into the CLI error type.
        fn error(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary d43bde0f02fd288f2707da55b4898fb31584c79c0cefc8803c32ada3f0236452 Borrow the two slices returned by the standard library at the first slash.
        fn split(s: &str) -> Option<(&str, &str)> {
            s.split_once('/')
        }
        // verus-boundary 4e85a891426bc7a44e455a58cafaf6bcfab3fcf10b716db2e469ad1d9019b80e Serialize the original tool and environment fields with the joined host names for the execution fingerprint.
        fn profile(tool: &str, hosts: &[&str], sep: &str, elan: &str) -> Self {
            json!({"toolchain":tool,"tools":["lake","lean"],"platform":hosts.join(sep),
        "environment":{"LEAN_PATH":"","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","LEAN_OPTS":"","ELAN_TOOLCHAIN":elan}})
        }
        // verus-boundary 84749c5d1e7ce24c07dd83a2de657fa113a6ad66375e534ac6d910a98feeda2b Forward the exact serialized input to the existing historical fingerprint codec.
        fn hash(&self) -> Result<String> {
            fingerprint(self)
        }
    }

    // verus-boundary a51e620a77dc44e54781e779aa5a61a65ec836a1a3a5458334bd3624f6311542 Forward the checkout JSON and exact interface directory to verified derive with the native readers.
    pub(crate) fn derive(data: &Value, interface: &Path) -> Result<Value> {
        super::derive(&mut Native, data, interface)
    }

    // verus-boundary a1e8b24867585d513932f42f18d05fae8c18e8752c50fe3fd7a9d60bf511ffef Bind the original arguments and output streams and convert the verified status byte to ExitCode.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(super::run::<Value, _>(&mut Native, args))
    }
    impl Config for Value {
        // verus-boundary 2d69ef5107ea16c36efe665b121156af533876f3c9ac08abb4100f72cd4dc2fe Construct the same ordered Rust map for locks and configurations.
        fn empty() -> Table<Self> {
            Table::new()
        }
        // verus-boundary 4d82f1f15b8b6e4fb75fe354530c73df6f201a8b7f48ecb6bc51cead2b959ba6 Store the original path spelling or owner and replace any earlier entry at this key.
        fn insert(t: &mut Table<Self>, k: &str, v: Self) {
            t.insert(k.to_owned(), v);
        }
        // verus-boundary 29a4d52c7fc5e2bb5b5c548cdb921fc7966a3e732263a01959ce02318557bc18 Look up the exact borrowed string in the ordered map.
        fn lookup<'a>(t: &'a Table<Self>, k: &str) -> Option<&'a Self> {
            t.get(k)
        }
        // verus-boundary 309538af68f6147078653332474ede89b107369ed150b35626f0d44c0690c641 Observe the original JSON string field without coercion.
        fn text<'a>(&'a self, k: &str) -> Option<&'a str> {
            self[k].as_str()
        }
        // verus-boundary e8d9168aaa98a587149ebe25de0fb6a6e903003ab363c8cb9d9d6365da7cc326 Format the original package registration diagnostic.
        fn unexpected(n: &str) -> Self::Fault {
            format!("unexpected package registration {n}").into()
        }
        // verus-boundary bc358a3a8b1f09d1c943601a30b972c9c73afc30492609bd7d39732ac38588b3 Serialize the three positional fields of the historical domain input.
        fn locked(tag: &str, execution: &str, pins: &Table<Self>) -> Self {
            json!([tag, execution, pins])
        }
    }
    impl Files<Value> for Native {
        type Dir = Path;
        // verus-boundary 322126fe55578ebb66c28eacca275faeecf247d16cc285a773ab8433c6fcfdb1 Borrow the original relative directory as a native Path.
        fn root(p: &str) -> &Path {
            Path::new(p)
        }
        // verus-boundary bed3f2dd87a37c3477c73e0fd4aa80f9f87a9f3660451106e7d9e30e953de89c Borrow a native path as UTF-8 when representable.
        fn name(d: &Path) -> Option<&str> {
            d.to_str()
        }
        // verus-boundary 2199418a7e68d5a9e45434e495fb075f0930e2a46a113facf645a1d263f9824b Preserve Path::is_file semantics for the optional lock file.
        fn file(&mut self, d: &Path, k: &str) -> bool {
            d.join(k).is_file()
        }
        // verus-boundary 6c0ecab2f77eca40684aadd3ab3e9373f54302adf74b209e16c8dbcd90bf6e64 Preserve Path::try_exists errors when probing the Lake DSL.
        fn exists(&mut self, d: &Path, k: &str) -> Result<bool> {
            Ok(d.join(k).try_exists()?)
        }
        // verus-boundary 3e2310e624f4fbd974c31fcb625afc33d66093a9fcdffb860f291eaf9ae20a88 Read and parse the complete JSON manifest using the native codecs.
        fn json(&mut self, d: &Path, k: &str) -> Result<Value> {
            Ok(serde_json::from_slice(&fs::read(d.join(k))?)?)
        }
        // verus-boundary 0f0811209b61286df5243285575b8c57138d777fbf33fd016a1e9ce2acd697c5 Project the Lake script digest into its original JSON field.
        fn lean(&mut self, d: &Path, k: &str) -> Result<Value> {
            Ok(json!({"lakefile.lean":file_sha(&d.join(k))?}))
        }
        // verus-boundary 59e4b6b9c581a3d65f1da2ea7639abb730af6250e7b8066256920b993934da57 Read the UTF-8 Lake configuration and convert native TOML to JSON.
        fn toml(&mut self, d: &Path, k: &str) -> Result<Value> {
            let data: toml::Value = toml::from_str(&fs::read_to_string(d.join(k))?)?;
            Ok(serde_json::to_value(data)?)
        }
    }

    impl Row for Value {
        // verus-boundary f71a4eb05bfd26ad669551a8ef4e1b612edfe23f50a43cc63d1e5fb9987d6243 Look up a borrowed target by its exact name in the ordered target map.
        fn get<'a>(t: &'a Targets<'_, Self>, k: &str) -> Option<&'a Self> {
            t.get(k)
        }
        // verus-boundary c271c8a141ab50bd4d6828ec7b3261ae8d62a6e98eba948a21633057d118f77f Read JSON by string index with the original null fallback.
        fn field<'a>(&'a self, k: &str) -> &'a Self {
            &self[k]
        }
        // verus-boundary 3097fa1cd793091deddbee693373946deca4e4da1f8c1eee9a41403377ad9e4f Use native str ordering on the UTF-8 names already decoded from the graph.
        fn less(a: &str, b: &str) -> bool {
            a < b
        }
    }
    impl Module for Value {
        type Graph = BTreeMap<String, Vec<String>>;
        // verus-boundary be11818fc9b19b6f29de37a088fee1c31968cb84a7daba3db3a0ada624198c86 Forward the registered package and name to the shared Lake settings projection.
        fn settings(&self, n: &str) -> Result<(Self, bool)> {
            crate::module_settings::project(self, n)
        }
        // verus-boundary e593a1a6e06d7f56bedc9fdf2405a21881ab89e21a12f6e6fc2363c4fc0a225b Observe serde_json field presence including an explicit null.
        fn entry<'a>(&'a self, k: &str) -> Option<&'a Self> {
            self.get(k)
        }
        // verus-boundary e89d685c647ed8f630ff90342a75e616396c9441830c165698cd5c0fc3c14be1 Copy the supplied JSON value into the selected field.
        fn assign(&mut self, k: &str, v: &Self) {
            self[k] = v.clone();
        }
        // verus-boundary 068e413ce393b428c53fa1b3e0ffff337ae29c4c60943ab93d9dfe47c1d9569b Borrow the original graph row at a known name.
        fn imports<'a>(g: &'a Self::Graph, n: &str) -> &'a Vec<String> {
            &g[n]
        }
        // verus-boundary e33e6c552090fa12effda9de7b9e539e39e63250e8c1f2ece102e9117b9c32df Encode the seven positional fields of the historical checkpoint key.
        fn input(
            domain: &str,
            owner: &str,
            source: &str,
            build: &Self,
            profile: &str,
            sha: &str,
            keys: &[(&String, &Self)],
        ) -> Self {
            json!([domain, owner, source, build, profile, sha, keys])
        }
        // verus-boundary ee0d94680c2c970f594e85e108f7f35b01a8d7a98c58aca794dbeb8b4c230f54 Encode a historical target using the unchanged key and direct dependencies.
        fn target(key: &str, deps: &Vec<String>) -> Self {
            json!({"key":key,"deps":deps})
        }
    }
    impl Sources<Value> for Native {
        // verus-boundary 3e7735bbb8b8ed3104443eec76f4d20bad27637872e4739b021a53bf8f477d1c Forward the exact selected source path to the existing file digest reader.
        fn sha(&mut self, path: &str) -> Result<String> {
            file_sha(Path::new(path))
        }
    }
    impl Request for Value {
        // verus-boundary 83da42ec7449e4a98749b57ca668457686145407c11cbc179ec6f4dcc1f5bb5f Decode the selected JSON graph into the native ordered adjacency map.
        fn graph(&self) -> Result<Self::Graph> {
            Ok(serde_json::from_value(self.clone())?)
        }
        // verus-boundary 36fcf0800db2ee5548f333c4f893b8d4061637ea7d98e53384c37c83d221ee90 Create the native ordered target map with borrowed names.
        fn targets<'a>() -> Targets<'a, Self> {
            Targets::new()
        }
        // verus-boundary 380111ad32b6d600d1db8ca7b468bddf51bb151319ba74535ddba7d9c44524f0 Store one computed JSON target under its original borrowed name.
        fn put<'a>(t: &mut Targets<'a, Self>, n: &'a str, row: Self) {
            t.insert(n, row);
        }
        // verus-boundary 743b37015ddf6a113012c015461804533a14f3f488af9fc5a34a5c8d818ad671 Encode the same domain and complete target map in the original JSON result.
        fn finish(domain: &str, t: &Targets<'_, Self>) -> Self {
            json!({"domain":domain,"targets":t})
        }
    }
    impl Console<Value> for Native {
        type Arg = OsString;
        type Path = std::path::PathBuf;
        // verus-boundary b745194a9586616b0956be2f9302c1d965e7bf6e8755cdcaba6f2211b9400af1 Borrow the original interface directory returned by the source graph.
        fn path(p: &Self::Path) -> &Path {
            p.as_path()
        }
        // verus-boundary adb17bb88bc72d4da15f009bcd95c4558c97623809f863047c1b86aea0d4eba8 Forward the original native arguments unchanged to the registered graph reader.
        fn read(&mut self, args: &[OsString]) -> Result<(Value, Self::Path)> {
            graph(args)
        }
        // verus-boundary 2fa45ab9dbf79d5db644ea31e97b8bb64407d06737974f16b17b1f9e415f7b43 Write the supplied JSON value and one newline to the original standard output.
        fn stdout(&mut self, v: Value) {
            println!("{v}");
        }
        // verus-boundary 7b9f64fd209b6a697b7653af540ed8eccad453215c10c5bebcfc67b77fe104eb Write the supplied prefix and error followed by one newline on standard error.
        fn stderr(&mut self, prefix: &str, e: Box<dyn std::error::Error>) {
            eprintln!("{prefix}{e}");
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[derive(Default)]
        struct Mock {
            args: Vec<OsString>,
            out: String,
            err: String,
            reads: Vec<String>,
            fault: &'static str,
            parts: Vec<String>,
            pins: BTreeMap<std::path::PathBuf, Value>,
            configs: BTreeMap<std::path::PathBuf, Value>,
            dsl: BTreeMap<std::path::PathBuf, Value>,
        }
        impl Mock {
            fn record(&mut self, key: &str) -> Result<()> {
                self.reads.push(key.into());
                if self.fault == key {
                    return Err(format!("failed {key}").into());
                }
                Ok(())
            }
        }
        impl Inputs<Value> for Mock {
            fn require(&mut self) -> Result<()> {
                self.record("authorize")
            }
            fn environment(&mut self) -> Result<Env> {
                self.record("environment")?;
                Ok(("tool".into(), self.parts.clone(), "elan".into()))
            }
        }
        #[test]
        fn execution_stops_on_registration_environment_and_missing_host() {
            for (fault, expected, reads) in [
                ("authorize", "failed authorize", &["authorize"][..]),
                (
                    "environment",
                    "failed environment",
                    &["authorize", "environment"][..],
                ),
                ("", "missing host", &["authorize", "environment"][..]),
            ] {
                let mut io = Mock {
                    fault,
                    parts: vec!["ok/a".into(), "unpartitioned".into(), "next/b".into()],
                    ..Mock::default()
                };
                assert_eq!(
                    execution::<Value, _>(&mut io).unwrap_err().to_string(),
                    expected
                );
                assert_eq!(io.reads, reads);
            }
        }
        #[test]
        fn execution_preserves_host_order_repetition_and_first_slash() {
            let mut io = Mock {
                parts: ["t/a/b", "/z", "other/z", "end/"].map(String::from).into(),
                ..Mock::default()
            };
            let value = execution::<Value, _>(&mut io).unwrap();
            let expected = json!({"toolchain":"tool","tools":["lake","lean"],"platform":"a/b+z+z+",
            "environment":{"LEAN_PATH":"","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","LEAN_OPTS":"","ELAN_TOOLCHAIN":"elan"}});
            assert_eq!(value, fingerprint(&expected).unwrap());
            assert_eq!(io.reads, ["authorize", "environment"]);
            assert!(hosts::<Value>(&[]).unwrap().is_empty());
        }
        impl Files<Value> for Mock {
            type Dir = Path;
            fn root(p: &str) -> &Path {
                Path::new(p)
            }
            fn name(d: &Path) -> Option<&str> {
                d.to_str()
            }
            fn file(&mut self, d: &Path, k: &str) -> bool {
                assert_eq!(k, "lake-manifest.json");
                self.reads.push(format!("lock? {}", d.display()));
                self.pins.contains_key(d)
            }
            fn exists(&mut self, d: &Path, k: &str) -> Result<bool> {
                assert_eq!(k, "lakefile.lean");
                self.record(&format!("dsl? {}", d.display()))?;
                Ok(self.dsl.contains_key(d))
            }
            fn json(&mut self, d: &Path, k: &str) -> Result<Value> {
                assert_eq!(k, "lake-manifest.json");
                self.record(&format!("json {}", d.display()))?;
                Ok(self.pins[d].clone())
            }
            fn lean(&mut self, d: &Path, k: &str) -> Result<Value> {
                assert_eq!(k, "lakefile.lean");
                self.record(&format!("lean {}", d.display()))?;
                Ok(self.dsl[d].clone())
            }
            fn toml(&mut self, d: &Path, k: &str) -> Result<Value> {
                assert_eq!(k, "lakefile.toml");
                self.record(&format!("toml {}", d.display()))?;
                Ok(self.configs[d].clone())
            }
        }
        const DIRS: [(&str, &str); 5] = [
            (".", "trureturing"),
            ("Reg", "reg"),
            ("tools/lean-inspector", "leanInspector"),
            ("tools/lean-inspector-reg", "regInspector"),
            ("api", "leanInspectorInterface"),
        ];
        fn workspace() -> Mock {
            let mut io = Mock::default();
            for (dir, owner) in DIRS {
                io.pins
                    .insert(dir.into(), json!({"entire":[owner,{"extra":true}]}));
                io.configs
                    .insert(dir.into(), json!({"name":owner,"require":[{"name":"x"}]}));
            }
            io.dsl.insert("Reg".into(), json!({"lakefile.lean":"hash"}));
            io
        }
        fn load(io: &mut Mock) -> Result<Loaded<Value>> {
            packages(io, Path::new("api"))
        }
        #[test]
        fn packages_bind_every_lock_and_prefer_lake_script_in_declared_order() {
            let mut io = workspace();
            let (key, configs) = load(&mut io).unwrap();
            let execution=fingerprint(&json!({"toolchain":"tool","tools":["lake","lean"],"platform":"",
        "environment":{"LEAN_PATH":"","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","LEAN_OPTS":"","ELAN_TOOLCHAIN":"elan"}})).unwrap();
            assert_eq!(
                key,
                fingerprint(&json!(["lean-olean-v1", execution, io.pins])).unwrap()
            );
            assert_eq!(configs.len(), 5);
            let mut reads = vec![String::from("authorize"), "environment".into()];
            for (dir, owner) in DIRS {
                let kind = if owner == "reg" { "lean" } else { "toml" };
                for op in ["lock?", "json", "dsl?", kind] {
                    reads.push(format!("{op} {dir}"))
                }
                let dir = Path::new(dir);
                assert_eq!(&configs[owner], io.dsl.get(dir).unwrap_or(&io.configs[dir]));
                let mut changed = workspace();
                changed.pins.get_mut(dir).unwrap()["entire"][1]["extra"] = json!(false);
                assert_ne!(key, load(&mut changed).unwrap().0);
            }
            assert_eq!(io.reads, reads);
            let mut previous = Table::from([("Reg".to_owned(), Value::Null)]);
            collect_lock(&mut io, Path::new("Reg"), &mut previous).unwrap();
            assert_eq!(previous["Reg"], io.pins[Path::new("Reg")]);
            let mut partial = workspace();
            partial.pins.remove(Path::new("api"));
            assert_ne!(load(&mut partial).unwrap().0, key);
            assert_eq!(
                &partial.reads[partial.reads.len() - 3..],
                ["lock? api", "dsl? api", "toml api"]
            );
        }
        #[test]
        fn packages_stop_on_first_lock_dsl_or_toml_error() {
            for fault in [
                "authorize",
                "environment",
                "json .",
                "dsl? .",
                "toml .",
                "json Reg",
                "dsl? Reg",
                "lean Reg",
                "toml api",
            ] {
                let mut workspace = workspace();
                workspace.fault = fault;
                assert_eq!(
                    load(&mut workspace).unwrap_err().to_string(),
                    format!("failed {fault}")
                );
                assert_eq!(workspace.reads.last().unwrap(), fault);
            }
        }
        #[test]
        fn packages_reject_missing_mismatched_and_duplicate_registrations() {
            let mut io = workspace();
            for (config, expected) in [
                (json!({}), "missing package name"),
                (json!({"name":"Reg"}), "unexpected package registration Reg"),
            ] {
                io.configs.insert(".".into(), config);
                assert_eq!(load(&mut io).unwrap_err().to_string(), expected);
                assert_eq!(io.reads.last().unwrap(), "toml .");
            }
            let mut io = workspace();
            let prior = Table::from([("trureturing".to_owned(), Value::Null)]);
            assert_eq!(
                configuration(&mut io, Path::new("."), "trureturing", &prior)
                    .unwrap_err()
                    .to_string(),
                "unexpected package registration trureturing"
            );
            assert_eq!(io.reads, ["dsl? .", "toml ."]);
        }
        #[test]
        fn prerequisites_require_every_target_and_strictly_increasing_names() {
            let targets = Targets::from([("A", json!({"key":1})), ("B", json!({"key":2}))]);
            for deps in [["A", "C"], ["A", "A"], ["B", "A"], ["C", "B"]] {
                assert_eq!(
                    prerequisites(&deps.map(String::from), &targets)
                        .unwrap_err()
                        .to_string(),
                    "incomplete or unordered legacy prerequisites"
                );
            }
        }
        #[test]
        fn prerequisites_keep_borrowed_key_pairs_in_order_including_null() {
            let targets = Targets::from([
                ("A", json!({"key":"a"})),
                ("A.X", json!({})),
                ("β", json!({"key":"b"})),
            ]);
            let deps = ["A", "A.X", "β"].map(String::from);
            let got = prerequisites(&deps, &targets).unwrap();
            assert_eq!(json!(got), json!([["A", "a"], ["A.X", null], ["β", "b"]]));
            assert!(prerequisites(&[], &targets).unwrap().is_empty());
            assert_eq!(prerequisites(&deps[1..2], &targets).unwrap().len(), 1);
        }
        impl Sources<Value> for Mock {
            fn sha(&mut self, path: &str) -> Result<String> {
                self.record(&format!("source {path}"))?;
                Ok(format!("sha:{path}"))
            }
        }
        #[test]
        fn module_restores_require_and_hashes_exact_ordered_key_input() {
            let deps = ["A", "B"].map(String::from).to_vec();
            let graph = Table::from([("C".to_owned(), deps.clone())]);
            let targets = Targets::from([("B", json!({"key":"b"})), ("A", json!({"key":"a"}))]);
            let row = json!({"source":"c.lean","package":"p","build":["c.olean"]});
            let mut io = Mock::default();
            for (r, version) in [
                (Some(json!([{"name":"β","rev":"1"}])), None),
                (Some(Value::Null), None),
                (None, None),
                (None, Some(json!("0.1.0"))),
                (Some(json!([{"name":"β","rev":"1"}])), Some(json!("0.1.0"))),
                (Some(Value::Null), Some(Value::Null)),
            ] {
                let mut config = json!({"name":"p","defaultTargets":["C"]});
                let mut projected = json!({"name":"p","lean_lib":[],"lean_exe":[]});
                if let Some(v) = version {
                    config["version"] = v.clone();
                    projected["version"] = v;
                }
                if let Some(v) = r {
                    config["require"] = v.clone();
                    projected["require"] = v;
                }
                let configs = Table::from([("p".to_owned(), config)]);
                let got = module(&mut io, &row, "C", "domain", &configs, &graph, &targets).unwrap();
                let expected = fingerprint(&json!([
                    "domain",
                    "p",
                    "c.lean",
                    ["c.olean"],
                    fingerprint(&projected).unwrap(),
                    "sha:c.lean",
                    [["A", "a"], ["B", "b"]]
                ]))
                .unwrap();
                assert_eq!(got, json!({"key":expected,"deps":["A","B"]}));
            }
            // Fixed v1 vector, independent of the current projection and fingerprint helpers.
            let config = json!({
                "name":"p", "version":"0.1.0",
                "require":[{"name":"dep","rev":"1"}],
                "lean_lib":[{"name":"C","version":"inner"}]
            });
            let configs = Table::from([("p".to_owned(), config)]);
            let got = module(&mut io, &row, "C", "domain", &configs, &graph, &targets).unwrap();
            assert_eq!(
                got["key"],
                "0d7374c4185cd2e71cac08e744aab6b6cd05f9cfcb95e12410f983540f4e592e"
            );
            assert_eq!(io.reads, ["source c.lean"; 7]);
        }
        #[test]
        fn module_checks_owner_source_projection_and_dependencies_before_file() {
            let deps = vec![String::from("missing")];
            let graph = Table::from([("C".to_owned(), deps)]);
            let mut io = Mock {
                fault: "source c.lean",
                ..Mock::default()
            };
            let configs = Table::from([
                ("p".to_owned(), json!({"name":"p"})),
                ("invalid".to_owned(), Value::Null),
            ]);
            for (row, expected) in [
                (json!({}), "missing module owner"),
                (json!({"package":"unknown"}), "missing source"),
                (
                    json!({"package":"unknown","source":"c.lean"}),
                    "unknown module owner",
                ),
                (
                    json!({"package":"invalid","source":"c.lean"}),
                    "invalid Lake project configuration",
                ),
                (
                    json!({"package":"p","source":"c.lean"}),
                    "incomplete or unordered legacy prerequisites",
                ),
            ] {
                assert_eq!(
                    module(
                        &mut io,
                        &row,
                        "C",
                        "domain",
                        &configs,
                        &graph,
                        &Targets::new()
                    )
                    .unwrap_err()
                    .to_string(),
                    expected
                );
                assert!(io.reads.is_empty());
            }
            let graph = Table::from([("C".to_owned(), Vec::new())]);
            let row = json!({"package":"p","source":"c.lean"});
            assert_eq!(
                module(
                    &mut io,
                    &row,
                    "C",
                    "domain",
                    &configs,
                    &graph,
                    &Targets::new()
                )
                .unwrap_err()
                .to_string(),
                "failed source c.lean"
            );
            assert_eq!(io.reads, ["source c.lean"]);
        }
        fn request() -> Value {
            json!({"graph":{"A":["B","C"],"B":["C"],"C":[]},"modules":{
                "A":{"package":"trureturing","source":"A.lean","build":"a"},
                "B":{"package":"reg","source":"B.lean","build":"b"},
                "C":{"package":"trureturing","source":"C.lean","build":"c"}
            }})
        }
        fn calculate(io: &mut Mock, data: &Value) -> Result<Value> {
            super::super::derive(io, data, Path::new("api"))
        }
        #[test]
        fn derive_in_dependency_order_binds_all_targets_and_locks() {
            let mut io = workspace();
            let data = request();
            let result = calculate(&mut io, &data).unwrap();
            assert_eq!(
                &io.reads[io.reads.len() - 3..],
                ["source C.lean", "source B.lean", "source A.lean"]
            );
            let domain = load(&mut workspace()).unwrap().0;
            let root = fingerprint(
                &json!({"name":"trureturing","require":[{"name":"x"}],"lean_lib":[],"lean_exe":[]}),
            )
            .unwrap();
            let reg =
                fingerprint(&json!({"lakefile.lean":"hash","lean_lib":[],"lean_exe":[]})).unwrap();
            let c = fingerprint(&json!([
                domain,
                "trureturing",
                "C.lean",
                "c",
                root,
                "sha:C.lean",
                []
            ]))
            .unwrap();
            let b = fingerprint(&json!([
                domain,
                "reg",
                "B.lean",
                "b",
                reg,
                "sha:B.lean",
                [["C", c]]
            ]))
            .unwrap();
            let a = fingerprint(&json!([
                domain,
                "trureturing",
                "A.lean",
                "a",
                root,
                "sha:A.lean",
                [["B", b], ["C", c]]
            ]))
            .unwrap();
            assert_eq!(
                result,
                json!({"domain":domain,"targets":{"A":{"key":a,"deps":["B","C"]},"B":{"key":b,"deps":["C"]},"C":{"key":c,"deps":[]}}})
            );
            let mut changed = workspace();
            changed.pins.remove(Path::new("api"));
            let other = calculate(&mut changed, &data).unwrap();
            assert_ne!(result["domain"], other["domain"]);
            for n in ["A", "B", "C"] {
                assert_ne!(result["targets"][n]["key"], other["targets"][n]["key"]);
            }
        }
        #[test]
        fn derive_decodes_before_packages_then_checks_order_before_reading_sources() {
            let mut io = workspace();
            io.fault = "authorize";
            let invalid = json!({"graph":42});
            let error = serde_json::from_value::<Table<Vec<String>>>(json!(42)).unwrap_err();
            assert_eq!(
                calculate(&mut io, &invalid).unwrap_err().to_string(),
                error.to_string()
            );
            assert!(io.reads.is_empty());
            let broken = json!({"graph":{"A":["A"],"B":["C"]}});
            assert_eq!(
                calculate(&mut io, &broken).unwrap_err().to_string(),
                "failed authorize"
            );
            for (data, expected) in [
                (broken, "missing dependency: C"),
                (
                    json!({"graph":{"A":["A"]}}),
                    "cycle in compiler dependencies",
                ),
            ] {
                let mut io = workspace();
                assert_eq!(calculate(&mut io, &data).unwrap_err().to_string(), expected);
                assert_eq!(io.reads.last().unwrap(), "toml api");
            }
            let mut io = workspace();
            io.fault = "source B.lean";
            assert_eq!(
                calculate(&mut io, &request()).unwrap_err().to_string(),
                "failed source B.lean"
            );
            assert_eq!(
                &io.reads[io.reads.len() - 2..],
                ["source C.lean", "source B.lean"]
            );
            let mut io = workspace();
            let mut data = request();
            data["graph"]["A"] = json!(["C", "B"]);
            assert_eq!(
                calculate(&mut io, &data).unwrap_err().to_string(),
                "incomplete or unordered legacy prerequisites"
            );
            assert_eq!(io.reads.last().unwrap(), "source B.lean");
            let result = calculate(&mut workspace(), &json!({"graph":{}})).unwrap();
            assert_eq!(result["targets"], json!({}));
        }
        impl Console<Value> for Mock {
            type Arg = OsString;
            type Path = std::path::PathBuf;
            fn path(p: &Self::Path) -> &Path {
                p.as_path()
            }
            fn read(&mut self, args: &[OsString]) -> Result<(Value, Self::Path)> {
                self.args = args.to_vec();
                self.record("graph")?;
                Ok((request(), "api".into()))
            }
            fn stdout(&mut self, v: Value) {
                self.out.push_str(&format!("{v}\n"));
            }
            fn stderr(&mut self, prefix: &str, e: Box<dyn std::error::Error>) {
                self.err.push_str(&format!("{prefix}{e}\n"));
            }
        }
        #[test]
        fn run_preserves_arguments_output_and_exit_status() {
            let mut io = workspace();
            let args = ["arg with spaces", "", "trailing"].map(OsString::from);
            assert_eq!(super::super::run::<Value, _>(&mut io, &args), 0);
            assert_eq!(io.args, args);
            let mut reference = workspace();
            let data = calculate(&mut reference, &request()).unwrap();
            assert_eq!(io.out, format!("{data}\n"));
            assert!(io.err.is_empty());
            assert_eq!(io.reads[0], "graph");
            assert_eq!(io.reads[1..], reference.reads);
        }
        #[test]
        fn run_prints_only_the_first_graph_package_or_source_failure() {
            for fault in [
                "graph",
                "authorize",
                "lean Reg",
                "source C.lean",
                "source A.lean",
            ] {
                let mut io = workspace();
                io.fault = fault;
                assert_eq!(super::super::run::<Value, _>(&mut io, &[]), 1);
                assert!(io.out.is_empty());
                assert_eq!(io.err, format!("legacy checkpoint keys: failed {fault}\n"));
                assert_eq!(io.reads.first().unwrap(), "graph");
                assert_eq!(io.reads.last().unwrap(), fault);
                if fault == "graph" {
                    assert_eq!(io.reads, ["graph"]);
                }
            }
        }
    }
}
