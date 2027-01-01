//! Read-only legacy generation checkpoint discovery for the compiler planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(next => ensures
    next == (reserved || (!found && count >= 980))
))]
fn descend(reserved: bool, found: bool, count: usize) -> bool {
    reserved || (!found && count >= 980)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (size>0 && size<=134217728)
))]
fn index_length(size: u64) -> bool {
    size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (uploaded && digest && id>0 && size==expected)
))]
fn immutable(uploaded: bool, digest: bool, id: u64, size: u64, expected: u64) -> bool {
    uploaded && digest && id > 0 && size == expected
}

use crate::publication_policy::lowercase_hex;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
type Bucket<V> = BTreeMap<String, V>;
const INVALID_BUCKET: &str = "invalid immutable object bucket";
const NO_ASSETS: &str = "missing bucket assets";
const BAD_NAME: &str = "invalid bucket asset name";
const DUPLICATE: &str = "duplicate bucket asset";

#[cfg(verus_keep_ghost)]
verus! {
type Name=Seq<char>;
trait Metadata:Sized{
    type Error;
    spec fn field(&self,k:Name)->Self;
    spec fn string(&self)->Option<&str>;
    spec fn number(&self)->Option<u64>;
    spec fn boolean(&self)->Option<bool>;
    spec fn array(&self)->Option<Seq<Self>>;
    spec fn reason(s:Name)->Self::Error;
    spec fn digest_label(s:Name)->Name;
    spec fn objects(bucket:&Bucket<Self>)->Map<Name,Self>;
    fn at(&self,key:&str)->(r:&Self) ensures *r==self.field(key@);
    fn text(&self)->(r:Option<&str>) ensures r==self.string();
    fn unsigned(&self)->(r:Option<u64>) ensures r==self.number();
    fn flag(&self)->(r:Option<bool>) ensures r==self.boolean();
    fn assets(self)->(r:Option<Vec<Self>>) ensures match r{
        None=>self.field("assets"@).array()==None,
        Some(v)=>self.field("assets"@).array()==Some(v@),
    };
    fn error(msg:&'static str)->(e:Self::Error) ensures e==Self::reason(msg@);
    fn label(s:&str)->(r:String) ensures r@==Self::digest_label(s@);
    fn empty()->(b:Bucket<Self>) ensures Self::objects(&b)==Map::empty();
    fn put(bucket:&mut Bucket<Self>,name:String,item:Self)->(dup:bool)
        ensures dup==Self::objects(old(bucket)).contains_key(name@),
                Self::objects(final(bucket))==Self::objects(old(bucket)).insert(name@,item);
    fn take(entry:&mut Self)->(r:Self) ensures r==*old(entry);
    fn owned(s:&str)->(r:String) ensures r@==s@;
}
spec fn is_text<V:Metadata>(v:V,s:Name)->bool{
    match v.string(){Some(x)=>x@==s,None=>false}
}
spec fn listed<V:Metadata>(xs:Seq<V>,seen:Map<Name,V>)->Result<Map<Name,V>,V::Error>
    decreases xs.len()
{
    if xs.len()==0{Ok(seen)}else{
        match xs[0].field("name"@).string(){
            None=>Err(V::reason(BAD_NAME@)),
            Some(s)=>if seen.contains_key(s@){Err(V::reason(DUPLICATE@))}
                else{listed(xs.drop_first(),seen.insert(s@,xs[0]))},
        }
    }
}
spec fn bucket_result<V:Metadata>(tag:Name,release:Option<V>)->Result<Option<Map<Name,V>>,V::Error>{
    match release{
        None=>Ok(None),
        Some(row)=>if !is_text(row.field("tag_name"@),tag) || row.field("draft"@).boolean()!=Some(false)
            || !(row.field("id"@).number() matches Some(id) && id>0){Err(V::reason(INVALID_BUCKET@))}
            else{match row.field("assets"@).array(){
                None=>Err(V::reason(NO_ASSETS@)),
                Some(xs)=>match listed(xs,Map::empty()){
                    Err(e)=>Err(e),Ok(table)=>Ok(Some(table))
                }
            }}
    }
}
spec fn checked_id<V:Metadata>(v:V,digest:Name,expected:u64)->Option<u64>{
    match v.field("id"@).number(){
        Some(id) if id>0 && v.field("size"@).number()==Some(expected)
            && is_text(v.field("state"@),"uploaded"@)
            && is_text(v.field("digest"@),V::digest_label(digest))=>Some(id),
        _=>None,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Metadata: Sized {
    type Error;
    fn at(&self, key: &str) -> &Self;
    fn text(&self) -> Option<&str>;
    fn unsigned(&self) -> Option<u64>;
    fn flag(&self) -> Option<bool>;
    fn assets(self) -> Option<Vec<Self>>;
    fn error(msg: &'static str) -> Self::Error;
    fn label(s: &str) -> String;
    fn empty() -> Bucket<Self>;
    fn put(bucket: &mut Bucket<Self>, name: String, item: Self) -> bool;
    fn take(entry: &mut Self) -> Self;
    fn owned(s: &str) -> String;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==is_text(*v,s@),))]
fn text_is<V: Metadata>(v: &V, s: &str) -> bool {
    match v.text() {
        Some(a) => a == s,
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    listed(assets@,Map::empty())==match out{Ok(table)=>Ok(V::objects(&table)),Err(e)=>Err(e)},
))]
fn index_assets<V: Metadata>(assets: Vec<V>) -> Result<Bucket<V>, V::Error> {
    #[cfg(verus_keep_ghost)]
    proof! {assert(assets@.skip(0)==assets@);}
    let mut items = assets;
    let mut out = V::empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(), listed(items@.skip(i as int),V::objects(&out))==listed(assets@,Map::empty()),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        let Some(name) = items[i].at("name").text() else {
            return Err(V::error(BAD_NAME));
        };
        let key = V::owned(name);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<V>> = verus_exec_expr!(Ghost(items@.skip(i as int)));
        let item = V::take(&mut items[i]);
        #[cfg(verus_keep_ghost)]
        proof! {assert(prior@.drop_first()==items@.skip(i+1));}
        if V::put(&mut out, key, item) {
            return Err(V::error(DUPLICATE));
        }
        i += 1;
    }
    Ok(out)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    bucket_result(tag@,release)==match out{
        Ok(Some(table))=>Ok(Some(V::objects(&table))),Ok(None)=>Ok(None),Err(e)=>Err(e)
    },
))]
fn fetch_bucket<V: Metadata>(tag: &str, release: Option<V>) -> Result<Option<Bucket<V>>, V::Error> {
    let Some(row) = release else { return Ok(None) };
    if !text_is(row.at("tag_name"), tag)
        || row.at("draft").flag() != Some(false)
        || match row.at("id").unsigned() {
            None => true,
            Some(id) => id == 0,
        }
    {
        return Err(V::error(INVALID_BUCKET));
    }
    let Some(items) = row.assets() else {
        return Err(V::error(NO_ASSETS));
    };
    Ok(Some(index_assets(items)?))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==checked_id(*asset,digest@,expected),))]
fn checked<V: Metadata>(asset: &V, digest: &str, expected: u64) -> Option<u64> {
    let id = asset.at("id").unsigned()?;
    if immutable(
        text_is(asset.at("state"), "uploaded"),
        text_is(asset.at("digest"), V::label(digest).as_str()),
        id,
        asset.at("size").unsigned()?,
        expected,
    ) {
        Some(id)
    } else {
        None
    }
}

const ADDRESS: &str = "invalid generation address";
const EXHAUSTED: &str = "generation bucket address exhausted";
const ROOT: &str = "lean-cache-objects-v1";
#[cfg(verus_keep_ghost)]
verus! {
type Contents<V>=Option<Map<Name,V>>;
spec fn hex(s:Seq<u8>,width:int)->bool{
    s.len()==width && forall|i:int|0<=i<s.len()==>(48<=#[trigger] s[i]<=57 || 97<=s[i]<=102)
}
spec fn key_name(d:Name,index:bool)->Name{if index{"checkpoint-"@+d}else{d}}
spec fn object_tag(d:Name,n:int)->Name{if n==0{ROOT@}else{"lean-cache-objects-v1-"@+d.take(n)}}
spec fn snapshot<V:Metadata>(b:Option<Bucket<V>>)->Contents<V>{
    match b{None=>None,Some(t)=>Some(V::objects(&t))}
}
trait Store:Sized{
    type Item:Metadata<Error=Self::Fault>;
    type Fault;
    spec fn cache(&self)->Map<Name,Contents<Self::Item>>;
    spec fn observed(self,path:Name)->(Self,Result<Option<Self::Item>,Self::Fault>);
    spec fn saved(self,tag:Name,objects:Contents<Self::Item>)->Self;
    fn contains(&self,tag:&str)->(b:bool) ensures b==self.cache().contains_key(tag@);
    fn assets(&self,tag:&str)->(b:Option<&Bucket<Self::Item>>)
        requires self.cache().contains_key(tag@),
        ensures self.cache()[tag@]==match b{None=>None,Some(t)=>Some(Self::Item::objects(t))};
    fn lookup<'a>(b:&'a Bucket<Self::Item>,name:&str)->(r:Option<&'a Self::Item>)
        ensures r==if Self::Item::objects(b).contains_key(name@){Some(&Self::Item::objects(b)[name@])}else{None};
    fn count(b:&Bucket<Self::Item>)->(r:usize) ensures r==Self::Item::objects(b).dom().len();
    fn save(&mut self,tag:&str,b:Option<Bucket<Self::Item>>)
        ensures *final(self)==old(self).saved(tag@,snapshot(b)),
            final(self).cache()==old(self).cache().insert(tag@,snapshot(b));
    fn optional(&mut self,path:&str)->(r:Result<Option<Self::Item>,Self::Fault>)
        ensures (*final(self),r)==old(self).observed(path@),final(self).cache()==old(self).cache();
    fn tag(d:&str,depth:usize)->(tag:String)
        requires hex(d.spec_bytes(),64),1<=depth<=64,
        ensures tag@==object_tag(d@,depth as int);
    fn checkpoint(d:&str)->(s:String) ensures s@=="checkpoint-"@+d@;
    fn release(tag:&str)->(p:String) ensures p@=="releases/tags/"@+tag@;
}
spec fn load<S:Store>(s:S,tag:Name)->(S,Result<(),S::Fault>){
    if s.cache().contains_key(tag){(s,Ok(()))}
    else{
        let (after,r)=s.observed("releases/tags/"@+tag);
        match r{
            Err(e)=>(after,Err(e)),
            Ok(row)=>match bucket_result(tag,row){
                Err(e)=>(after,Err(e)),
                Ok(entries)=>(after.saved(tag,entries),Ok(())),
            }
        }
    }
}
spec fn probe<S:Store>(s:S,d:Name,name:Name,n:int)->(S,Result<Option<(Name,S::Item)>,S::Fault>)
    decreases 65-n
{
    if n>=65{(s,Err(S::Item::reason(EXHAUSTED@)))}
    else{
        let tag=object_tag(d,n);
        let (after,r)=load(s,tag);
        match r{
            Err(e)=>(after,Err(e)),
            Ok(())=>match after.cache()[tag]{
                None=>(after,Ok(None)),
                Some(b)=>{
                    let found=b.contains_key(name);
                    if (found && is_text(b[name].field("state"@),"starter"@) && b[name].field("size"@).number()==Some(0u64))
                        || (!found && b.dom().len()>=980){
                        probe(after,d,name,n+1)
                    }else{(after,Ok(if found{Some((tag,b[name]))}else{None}))}
                }
            }
        }
    }
}
spec fn addressed<S:Store>(s:S,d:Name,index:bool)->(S,Result<Option<(Name,S::Item)>,S::Fault>){
    if hex(vstd::utf8::encode_utf8(d),64){probe(s,d,key_name(d,index),0)}
    else{(s,Err(S::Item::reason(ADDRESS@)))}
}
spec fn located<S:Store>(s:S,d:Name,index:bool)->(S,Result<Option<S::Item>,S::Fault>){
    let (after,r)=addressed(s,d,index);
    (after,match r{Err(e)=>Err(e),Ok(None)=>Ok(None),Ok(Some((_,v)))=>Ok(Some(v))})
}
spec fn resolved<S:Store>(s:S,d:Name,size:u64)->(S,Result<(Name,u64),S::Fault>){
    let (after,r)=addressed(s,d,false);
    (after,match r{
        Err(e)=>Err(e),Ok(None)=>Err(S::Item::reason(MISSING_VOLUME@)),
        Ok(Some((tag,v)))=>match checked_id(v,d,size){
            None=>Err(S::Item::reason(CHANGED@)),Some(id)=>Ok((tag,id)),
        }
    })
}
}
#[cfg(not(verus_keep_ghost))]
trait Store: Sized {
    type Item: Metadata<Error = Self::Fault>;
    type Fault;
    fn contains(&self, tag: &str) -> bool;
    fn assets(&self, tag: &str) -> Option<&Bucket<Self::Item>>;
    fn lookup<'a>(b: &'a Bucket<Self::Item>, name: &str) -> Option<&'a Self::Item>;
    fn count(b: &Bucket<Self::Item>) -> usize;
    fn save(&mut self, tag: &str, b: Option<Bucket<Self::Item>>);
    fn optional(&mut self, path: &str) -> Result<Option<Self::Item>, Self::Fault>;
    fn tag(d: &str, depth: usize) -> String;
    fn checkpoint(d: &str) -> String;
    fn release(tag: &str) -> String;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(remote),out)==load(*old(remote),tag@),
    out.is_ok() ==> final(remote).cache().contains_key(tag@),
))]
fn load_bucket<S: Store>(remote: &mut S, tag: &str) -> Result<(), S::Fault> {
    if !remote.contains(tag) {
        let release = remote.optional(S::release(tag).as_str())?;
        let entries = fetch_bucket(tag, release)?;
        remote.save(tag, entries);
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    located(*old(remote),digest@,index)==(*final(remote),match out{
        Ok(Some(v))=>Ok(Some(*v)),Ok(None)=>Ok(None),Err(e)=>Err(e)
    }),
))]
fn locate<'a, S: Store>(
    remote: &'a mut S,
    digest: &str,
    index: bool,
) -> Result<Option<&'a S::Item>, S::Fault> {
    Ok(match locate_with_tag(remote, digest, index)? {
        Some((_, item)) => Some(item),
        None => None,
    })
}

// The worker must address a range on the actual bucket, including any
// overflow prefix followed by discovery. A plan provides no trusted URL.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    addressed(*old(remote),digest@,index)==(*final(remote),match out{
        Ok(Some((tag,v)))=>Ok(Some((tag@,*v))),Ok(None)=>Ok(None),Err(e)=>Err(e)
    }),
))]
fn locate_with_tag<'a, S: Store>(
    remote: &'a mut S,
    digest: &str,
    index: bool,
) -> Result<Option<(String, &'a S::Item)>, S::Fault> {
    if !lowercase_hex(digest.as_bytes(), 64) {
        return Err(S::Item::error(ADDRESS));
    }
    let name = if index {
        S::checkpoint(digest)
    } else {
        S::Item::owned(digest)
    };
    let mut tag = S::Item::owned(ROOT);
    let mut depth = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant depth<=65,hex(digest.spec_bytes(),64),depth==0 ==> tag@==ROOT@,
            name@==key_name(digest@,index),
            probe(*remote,digest@,name@,depth as int)==addressed(*old(remote),digest@,index),
        decreases 65-depth,
    ))]
    while depth <= 64 {
        if depth > 0 {
            tag = S::tag(digest, depth);
        }
        load_bucket(remote, tag.as_str())?;
        let Some(assets) = remote.assets(tag.as_str()) else {
            return Ok(None);
        };
        let asset = S::lookup(assets, name.as_str());
        let reserved = match asset {
            Some(v) => text_is(v.at("state"), "starter") && v.at("size").unsigned() == Some(0),
            None => false,
        };
        if !descend(reserved, asset.is_some(), S::count(assets)) {
            let Some(found) = remote.assets(tag.as_str()) else {
                return Ok(None);
            };
            return Ok(match S::lookup(found, name.as_str()) {
                Some(value) => Some((tag, value)),
                None => None,
            });
        }
        depth += 1;
    }
    Err(S::Item::error(EXHAUSTED))
}

const MISSING_VOLUME: &str = "missing immutable generation volume";

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    resolved(*old(remote),digest@,size)==(*final(remote),match out{
        Ok((tag,id))=>Ok((tag@,id)),Err(e)=>Err(e)
    }),
))]
fn resolve_volume<S: Store>(
    remote: &mut S, digest: &str, size: u64,
) -> Result<(String, u64), S::Fault> {
    let Some((tag, asset)) = locate_with_tag(remote, digest, false)? else {
        return Err(S::Item::error(MISSING_VOLUME));
    };
    match checked(asset, digest, size) {
        Some(id) => Ok((tag, id)),
        None => Err(S::Item::error(CHANGED)),
    }
}

type Volumes = BTreeMap<String, u64>;
type Sizes<'a> = std::collections::btree_map::Iter<'a, String, u64>;
const CHANGED: &str = "changed generation volume";
const MISSING_RUN: &str = "missing checkpoint publisher";
#[cfg(verus_keep_ghost)]
verus! {
trait History:Store{
    spec fn runs(&self)->Map<Name,Self::Item>;
    spec fn remembered(self,path:Name,v:Self::Item)->Self;
    spec fn sizes(m:&Volumes)->Map<Name,u64>;
    spec fn ordered(m:&Volumes)->Seq<(String,u64)>;
    spec fn left(it:&Sizes)->Seq<(String,u64)>;
    fn empty_sizes()->(m:Volumes) ensures Self::sizes(&m)==Map::empty();
    fn entries(m:&Volumes)->(it:Sizes) ensures Self::left(&it)==Self::ordered(m);
    fn next<'a>(it:&mut Sizes<'a>)->(r:Option<(&'a String,&'a u64)>)
        ensures match r{
            None=>Self::left(old(it)).len()==0,
            Some((k,v))=>Self::left(old(it)).len()>0 && Self::left(old(it))[0]==(*k,*v)
                && Self::left(final(it))==Self::left(old(it)).drop_first(),
        };
    fn insert(m:&mut Volumes,k:&String,v:u64)
        ensures Self::sizes(final(m))==Self::sizes(old(m)).insert(k@,v);
    fn attempt(run:&str,n:&str)->(p:String) ensures p@==attempt_path(run@,n@);
    fn cached(&self,path:&str)->(r:Option<Self::Item>)
        ensures r==if self.runs().contains_key(path@){Some(self.runs()[path@])}else{None};
    fn remember(&mut self,path:String,v:&Self::Item)
        ensures *final(self)==old(self).remembered(path@,*v), final(self).runs()==old(self).runs().insert(path@,*v);
}
spec fn attempt_path(r:Name,n:Name)->Name{"actions/runs/"@+r+"/attempts/"@+n}
spec fn publisher_result<S:History>(s:S,path:Name)->(S,Result<S::Item,S::Fault>){
    if s.runs().contains_key(path){(s,Ok(s.runs()[path]))}
    else{
        let (after,r)=s.observed(path);
        match r{
            Err(e)=>(after,Err(e)),
            Ok(None)=>(after,Err(S::Item::reason(MISSING_RUN@))),
            Ok(Some(v))=>(after.remembered(path,v),Ok(v))
        }
    }
}
spec fn confirmed<S:History>(s:S,rows:Seq<(String,u64)>,done:Map<Name,u64>)->(S,Result<Map<Name,u64>,S::Fault>)
    decreases rows.len()
{
    if rows.len()==0{(s,Ok(done))}else{
        let (digest,size)=rows[0];
        let (after,r)=located(s,digest@,false);
        match r{
            Err(e)=>(after,Err(e)),
            Ok(None)=>confirmed(after,rows.drop_first(),done),
            Ok(Some(v))=>if checked_id(v,digest@,size).is_none(){(after,Err(S::Item::reason(CHANGED@)))}
                else{confirmed(after,rows.drop_first(),done.insert(digest@,size))},
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait History: Store {
    fn empty_sizes() -> Volumes;
    fn entries(m: &Volumes) -> Sizes<'_>;
    fn next<'a>(it: &mut Sizes<'a>) -> Option<(&'a String, &'a u64)>;
    fn insert(m: &mut Volumes, k: &String, v: u64);
    fn attempt(run: &str, n: &str) -> String;
    fn cached(&self, path: &str) -> Option<Self::Item>;
    fn remember(&mut self, path: String, v: &Self::Item);
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),out)==publisher_result(*old(s),attempt_path(run@,attempt@)),
))]
fn publisher<S: History>(s: &mut S, run: &str, attempt: &str) -> Result<S::Item, S::Fault> {
    let path = S::attempt(run, attempt);
    if let Some(record) = s.cached(path.as_str()) {
        return Ok(record);
    }
    let Some(record) = s.optional(path.as_str())? else {
        return Err(S::Item::error(MISSING_RUN));
    };
    s.remember(path, &record);
    Ok(record)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),match out{Ok(m)=>Ok(S::sizes(&m)),Err(e)=>Err(e)})==confirmed(*old(s),S::ordered(sizes),Map::empty()),
))]
fn confirm<S: History>(s: &mut S, sizes: &Volumes) -> Result<Volumes, S::Fault> {
    let mut found = S::empty_sizes();
    let mut it = S::entries(sizes);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant confirmed(*s,S::left(&it),S::sizes(&found))==confirmed(*old(s),S::ordered(sizes),Map::empty()),
        decreases S::left(&it).len(),
    ))]
    loop {
        let Some((digest, size)) = S::next(&mut it) else {
            return Ok(found);
        };
        let Some(asset) = locate(s, digest.as_str(), false)? else {
            continue;
        };
        if checked(asset, digest.as_str(), *size).is_none() {
            return Err(S::Item::error(CHANGED));
        }
        S::insert(&mut found, digest, *size);
    }
}

const NO_ADDRESS: &str = "missing receipt address";
const DOWNLOAD_FAILURE: &str = "generation index download failed";
const BINARY: &str = "Accept: application/octet-stream";
const NOT_FOUND: &str = "(HTTP 404)";
struct Reply {
    success: bool,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Download<S:History>:Sized{
    spec fn endpoint(id:u64)->Name;
    spec fn response(self,path:Name,flag:Name,header:Name)->(Self,Result<Reply,S::Fault>);
    spec fn matches(bytes:Seq<u8>,needle:Name)->bool;
    spec fn decoded(s:S,m:S::Item,bytes:Seq<u8>)->(S,Result<Option<S::Item>,S::Fault>);
    fn asset(id:u64)->(path:String) ensures path@==Self::endpoint(id);
    fn fetch(&mut self,path:&str,flag:&str,header:&str)->(r:Result<Reply,S::Fault>)
        ensures (*final(self),r)==old(self).response(path@,flag@,header@);
    fn contains(bytes:&[u8],needle:&str)->(b:bool) ensures b==Self::matches(bytes@,needle@);
    fn read_index(s:&mut S,m:&S::Item,bytes:&[u8])->(out:Result<Option<S::Item>,S::Fault>)
        ensures (*final(s),out)==Self::decoded(*old(s),*m,bytes@);
}
spec fn downloaded<S:History,D:Download<S>>(s:S,d:D,m:S::Item,size:u64,id:u64)->(S,D,Result<Option<S::Item>,S::Fault>){
    let (next,r)=d.response(D::endpoint(id),"-H"@,BINARY@);
    match r {
        Err(e)=>(s,next,Err(e)),
        Ok(reply)=>if !reply.success{
            if D::matches(reply.stderr@,NOT_FOUND@){(s,next,Ok(None))}
            else{(s,next,Err(S::Item::reason(DOWNLOAD_FAILURE@)))}
        }else if reply.stdout@.len()!=size{(s,next,Ok(None))}
        else{
            let (after,r)=D::decoded(s,m,reply.stdout@);
            (after,next,r)
        },
    }
}
spec fn receipt_result<S:History,D:Download<S>>(s:S,d:D,m:S::Item)->(S,D,Result<Option<S::Item>,S::Fault>){
    match m.field("digest"@).string(){
        None=>(s,d,Err(S::Item::reason(NO_ADDRESS@))),
        Some(digest)=>{
            let (after,r)=located(s,digest@,true);
            match r{
                Err(e)=>(after,d,Err(e)),
                Ok(None)=>(after,d,Ok(None)),
                Ok(Some(v))=>match v.field("size"@).number(){
                    Some(n) if 0<n<=134217728=>match checked_id(v,digest@,n){
                        Some(id)=>downloaded(after,d,m,n,id),
                        None=>(after,d,Ok(None))
                    },
                    _=>(after,d,Ok(None)),
                },
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Download<S: History>: Sized {
    fn asset(id: u64) -> String;
    fn fetch(&mut self, path: &str, flag: &str, header: &str) -> Result<Reply, S::Fault>;
    fn contains(bytes: &[u8], needle: &str) -> bool;
    fn read_index(s: &mut S, m: &S::Item, bytes: &[u8]) -> Result<Option<S::Item>, S::Fault>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),*final(d),out)==receipt_result(*old(s),*old(d),*metadata),
))]
fn receipt<S: History, D: Download<S>>(
    s: &mut S,
    d: &mut D,
    metadata: &S::Item,
) -> Result<Option<S::Item>, S::Fault> {
    let Some(digest) = metadata.at("digest").text() else {
        return Err(S::Item::error(NO_ADDRESS));
    };
    let Some(asset) = locate(s, digest, true)? else {
        return Ok(None);
    };
    let Some(size) = asset.at("size").unsigned() else {
        return Ok(None);
    };
    if !index_length(size) {
        return Ok(None);
    }
    let Some(id) = checked(asset, digest, size) else {
        return Ok(None);
    };
    let out = d.fetch(D::asset(id).as_str(), "-H", BINARY)?;
    if !out.success {
        if D::contains(&out.stderr, NOT_FOUND) {
            return Ok(None);
        }
        return Err(S::Item::error(DOWNLOAD_FAILURE));
    }
    if out.stdout.len() as u64 != size {
        return Ok(None);
    }
    D::read_index(s, metadata, &out.stdout)
}

type Wanted<'a> = std::collections::BTreeSet<&'a str>;
#[cfg(verus_keep_ghost)]
verus! {
spec fn prefixed(s:Name,p:Name)->bool{p.len()<=s.len() && s.take(p.len() as int)==p}
trait Descriptor:Metadata{
    spec fn parsed(text:Name)->Option<Vec<String>>;
    spec fn members(set:&Wanted)->Set<Name>;
    spec fn make(digest:Name,source:Name,keys:Seq<String>)->Self;
    fn strip<'a>(s:&'a str,prefix:&str)->(r:Option<&'a str>) ensures
        match r{
            None=> !prefixed(s@,prefix@),
            Some(d)=> prefixed(s@,prefix@) && d@==s@.skip(prefix@.len() as int),
        };
    fn parse(message:&str)->(r:Option<Vec<String>>) ensures r==Self::parsed(message@);
    fn wanted(set:&Wanted,k:&str)->(b:bool) ensures b==Self::members(set).contains(k@);
    fn build(digest:&str,source:&str,keys:Vec<String>)->(r:Self)
        ensures r==Self::make(digest@,source@,keys@);
}
spec fn relevant(keys:Seq<String>,want:Set<Name>)->bool{
    (forall|i:int|0<=i<keys.len()==>hex(vstd::utf8::encode_utf8(#[trigger] keys[i]@),64))
    && (exists|i:int|0<=i<keys.len() && want.contains(#[trigger] keys[i]@))
}
spec fn described<V:Descriptor>(v:V,p:Name,want:Set<Name>)->Option<V>{
    let tag=v.field("target"@);
    match (v.field("name"@).string(),tag.field("target"@).field("oid"@).string(),tag.field("message"@).string()){
        (Some(name),Some(source),Some(message)) if prefixed(name@,p)=>{
            let digest=name@.skip(p.len() as int);
            if hex(vstd::utf8::encode_utf8(digest),64) && hex(source.spec_bytes(),40){
                match V::parsed(message@){
                    Some(keys) if relevant(keys@,want)=>Some(V::make(digest,source@,keys@)),
                    _=>None,
                }
            }else{None}
        },
        _=>None,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Descriptor: Metadata {
    fn strip<'a>(s: &'a str, prefix: &str) -> Option<&'a str>;
    fn parse(message: &str) -> Option<Vec<String>>;
    fn wanted(set: &Wanted, k: &str) -> bool;
    fn build(digest: &str, source: &str, keys: Vec<String>) -> Self;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==relevant(keys@,V::members(want))))]
fn advertised<V: Descriptor>(keys: &[String], want: &Wanted) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=keys.len(),forall|j:int|0<=j<i==>hex(vstd::utf8::encode_utf8(#[trigger] keys@[j]@),64),
        decreases keys.len()-i,
    ))]
    while i < keys.len() {
        if !lowercase_hex(keys[i].as_str().as_bytes(), 64) {
            return false;
        }
        i += 1;
    }
    i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=keys.len(),forall|j:int|0<=j<keys.len()==>hex(vstd::utf8::encode_utf8(#[trigger] keys@[j]@),64),
            forall|j:int|0<=j<i==> !V::members(want).contains(#[trigger] keys@[j]@),
        decreases keys.len()-i,
    ))]
    while i < keys.len() {
        if V::wanted(want, keys[i].as_str()) {
            return true;
        }
        i += 1;
    }
    false
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==described(*row,prefix@,V::members(wanted))))]
fn descriptor<V: Descriptor>(row: &V, prefix: &str, wanted: &Wanted) -> Option<V> {
    let digest = V::strip(row.at("name").text()?, prefix)?;
    let source = row.at("target").at("target").at("oid").text()?;
    if !lowercase_hex(digest.as_bytes(), 64) || !lowercase_hex(source.as_bytes(), 40) {
        return None;
    }
    let keys = V::parse(row.at("target").at("message").text()?)?;
    if !advertised::<V>(&keys, wanted) {
        return None;
    }
    Some(V::build(digest, source, keys))
}

const QUERY: &str = r#"query($owner:String!, $name:String!, $prefix:String!, $cursor:String){repository(owner:$owner, name:$name){refs(refPrefix:"refs/tags/",query:$prefix,first:100,after:$cursor){nodes{name target{... on Tag{message target{oid}}}} pageInfo{endCursor hasNextPage}}}}"#;
const BAD_REPOSITORY: &str = "invalid publisher repository";
const LIST_FAILED: &str = "failed to list generation checkpoint tags";
const QUERY_FAILED: &str = "generation checkpoint query failed";
#[cfg(verus_keep_ghost)]
verus! {
trait Graph:Descriptor{
    spec fn parts(repo:&str)->Option<(&str,&str)>;
    spec fn body(bytes:Seq<u8>)->Result<Self,Self::Error>;
    spec fn null(&self)->bool;
    spec fn property(&self,key:Name)->Option<Self>;
    fn split(repo:&str)->(r:Option<(&str,&str)>) ensures r==Self::parts(repo);
    fn param(k:&str,v:&str)->(r:String) ensures r@==k@+"="@+v@;
    fn decode(bytes:&[u8])->(r:Result<Self,Self::Error>) ensures r==Self::body(bytes@);
    fn get(&self,key:&str)->(r:Option<&Self>) ensures match r{
        None=>self.property(key@)==None,Some(x)=>self.property(key@)==Some(*x)
    };
    fn is_null(&self)->(b:bool) ensures b==self.null();
    fn rows(&self)->(r:Option<&[Self]>) ensures match r{
        None=>self.array()==None,Some(xs)=>self.array()==Some(xs@)
    };
    fn refs(self)->(v:Self) ensures v==self.field("data"@).field("repository"@).field("refs"@);
}
spec fn argv(args:Seq<&str>)->Seq<Name>{args.map(|i:int,s:&str|s@)}
trait Query<V:Graph>:Sized{
    spec fn sent(self,args:Seq<Name>)->(Self,Result<Reply,V::Error>);
    fn execute(&mut self,args:&[&str])->(r:Result<Reply,V::Error>)
        ensures (*final(self),r)==old(self).sent(argv(args@));
}
spec fn arg_value(c:Option<&str>)->Option<Name>{match c{None=>None,Some(s)=>Some(s@)}}
spec fn graphql(owner:Name,name:Name,prefix:Name,cursor:Option<Name>)->Seq<Name>{
    let args=seq!["api"@,"graphql"@,"-f"@,("query"@+"="@)+QUERY@,"-f"@,("owner"@+"="@)+owner,
        "-f"@,("name"@+"="@)+name,"-f"@,("prefix"@+"="@)+prefix];
    match cursor{None=>args,Some(c)=>args.push("-f"@).push(("cursor"@+"="@)+c)}
}
spec fn listed_page<V:Graph>(r:Result<Reply,V::Error>)->Result<V,V::Error>{
    match r{
        Err(e)=>Err(e),
        Ok(out)=>if !out.success{Err(V::reason(LIST_FAILED@))}
        else{match V::body(out.stdout@){
            Err(e)=>Err(e),
            Ok(body)=>{
                let fail=match body.property("errors"@){
                    None=>false,
                    Some(errors)=> !errors.null() && match errors.array(){None=>true,Some(xs)=>xs.len()!=0},
                };
                if fail{Err(V::reason(QUERY_FAILED@))}
                else{Ok(body.field("data"@).field("repository"@).field("refs"@))}
            },
        }}
    }
}
spec fn queried<V:Graph,Q:Query<V>>(q:Q,repo:&str,p:Name,cursor:Option<Name>)->(Q,Result<V,V::Error>){
    match V::parts(repo){
        None=>(q,Err(V::reason(BAD_REPOSITORY@))),
        Some((owner,name))=>{
            let (next,r)=q.sent(graphql(owner@,name@,p,cursor));
            (next,listed_page::<V>(r))
        },
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Graph: Descriptor {
    fn split(repo: &str) -> Option<(&str, &str)>;
    fn param(k: &str, v: &str) -> String;
    fn decode(bytes: &[u8]) -> Result<Self, Self::Error>;
    fn get(&self, key: &str) -> Option<&Self>;
    fn is_null(&self) -> bool;
    fn rows(&self) -> Option<&[Self]>;
    fn refs(self) -> Self;
}
#[cfg(not(verus_keep_ghost))]
trait Query<V: Graph>: Sized {
    fn execute(&mut self, args: &[&str]) -> Result<Reply, V::Error>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(q),out)==queried::<V,Q>(*old(q),repo,prefix@,arg_value(cursor)),
))]
fn page<V: Graph, Q: Query<V>>(
    q: &mut Q,
    repo: &str,
    prefix: &str,
    cursor: Option<&str>,
) -> Result<V, V::Error> {
    let Some((owner, name)) = V::split(repo) else {
        return Err(V::error(BAD_REPOSITORY));
    };
    let query = V::param("query", QUERY);
    let owner_arg = V::param("owner", owner);
    let name_arg = V::param("name", name);
    let prefix_arg = V::param("prefix", prefix);
    let mut args = Vec::new();
    args.push("api");
    args.push("graphql");
    args.push("-f");
    args.push(query.as_str());
    args.push("-f");
    args.push(owner_arg.as_str());
    args.push("-f");
    args.push(name_arg.as_str());
    args.push("-f");
    args.push(prefix_arg.as_str());
    let after;
    if let Some(c) = cursor {
        after = V::param("cursor", c);
        args.push("-f");
        args.push(after.as_str());
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(argv(args@),graphql(owner@,name@,prefix@,arg_value(cursor)));}
    let out = q.execute(&args)?;
    if !out.success {
        return Err(V::error(LIST_FAILED));
    }
    let body = V::decode(&out.stdout)?;
    if let Some(errors) = body.get("errors") {
        if !errors.is_null() {
            match errors.rows() {
                Some(xs) if xs.is_empty() => {}
                _ => return Err(V::error(QUERY_FAILED)),
            }
        }
    }
    Ok(body.refs())
}

const BAD_DOMAIN: &str = "invalid checkpoint domain";
const NO_TARGETS: &str = "missing compiler targets";
const BAD_KEY: &str = "invalid target key";
const NO_NODES: &str = "missing ref list";
#[cfg(verus_keep_ghost)]
verus! {
trait Targets<'a>:Graph+'a{
    type Iter;
    spec fn object(&self)->Option<Seq<Self>>;
    spec fn left(it:&Self::Iter)->Seq<Self>;
    fn values(&'a self)->(r:Option<Self::Iter>) ensures match r{
        None=>self.object()==None,Some(it)=>self.object()==Some(Self::left(&it)),
    };
    fn next(it:&mut Self::Iter)->(r:Option<&'a Self>) ensures match r{
        None=>Self::left(old(it)).len()==0,
        Some(x)=>Self::left(old(it)).len()>0 && Self::left(old(it))[0]==*x && Self::left(final(it))==Self::left(old(it)).drop_first(),
    };
    fn empty_keys()->(r:Wanted<'a>) ensures Self::members(&r)==Set::empty();
    fn insert_key(w:&mut Wanted<'a>,key:&'a str) ensures Self::members(final(w))==Self::members(old(w)).insert(key@);
    fn prefix(domain:&str)->(s:String) ensures s@==tag_prefix(domain@);
}
spec fn tag_prefix(d:Name)->Name{"lean-checkpoint-v1-"@+d+"-"@}
spec fn request_keys<V:Graph>(rows:Seq<V>,want:Set<Name>)->Result<Set<Name>,V::Error>
    decreases rows.len()
{
    if rows.len()==0{Ok(want)}
    else{match rows[0].field("key"@).string(){
        Some(k) if hex(k.spec_bytes(),64)=>request_keys(rows.drop_first(),want.insert(k@)),
        _=>Err(V::reason(BAD_KEY@))
    }}
}
spec fn requested<'a,V:Targets<'a>>(req:V)->Result<(Name,Set<Name>),V::Error>{
    match req.field("domain"@).string(){
        Some(domain) if hex(domain.spec_bytes(),64)=>match req.field("targets"@).object(){
            None=>Err(V::reason(NO_TARGETS@)),
            Some(rows)=>match request_keys(rows,Set::empty()){
                Err(e)=>Err(e),Ok(want)=>Ok((tag_prefix(domain@),want)),
            }
        },
        _=>Err(V::reason(BAD_DOMAIN@)),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Targets<'a>: Graph + 'a {
    type Iter;
    fn values(&'a self) -> Option<Self::Iter>;
    fn next(it: &mut Self::Iter) -> Option<&'a Self>;
    fn empty_keys() -> Wanted<'a>;
    fn insert_key(w: &mut Wanted<'a>, key: &'a str);
    fn prefix(domain: &str) -> String;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out{Ok(w)=>Ok(V::members(&w)),Err(e)=>Err(e)})==request_keys(V::left(&input),Set::empty()),
))]
fn target_keys<'a, V: Targets<'a>>(input: V::Iter) -> Result<Wanted<'a>, V::Error> {
    let mut it = input;
    let mut wanted = V::empty_keys();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant request_keys(V::left(&it),V::members(&wanted))==request_keys(V::left(&input),Set::empty()),
        decreases V::left(&it).len(),
    ))]
    loop {
        let Some(row) = V::next(&mut it) else {
            return Ok(wanted);
        };
        let Some(key) = row.at("key").text() else {
            return Err(V::error(BAD_KEY));
        };
        if !lowercase_hex(key.as_bytes(), 64) {
            return Err(V::error(BAD_KEY));
        }
        V::insert_key(&mut wanted, key);
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out{Ok((p,w))=>Ok((p@,V::members(&w))),Err(e)=>Err(e)})==requested(*req),
))]
fn request<'a, V: Targets<'a>>(req: &'a V) -> Result<(String, Wanted<'a>), V::Error> {
    let Some(domain) = req.at("domain").text() else {
        return Err(V::error(BAD_DOMAIN));
    };
    if !lowercase_hex(domain.as_bytes(), 64) {
        return Err(V::error(BAD_DOMAIN));
    }
    let prefix = V::prefix(domain);
    let Some(rows) = req.at("targets").values() else {
        return Err(V::error(NO_TARGETS));
    };
    Ok((prefix, target_keys::<V>(rows)?))
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn collected<S:History,D:Download<S>>(s:S,d:D,p:Name,w:Set<Name>,rows:Seq<S::Item>,found:Seq<S::Item>)
    ->(S,D,Result<Seq<S::Item>,S::Fault>) where S::Item:Graph
    decreases rows.len()
{
    if rows.len()==0{(s,d,Ok(found))}
    else{match described(rows[0],p,w){
        None=>collected(s,d,p,w,rows.drop_first(),found),
        Some(meta)=>{
            let (after,reader,r)=receipt_result(s,d,meta);
            match r{
                Err(e)=>(after,reader,Err(e)),
                Ok(v)=>collected(after,reader,p,w,rows.drop_first(),match v{Some(index)=>found.push(index),None=>found}),
            }
        }
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),*final(d),match out{Ok(v)=>Ok(v@),Err(e)=>Err(e)})==match refs.field("nodes"@).array(){
        None=>(*old(s),*old(d),Err(S::Item::reason(NO_NODES@))),
        Some(rows)=>collected(*old(s),*old(d),prefix@,S::Item::members(wanted),rows,snapshots@),
    },
))]
fn collect_nodes<S: History, D: Download<S>>(
    s: &mut S,
    d: &mut D,
    prefix: &str,
    wanted: &Wanted,
    refs: &S::Item,
    snapshots: Vec<S::Item>,
) -> Result<Vec<S::Item>, S::Fault>
where
    S::Item: Graph,
{
    let Some(rows) = refs.at("nodes").rows() else {
        return Err(S::Item::error(NO_NODES));
    };
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(rows@.skip(0),rows@);}
    let mut found = snapshots;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),refs.field("nodes"@).array()==Some(rows@),
            collected(*s,*d,prefix@,S::Item::members(wanted),rows@.skip(i as int),found@)
            ==collected(*old(s),*old(d),prefix@,S::Item::members(wanted),rows@,snapshots@),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(rows@.skip(i as int)[0]==rows@[i as int]);vstd::assert_seqs_equal!(rows@.skip(i as int).drop_first(),rows@.skip(i+1));}
        if let Some(meta) = descriptor(&rows[i], prefix, wanted) {
            if let Some(index) = receipt(s, d, &meta)? {
                found.push(index);
            }
        }
        i += 1;
    }
    Ok(found)
}

type Seen = std::collections::BTreeSet<String>;
const NO_PAGE: &str = "missing pagination";
const NO_CURSOR: &str = "missing cursor";
const REPEAT: &str = "repeated checkpoint cursor";
#[cfg(verus_keep_ghost)]
verus! {
trait Pages:Graph{
    spec fn seen(v:&Seen)->Set<Name>;
    fn start()->(s:Seen) ensures Self::seen(&s)==Set::empty();
    fn remember(s:&mut Seen,c:&str)->(fresh:bool)
        ensures fresh== !Self::seen(old(s)).contains(c@),
            Self::seen(final(s))==Self::seen(old(s)).insert(c@),
            Self::seen(final(s)).len()<=usize::MAX,
            fresh==>Self::seen(final(s)).len()==Self::seen(old(s)).len()+1;
    fn no_keys(keys:&Wanted)->(empty:bool) ensures empty==(Self::members(keys)==Set::empty());
}
spec fn pending_page<V:Pages>(refs:V,seen:Set<Name>)->Result<Option<Name>,V::Error>{
    let info=refs.field("pageInfo"@);
    match info.field("hasNextPage"@).boolean(){
        None=>Err(V::reason(NO_PAGE@)),
        Some(false)=>Ok(None),
        Some(true)=>match info.field("endCursor"@).string(){
            Some(c) if c@.len()>0=>if seen.contains(c@){Err(V::reason(REPEAT@))}else{Ok(Some(c@))},
            _=>Err(V::reason(NO_CURSOR@)),
        },
    }
}
spec fn current(x:Option<String>)->Option<Name>{match x{Some(s)=>Some(s@),None=>None}}
// Each continued page added a distinct key to the native set. The extra
// position covers the terminal page. No request count is imposed at runtime.
spec fn traversal<S:History,D:Download<S>,Q:Query<S::Item>>(
    s:S,d:D,q:Q,repo:&str,p:Name,w:Set<Name>,cursor:Option<Name>,seen:Set<Name>,prior:Seq<S::Item>,left:int,
)->Option<(S,D,Q,Result<Seq<S::Item>,S::Fault>)> where S::Item:Pages
    decreases left
{
    if left<=0{None}
    else if w==Set::empty(){Some((s,d,q,Ok(prior)))}
    else{
        let (next,r)=queried::<S::Item,Q>(q,repo,p,cursor);
        match r{
            Err(e)=>Some((s,d,next,Err(e))),
            Ok(refs)=>match refs.field("nodes"@).array(){
                None=>Some((s,d,next,Err(S::Item::reason(NO_NODES@)))),
                Some(nodes)=>{
                    let (after,reader,result)=collected(s,d,p,w,nodes,prior);
                    match result{
                        Err(e)=>Some((after,reader,next,Err(e))),
                        Ok(found)=>match pending_page(refs,seen){
                            Err(e)=>Some((after,reader,next,Err(e))),
                            Ok(None)=>Some((after,reader,next,Ok(found))),
                            Ok(Some(c))=>traversal(after,reader,next,repo,p,w,Some(c),seen.insert(c),found,left-1),
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Pages: Graph {
    fn start() -> Seen;
    fn remember(s: &mut Seen, c: &str) -> bool;
    fn no_keys(keys: &Wanted) -> bool;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out{Err(e)=>Err(e),Ok(x)=>Ok(current(x))})==pending_page(*refs,V::seen(old(seen))),
    match out{Ok(Some(c))=>V::seen(final(seen))==V::seen(old(seen)).insert(c@)
        && V::seen(final(seen)).len()==V::seen(old(seen)).len()+1 && V::seen(final(seen)).len()<=usize::MAX,_=>true},
))]
fn next_page<V: Pages>(refs: &V, seen: &mut Seen) -> Result<Option<String>, V::Error> {
    let info = refs.at("pageInfo");
    let Some(next) = info.at("hasNextPage").flag() else {
        return Err(V::error(NO_PAGE));
    };
    if !next {
        return Ok(None);
    }
    let Some(after) = info.at("endCursor").text() else {
        return Err(V::error(NO_CURSOR));
    };
    if after.is_empty() {
        return Err(V::error(NO_CURSOR));
    }
    if !V::remember(seen, after) {
        return Err(V::error(REPEAT));
    }
    Ok(Some(V::owned(after)))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    Some((*final(s),*final(d),*final(q),match out{Ok(v)=>Ok(v@),Err(e)=>Err(e)}))
        ==traversal(*old(s),*old(d),*old(q),repo,prefix@,S::Item::members(wanted),None,Set::empty(),Seq::empty(),usize::MAX+1),
))]
fn scan<S: History, D: Download<S>, Q: Query<S::Item>>(
    s: &mut S,
    d: &mut D,
    q: &mut Q,
    repo: &str,
    prefix: &str,
    wanted: &Wanted,
) -> Result<Vec<S::Item>, S::Fault>
where
    S::Item: Pages,
{
    let mut snapshots = Vec::new();
    if S::Item::no_keys(wanted) {
        return Ok(snapshots);
    }
    let mut cursor = None::<String>;
    let mut seen = S::Item::start();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant S::Item::members(wanted)!=Set::empty(), S::Item::seen(&seen).len()<=usize::MAX,
            traversal(*s,*d,*q,repo,prefix@,S::Item::members(wanted),current(cursor),S::Item::seen(&seen),snapshots@,usize::MAX+1-S::Item::seen(&seen).len())
            ==traversal(*old(s),*old(d),*old(q),repo,prefix@,S::Item::members(wanted),None,Set::empty(),Seq::empty(),usize::MAX+1),
        decreases usize::MAX-S::Item::seen(&seen).len(),
    ))]
    loop {
        let after = match &cursor {
            Some(c) => Some(c.as_str()),
            None => None,
        };
        let refs = page::<S::Item, Q>(q, repo, prefix, after)?;
        snapshots = collect_nodes(s, d, prefix, wanted, &refs, snapshots)?;
        let Some(next) = next_page(&refs, &mut seen)? else {
            return Ok(snapshots);
        };
        cursor = Some(next);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Selection:History{
    type Request;
    spec fn array(req:Self::Item,key:Name,rows:Seq<Self::Item>)->Self::Item;
    spec fn cleared(req:Self::Item,key:Name)->Self::Item;
    spec fn decoded(req:Self::Item)->Result<Self::Request,Self::Fault>;
    spec fn selected(self,req:Self::Request)->(Self,Result<Self::Item,Self::Fault>);
    fn set_array(req:&mut Self::Item,key:&str,rows:Vec<Self::Item>)
        ensures *final(req)==Self::array(*old(req),key@,rows@);
    fn clear(req:&mut Self::Item,key:&str)
        ensures *final(req)==Self::cleared(*old(req),key@);
    fn decode(req:Self::Item)->(r:Result<Self::Request,Self::Fault>) ensures r==Self::decoded(req);
    fn select(&mut self,req:Self::Request)->(out:Result<Self::Item,Self::Fault>)
        ensures (*final(self),out)==old(self).selected(req);
}
spec fn discovery<S:Selection,D:Download<S>,Q:Query<S::Item>>(s:S,d:D,q:Q,repo:&str,req:S::Item)
    ->Option<(S,D,Q,Result<S::Item,S::Fault>)> where S::Item:Pages+for<'a> Targets<'a>
{
    match requested(req){
        Err(e)=>Some((s,d,q,Err(e))),
        Ok((prefix,want))=>match traversal(s,d,q,repo,prefix,want,None,Set::empty(),Seq::empty(),usize::MAX+1){
            None=>None,
            Some((remote,reader,query,snapshots))=>match snapshots{
                Err(e)=>Some((remote,reader,query,Err(e))),
                Ok(rows)=>match S::decoded(S::cleared(S::array(req,"snapshots"@,rows),"confirmed"@)){
                    Err(e)=>Some((remote,reader,query,Err(e))),
                    Ok(input)=>{
                        let (after,result)=remote.selected(input);
                        Some((after,reader,query,result))
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Selection: History {
    type Request;
    fn set_array(req: &mut Self::Item, key: &str, rows: Vec<Self::Item>);
    fn clear(req: &mut Self::Item, key: &str);
    fn decode(req: Self::Item) -> Result<Self::Request, Self::Fault>;
    fn select(&mut self, req: Self::Request) -> Result<Self::Item, Self::Fault>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    Some((*final(s),*final(d),*final(q),out))==discovery(*old(s),*old(d),*old(q),repo,input),
))]
fn discover<S: Selection, D: Download<S>, Q: Query<S::Item>>(
    s: &mut S,
    d: &mut D,
    q: &mut Q,
    repo: &str,
    input: S::Item,
) -> Result<S::Item, S::Fault>
where
    S::Item: Pages + for<'a> Targets<'a>,
{
    let mut req = input;
    let (prefix, wanted) = request(&req)?;
    let snapshots = scan(s, d, q, repo, prefix.as_str(), &wanted)?;
    S::set_array(&mut req, "snapshots", snapshots);
    S::clear(&mut req, "confirmed");
    s.select(S::decode(req)?)
}

const DIAGNOSTIC: &str = "discover historical checkpoints: ";
#[cfg(verus_keep_ghost)]
verus! {
trait Console<P>:Sized{
    type Value:Graph;
    spec fn read(self,path:P)->(Self,Result<Vec<u8>,<Self::Value as Metadata>::Error>);
    spec fn planned(self,req:Self::Value)->(Self,Result<Self::Value,<Self::Value as Metadata>::Error>);
    spec fn printed(self,value:Self::Value)->Self;
    spec fn failure(self,prefix:Name,e:<Self::Value as Metadata>::Error)->Self;
    fn file(&mut self,path:P)->(r:Result<Vec<u8>,<Self::Value as Metadata>::Error>)
        ensures (*final(self),r)==old(self).read(path);
    fn plan(&mut self,req:Self::Value)->(r:Result<Self::Value,<Self::Value as Metadata>::Error>)
        ensures (*final(self),r)==old(self).planned(req);
    fn stdout(&mut self,value:Self::Value) ensures *final(self)==old(self).printed(value);
    fn stderr(&mut self,prefix:&str,e:<Self::Value as Metadata>::Error)
        ensures *final(self)==old(self).failure(prefix@,e);
}
spec fn execution<P,C:Console<P>>(c:C,path:P)->(C,Result<C::Value,<C::Value as Metadata>::Error>){
    let (after,r)=c.read(path);
    match r{
        Err(e)=>(after,Err(e)),
        Ok(bytes)=>match C::Value::body(bytes@){
            Err(e)=>(after,Err(e)),
            Ok(req)=>after.planned(req),
        },
    }
}
spec fn command<P,C:Console<P>>(c:C,path:P)->(C,u8){
    let (after,r)=execution(c,path);
    match r{
        Ok(v)=>(after.printed(v),0u8),
        Err(e)=>(after.failure(DIAGNOSTIC@,e),1u8),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Console<P>: Sized {
    type Value: Graph;
    fn file(&mut self, path: P) -> Result<Vec<u8>, <Self::Value as Metadata>::Error>;
    fn plan(&mut self, req: Self::Value) -> Result<Self::Value, <Self::Value as Metadata>::Error>;
    fn stdout(&mut self, value: Self::Value);
    fn stderr(&mut self, prefix: &str, e: <Self::Value as Metadata>::Error);
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(c),out)==execution(*old(c),path)))]
fn execute<P, C: Console<P>>(
    path: P,
    c: &mut C,
) -> Result<C::Value, <C::Value as Metadata>::Error> {
    let bytes = c.file(path)?;
    c.plan(C::Value::decode(&bytes)?)
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures (*final(c),code)==command(*old(c),path)))]
fn run<P, C: Console<P>>(path: P, c: &mut C) -> u8 {
    match execute(path, c) {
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
    use crate::module_promotion::runtime::{api, gh, optional};

    use serde_json::{Value, json};
    use std::{collections::BTreeMap, error::Error, ffi::OsStr, fs, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    impl Metadata for Value {
        type Error = Box<dyn Error>;
        // verus-boundary 52b2cbfb2dbcd6ff7ba61860c82828d23b771e5fd6f26ddc2253082471a34f4f Borrow the original JSON field using the serde_json indexing convention.
        fn at(&self, key: &str) -> &Self {
            &self[key]
        }
        // verus-boundary 1f5b57213b2f67e600a05d87a866be48001338d1fa65887283ab8ac22de3f865 Observe the JSON string representation.
        fn text(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary 52a254a041c2c451132eded99c41ad347076c87b4d180f69906c398e32bd5afd Observe serde_json Value::as_u64.
        fn unsigned(&self) -> Option<u64> {
            self.as_u64()
        }
        // verus-boundary 74d2aedb16e63d9d4e8d43ada2b0735508dc335e3f90f3259299258864bbfe25 Observe serde_json Value::as_bool.
        fn flag(&self) -> Option<bool> {
            self.as_bool()
        }
        // verus-boundary daabf9cafe3e0cc180c9886a6ca8d87d21ef78d8f7a1720241f05dd7a2d07dc7 Take the original JSON array storage without copying its contents.
        fn assets(mut self) -> Option<Vec<Self>> {
            self["assets"].as_array_mut().map(std::mem::take)
        }
        // verus-boundary 9bda894caad0949409d67ff16ddfe2f3692bca032e31145b9290d2f5b1b9abbf Convert a static diagnostic to the boxed error type.
        fn error(msg: &'static str) -> Self::Error {
            msg.into()
        }
        // verus-boundary 29de542928f4ce5e5110d46cdbf47555cafd387da90e1e51f050b0feece996d7 Format the original GitHub SHA-256 digest label.
        fn label(s: &str) -> String {
            format!("sha256:{s}")
        }
        // verus-boundary 6ff502ed461d75c87e0f8092c52fa5458af6b036d79d35eeb8552bdf9b373910 Create the native empty BTreeMap.
        fn empty() -> Bucket<Self> {
            BTreeMap::new()
        }
        // verus-boundary 650aff3e85d07d984278f57387d70b065f4df0a2a87285e585ba9015c68f4725 Observe the previous value returned by native BTreeMap insertion.
        fn put(bucket: &mut Bucket<Self>, name: String, item: Self) -> bool {
            bucket.insert(name, item).is_some()
        }
        // verus-boundary bee6f1831bd4b8ddf26fb1551840b74c8ad148ac7eb5698f01adfcd4f8747323 Move the original indexed JSON entry out of the array.
        fn take(entry: &mut Self) -> Self {
            entry.take()
        }
        // verus-boundary 30ec288ff65f8aef885b73aaed15aaeb073f71a52ecaa87291770c06afbf833e Copy a borrowed key into its native String.
        fn owned(s: &str) -> String {
            s.to_owned()
        }
    }

    struct Remote<F> {
        buckets: BTreeMap<String, Option<Bucket<Value>>>,
        runs: BTreeMap<String, Value>,
        get: F,
    }
    impl<F: FnMut(&str) -> Result<Option<Value>>> Store for Remote<F> {
        type Item = Value;
        type Fault = Box<dyn Error>;
        // verus-boundary f28499713bee48ac7c083c47f53bfa9ce8aa18b039805ef245f22c2a81d8e608 Read native bucket cache membership.
        fn contains(&self, tag: &str) -> bool {
            self.buckets.contains_key(tag)
        }
        // verus-boundary 1a32f12a9da593bbd6aed7a0e6b26186c1e7142344f66a1f53d2ea1f1b960c99 Borrow the cached optional asset map for a known tag.
        fn assets(&self, tag: &str) -> Option<&Bucket<Value>> {
            self.buckets[tag].as_ref()
        }
        // verus-boundary cd3c7ae3a34667b253d4f23b5ce9fb9f50f135d7415ce4d9a708b5a51a8af4cf Observe native BTreeMap lookup by asset name.
        fn lookup<'a>(b: &'a Bucket<Value>, name: &str) -> Option<&'a Value> {
            b.get(name)
        }
        // verus-boundary 45b530619bfe21f3d28e1dc38594a3289d2983fef5b724b1e8e7f9beb88f45c1 Read the native BTreeMap length.
        fn count(b: &Bucket<Value>) -> usize {
            b.len()
        }
        // verus-boundary 102faa9e217897a52017de40e3d3a6e4a04060042cd46dc323dab5a4d960a4d0 Insert a cached bucket or cached absence under the supplied tag.
        fn save(&mut self, tag: &str, b: Option<Bucket<Value>>) {
            self.buckets.insert(tag.to_owned(), b);
        }
        // verus-boundary 82e212316b907d85fd8201405493213e2885089f2aaf2bac9cbadff04fd6852e Forward the endpoint to module_promotion::optional or the injected reader unchanged.
        fn optional(&mut self, path: &str) -> Result<Option<Value>> {
            (self.get)(path)
        }
        // verus-boundary 4664c707f91893e67209a0ee2c1459e4bec7198ddebd924a5deb1b0f16014557 Format the original bucket tag using a validated ASCII prefix of depth 1 through 64.
        fn tag(d: &str, depth: usize) -> String {
            format!("lean-cache-objects-v1-{}", &d[..depth])
        }
        // verus-boundary a1a6767eb3f9be0564df2877d6332333ba6957df9f39a61fa19d800c42538d51 Format the original index asset name.
        fn checkpoint(d: &str) -> String {
            format!("checkpoint-{d}")
        }
        // verus-boundary 832eab32d4d67967c3d5a5470183d68f6029ca7425ee394938105cef342a551e Format the Release tag endpoint.
        fn release(tag: &str) -> String {
            format!("releases/tags/{tag}")
        }
    }
    impl<F: FnMut(&str) -> Result<Option<Value>>> History for Remote<F> {
        // verus-boundary 51f84b43fb939d7cbf3e16c4d20b52207c0e1deadcb69c63d3be82a4b469eb30 Create the native empty BTreeMap for confirmed sizes.
        fn empty_sizes() -> Volumes {
            Volumes::new()
        }
        // verus-boundary 5f995ff240442e7bf761fbf180f2699e67750aba1bbab0a035758c47ebf309d5 Borrow the native BTreeMap iterator in ascending key order.
        fn entries(m: &Volumes) -> Sizes<'_> {
            m.iter()
        }
        // verus-boundary 462ec0c176c8ebce969f3bc51baa8b1da7176857abdb02e985e15bc9595c0baa Observe the next borrowed key and size from the native iterator.
        fn next<'a>(it: &mut Sizes<'a>) -> Option<(&'a String, &'a u64)> {
            it.next()
        }
        // verus-boundary 170b13b60ed23b2a567990ff72b27236099e5304c15b91d48112bbf9bdc59fc5 Copy the borrowed digest and insert the confirmed size in the native map.
        fn insert(m: &mut Volumes, k: &String, v: u64) {
            m.insert(k.clone(), v);
        }
        // verus-boundary 9d3667f7adc48c6a5d49b5720448ff9cedeee3e8aa0c949197d78602574eb380 Format the original run and attempt endpoint.
        fn attempt(run: &str, n: &str) -> String {
            format!("actions/runs/{run}/attempts/{n}")
        }
        // verus-boundary c2842c77a4ccbb6c9d712bb4c1df073aa3652b5ab7678e33b89192e1e3b45239 Clone the optional cached JSON record for this endpoint.
        fn cached(&self, path: &str) -> Option<Value> {
            self.runs.get(path).cloned()
        }
        // verus-boundary 52c43ccdd3f0c505366827470b847fc25fa149f1a8cce849482676b776daa14c Clone the supplied JSON record into the native endpoint cache.
        fn remember(&mut self, path: String, v: &Value) {
            self.runs.insert(path, v.clone());
        }
    }
    impl<F, D> Download<Remote<F>> for D
    where
        F: FnMut(&str) -> Result<Option<Value>>,
        D: FnMut(&str, &str, &str) -> Result<Reply>,
    {
        // verus-boundary c2fd6019519db6bf87862d8b98a5f09e7c6f3660086df683ca5f0247dcfb2da7 Format the original GitHub Release asset endpoint for the supplied id.
        fn asset(id: u64) -> String {
            format!("releases/assets/{id}")
        }
        // verus-boundary fe8e553a4fb2af631b6495d2615e44ef5cecdba56aa265bed31715ad9f427ca3 Forward the endpoint and both arguments to the injected binary reader.
        fn fetch(&mut self, path: &str, flag: &str, header: &str) -> Result<Reply> {
            self(path, flag, header)
        }
        // verus-boundary e95e658a0ad89e73d2888f708d771a09d6e7df96e00810d12168f22ec3042c91 Observe native lossy UTF-8 decoding and substring membership for the supplied needle.
        fn contains(bytes: &[u8], needle: &str) -> bool {
            String::from_utf8_lossy(bytes).contains(needle)
        }
        // verus-boundary cb26d14eb87818dad879692036e3c8f7de9f1294bf75a2d9d5bbd4062793992a Forward original metadata and raw bytes to legacy_receipt::read_index with the publisher callback.
        fn read_index(s: &mut Remote<F>, m: &Value, bytes: &[u8]) -> Result<Option<Value>> {
            crate::legacy_receipt::runtime::read_index(m, bytes, |r, a| publisher(s, r, a))
        }
    }
    // verus-boundary 7ac88f3cdf741b930cc2e7b550e6e8af564172ac7cd1fde6df461c9c94a9a057 Run the bound API command with both supplied arguments and preserve native status and streams.
    fn download(path: &str, flag: &str, header: &str) -> Result<Reply> {
        let out = api(path).args([flag, header]).output()?;
        Ok(Reply {
            success: out.status.success(),
            stdout: out.stdout,
            stderr: out.stderr,
        })
    }
    impl Descriptor for Value {
        // verus-boundary 0dc2571382d8fa6034ffc2a9d3c2658d6478c8f346e1344c48ee1c193dbe023b Read the native str::strip_prefix result for the supplied prefix.
        fn strip<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
            s.strip_prefix(prefix)
        }
        // verus-boundary 5b18014852c98c708c3491b9e4f6a45e8d8bca8db4fbc501dc08c031cbcbdc17 Observe serde decoding as a vector of strings without converting malformed values.
        fn parse(message: &str) -> Option<Vec<String>> {
            serde_json::from_str(message).ok()
        }
        // verus-boundary e246ee0a49c9ab5207eddfbae30434f17f246639435d1f4a6b0ff2c866871af7 Observe native BTreeSet membership of the borrowed key.
        fn wanted(set: &Wanted, k: &str) -> bool {
            set.contains(k)
        }
        // verus-boundary 9125d9d7cd6db2c896af19b44b5640fd7ff903c251fc9017525fffdc81c14f4a Construct the original JSON descriptor from the supplied fields.
        fn build(digest: &str, source: &str, keys: Vec<String>) -> Self {
            json!({"digest":digest,"source":source,"advertised":keys})
        }
    }
    impl Graph for Value {
        // verus-boundary 0e431c078cf1a5cc9e78e18989d68329baa7f02c925c96c86337f71978e3a791 Observe the first slash split of the configured repository.
        fn split(repo: &str) -> Option<(&str, &str)> {
            repo.split_once('/')
        }
        // verus-boundary a89cbe78b536bf333dcd9b383d7bb32ae2bb0338f7e161ff96b7913ab24a8c23 Format one supplied GraphQL parameter as a native key=value pair.
        fn param(k: &str, v: &str) -> String {
            format!("{k}={v}")
        }
        // verus-boundary 4e8920ee15c8aedfe581f0bf0185c95b1c4ecdb0c584f66bc3ada15a2d846ba8 Decode the original response bytes with serde_json and preserve its error.
        fn decode(bytes: &[u8]) -> Result<Self> {
            Ok(serde_json::from_slice(bytes)?)
        }
        // verus-boundary 4c87be494d654abbf1819f3f60fa52178bcddbf84f802e2c971c655c19a39975 Borrow a JSON property with Value::get.
        fn get(&self, key: &str) -> Option<&Self> {
            Value::get(self, key)
        }
        // verus-boundary 94de28499a99f4c049bea1d7d025341d2f9f5be5abdcb9e5cd8f1a6ed7e536b6 Observe the JSON null variant.
        fn is_null(&self) -> bool {
            Value::is_null(self)
        }
        // verus-boundary 8b9989854d8a714b35811872a933c9078198b4629c07208e38aef329e4b28873 Borrow the JSON array as a slice when present.
        fn rows(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary 85962e05360512c99ce88585d67cd6510478a68218df4439bb2362ecebf83675 Move out data.repository.refs using the original serde JSON indexing.
        fn refs(mut self) -> Self {
            self["data"]["repository"]["refs"].take()
        }
    }
    impl<F: FnMut(&[&str]) -> Result<Reply>> Query<Value> for F {
        // verus-boundary befff23ff8c9e6537aba466fd7c973c1ebed1f2522f677f35ff4bffd5aad5fe8 Forward the unmodified argument slice to the supplied query operation.
        fn execute(&mut self, args: &[&str]) -> Result<Reply> {
            self(args)
        }
    }
    // verus-boundary 63fb446bc64b0c58bf4b6253c073796933aca5916ab4483fd178eb9ef48155cb Run the bound gh command with the supplied arguments and preserve its status and streams.
    fn graphql_request(args: &[&str]) -> Result<Reply> {
        let out = gh().args(args).output()?;
        Ok(Reply {
            success: out.status.success(),
            stdout: out.stdout,
            stderr: out.stderr,
        })
    }
    impl<'a> Targets<'a> for Value {
        type Iter = serde_json::map::Values<'a>;
        // verus-boundary 5d7d09e8e7487cd8d82d331f23868085a426845a821ba8cac3963b8a49488fa2 Borrow the original serde_json object values iterator when the input is an object.
        fn values(&'a self) -> Option<Self::Iter> {
            self.as_object().map(serde_json::Map::values)
        }
        // verus-boundary c0f108286b8d4ecd4927d76b958cd134209ca1466f5411634583c1dcdc97b72b Observe one item from the native serde_json values iterator or its exhaustion.
        fn next(it: &mut Self::Iter) -> Option<&'a Self> {
            it.next()
        }
        // verus-boundary 29bb878f8b39b94ebfa8bcd5442a5e4ea6dbf325d5feb88cf85fcbd427ff9a20 Construct the empty native set of borrowed keys.
        fn empty_keys() -> Wanted<'a> {
            Wanted::new()
        }
        // verus-boundary 79f5c335e0dc2ab1be1ba10f8fe2d228b0bf9cdc82d9b048aee1e636a498ea2b Insert the borrowed key into the native set using content equality.
        fn insert_key(w: &mut Wanted<'a>, key: &'a str) {
            w.insert(key);
        }
        // verus-boundary c2b7bad5747182fc9c8bbb1bada48cc58d7b1e1e95d84d649104230690bced82 Format the original checkpoint tag prefix from the supplied domain.
        fn prefix(domain: &str) -> String {
            format!("lean-checkpoint-v1-{domain}-")
        }
    }
    impl Pages for Value {
        // verus-boundary 93e3ffcd80b02ec7ea21c2a2adeac3757857a486017e2a2df2508eae8e95ca2d Create the native empty set of pagination cursors.
        fn start() -> Seen {
            Seen::new()
        }
        // verus-boundary 5a5435aa832d75a30a0904b6afdaca6c2eaf37da0f26a818897dbcaf8af35400 Use native BTreeSet insertion and its fresh-key flag, assuming representable cardinality after insertion.
        fn remember(s: &mut Seen, c: &str) -> bool {
            s.insert(c.to_owned())
        }
        // verus-boundary 377fcd18a46a526a571935ba61765d5696fc7a9ece4b27df0742d148d447125d Observe native emptiness of the requested key set.
        fn no_keys(keys: &Wanted) -> bool {
            keys.is_empty()
        }
    }
    impl<F: FnMut(&str) -> Result<Option<Value>>> Selection for Remote<F> {
        type Request = crate::compiler_legacy::runtime::Request;
        // verus-boundary 7dacc757ce2b520fc05a06fc60e1bae3eee6a0464cab4d2e03911e1ff24525a9 Install a native JSON array at the supplied key.
        fn set_array(req: &mut Value, key: &str, rows: Vec<Value>) {
            req[key] = Value::Array(rows);
        }
        // verus-boundary 509c81bfa888de55add4e9ffe8de118aee74ba9f9a362d5c3c75281adeee7b94 Install an empty native JSON object at the supplied key.
        fn clear(req: &mut Value, key: &str) {
            req[key] = json!({});
        }
        // verus-boundary d93fcef7d20f36e890ac7cf2e446df62460e5f5089a194ee349e6370dd44bd15 Deserialize the supplied JSON into the compiler_legacy request type.
        fn decode(req: Value) -> Result<Self::Request> {
            Ok(serde_json::from_value(req)?)
        }
        // verus-boundary 159f0146c424d8ee289fe94036aa43d174c836359f0a10d28962d100619ebe22 Forward the request to compiler_legacy::select with the verified volume callback.
        fn select(&mut self, req: Self::Request) -> Result<Value> {
            crate::compiler_legacy::runtime::select(req, |sizes| confirm(self, sizes))
        }
    }
    // verus-boundary 9e573885cab9893954c39cb8a1250423db5a7108c849ec5d741f33196f51c05e Bind the original empty caches, repository and native API readers to the verified discovery routine.
    pub(crate) fn discover(req: Value) -> Result<Value> {
        let mut remote = Remote {
            buckets: BTreeMap::new(),
            runs: BTreeMap::new(),
            get: optional,
        };
        super::discover(
            &mut remote,
            &mut download,
            &mut graphql_request,
            crate::publication_policy::REPO,
            req,
        )
    }
    // verus-boundary c67eb27b958aa684147eb37c1e002c445c0cc9bf7415a12e49a98b7dbae30fe0 Bind the read-only Release API and cache its object buckets across one assignment.
    pub(crate) fn volume_reader(deadline: std::time::Instant) -> impl FnMut(&str, u64) -> Result<(String, u64)> {
        let mut remote = Remote {
            buckets: BTreeMap::new(),
            runs: BTreeMap::new(),
            get: move |path: &str| crate::module_promotion::runtime::optional_until(path, deadline),
        };
        move |digest, size| resolve_volume(&mut remote, digest, size)
    }

    struct Native;
    impl Console<&OsStr> for Native {
        type Value = Value;
        // verus-boundary bc310c54e63bf5c32e2c655de0dea3996a421deafc43a566433023a051d728ec Read the supplied native path as bytes and preserve the I/O error.
        fn file(&mut self, path: &OsStr) -> Result<Vec<u8>> {
            Ok(fs::read(path)?)
        }
        // verus-boundary b6eb3c72697332f69105747feedc9848df787265f63ff1821f56e161d23433d3 Forward the parsed request unchanged to discovery with the bound native readers.
        fn plan(&mut self, req: Value) -> Result<Value> {
            discover(req)
        }
        // verus-boundary 224b966c2f6c7702608cfba4c59b9445c36bde6a9d020c68b71466ca3ce7d431 Print the native JSON display on stdout with one newline.
        fn stdout(&mut self, value: Value) {
            println!("{value}");
        }
        // verus-boundary eef22b2227c2606424453d9e2a9f3e9a55a2a78b0de125ea7d9ac1b412740b3e Write the supplied prefix and native error to stderr with one newline.
        fn stderr(&mut self, prefix: &str, e: Box<dyn Error>) {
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
        fn remote<F: FnMut(&str) -> Result<Option<Value>>>(get: F) -> Remote<F> {
            Remote {
                buckets: BTreeMap::new(),
                runs: BTreeMap::new(),
                get,
            }
        }
        fn release(tag: &str, assets: Vec<Value>) -> Value {
            json!({"tag_name":tag,"id":42,"draft":false,"assets":assets})
        }
        #[test]
        fn volume_reader_keeps_the_checked_overflow_tag_and_rejects_changes() {
            let digest = "5".repeat(64);
            let child = format!("{ROOT}-5");
            let mut calls = vec![];
            let mut r = remote(|path| {
                calls.push(path.to_owned());
                Ok(Some(if path.ends_with(ROOT) {
                    release(ROOT, vec![json!({"name":digest,"state":"starter","size":0})])
                } else {
                    release(&child, vec![json!({"name":digest,"state":"uploaded","size":44,
                        "id":27,"digest":format!("sha256:{digest}")})])
                }))
            });
            assert_eq!(resolve_volume(&mut r, &digest, 44).unwrap(), (child.clone(), 27));
            assert_eq!(resolve_volume(&mut r, &digest, 45).unwrap_err().to_string(), CHANGED);
            assert_eq!(resolve_volume(&mut r, &"6".repeat(64), 44).unwrap_err().to_string(), MISSING_VOLUME);
            assert_eq!(calls.len(), 2);
        }

        #[test]
        fn locate_descends_only_for_occupied_or_reserved_tags_and_caches_misses() {
            let digest = "5".repeat(64);
            let name = format!("checkpoint-{digest}");
            for (size, reserved, depth) in [(979, false, 1), (980, false, 2), (0, true, 2)] {
                let mut calls = Vec::new();
                let mut r = remote(|path| {
                    calls.push(path.to_owned());
                    if path == "releases/tags/lean-cache-objects-v1" {
                        let mut assets: Vec<Value> =
                            (0..size).map(|i| json!({"name":i.to_string()})).collect();
                        if reserved {
                            assets.push(json!({"name":name,"state":"starter","size":0}));
                        }
                        Ok(Some(release(ROOT, assets)))
                    } else {
                        assert_eq!(path, "releases/tags/lean-cache-objects-v1-5");
                        Ok(None)
                    }
                });
                assert!(locate(&mut r, &digest, true).unwrap().is_none());
                assert!(locate(&mut r, &digest, true).unwrap().is_none());
                assert_eq!(calls.len(), depth);
            }
            for bytes in [json!(1), json!("0"), Value::Null] {
                let asset = json!({"name":digest,"state":"starter","size":bytes});
                let mut r = remote(|path| {
                    assert_eq!(path, "releases/tags/lean-cache-objects-v1");
                    Ok(Some(release(ROOT, vec![asset.clone()])))
                });
                assert_eq!(locate(&mut r, &digest, false).unwrap(), Some(&asset));
            }
        }

        #[test]
        fn locate_preserves_65_probes_and_stops_at_the_first_read_error() {
            let key = "e".repeat(64);
            let mut reads = 0usize;
            let mut r = remote(|path| {
                let tag = if reads == 0 {
                    ROOT.to_string()
                } else {
                    format!("{ROOT}-{}", &key[..reads])
                };
                assert_eq!(path, format!("releases/tags/{tag}"));
                reads += 1;
                Ok(Some(release(
                    &tag,
                    vec![json!({"name":key,"state":"starter","size":0})],
                )))
            });
            assert_eq!(
                locate(&mut r, &"E".repeat(64), false)
                    .unwrap_err()
                    .to_string(),
                "invalid generation address"
            );
            assert!(r.buckets.is_empty());
            assert_eq!(
                locate(&mut r, &key, false).unwrap_err().to_string(),
                "generation bucket address exhausted"
            );
            assert_eq!(r.buckets.len(), 65);
            assert_eq!(reads, 65);
            let mut r = remote(|_| Err("first read".into()));
            assert_eq!(
                locate(&mut r, &key, false).unwrap_err().to_string(),
                "first read"
            );
            assert!(r.buckets.is_empty());
        }
        #[test]
        fn publisher_reuses_only_successful_records_for_the_same_run_and_attempt() {
            let mut calls = Vec::new();
            let mut r = remote(|path| {
                calls.push(path.to_owned());
                match calls.len() {
                    1 => Ok(None),
                    2 => Err("publisher read failed".into()),
                    n => Ok(Some(json!({"path":path,"read":n}))),
                }
            });
            for reason in ["missing checkpoint publisher", "publisher read failed"] {
                assert_eq!(
                    publisher(&mut r, "12", "3").unwrap_err().to_string(),
                    reason
                );
                assert!(r.runs.is_empty());
            }
            let first = publisher(&mut r, "12", "3").unwrap();
            assert_eq!(first, json!({"path":"actions/runs/12/attempts/3","read":3}));
            assert_eq!(publisher(&mut r, "12", "3").unwrap(), first);
            assert_eq!(publisher(&mut r, "12", "4").unwrap()["read"], 4);
            assert_eq!(publisher(&mut r, "1", "23").unwrap()["read"], 5);
            assert_eq!(publisher(&mut r, "12", "3").unwrap(), first);
            assert_eq!(r.runs.len(), 3);
            assert_eq!(
                calls,
                [
                    "actions/runs/12/attempts/3",
                    "actions/runs/12/attempts/3",
                    "actions/runs/12/attempts/3",
                    "actions/runs/12/attempts/4",
                    "actions/runs/1/attempts/23"
                ]
            );
        }
        #[test]
        fn confirm_skips_missing_volumes_and_stops_on_the_first_sorted_error() {
            let present = "b".repeat(64);
            let absent = "a".repeat(64);
            let mut reads = 0;
            let mut r = remote(|path| {
                assert_eq!(path, "releases/tags/lean-cache-objects-v1");
                reads += 1;
                let volume = json!({"name":present,"id":17,"digest":format!("sha256:{present}"),"size":13,"state":"uploaded"});
                Ok(Some(release(ROOT, vec![volume])))
            });
            assert!(confirm(&mut r, &Volumes::new()).unwrap().is_empty());
            assert!(r.buckets.is_empty());
            let mut input = Volumes::from([(present.clone(), 13), (absent, 9)]);
            assert_eq!(
                confirm(&mut r, &input).unwrap(),
                Volumes::from([(present.clone(), 13)])
            );
            input.insert("z".into(), 0);
            input.insert(present.clone(), 14);
            assert_eq!(
                confirm(&mut r, &input).unwrap_err().to_string(),
                "changed generation volume"
            );
            input.insert("0".into(), 1);
            assert_eq!(
                confirm(&mut r, &input).unwrap_err().to_string(),
                "invalid generation address"
            );
            assert_eq!(reads, 1);
        }
        fn index_asset(digest: &str, size: u64) -> Value {
            json!({"id":42,"name":format!("checkpoint-{digest}"),"digest":format!("sha256:{digest}"),"state":"uploaded","size":size})
        }
        #[test]
        fn receipt_checks_metadata_before_the_binary_request_and_distinguishes_404() {
            let digest = "a".repeat(64);
            let meta = json!({"digest":digest});
            let mut no_request = |_: &str, _: &str, _: &str| -> Result<Reply> {
                panic!("unexpected index download")
            };
            let mut s = remote(|_| panic!("unexpected bucket lookup"));
            assert_eq!(
                receipt(&mut s, &mut no_request, &json!({}))
                    .unwrap_err()
                    .to_string(),
                "missing receipt address"
            );
            assert_eq!(
                receipt(&mut s, &mut no_request, &json!({"digest":"abc"}))
                    .unwrap_err()
                    .to_string(),
                "invalid generation address"
            );
            let mut wrong = index_asset(&digest, 1);
            wrong["digest"] = json!(digest);
            for assets in [
                vec![],
                vec![index_asset(&digest, 0)],
                vec![index_asset(&digest, 134_217_729)],
                vec![wrong],
            ] {
                let mut s = remote(|_| Ok(Some(release(ROOT, assets.clone()))));
                assert!(receipt(&mut s, &mut no_request, &meta).unwrap().is_none());
            }
            let mut s =
                remote(|_| Ok(Some(release(ROOT, vec![index_asset(&digest, 134_217_728)]))));
            for (diagnostic, missing) in [
                (&b"\xffremoved (HTTP 404)\n"[..], true),
                (&b"HTTP 404"[..], false),
                (&b"(HTTP 403)"[..], false),
            ] {
                let mut download = |path: &str, flag: &str, header: &str| {
                    assert_eq!(
                        (path, flag, header),
                        (
                            "releases/assets/42",
                            "-H",
                            "Accept: application/octet-stream"
                        )
                    );
                    Ok(Reply {
                        success: false,
                        stdout: vec![],
                        stderr: diagnostic.to_vec(),
                    })
                };
                let result = receipt(&mut s, &mut download, &meta);
                if missing {
                    assert!(result.unwrap().is_none())
                } else {
                    assert_eq!(
                        result.unwrap_err().to_string(),
                        "generation index download failed"
                    )
                }
            }
            let mut failed = |_: &str, _: &str, _: &str| -> Result<Reply> {
                Err("index command unavailable".into())
            };
            assert_eq!(
                receipt(&mut s, &mut failed, &meta).unwrap_err().to_string(),
                "index command unavailable"
            );
        }
        fn checkpoint() -> (Value, Value) {
            use sha2::{Digest, Sha256};
            let source = "a".repeat(40);
            let key = "b".repeat(64);
            let volume = "5".repeat(64);
            let row = json!({"key":key,"deps":[],"paths":["A.olean"],"volume":volume,"offset":0,"bytes":8,"sha256":"e".repeat(64)});
            let index = json!({"producer":{"run":"7","attempt":"2"},"source":source,"targets":{"A":row},"volumes":{(volume.clone()):8}});
            let digest = format!("{:x}", Sha256::digest(index.to_string().as_bytes()));
            (
                json!({"source":source,"digest":digest,"advertised":[key]}),
                index,
            )
        }
        fn producer() -> Value {
            json!({"head_branch":crate::publication_policy::BRANCH,"event":"schedule",
                "repository":{"full_name":crate::publication_policy::REPO},"path":".github/workflows/cache-release-publish.yml"})
        }
        #[test]
        fn receipt_checks_actual_bytes_before_publisher_and_preserves_the_index() {
            let (meta, index) = checkpoint();
            let payload = index.to_string();
            let size = payload.len() as u64;
            for advertised in [size - 1, size + 1, size] {
                let mut runs = 0;
                let mut s = remote(|path| match path {
                    "releases/tags/lean-cache-objects-v1" => Ok(Some(release(
                        ROOT,
                        vec![index_asset(meta["digest"].as_str().unwrap(), advertised)],
                    ))),
                    "actions/runs/7/attempts/2" => {
                        runs += 1;
                        Ok(Some(producer()))
                    }
                    _ => panic!("unexpected request {path}"),
                });
                let mut download = |_: &str, _: &str, _: &str| {
                    Ok(Reply {
                        success: true,
                        stdout: payload.as_bytes().to_vec(),
                        stderr: b"(HTTP 404)".to_vec(),
                    })
                };
                let result = receipt(&mut s, &mut download, &meta).unwrap();
                if advertised == size {
                    assert_eq!(result.as_ref(), Some(&index));
                    assert_eq!(runs, 1);
                } else {
                    assert!(result.is_none());
                    assert_eq!(runs, 0);
                }
            }
        }
        #[test]
        fn descriptor_requires_the_exact_tag_source_and_string_array() {
            let key = "b".repeat(64);
            let want = Wanted::from([key.as_str()]);
            let digest = "c".repeat(64);
            let source = "a".repeat(40);
            let input = json!({"name":format!("tag-{digest}"),"target":{"target":{"oid":source},"message":json!([key]).to_string()}});
            assert_eq!(
                descriptor(&input, "tag-", &want),
                Some(json!({"source":source,"digest":digest,"advertised":[key]}))
            );
            assert_eq!(descriptor(&input, "ag-", &want), None);
            for bad in ["A".repeat(40), "a".repeat(39), "a".repeat(41)] {
                let mut row = input.clone();
                row["target"]["target"]["oid"] = json!(bad);
                assert_eq!(descriptor(&row, "tag-", &want), None);
            }
            for name in [
                format!("tag-{digest}x"),
                format!("tag-{}", digest.to_uppercase()),
                "tag-".to_string(),
            ] {
                let mut row = input.clone();
                row["name"] = json!(name);
                assert_eq!(descriptor(&row, "tag-", &want), None);
            }
            for bad in [
                json!([key]),
                json!("["),
                json!(json!([key, 5]).to_string()),
                Value::Null,
            ] {
                let mut row = input.clone();
                row["target"]["message"] = bad;
                assert_eq!(descriptor(&row, "tag-", &want), None);
            }
        }
        #[test]
        fn descriptor_validates_every_key_even_after_a_match_and_keeps_duplicates() {
            let key = "b".repeat(64);
            let other = "d".repeat(64);
            let want = Wanted::from([key.as_str()]);
            let tag = format!("tag-{}", "a".repeat(64));
            let row = |keys: Value| json!({"name":tag,"target":{"target":{"oid":"f".repeat(40)},"message":keys.to_string()}});
            for keys in [
                json!([]),
                json!([other]),
                json!([key, ""]),
                json!(["?", key]),
                json!([key, "B".repeat(64)]),
            ] {
                assert!(descriptor(&row(keys), "tag-", &want).is_none());
            }
            let keys = json!([other, key, other, key]);
            assert_eq!(
                descriptor(&row(keys.clone()), "tag-", &want).unwrap()["advertised"],
                keys
            );
        }
        fn refs_page(nodes: Value, next: bool) -> Value {
            json!({"data":{"repository":{"refs":{"nodes":nodes,"pageInfo":{"hasNextPage":next,"endCursor":"more"}}}}})
        }
        fn reply(body: &Value) -> Reply {
            Reply {
                success: true,
                stdout: body.to_string().into_bytes(),
                stderr: vec![],
            }
        }
        #[test]
        fn page_sends_the_bound_repository_prefix_and_only_the_given_cursor() {
            let repo = crate::publication_policy::REPO;
            let (owner, name) = repo.split_once('/').unwrap();
            let body = refs_page(json!([{"name":"tag"}]), false);
            for cursor in [None, Some("next=1"), Some("")] {
                let mut expected = vec![
                    "api".to_string(),
                    "graphql".to_string(),
                    "-f".into(),
                    format!("query={QUERY}"),
                    "-f".into(),
                    format!("owner={owner}"),
                    "-f".into(),
                    format!("name={name}"),
                    "-f".into(),
                    "prefix=tag-".into(),
                ];
                if let Some(c) = cursor {
                    expected.extend(["-f".to_owned(), format!("cursor={c}")]);
                }
                let mut calls = 0;
                let mut q = |args: &[&str]| {
                    calls += 1;
                    assert_eq!(args, expected);
                    Ok(reply(&body))
                };
                assert_eq!(
                    page::<Value, _>(&mut q, repo, "tag-", cursor).unwrap(),
                    body["data"]["repository"]["refs"]
                );
                assert_eq!(calls, 1);
            }
        }
        #[test]
        fn page_preserves_repository_command_json_and_graphql_error_order() {
            let mut q = |_: &[&str]| -> Result<Reply> { Err("command stopped".into()) };
            assert_eq!(
                page::<Value, _>(&mut q, "bad", "", None)
                    .unwrap_err()
                    .to_string(),
                "invalid publisher repository"
            );
            assert_eq!(
                page::<Value, _>(&mut q, "a/b", "", None)
                    .unwrap_err()
                    .to_string(),
                "command stopped"
            );
            for success in [false, true] {
                let mut q = |_: &[&str]| {
                    Ok(Reply {
                        success,
                        stdout: b"{".to_vec(),
                        stderr: vec![],
                    })
                };
                let err = page::<Value, _>(&mut q, "a/b", "", None).unwrap_err();
                if success {
                    assert!(err.downcast_ref::<serde_json::Error>().is_some());
                } else {
                    assert_eq!(err.to_string(), "failed to list generation checkpoint tags");
                }
            }
            for (errors, ok) in [
                (Value::Null, true),
                (json!([]), true),
                (json!([null]), false),
                (json!(""), false),
                (json!({}), false),
            ] {
                let mut body = refs_page(json!([]), true);
                body["errors"] = errors;
                let mut q = |_: &[&str]| Ok(reply(&body));
                let result = page::<Value, _>(&mut q, "a/b", "", None);
                if ok {
                    assert_eq!(result.unwrap(), body["data"]["repository"]["refs"]);
                } else {
                    assert_eq!(
                        result.unwrap_err().to_string(),
                        "generation checkpoint query failed"
                    );
                }
            }
        }
        #[test]
        fn request_checks_domain_before_targets_and_deduplicates_valid_keys() {
            let domain = "c".repeat(64);
            let key = "d".repeat(64);
            for (req, reason) in [
                (json!({}), "invalid checkpoint domain"),
                (
                    json!({"domain":"C".repeat(64),"targets":[]}),
                    "invalid checkpoint domain",
                ),
                (json!({"domain":domain}), "missing compiler targets"),
                (
                    json!({"domain":domain,"targets":[]}),
                    "missing compiler targets",
                ),
                (
                    json!({"domain":domain,"targets":{"B":{"key":key},"C":{"key":"E".repeat(64)}}}),
                    "invalid target key",
                ),
                (
                    json!({"domain":domain,"targets":{"A":{}}}),
                    "invalid target key",
                ),
            ] {
                assert_eq!(request(&req).unwrap_err().to_string(), reason);
            }
            assert!(
                request(&json!({"domain":domain,"targets":{}}))
                    .unwrap()
                    .1
                    .is_empty()
            );
            let req = json!({"domain":domain,"targets":{"A":{"key":key},"B":{"key":key}}});
            let (prefix, wanted) = request(&req).unwrap();
            assert_eq!(prefix, format!("lean-checkpoint-v1-{domain}-"));
            assert_eq!(wanted, Wanted::from([key.as_str()]));
        }
        fn tag(meta: &Value, prefix: &str) -> Value {
            json!({"name":format!("{prefix}{}",meta["digest"].as_str().unwrap()),
                "target":{"message":meta["advertised"].to_string(),"target":{"oid":meta["source"]}}})
        }
        #[test]
        fn nodes_preserve_prior_snapshots_and_stop_after_the_first_receipt_error() {
            let (meta, index) = checkpoint();
            let payload = index.to_string();
            let digest = meta["digest"].as_str().unwrap();
            let key = meta["advertised"][0].as_str().unwrap();
            let wanted = Wanted::from([key]);
            let valid = tag(&meta, "p-");
            let mut s = remote(|path| match path {
                "releases/tags/lean-cache-objects-v1" => Ok(Some(release(
                    ROOT,
                    vec![index_asset(digest, payload.len() as u64)],
                ))),
                "actions/runs/7/attempts/2" => Ok(Some(producer())),
                _ => panic!("unexpected request {path}"),
            });
            let mut calls = 0;
            let mut d = |_: &str, _: &str, _: &str| {
                calls += 1;
                match calls {
                    1 => Ok(Reply {
                        success: false,
                        stdout: vec![],
                        stderr: b"(HTTP 404)".to_vec(),
                    }),
                    2 | 3 => Ok(reply(&index)),
                    4 => Err("receipt failed".into()),
                    _ => panic!("unexpected download"),
                }
            };
            let read = |s: &mut _, d: &mut _, refs: Value| {
                collect_nodes(s, d, "p-", &wanted, &refs, vec![json!("prior")])
            };
            assert_eq!(
                read(&mut s, &mut d, json!({})).unwrap_err().to_string(),
                "missing ref list"
            );
            assert_eq!(
                read(&mut s, &mut d, json!({"nodes":[null,valid,valid,valid]})).unwrap(),
                vec![json!("prior"), index.clone(), index.clone()]
            );
            assert_eq!(
                read(&mut s, &mut d, json!({"nodes":[valid,valid]}))
                    .unwrap_err()
                    .to_string(),
                "receipt failed"
            );
            assert_eq!(calls, 4);
        }
        #[test]
        fn pagination_keeps_node_errors_ahead_of_cursor_errors_and_rejects_repeats() {
            let mut s = remote(|_| panic!("unexpected bucket read"));
            let mut d =
                |_: &str, _: &str, _: &str| -> Result<Reply> { panic!("unexpected download") };
            let keys = Wanted::from(["wanted"]);
            let mut seen = Vec::new();
            let mut q = |args: &[&str]| {
                seen.push(args.last().unwrap().to_string());
                Ok(reply(&refs_page(json!([]), true)))
            };
            assert!(
                scan(&mut s, &mut d, &mut q, "a/b", "p-", &Wanted::new())
                    .unwrap()
                    .is_empty()
            );
            assert_eq!(
                scan(&mut s, &mut d, &mut q, "a/b", "p-", &keys)
                    .unwrap_err()
                    .to_string(),
                "repeated checkpoint cursor"
            );
            assert_eq!(seen, ["prefix=p-", "cursor=more"]);
            for (refs, expected) in [
                (json!({}), "missing ref list"),
                (json!({"nodes":[]}), "missing pagination"),
                (
                    json!({"nodes":[],"pageInfo":{"hasNextPage":0}}),
                    "missing pagination",
                ),
                (
                    json!({"nodes":[],"pageInfo":{"hasNextPage":true}}),
                    "missing cursor",
                ),
                (
                    json!({"nodes":[],"pageInfo":{"hasNextPage":true,"endCursor":""}}),
                    "missing cursor",
                ),
            ] {
                let mut q = |_: &[&str]| Ok(reply(&json!({"data":{"repository":{"refs":refs}}})));
                assert_eq!(
                    scan(&mut s, &mut d, &mut q, "a/b", "p-", &keys)
                        .unwrap_err()
                        .to_string(),
                    expected
                );
            }
            let (meta, _) = checkpoint();
            let refs = json!({"nodes":[tag(&meta,"p-")]});
            let mut q = |_: &[&str]| Ok(reply(&json!({"data":{"repository":{"refs":refs}}})));
            let mut s = remote(|_| Err("bucket read failed".into()));
            let keys = Wanted::from([meta["advertised"][0].as_str().unwrap()]);
            assert_eq!(
                scan(&mut s, &mut d, &mut q, "a/b", "p-", &keys)
                    .unwrap_err()
                    .to_string(),
                "bucket read failed"
            );
        }
        #[test]
        fn pagination_reads_all_distinct_cursors_and_ignores_the_last_end_cursor() {
            let mut s = remote(|_| panic!("unexpected bucket read"));
            let mut d =
                |_: &str, _: &str, _: &str| -> Result<Reply> { panic!("unexpected download") };
            let mut count = 0;
            let mut q = |args: &[&str]| {
                if count != 0 {
                    assert_eq!(args.last().unwrap(), &format!("cursor={count}"));
                }
                count += 1;
                let mut body = refs_page(json!([]), count <= 103);
                body["data"]["repository"]["refs"]["pageInfo"]["endCursor"] = if count <= 103 {
                    json!(count.to_string())
                } else {
                    Value::Null
                };
                Ok(reply(&body))
            };
            assert!(
                scan(
                    &mut s,
                    &mut d,
                    &mut q,
                    "a/b",
                    "p-",
                    &Wanted::from(["wanted"])
                )
                .unwrap()
                .is_empty()
            );
            assert_eq!(count, 104);
        }
        use super::super::discover as run_discovery;
        #[test]
        fn discovery_overwrites_untrusted_snapshots_and_never_queries_empty_targets() {
            let mut s = remote(|_| panic!("unexpected optional request"));
            let mut d =
                |_: &str, _: &str, _: &str| -> Result<Reply> { panic!("unexpected asset request") };
            let mut q = |_: &[&str]| -> Result<Reply> { panic!("unexpected GraphQL request") };
            let source = "a".repeat(40);
            let mut input = json!({"source":source,"domain":"c".repeat(64),"targets":{},"modules":{},"snapshots":false,"confirmed":"untrusted"});
            assert_eq!(
                run_discovery(&mut s, &mut d, &mut q, "a/b", input.clone()).unwrap(),
                json!({"source":source,"targets":{},"volumes":{}})
            );
            input["source"] = json!("bad");
            assert_eq!(
                run_discovery(&mut s, &mut d, &mut q, "a/b", input.clone())
                    .unwrap_err()
                    .to_string(),
                "invalid legacy source"
            );
            input["modules"] = Value::Null;
            assert!(
                run_discovery(&mut s, &mut d, &mut q, "a/b", input)
                    .unwrap_err()
                    .downcast_ref::<serde_json::Error>()
                    .is_some()
            );
        }
        #[test]
        fn discovery_replays_two_pages_cached_producer_and_reserved_volume_in_order() {
            let (meta, index) = checkpoint();
            let domain = "c".repeat(64);
            let prefix = format!("lean-checkpoint-v1-{domain}-");
            let digest = meta["digest"].as_str().unwrap();
            let source = &meta["source"];
            let key = &meta["advertised"][0];
            let req = json!({"source":source,"domain":domain,"modules":{"A":{"extra_builds":[],"plugin_input":false}},"targets":{"A":{"key":key,"deps":[]}}});
            let volume = "5".repeat(64);
            let mut unrelated = meta.clone();
            unrelated["advertised"] = json!(["0".repeat(64)]);
            let matching = tag(&meta, &prefix);
            for (hits, size) in [
                (false, None),
                (true, None),
                (true, Some(8)),
                (true, Some(7)),
            ] {
                let mut pages = 0;
                let mut reads = Vec::new();
                let mut downloads = 0;
                let mut q = |args: &[&str]| {
                    pages += 1;
                    match pages {
                        1 => {
                            assert_eq!(
                                args.last().copied(),
                                Some(format!("prefix={prefix}").as_str())
                            );
                            Ok(reply(&refs_page(
                                json!([{}, tag(&unrelated, &prefix)]),
                                true,
                            )))
                        }
                        2 => {
                            assert_eq!(args.last().copied(), Some("cursor=more"));
                            Ok(reply(&refs_page(
                                if hits {
                                    json!([matching, matching])
                                } else {
                                    json!([])
                                },
                                false,
                            )))
                        }
                        _ => panic!("extra page"),
                    }
                };
                let mut s = remote(|path| {
                    reads.push(path.to_owned());
                    let body=match path{
                        "releases/tags/lean-cache-objects-v1"=>release(ROOT,vec![index_asset(digest,index.to_string().len() as u64),
                            json!({"name":volume,"state":"starter","size":0})]),
                        "actions/runs/7/attempts/2"=>producer(),
                        "releases/tags/lean-cache-objects-v1-5"=>release("lean-cache-objects-v1-5",size.into_iter().map(|n|
                            json!({"name":volume,"state":"uploaded","size":n,"id":6,"digest":format!("sha256:{volume}")})).collect()),
                        _=>panic!("unexpected optional request {path}"),
                    };
                    Ok(Some(body))
                });
                let mut d = |path: &str, flag: &str, header: &str| {
                    assert_eq!(
                        (path, flag, header),
                        (
                            "releases/assets/42",
                            "-H",
                            "Accept: application/octet-stream"
                        )
                    );
                    downloads += 1;
                    Ok(reply(&index))
                };
                let result = run_discovery(
                    &mut s,
                    &mut d,
                    &mut q,
                    crate::publication_policy::REPO,
                    req.clone(),
                );
                match size {
                    None => assert_eq!(
                        result.unwrap(),
                        json!({"source":source,"targets":{},"volumes":{}})
                    ),
                    Some(8) => assert_eq!(
                        result.unwrap(),
                        json!({"source":source,"targets":index["targets"],"volumes":index["volumes"]})
                    ),
                    _ => assert_eq!(result.unwrap_err().to_string(), "changed generation volume"),
                }
                assert_eq!(pages, 2);
                if hits {
                    assert_eq!(
                        reads,
                        [
                            "releases/tags/lean-cache-objects-v1",
                            "actions/runs/7/attempts/2",
                            "releases/tags/lean-cache-objects-v1-5"
                        ]
                    );
                    assert_eq!(downloads, 2);
                } else {
                    assert!(reads.is_empty());
                    assert_eq!(downloads, 0);
                }
            }
        }
        #[derive(Default)]
        struct Terminal {
            input: Option<Vec<u8>>,
            events: Vec<String>,
            result: Option<Value>,
        }
        impl Console<&OsStr> for Terminal {
            type Value = Value;
            fn file(&mut self, path: &OsStr) -> Result<Vec<u8>> {
                assert_eq!(path, OsStr::new("request data"));
                self.events.push("read".into());
                self.input.take().ok_or_else(|| "read failed".into())
            }
            fn plan(&mut self, req: Value) -> Result<Value> {
                self.events.push(format!("request {req}"));
                self.result.take().ok_or_else(|| "discovery failed".into())
            }
            fn stdout(&mut self, value: Value) {
                self.events.push(format!("stdout {value}\n"))
            }
            fn stderr(&mut self, prefix: &str, e: Box<dyn Error>) {
                self.events.push(format!("stderr {prefix}{e}\n"))
            }
        }
        #[test]
        fn run_reads_the_original_path_and_prints_only_the_selected_json() {
            let mut io = Terminal {
                input: Some(br#" {"k":2} "#.to_vec()),
                result: Some(json!({"targets":{}})),
                ..Terminal::default()
            };
            assert_eq!(super::super::run(OsStr::new("request data"), &mut io), 0);
            assert_eq!(
                io.events,
                ["read", "request {\"k\":2}", "stdout {\"targets\":{}}\n"]
            );
        }
        #[test]
        fn run_stops_at_the_first_read_decode_or_discovery_error_with_original_prefix() {
            let mut io = Terminal::default();
            let path = OsStr::new("request data");
            assert_eq!(super::super::run(path, &mut io), 1);
            assert_eq!(
                io.events,
                [
                    "read",
                    "stderr discover historical checkpoints: read failed\n"
                ]
            );
            io.events.clear();
            io.input = Some(b"{".to_vec());
            assert_eq!(super::super::run(path, &mut io), 1);
            assert_eq!(
                io.events,
                [
                    "read",
                    "stderr discover historical checkpoints: EOF while parsing an object at line 1 column 1\n"
                ]
            );
            io.events.clear();
            io.input = Some(b"null".to_vec());
            assert_eq!(super::super::run(path, &mut io), 1);
            assert_eq!(
                io.events,
                [
                    "read",
                    "request null",
                    "stderr discover historical checkpoints: discovery failed\n"
                ]
            );
        }
        #[test]
        fn bucket_preserves_release_and_asset_first_errors() {
            let release =
                |assets: Value| json!({"tag_name":"t","id":1,"draft":false,"assets":assets});
            assert!(fetch_bucket::<Value>("t", None).unwrap().is_none());
            for (row, reason) in [
                (json!({"draft":true}), "invalid immutable object bucket"),
                (
                    json!({"tag_name":"t","id":0,"draft":false}),
                    "invalid immutable object bucket",
                ),
                (
                    json!({"tag_name":"t","id":1,"draft":0}),
                    "invalid immutable object bucket",
                ),
                (release(Value::Null), "missing bucket assets"),
                (
                    release(json!([null,{"name":"x"},{"name":"x"}])),
                    "invalid bucket asset name",
                ),
                (
                    release(json!([{"name":"x"},{"name":"x"},null])),
                    "duplicate bucket asset",
                ),
            ] {
                assert_eq!(
                    fetch_bucket("t", Some(row)).unwrap_err().to_string(),
                    reason
                );
            }
            let rows = json!([{"name":"","id":1},{"name":"b","other":[false]}]);
            let table = fetch_bucket("t", Some(release(rows.clone())))
                .unwrap()
                .unwrap();
            assert_eq!(table[""], rows[0]);
            assert_eq!(table["b"], rows[1]);
        }
        #[test]
        fn checkpoint_asset_requires_positive_id_uploaded_digest_and_exact_size() {
            let digest = "e".repeat(64);
            let good =
                json!({"id":42,"state":"uploaded","digest":format!("sha256:{digest}"),"size":8});
            assert_eq!(checked(&good, &digest, 8), Some(42));
            for (key, value) in [
                ("id", json!(0)),
                ("id", json!("42")),
                ("digest", json!(digest)),
                ("state", json!("starter")),
                ("size", json!(8.0)),
                ("size", json!(7)),
                ("size", Value::Null),
            ] {
                let mut row = good.clone();
                row[key] = value;
                assert_eq!(checked(&row, &digest, 8), None);
            }
            assert!(!index_length(0));
            assert!(index_length(134_217_728));
            assert!(!index_length(134_217_729));
        }
    }
}
