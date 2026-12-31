//! Report publication from explicit or live release observations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (1 <= workers && workers <= 256)
))]
fn matrix_limit(workers: u64) -> bool {
    workers > 0 && workers <= 256
}

#[cfg_attr(verus_keep_ghost, verus_spec(reuse => ensures
    reuse == (matches && (confirmed || partial))
))]
fn reusable(matches: bool, confirmed: bool, partial: bool) -> bool {
    matches && (confirmed || partial)
}

#[cfg_attr(verus_keep_ghost, verus_spec(emit => ensures
    emit == (!finished && !resumed)
))]
fn new_layout(finished: bool, resumed: bool) -> bool {
    !finished && !resumed
}

#[cfg_attr(verus_keep_ghost, verus_spec(scan => ensures
    scan == (!finished && !checkpoint)
))]
fn historical_scan(finished: bool, checkpoint: bool) -> bool {
    !finished && !checkpoint
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_source && lanes <= 20 && lanes <= shards)
))]
fn job_plan(same_source: bool, lanes: usize, shards: usize) -> bool {
    same_source && lanes <= 20 && lanes <= shards
}

use crate::publication_policy::lowercase_hex;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait ReportValue:Sized {
    spec fn summary(shards:usize,lanes:usize)->Self;
    fn job_summary(shards:usize,lanes:usize)->(r:Self) ensures r==Self::summary(shards,lanes);
    fn shard_count(fields:&Self::Fields)->(r:usize) ensures r==Self::object_keys(fields).len();
    fn source_matches(&self,source:&str)->(r:bool) ensures r==match self.as_name(){Some(s)=>s@==source@,None=>false};
    spec fn parsed_checkout(data:Seq<u8>)->Check<Self,Checkout<Self::Rows>>;
    fn decode_checkout(data:&Vec<u8>)->(r:Check<Self,Checkout<Self::Rows>>) ensures r==Self::parsed_checkout(data@);
    spec fn parsed_request(data:Seq<u8>)->Check<Self,Request<Self,Self::Rows>>;
    fn decode_request(data:&Vec<u8>)->(r:Check<Self,Request<Self,Self::Rows>>) ensures r==Self::parsed_request(data@);
    spec fn empty_rows()->Self::Rows;
    spec fn publication(source:Text,mathlib:Text,revision:Text,capacity:u64,targets:Table<Self>,base:Self)->Self;
    fn encode_publication(source:&str,mathlib:&str,revision:&str,capacity:u64,targets:&Self::Rows,base:Self)
        ->(r:Self) ensures r==Self::publication(source@,mathlib@,revision@,capacity,Self::table(targets),base);
    spec fn deserialized(bytes:Seq<u8>)->Check<Self,Self>;
    fn deserialize_value(bytes:&Vec<u8>)->(r:Check<Self,Self>) ensures r==Self::deserialized(bytes@);
    fn compiler_tag(source:&str)->(tag:String) ensures tag@=="lean-modules-"@+source@;
    spec fn target_bytes(rows:Table<Self>)->Check<Self,Vec<u8>>;
    fn encode_targets(rows:&Self::Rows)->(r:Check<Self,Vec<u8>>) ensures r==Self::target_bytes(Self::table(rows));
    spec fn taken(self,key:Text)->(Self,Self);
    fn take_field(&mut self,key:&str)->(r:Self) ensures (*final(self),r)==old(self).taken(key@);
    spec fn retained(rows:Self::Rows)->Self::Rows;
    fn retain_reports(rows:&mut Self::Rows) ensures *final(rows)==Self::retained(*old(rows)),
        Self::table(final(rows))==Self::table(old(rows)).restrict(
            Self::table(old(rows)).dom().filter(|key:Text|Self::table(old(rows))[key].item("report_inputs"@).is_some()));
    spec fn trimmed(bytes:Seq<u8>)->Check<Self,String>;
    fn decode_head(bytes:&Vec<u8>)->(r:Check<Self,String>) ensures r==Self::trimmed(bytes@);
    spec fn empty_object()->Self;
    fn blank()->(r:Self) ensures r==Self::empty_object();
    spec fn initial(source:Text,mathlib:Text,revision:Text,index:Self,capacity:u64,workers:u64,targets:Table<Self>,previous:Self)->Self;
    fn request(source:&str,mathlib:&str,revision:&str,index:&Self,capacity:u64,workers:u64,targets:&Self::Rows,previous:&Self)
        ->(r:Self) ensures r==Self::initial(source@,mathlib@,revision@,*index,capacity,workers,Self::table(targets),*previous);
    spec fn bound_request(request:Self)->Check<Self,Self>;
    fn bind(request:Self)->(r:Check<Self,Self>) ensures r==Self::bound_request(request);
    spec fn sorted_names(rows:Table<Self>)->Self;
    fn names(rows:&Self::Rows)->(r:Self) ensures r==Self::sorted_names(Self::table(rows));
    spec fn fingerprint(mathlib:Text,inputs:Seq<Self>)->Check<Self,String>;
    fn digest(mathlib:&str,inputs:&Vec<Self>)->(r:Check<Self,String>) ensures r==Self::fingerprint(mathlib@,inputs@);
    spec fn layout_json(version:Text,mathlib_version:Text,base:Self,capacity:Self,saved:Table<Self>,groups:Table<Self>,hash:Text)->Self;
    fn encode_layout(version:&str,mathlib_version:&str,base:&Self,capacity:&Self,saved:&Self::Rows,groups:&Self::Rows,hash:&str)
        ->(r:Self) ensures r==Self::layout_json(version@,mathlib_version@,*base,*capacity,Self::table(saved),Self::table(groups),hash@);
    spec fn absent()->Self;
    fn no_layout()->(r:Self) ensures r==Self::absent();
    spec fn plan_json(source:Text,version:Text,mathlib:Text,mathlib_version:Text,base:Self,capacity:Self,targets:Table<Self>,
        allocation:Self,inherited:Table<Self>,layout:Self)->Self;
    fn encode_plan(b:&Basis<'_,Self>,mathlib_version:&str,capacity:&Self,targets:&Self::Rows,allocation:&Self,inherited:&Self::Rows,layout:Self)
        ->(r:Self) ensures r==Self::plan_json(b.source@,b.version@,b.mathlib@,mathlib_version@,*b.base.at("version"@),*capacity,
            Self::table(targets),*allocation,Self::table(inherited),layout);
    spec fn string(s:Text)->Self;
    fn encode_name(s:&str)->(r:Self) ensures r==Self::string(s@);
    fn target<'a>(rows:&'a mut Self::Rows,name:&str)->(r:Option<&'a mut Self>)
        ensures match r{
            None=>!Self::table(old(rows)).contains_key(name@) && Self::table(final(rows))==Self::table(old(rows)),
            Some(v)=>Self::table(old(rows)).contains_key(name@) && *v==Self::table(old(rows))[name@]
                && Self::table(final(rows))==Self::table(old(rows)).insert(name@,*final(v)),
        };
    spec fn decoded(value:Self)->Check<Self,Self::Rows>;
    fn decode(value:Self)->(r:Check<Self,Self::Rows>) ensures r==Self::decoded(value);
    spec fn recovery_json(version:Text,source:Text,mathlib:Text,missing:Table<Self>,base:Self,source_only:bool)->Self;
    fn recovery(version:&str,source:&str,mathlib:&str,missing:&Self::Rows,base:&Self,source_only:bool)->(r:Self)
        ensures r==Self::recovery_json(version@,source@,mathlib@,Self::table(missing),*base,source_only);
    spec fn object_rows(fields:&Self::Fields)->Table<Self>;
    spec fn rest(it:&Shards<'_>)->Pairs<Self>;
    fn shards(fields:&Self::Fields)->(it:Shards<'_>) ensures
        Self::object_keys(fields).no_duplicates(),
        Self::object_keys(fields).to_set()==Self::object_rows(fields).dom(),
        Self::rest(&it)==pairs(Self::object_rows(fields),Self::object_keys(fields));
    fn step<'a>(it:&mut Shards<'a>)->(r:Option<(&'a String,&'a Self)>) ensures match r{
        None=>Self::rest(old(it)).len()==0,
        Some((name,row))=>Self::rest(old(it)).len()>0 && Self::rest(old(it))[0]==(name@,*row)
            && Self::rest(final(it))==Self::rest(old(it)).drop_first(),
    };
    fn empty()->(r:Self::Rows) ensures r==Self::empty_rows(),Self::table(&r)==Map::empty();
    fn insert(rows:&mut Self::Rows,name:&String,row:&Self)
        ensures Self::table(final(rows))==Self::table(old(rows)).insert(name@,*row);
    fn is_empty_table(rows:&Self::Rows)->(r:bool) ensures r==Self::table(rows).is_empty();
    spec fn layout(&self,request:&Self,version:Text)->Check<Self,()>;
    spec fn setting(&self,key:Text,v:Self)->Self;
    fn validate_layout(&self,request:&Self,version:&str)->(r:Check<Self,()>) ensures r==self.layout(request,version@);
    fn set_field(&mut self,key:&str,v:Self) ensures *final(self)==old(self).setting(key@,v);
    fn copy_json(&self)->(r:Self) ensures r==*self;
    spec fn table(rows:&Self::Rows)->Table<Self>;
    spec fn remaining(it:&Targets<'_>)->Pairs<Self>;
    spec fn array(&self)->Option<Seq<Self>>;
    spec fn pair(key:Text,v:Self)->Self;
    fn list(&self)->(v:Option<&[Self]>) ensures match v{
        None=>self.array().is_none(),Some(xs)=>self.array()==Some(xs@),
    };
    fn key_pair(key:&str,v:&Self)->(r:Self) ensures r==Self::pair(key@,*v);
    fn iter(rows:&Self::Rows)->(it:Targets<'_>) ensures
        Self::keys(rows).no_duplicates(),Self::keys(rows).to_set()==Self::table(rows).dom(),
        Self::remaining(&it)==pairs(Self::table(rows),Self::keys(rows));
    fn next<'a>(it:&mut Targets<'a>)->(r:Option<(&'a String,&'a Self)>) ensures match r{
        None=>Self::remaining(old(it)).len()==0,
        Some((k,v))=>Self::remaining(old(it)).len()>0 && Self::remaining(old(it))[0]==(k@,*v)
            && Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
    };
    type Fault;
    type Fields;
    spec fn error(msg:Text)->Self::Fault;
    spec fn validated(&self,kind:Text)->Check<Self,()>;
    spec fn object(&self)->Option<&Self::Fields>;
    spec fn object_keys(map:&Self::Fields)->Seq<Text>;
    spec fn keys(rows:&Self::Rows)->Seq<Text>;
    spec fn null(&self)->bool;
    fn failure(msg:&'static str)->(e:Self::Fault) ensures e==Self::error(msg@);
    fn validate(&self,kind:&str)->(r:Check<Self,()>) ensures r==self.validated(kind@);
    fn fields(&self)->(r:Option<&Self::Fields>) ensures r==self.object();
    fn same_keys(prior:&Self::Fields,targets:&Self::Rows)->(ok:bool)
        ensures ok==(Self::object_keys(prior)==Self::keys(targets));
    fn is_json_null(&self)->(ok:bool) ensures ok==self.null();
    fn version(source:&str)->(v:String) ensures v@=="lean-modules-"@+source@+"-report"@;
    type Rows;
    spec fn lookup(rows:&Self::Rows,key:Text)->Option<&Self>;
    fn get_field(&self,key:&str)->(r:Option<&Self>) ensures r==self.item(key@);
    fn same(&self,other:&Self)->(r:bool) ensures r==self.same_json(other);
    fn find<'a>(rows:&'a Self::Rows,key:&str)->(r:Option<&'a Self>) ensures r==Self::lookup(rows,key@);
    spec fn at(&self,key:Text)->&Self;
    spec fn item(&self,key:Text)->Option<&Self>;
    spec fn same_json(&self,other:&Self)->bool;
    spec fn as_name(&self)->Option<&str>;
    spec fn as_number(&self)->Option<u64>;
    // The caller supplies staged_compiler's plan comparison for its own revision.
    spec fn fits(&self,shard:&Self,report:bool)->bool{
        self.at("members"@).same_json(shard.at("members"@))
        && self.at("fingerprint"@).same_json(shard.at("fingerprint"@))
        && (shard.item("assembly"@).is_none() || self.at("assembly"@).same_json(shard.at("assembly"@)))
        && (!report || (shard.at("key"@).as_name().is_some() && self.at("key"@).same_json(shard.at("key"@))))
    }
    fn matches(&self,shard:&Self,report:bool)->(ok:bool) ensures ok==self.fits(shard,report);
    fn field(&self,key:&str)->(v:&Self) ensures v==self.at(key@);
    fn text(&self)->(v:Option<&str>) ensures v==self.as_name();
    fn number(&self)->(v:Option<u64>) ensures v==self.as_number();
}
spec fn hex(bytes:Seq<u8>,width:nat)->bool{
    bytes.len()==width && forall|i:int|0<=i<width ==> (48<=#[trigger] bytes[i]<=57 || 97<=bytes[i]<=102)
}
spec fn accepted<V:ReportValue>(row:&V,shard:&V,confirmed:bool,partial:bool)->bool{
    row.fits(shard,true) && (confirmed || partial)
    && row.at("version"@).as_name().is_some()
    && (match row.at("bytes"@).as_number(){Some(n)=>n>0,None=>false})
    && (match row.at("sha256"@).as_name(){Some(s)=>hex(s.spec_bytes(),64),None=>false})
}
}
#[cfg(not(verus_keep_ghost))]
trait ReportValue: Sized {
    fn job_summary(shards: usize, lanes: usize) -> Self;
    fn shard_count(fields: &Self::Fields) -> usize;
    fn source_matches(&self, source: &str) -> bool;
    fn decode_checkout(data: &Vec<u8>) -> Check<Self, Checkout<Self::Rows>>;
    fn decode_request(data: &Vec<u8>) -> Check<Self, Request<Self, Self::Rows>>;
    fn encode_publication(
        source: &str,
        mathlib: &str,
        revision: &str,
        capacity: u64,
        targets: &Self::Rows,
        base: Self,
    ) -> Self;
    fn deserialize_value(bytes: &Vec<u8>) -> Check<Self, Self>;
    fn compiler_tag(source: &str) -> String;
    fn encode_targets(rows: &Self::Rows) -> Check<Self, Vec<u8>>;
    fn take_field(&mut self, key: &str) -> Self;
    fn retain_reports(rows: &mut Self::Rows);
    fn decode_head(bytes: &Vec<u8>) -> Check<Self, String>;
    fn blank() -> Self;
    fn request(
        source: &str,
        mathlib: &str,
        revision: &str,
        index: &Self,
        capacity: u64,
        workers: u64,
        targets: &Self::Rows,
        previous: &Self,
    ) -> Self;
    fn bind(request: Self) -> Check<Self, Self>;
    fn names(rows: &Self::Rows) -> Self;
    fn digest(mathlib: &str, inputs: &Vec<Self>) -> Check<Self, String>;
    fn encode_layout(
        version: &str,
        mathlib_version: &str,
        base: &Self,
        capacity: &Self,
        saved: &Self::Rows,
        groups: &Self::Rows,
        hash: &str,
    ) -> Self;
    fn no_layout() -> Self;
    fn encode_plan(
        b: &Basis<'_, Self>,
        mathlib_version: &str,
        capacity: &Self,
        targets: &Self::Rows,
        allocation: &Self,
        inherited: &Self::Rows,
        layout: Self,
    ) -> Self;
    fn encode_name(s: &str) -> Self;
    fn target<'a>(rows: &'a mut Self::Rows, name: &str) -> Option<&'a mut Self>;
    fn decode(value: Self) -> Check<Self, Self::Rows>;
    fn recovery(
        version: &str,
        source: &str,
        mathlib: &str,
        missing: &Self::Rows,
        base: &Self,
        source_only: bool,
    ) -> Self;
    fn shards(fields: &Self::Fields) -> Shards<'_>;
    fn step<'a>(it: &mut Shards<'a>) -> Option<(&'a String, &'a Self)>;
    fn empty() -> Self::Rows;
    fn insert(rows: &mut Self::Rows, name: &String, row: &Self);
    fn is_empty_table(rows: &Self::Rows) -> bool;
    fn validate_layout(&self, request: &Self, version: &str) -> Check<Self, ()>;
    fn set_field(&mut self, key: &str, v: Self);
    fn copy_json(&self) -> Self;
    fn list(&self) -> Option<&[Self]>;
    fn key_pair(key: &str, v: &Self) -> Self;
    fn iter(rows: &Self::Rows) -> Targets<'_>;
    fn next<'a>(it: &mut Targets<'a>) -> Option<(&'a String, &'a Self)>;
    type Fault;
    type Fields;
    fn failure(msg: &'static str) -> Self::Fault;
    fn validate(&self, kind: &str) -> Check<Self, ()>;
    fn fields(&self) -> Option<&Self::Fields>;
    fn same_keys(prior: &Self::Fields, targets: &Self::Rows) -> bool;
    fn is_json_null(&self) -> bool;
    fn version(source: &str) -> String;
    type Rows;
    fn get_field(&self, key: &str) -> Option<&Self>;
    fn same(&self, other: &Self) -> bool;
    fn find<'a>(rows: &'a Self::Rows, key: &str) -> Option<&'a Self>;
    fn matches(&self, shard: &Self, report: bool) -> bool;
    fn field(&self, key: &str) -> &Self;
    fn text(&self) -> Option<&str>;
    fn number(&self) -> Option<u64>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==accepted(row,shard,confirmed,partial)))]
fn eligible<V: ReportValue>(row: &V, shard: &V, confirmed: bool, partial: bool) -> bool {
    if !reusable(row.matches(shard, true), confirmed, partial)
        || row.field("version").text().is_none()
    {
        return false;
    }
    let Some(n) = row.field("bytes").number() else {
        return false;
    };
    if n == 0 {
        return false;
    }
    let Some(digest) = row.field("sha256").text() else {
        return false;
    };
    lowercase_hex(digest.as_bytes(), 64)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn prior<'a,V:ReportValue>(resumed:bool,checkpoint:&'a V,previous:&'a V,key:Text)->&'a V{
    match checkpoint.at("partials"@).item(key) {
        Some(saved) if resumed=>saved,
        _=>previous.at(key),
    }
}
spec fn selected<'a,V:ReportValue>(shard:&V,old:&V,confirmed:&'a V::Rows,partials:&'a V::Rows,key:Text)->Option<&'a V>{
    match V::lookup(confirmed,key){
        Some(row) if accepted(row,shard,row.same_json(old),false)=>Some(row),
        _=>match V::lookup(partials,key){
            Some(row) if accepted(row,shard,false,true)=>Some(row),
            _=>None,
        }
    }
}
}
#[cfg_attr(verus_keep_ghost, verus_spec(row=>ensures row==prior(resumed,checkpoint,previous,key@)))]
fn original<'a, V: ReportValue>(
    resumed: bool,
    checkpoint: &'a V,
    previous: &'a V,
    key: &str,
) -> &'a V {
    let saved = if resumed {
        checkpoint.field("partials").get_field(key)
    } else {
        None
    };
    saved.unwrap_or(previous.field(key))
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==selected(shard,old,confirmed,partials,key@)))]
fn choose<'a, V: ReportValue>(
    shard: &V,
    old: &V,
    confirmed: &'a V::Rows,
    partials: &'a V::Rows,
    key: &str,
) -> Option<&'a V> {
    if let Some(row) = V::find(confirmed, key) {
        if eligible(row, shard, row.same(old), false) {
            return Some(row);
        }
    }
    if let Some(row) = V::find(partials, key) {
        if eligible(row, shard, false, true) {
            return Some(row);
        }
    }
    None
}

type Check<V, T> = std::result::Result<T, <V as ReportValue>::Fault>;
const BAD_LIMITS: &str = "invalid report source or planning limits";
#[cfg(verus_keep_ghost)]
verus! {
spec fn done<V:ReportValue>(base:&V,source:Text,targets:&V::Rows)->bool{
    (match base.at("source"@).as_name(){Some(s)=>s@==source,None=>false})
    && match base.at("targets"@).object(){
        Some(prior)=>V::object_keys(prior)==V::keys(targets),None=>false,
    }
}
spec fn started<V:ReportValue>(workers:u64,capacity:u64,source:Text,base:&V,targets:&V::Rows,checkpoint:&V)
    ->Check<V,(Text,bool,bool)>{
    if !(1<=workers<=256 && capacity>0 && hex(vstd::utf8::encode_utf8(source),40)){
        Err(V::error(BAD_LIMITS@))
    }else{match base.validated("report"@){
        Err(e)=>Err(e),
        Ok(())=>{
            let finished=done(base,source,targets);
            Ok(("lean-modules-"@+source+"-report"@,finished,!checkpoint.null() && !finished))
        }
    }}
}
spec fn start_view<V:ReportValue>(r:Check<V,(String,bool,bool)>)->Check<V,(Text,bool,bool)>{
    match r{Err(e)=>Err(e),Ok((tag,f,c))=>Ok((tag@,f,c))}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    start_view::<V>(r)==started(workers,capacity,source@,base,targets,checkpoint)
))]
fn begin<V: ReportValue>(
    workers: u64,
    capacity: u64,
    source: &str,
    base: &V,
    targets: &V::Rows,
    checkpoint: &V,
) -> Check<V, (String, bool, bool)> {
    if !matrix_limit(workers) || capacity == 0 || !lowercase_hex(source.as_bytes(), 40) {
        return Err(V::failure(BAD_LIMITS));
    }
    base.validate("report")?;
    let version = V::version(source);
    let same = match base.field("source").text() {
        Some(s) => s == source,
        None => false,
    };
    let finished = same
        && match base.field("targets").fields() {
            Some(prior) => V::same_keys(prior, targets),
            None => false,
        };
    let resumed = !checkpoint.is_json_null() && !finished;
    Ok((version, finished, resumed))
}

const BAD_TARGET: &str = "report keys are required for every target";
#[cfg(not(verus_keep_ghost))]
type Targets<'a> = std::collections::btree_map::Iter<'a, String, serde_json::Value>;
#[cfg(verus_keep_ghost)]
verus! {
struct Targets<'a>{row:Ghost<&'a String>}
type Table<V>=Map<Text,V>;
type Pairs<V>=Seq<(Text,V)>;
spec fn pairs<V>(rows:Table<V>,keys:Seq<Text>)->Pairs<V>{
    keys.map(|i:int,key:Text|(key,rows[key]))
}
spec fn collected<V:ReportValue>(xs:Pairs<V>,prefix:Seq<V>)->Check<V,Seq<V>>
    decreases xs.len()
{
    if xs.len()==0 {Ok(prefix)}
    else{
        let (name,row)=xs[0];
        let key=row.at("key"@);
        if row.at("report_inputs"@).array().is_none() || key.as_name().is_none(){
            Err(V::error(BAD_TARGET@))
        }else{
            collected::<V>(xs.drop_first(),prefix.push(V::pair(name,*key)))
        }
    }
}
spec fn ordered<V:ReportValue>(targets:&V::Rows)->Check<V,Seq<V>>{
    collected::<V>(pairs(V::table(targets),V::keys(targets)),Seq::empty())
}
spec fn input_view<V:ReportValue>(r:Check<V,Vec<V>>)->Check<V,Seq<V>>{
    match r{Err(e)=>Err(e),Ok(v)=>Ok(v@)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures input_view::<V>(r)==ordered::<V>(targets)))]
fn report_keys<V: ReportValue>(targets: &V::Rows) -> Check<V, Vec<V>> {
    let mut inputs = Vec::new();
    let mut it = V::iter(targets);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant ordered::<V>(targets)==collected::<V>(V::remaining(&it),inputs@),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::next(&mut it) else {
            return Ok(inputs);
        };
        if row.field("report_inputs").list().is_none() || row.field("key").text().is_none() {
            return Err(V::failure(BAD_TARGET));
        }
        inputs.push(V::key_pair(name.as_str(), row.field("key")));
    }
}

const MISSING_BASE: &str = "original report base not restored";
#[cfg(verus_keep_ghost)]
verus! {
spec fn restored<V:ReportValue>(resume:bool,request:V,checkpoint:&V,base:&V,version:Text)->Check<V,V>{
    if !resume{Ok(request)}
    else{match checkpoint.layout(&request,version){
        Err(e)=>Err(e),
        Ok(())=>{
            let valid=match checkpoint.item("base_version"@){
                Some(v)=>v.same_json(base.at("version"@)),
                None=>false,
            };
            if valid{Ok(request.setting("capacity"@,*checkpoint.at("capacity"@))
                .setting("groups"@,*checkpoint.at("groups"@)))}
            else{Err(V::error(MISSING_BASE@))}
        }
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    r==restored(resume,request,checkpoint,base,version@)
))]
fn restore<V: ReportValue>(
    resume: bool,
    request: V,
    checkpoint: &V,
    base: &V,
    version: &str,
) -> Check<V, V> {
    if !resume {
        return Ok(request);
    }
    checkpoint.validate_layout(&request, version)?;
    let valid = match checkpoint.get_field("base_version") {
        Some(v) => v.same(base.field("version")),
        None => false,
    };
    if !valid {
        return Err(V::failure(MISSING_BASE));
    }
    let mut out = request;
    out.set_field("capacity", checkpoint.field("capacity").copy_json());
    out.set_field("groups", checkpoint.field("groups").copy_json());
    Ok(out)
}

#[cfg(not(verus_keep_ghost))]
type Shards<'a> = serde_json::map::Iter<'a>;
#[cfg(verus_keep_ghost)]
verus! {
struct Shards<'a>{row:Ghost<&'a String>}
spec fn planned<V:ReportValue>(fields:&V::Fields)->Pairs<V>{
    pairs(V::object_rows(fields),V::object_keys(fields))
}
spec fn candidates_for<V:ReportValue>(xs:Pairs<V>,resumed:bool,checkpoint:&V,previous:&V,out:Table<V>)
    ->Table<V> decreases xs.len(){
    if xs.len()==0{out}else{
        let (key,shard)=xs[0];
        let old=prior(resumed,checkpoint,previous,key);
        let updated=if old.fits(&shard,true){out.insert(key,*old)}else{out};
        candidates_for(xs.drop_first(),resumed,checkpoint,previous,updated)
    }
}
spec fn missing_from<V:ReportValue>(xs:Pairs<V>,confirmed:&V::Rows,out:Table<V>)->Table<V>
    decreases xs.len(){
    if xs.len()==0{out}else{
        let (key,shard)=xs[0];
        let valid=match V::lookup(confirmed,key){None=>false,Some(row)=>accepted(row,&shard,true,false)};
        let updated=if valid{out}else{out.insert(key,shard)};
        missing_from::<V>(xs.drop_first(),confirmed,updated)
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    V::table(&out)==candidates_for(planned::<V>(fields),resumed,checkpoint,previous,Map::empty())
))]
fn candidates<V: ReportValue>(
    fields: &V::Fields,
    resumed: bool,
    checkpoint: &V,
    previous: &V,
) -> V::Rows {
    let mut it = V::shards(fields);
    let mut out = V::empty();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant candidates_for(planned::<V>(fields),resumed,checkpoint,previous,Map::empty())==
            candidates_for(V::rest(&it),resumed,checkpoint,previous,V::table(&out)),
        decreases V::rest(&it).len(),
    ))]
    loop {
        let Some((name, shard)) = V::step(&mut it) else {
            return out;
        };
        let old = original(resumed, checkpoint, previous, name.as_str());
        if old.matches(shard, true) {
            V::insert(&mut out, name, old);
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    V::table(&out)==missing_from::<V>(planned::<V>(fields),confirmed,Map::empty())
))]
fn missing<V: ReportValue>(fields: &V::Fields, confirmed: &V::Rows) -> V::Rows {
    let mut it = V::shards(fields);
    let mut out = V::empty();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant missing_from::<V>(planned::<V>(fields),confirmed,Map::empty())==
            missing_from::<V>(V::rest(&it),confirmed,V::table(&out)),
        decreases V::rest(&it).len(),
    ))]
    loop {
        let Some((name, shard)) = V::step(&mut it) else {
            return out;
        };
        let valid = match V::find(confirmed, name.as_str()) {
            Some(row) => eligible(row, shard, true, false),
            None => false,
        };
        if !valid {
            V::insert(&mut out, name, shard);
        }
    }
}

const NO_SHARDS: &str = "missing planned shards";
struct Basis<'a, V> {
    version: &'a str,
    source: &'a str,
    mathlib: &'a str,
    base: &'a V,
    checkpoint: &'a V,
    previous: &'a V,
    finished: bool,
    resumed: bool,
}
type Evidence<R> = (R, R);
#[cfg(verus_keep_ghost)]
verus! {
trait Observations<V:ReportValue>:Sized{
    spec fn confirmed(self,rows:Table<V>,report:bool)->(Self,Check<V,V::Rows>);
    fn confirm(&mut self,rows:&V::Rows,report:bool)->(r:Check<V,V::Rows>)
        ensures (*final(self),r)==old(self).confirmed(V::table(rows),report);
    spec fn recovered(self,request:V)->(Self,Check<V,V>);
    fn recover(&mut self,request:&V)->(r:Check<V,V>)
        ensures (*final(self),r)==old(self).recovered(*request);
}
struct Context<'a,V>{
    source:Text,version:Text,mathlib:Text,
    base:&'a V,checkpoint:&'a V,previous:&'a V,finished:bool,resumed:bool,
}
spec fn context<'a,V>(b:&Basis<'a,V>)->Context<'a,V>{
    Context{source:b.source@,version:b.version@,mathlib:b.mathlib@,base:b.base,checkpoint:b.checkpoint,
        previous:b.previous,finished:b.finished,resumed:b.resumed}
}
spec fn observations<V:ReportValue,C:Observations<V>>(c:C,b:Context<'_,V>,live:bool,allocation:&V,initial:Evidence<V::Rows>)
    ->(C,Check<V,Evidence<V::Rows>>){
    if !live{(c,Ok(initial))}
    else{match allocation.at("shards"@).object(){
        None=>(c,Err(V::error(NO_SHARDS@))),
        Some(fields)=>{
            let xs=planned::<V>(fields);
            let candidates=candidates_for(xs,b.resumed,b.checkpoint,b.previous,Map::empty());
            let (c,result)=c.confirmed(candidates,true);
            match result {
                Err(e)=>(c,Err(e)),
                Ok(rows)=>{
                    let missing=missing_from::<V>(xs,&rows,Map::empty());
                    if missing.is_empty(){(c,Ok((rows,initial.1)))}
                    else{
                        let request=V::recovery_json(b.version,b.source,b.mathlib,missing,
                            *b.base.at("version"@),b.finished || b.resumed);
                        let (c,response)=c.recovered(request);
                        (c,match response {
                            Err(e)=>Err(e),
                            Ok(data)=>match V::decoded(data){Err(e)=>Err(e),Ok(partials)=>Ok((rows,partials))}
                        })
                    }
                }
            }
        }
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait Observations<V: ReportValue> {
    fn confirm(&mut self, rows: &V::Rows, report: bool) -> Check<V, V::Rows>;
    fn recover(&mut self, request: &V) -> Check<V, V>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(c),r)==observations(*old(c),context(b),live,allocation,initial)
))]
fn observe_rows<V: ReportValue, C: Observations<V>>(
    c: &mut C,
    b: &Basis<'_, V>,
    live: bool,
    allocation: &V,
    initial: Evidence<V::Rows>,
) -> Check<V, Evidence<V::Rows>> {
    if !live {
        return Ok(initial);
    }
    let Some(fields) = allocation.field("shards").fields() else {
        return Err(V::failure(NO_SHARDS));
    };
    let candidates = candidates(fields, b.resumed, b.checkpoint, b.previous);
    let confirmed = c.confirm(&candidates, true)?;
    let missing = missing::<V>(fields, &confirmed);
    let partials = if V::is_empty_table(&missing) {
        initial.1
    } else {
        let recovery = V::recovery(
            b.version,
            b.source,
            b.mathlib,
            &missing,
            b.base.field("version"),
            !historical_scan(b.finished, b.resumed),
        );
        V::decode(c.recover(&recovery)?)?
    };
    Ok((confirmed, partials))
}

const NO_MEMBERS: &str = "missing members";
const BAD_MEMBER: &str = "invalid member";
const UNKNOWN_MEMBER: &str = "unknown member";
#[cfg(verus_keep_ghost)]
verus! {
spec fn annotated<V:ReportValue>(targets:Table<V>,members:Seq<V>,shard:Text)
    ->(Table<V>,Check<V,()>) decreases members.len(){
    if members.len()==0{(targets,Ok(()))}
    else{match members[0].as_name(){
        None=>(targets,Err(V::error(BAD_MEMBER@))),
        Some(name)=>if !targets.contains_key(name@){(targets,Err(V::error(UNKNOWN_MEMBER@)))}
        else{
            let row=targets[name@].setting("shard"@,V::string(shard));
            annotated(targets.insert(name@,row),members.drop_first(),shard)
        }
    }}
}
spec fn assigned<V:ReportValue>(targets:Table<V>,members:&V,shard:Text)->(Table<V>,Check<V,()>) {
    match members.array(){
        None=>(targets,Err(V::error(NO_MEMBERS@))),
        Some(xs)=>annotated(targets,xs,shard),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (V::table(final(targets)),r)==assigned(V::table(old(targets)),members,shard@)
))]
fn assign<V: ReportValue>(targets: &mut V::Rows, members: &V, shard: &str) -> Check<V, ()> {
    let Some(xs) = members.list() else {
        return Err(V::failure(NO_MEMBERS));
    };
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(xs@,xs@.skip(0));}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),
            assigned(V::table(old(targets)),members,shard@)==annotated(V::table(targets),xs@.skip(i as int),shard@),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        let Some(name) = xs[i].text() else {
            return Err(V::failure(BAD_MEMBER));
        };
        let Some(target) = V::target(targets, name) else {
            return Err(V::failure(UNKNOWN_MEMBER));
        };
        target.set_field("shard", V::encode_name(shard));
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(xs@.skip(i as int).drop_first(),xs@.skip(i+1));}
        i += 1;
    }
    Ok(())
}

struct Bound<R> {
    targets: R,
    groups: R,
    inherited: R,
    saved: R,
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn bind_rows<V:ReportValue>(xs:Pairs<V>,b:Context<'_,V>,confirmed:&V::Rows,partials:&V::Rows,acc:Bound<Table<V>>)
    ->Check<V,Bound<Table<V>>> decreases xs.len(){
    if xs.len()==0{Ok(acc)}else{
        let (key,shard)=xs[0];
        let members=shard.at("members"@);
        let (targets,r)=assigned(acc.targets,members,key);
        match r{
            Err(e)=>Err(e),
            Ok(())=>{
                let old=prior(b.resumed,b.checkpoint,b.previous,key);
                let (inherited,saved)=match selected(&shard,old,confirmed,partials,key){
                    None=>(acc.inherited,acc.saved),
                    Some(row)=>(acc.inherited.insert(key,*row),if b.previous.at(key).same_json(row){
                        acc.saved
                    }else{acc.saved.insert(key,*row)}),
                };
                bind_rows(xs.drop_first(),b,confirmed,partials,Bound{targets,groups:acc.groups.insert(key,*members),inherited,saved})
            }
        }
    }
}
spec fn distribution<V:ReportValue>(targets:Table<V>,allocation:&V,b:Context<'_,V>,confirmed:&V::Rows,partials:&V::Rows)
    ->Check<V,Bound<Table<V>>>{
    match allocation.at("shards"@).object(){
        None=>Err(V::error(NO_SHARDS@)),
        Some(map)=>bind_rows(planned::<V>(map),b,confirmed,partials,Bound{
            targets,groups:Map::empty(),inherited:Map::empty(),saved:Map::empty()
        })
    }
}
spec fn bound<V:ReportValue>(targets:&V::Rows,groups:&V::Rows,inherited:&V::Rows,saved:&V::Rows)->Bound<Table<V>>{
    Bound{targets:V::table(targets),groups:V::table(groups),inherited:V::table(inherited),saved:V::table(saved)}
}
spec fn bound_view<V:ReportValue>(r:Check<V,Bound<V::Rows>>)->Check<V,Bound<Table<V>>>{
    match r{Err(e)=>Err(e),Ok(t)=>Ok(bound::<V>(&t.targets,&t.groups,&t.inherited,&t.saved))}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    bound_view::<V>(r)==distribution(V::table(&initial),allocation,context(b),confirmed,partials)
))]
fn distribute<V: ReportValue>(
    initial: V::Rows,
    allocation: &V,
    b: &Basis<'_, V>,
    confirmed: &V::Rows,
    partials: &V::Rows,
) -> Check<V, Bound<V::Rows>> {
    let mut targets = initial;
    let mut inherited = V::empty();
    let mut groups = V::empty();
    let mut saved = V::empty();
    let Some(fields) = allocation.field("shards").fields() else {
        return Err(V::failure(NO_SHARDS));
    };
    let mut it = V::shards(fields);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant distribution(V::table(&initial),allocation,context(b),confirmed,partials)==
            bind_rows(V::rest(&it),context(b),confirmed,partials,bound::<V>(&targets,&groups,&inherited,&saved)),
        decreases V::rest(&it).len(),
    ))]
    loop {
        let Some((name, shard)) = V::step(&mut it) else {
            return Ok(Bound {
                targets,
                groups,
                inherited,
                saved,
            });
        };
        let members = shard.field("members");
        V::insert(&mut groups, name, members);
        assign(&mut targets, members, name.as_str())?;
        let old = original(b.resumed, b.checkpoint, b.previous, name.as_str());
        if let Some(row) = choose(shard, old, confirmed, partials, name.as_str()) {
            V::insert(&mut inherited, name, row);
            if !b.previous.field(name.as_str()).same(row) {
                V::insert(&mut saved, name, row);
            }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn completed<V:ReportValue>(b:Context<'_,V>,mathlib_version:Text,inputs:Seq<V>,request:V,allocation:V,rows:Bound<Table<V>>)
    ->Check<V,V>{
    let (req,plan)=if rows.inherited.is_empty(){(request,Ok(allocation))}
        else{
            let updated=request.setting("confirmed"@,V::sorted_names(rows.inherited));
            (updated,V::bound_request(updated))
        };
    match plan{
        Err(e)=>Err(e),
        Ok(v)=>{
            let capacity=*req.at("capacity"@);
            let base=*b.base.at("version"@);
            let layout=if !b.finished && !b.resumed{
                match V::fingerprint(b.mathlib,inputs){
                    Err(e)=>Err(e),
                    Ok(hash)=>Ok(V::layout_json(b.version,mathlib_version,base,capacity,rows.saved,rows.groups,hash@)),
                }
            }else{Ok(V::absent())};
            match layout{
                Err(e)=>Err(e),
                Ok(l)=>Ok(V::plan_json(b.source,b.version,b.mathlib,mathlib_version,base,capacity,rows.targets,v,rows.inherited,l)),
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==completed(context(b),mathlib_version@,inputs@,request,allocation,bound::<V>(&rows.targets,&rows.groups,&rows.inherited,&rows.saved))
))]
fn finish<V: ReportValue>(
    b: &Basis<'_, V>,
    mathlib_version: &str,
    inputs: &Vec<V>,
    request: V,
    allocation: V,
    rows: Bound<V::Rows>,
) -> Check<V, V> {
    let mut req = request;
    let plan = if !V::is_empty_table(&rows.inherited) {
        req.set_field("confirmed", V::names(&rows.inherited));
        V::bind(req.copy_json())?
    } else {
        allocation
    };
    let layout = if new_layout(b.finished, b.resumed) {
        let hash = V::digest(b.mathlib, inputs)?;
        V::encode_layout(
            b.version,
            mathlib_version,
            b.base.field("version"),
            req.field("capacity"),
            &rows.saved,
            &rows.groups,
            hash.as_str(),
        )
    } else {
        V::no_layout()
    };
    Ok(V::encode_plan(
        b,
        mathlib_version,
        req.field("capacity"),
        &rows.targets,
        &plan,
        &rows.inherited,
        layout,
    ))
}

#[cfg_attr(
    not(verus_keep_ghost),
    derive(serde::Deserialize),
    serde(deny_unknown_fields)
)]
struct Request<V, R> {
    source: String,
    mathlib: String,
    mathlib_version: String,
    capacity: u64,
    workers: u64,
    compiler_index: V,
    targets: R,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    base: V,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    checkpoint: V,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    confirmed: R,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    partials: R,
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn composed<V:ReportValue,C:Observations<V>>(c:C,p:Request<V,V::Rows>,live:bool)->(C,Check<V,V>){
    match started(p.workers,p.capacity,p.source@,&p.base,&p.targets,&p.checkpoint){
        Err(e)=>(c,Err(e)),
        Ok((version,finished,resumed))=>match ordered::<V>(&p.targets){
            Err(e)=>(c,Err(e)),
            Ok(inputs)=>{
                let previous=if p.base.null(){V::empty_object()}else{*p.base.at("shards"@)};
                let request=V::initial(p.source@,p.mathlib@,p.mathlib_version@,p.compiler_index,p.capacity,
                    p.workers,V::table(&p.targets),previous);
                match restored(resumed,request,&p.checkpoint,&p.base,version){
                    Err(e)=>(c,Err(e)),
                    Ok(req)=>match V::bound_request(req){
                        Err(e)=>(c,Err(e)),
                        Ok(plan)=>{
                            let b=Context{version,source:p.source@,mathlib:p.mathlib@,base:&p.base,
                                checkpoint:&p.checkpoint,previous:&previous,finished,resumed};
                            let (c,obs)=observations(c,b,live,&plan,(p.confirmed,p.partials));
                            (c,match obs{
                                Err(e)=>Err(e),
                                Ok((confirmed,partials))=>match distribution(V::table(&p.targets),&plan,b,&confirmed,&partials){
                                    Err(e)=>Err(e),
                                    Ok(rows)=>completed(b,p.mathlib_version@,inputs,req,plan,rows),
                                }
                            })
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==composed(*old(c),req,live)))]
fn compose<V: ReportValue, C: Observations<V>>(
    c: &mut C,
    req: Request<V, V::Rows>,
    live: bool,
) -> Check<V, V> {
    let Request {
        source,
        mathlib,
        mathlib_version,
        capacity,
        workers,
        compiler_index,
        targets,
        base,
        checkpoint,
        confirmed,
        partials,
    } = req;
    let (version, finished, resumed) = begin(
        workers,
        capacity,
        source.as_str(),
        &base,
        &targets,
        &checkpoint,
    )?;
    let inputs = report_keys::<V>(&targets)?;
    let previous = if base.is_json_null() {
        V::blank()
    } else {
        base.field("shards").copy_json()
    };
    let request = V::request(
        source.as_str(),
        mathlib.as_str(),
        mathlib_version.as_str(),
        &compiler_index,
        capacity,
        workers,
        &targets,
        &previous,
    );
    let request = restore(resumed, request, &checkpoint, &base, version.as_str())?;
    let allocation = V::bind(request.copy_json())?;
    let basis = Basis {
        version: version.as_str(),
        source: source.as_str(),
        mathlib: mathlib.as_str(),
        base: &base,
        checkpoint: &checkpoint,
        previous: &previous,
        finished,
        resumed,
    };
    let (confirmed, partials) = observe_rows(c, &basis, live, &allocation, (confirmed, partials))?;
    let rows = distribute(targets, &allocation, &basis, &confirmed, &partials)?;
    finish(
        &basis,
        mathlib_version.as_str(),
        &inputs,
        request,
        allocation,
        rows,
    )
}

const BAD_CHECKOUT_LIMITS: &str = "invalid report planning limits";
const BAD_HEAD: &str = "invalid checkout HEAD";
#[cfg(verus_keep_ghost)]
verus! {
trait Head<V:ReportValue>:Sized{
    spec fn command(self,exe:Text,verb:Text,flag:Text,refname:Text)->(Self,Check<V,(bool,Vec<u8>)>);
    fn run_head(&mut self,exe:&str,verb:&str,flag:&str,refname:&str)->(r:Check<V,(bool,Vec<u8>)>)
        ensures (*final(self),r)==old(self).command(exe@,verb@,flag@,refname@);
}
spec fn checkout_head<V:ReportValue,C:Head<V>>(c:C,workers:u64,capacity:u64)->(C,Check<V,String>){
    if workers<1 || workers>256 || capacity==0{(c,Err(V::error(BAD_CHECKOUT_LIMITS@)))}
    else{
        let (c,out)=c.command("git"@,"rev-parse"@,"--verify"@,"HEAD"@);
        (c,match out{
            Err(e)=>Err(e),
            Ok((success,bytes))=>match V::trimmed(bytes@){
                Err(e)=>Err(e),
                Ok(s)=>if success && hex(vstd::utf8::encode_utf8(s@),40){Ok(s)}
                    else{Err(V::error(BAD_HEAD@))}
            }
        })
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Head<V: ReportValue> {
    fn run_head(
        &mut self,
        exe: &str,
        verb: &str,
        flag: &str,
        refname: &str,
    ) -> Check<V, (bool, Vec<u8>)>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(c),r)==checkout_head::<V,C>(*old(c),workers,capacity)
))]
fn read_head<V: ReportValue, C: Head<V>>(
    c: &mut C,
    workers: u64,
    capacity: u64,
) -> Check<V, String> {
    if !matrix_limit(workers) || capacity == 0 {
        return Err(V::failure(BAD_CHECKOUT_LIMITS));
    }
    let (success, stdout) = c.run_head("git", "rev-parse", "--verify", "HEAD")?;
    let source = V::decode_head(&stdout)?;
    if !success || !lowercase_hex(source.as_str().as_bytes(), 40) {
        return Err(V::failure(BAD_HEAD));
    }
    Ok(source)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Projection<V:ReportValue>:Sized{
    spec fn projected(self,data:Seq<u8>)->(Self,Check<V,V>);
    fn project(&mut self,data:&Vec<u8>)->(r:Check<V,V>) ensures (*final(self),r)==old(self).projected(data@);
}
spec fn projection<V:ReportValue,C:Projection<V>>(c:C,rows:Table<V>)->(C,Check<V,V::Rows>){
    match V::target_bytes(rows){
        Err(e)=>(c,Err(e)),
        Ok(bytes)=>{
            let (c,r)=c.projected(bytes@);
            (c,match r{
                Err(e)=>Err(e),
                Ok(value)=>match V::decoded(value.taken("targets"@).1){
                    Err(e)=>Err(e),Ok(rows)=>Ok(V::retained(rows)),
                }
            })
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Projection<V: ReportValue> {
    fn project(&mut self, data: &Vec<u8>) -> Check<V, V>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==row.item("report_inputs"@).is_some()))]
fn has_inputs<V: ReportValue>(row: &V) -> bool {
    row.get_field("report_inputs").is_some()
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==projection::<V,C>(*old(c),V::table(rows))))]
fn project_targets<V: ReportValue, C: Projection<V>>(
    c: &mut C,
    rows: &V::Rows,
) -> Check<V, V::Rows> {
    let bytes = V::encode_targets(rows)?;
    let mut projected = c.project(&bytes)?;
    let mut targets = V::decode(projected.take_field("targets"))?;
    V::retain_reports(&mut targets);
    Ok(targets)
}

const NO_COMPILER: &str = "missing published compiler index for checkout";
const NO_REPORT: &str = "missing requested report baseline";
#[cfg(verus_keep_ghost)]
verus! {
trait Releases<V:ReportValue>:Sized{
    spec fn baseline(self,kind:Text,version:Option<Text>)->(Self,Check<V,Option<Vec<u8>>>);
    fn read(&mut self,kind:&str,version:Option<String>)->(r:Check<V,Option<Vec<u8>>>)
        ensures (*final(self),r)==old(self).baseline(kind@,version.deep_view());
}
spec fn baselines<V:ReportValue,C:Releases<V>>(c:C,source:Text,version:Option<Text>)->(C,Check<V,(Vec<u8>,V)>){
    let (c,compiler)=c.baseline("compiler"@,Some("lean-modules-"@+source));
    match compiler{
        Err(e)=>(c,Err(e)),
        Ok(None)=>(c,Err(V::error(NO_COMPILER@))),
        Ok(Some(data))=>{
            let (c,report)=c.baseline("report"@,version);
            (c,match report{
                Err(e)=>Err(e),
                Ok(None)=>if version.is_some(){Err(V::error(NO_REPORT@))}else{Ok((data,V::absent()))},
                Ok(Some(bytes))=>match V::deserialized(bytes@){
                    Err(e)=>Err(e),Ok(value)=>Ok((data,value)),
                }
            })
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Releases<V: ReportValue> {
    fn read(&mut self, kind: &str, version: Option<String>) -> Check<V, Option<Vec<u8>>>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(c),r)==baselines::<V,C>(*old(c),source@,version.deep_view())
))]
fn read_bases<V: ReportValue, C: Releases<V>>(
    c: &mut C,
    source: &str,
    version: Option<String>,
) -> Check<V, (Vec<u8>, V)> {
    let Some(compiler) = c.read("compiler", Some(V::compiler_tag(source)))? else {
        return Err(V::failure(NO_COMPILER));
    };
    let explicit = version.is_some();
    let base = match c.read("report", version)? {
        Some(bytes) => V::deserialize_value(&bytes)?,
        None if explicit => return Err(V::failure(NO_REPORT)),
        None => V::no_layout(),
    };
    Ok((compiler, base))
}

#[cfg_attr(
    not(verus_keep_ghost),
    derive(serde::Deserialize),
    serde(deny_unknown_fields)
)]
struct Checkout<R> {
    mathlib: String,
    mathlib_version: String,
    targets: R,
    base_version: Option<String>,
    capacity: u64,
    workers: u64,
}
#[cfg(verus_keep_ghost)]
verus! {
trait CheckoutIo<V:ReportValue>:Head<V>+Projection<V>+Releases<V>+Observations<V>{
    spec fn publication_inputs(self,request:V)->(Self,Check<V,V>);
    fn restore_base(&mut self,request:V)->(r:Check<V,V>) ensures (*final(self),r)==old(self).publication_inputs(request);
}
spec fn prepared<V:ReportValue,C:CheckoutIo<V>>(c:C,input:Checkout<V::Rows>,source:String,targets:V::Rows,compiler:Vec<u8>,base:V)
    ->(C,Check<V,V>){
    let request=V::publication(source@,input.mathlib@,input.mathlib_version@,input.capacity,V::table(&targets),base);
    let (c,reply)=c.publication_inputs(request);
    match reply {
        Err(e)=>(c,Err(e)),
        Ok(obj)=>match V::deserialized(compiler@){
            Err(e)=>(c,Err(e)),
            Ok(index)=>{
                let (rest,base)=obj.taken("base"@);
                let checkpoint=rest.taken("layout"@).1;
                composed(c,Request{source,mathlib:input.mathlib,mathlib_version:input.mathlib_version,
                    capacity:input.capacity,workers:input.workers,compiler_index:index,targets,
                    base,checkpoint,confirmed:V::empty_rows(),partials:V::empty_rows()},true)
            }
        }
    }
}
spec fn observed_result<V:ReportValue,C:CheckoutIo<V>>(c:C,input:Checkout<V::Rows>)->(C,Check<V,V>){
    let (c,head)=checkout_head::<V,C>(c,input.workers,input.capacity);
    match head {
        Err(e)=>(c,Err(e)),
        Ok(source)=>{
            let (c,projection)=projection::<V,C>(c,V::table(&input.targets));
            match projection {
                Err(e)=>(c,Err(e)),
                Ok(rows)=>{
                    let (c,releases)=baselines::<V,C>(c,source@,input.base_version.deep_view());
                    match releases{
                        Err(e)=>(c,Err(e)),
                        Ok((compiler,base))=>prepared::<V,C>(c,input,source,rows,compiler,base),
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait CheckoutIo<V: ReportValue>: Head<V> + Projection<V> + Releases<V> + Observations<V> {
    fn restore_base(&mut self, request: V) -> Check<V, V>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==observed_result::<V,C>(*old(c),input)))]
fn observed<V: ReportValue, C: CheckoutIo<V>>(c: &mut C, input: Checkout<V::Rows>) -> Check<V, V> {
    let Checkout {
        targets,
        base_version,
        mathlib,
        mathlib_version,
        workers,
        capacity,
    } = input;
    let source = read_head::<V, _>(c, workers, capacity)?;
    let targets = project_targets::<V, _>(c, &targets)?;
    let (compiler, base) = read_bases::<V, _>(c, source.as_str(), base_version)?;
    let request = V::encode_publication(
        source.as_str(),
        mathlib.as_str(),
        mathlib_version.as_str(),
        capacity,
        &targets,
        base,
    );
    let mut recovered = c.restore_base(request)?;
    let compiler_index = V::deserialize_value(&compiler)?;
    let base = recovered.take_field("base");
    let checkpoint = recovered.take_field("layout");
    compose(
        c,
        Request {
            source,
            mathlib,
            mathlib_version,
            capacity,
            workers,
            compiler_index,
            targets,
            base,
            checkpoint,
            confirmed: V::empty(),
            partials: V::empty(),
        },
        true,
    )
}

#[cfg(verus_keep_ghost)]
verus! {
trait Console<V:ReportValue,T>:Sized {
    spec fn stdout(self,value:T)->Self;
    spec fn stderr(self,prefix:Text,e:V::Fault)->Self;
    fn print(&mut self,value:&T) ensures *final(self)==old(self).stdout(*value);
    fn diagnostic(&mut self,prefix:&str,e:&V::Fault) ensures *final(self)==old(self).stderr(prefix@,*e);
}
spec fn displayed<V:ReportValue,T,C:Console<V,T>>(c:C,result:Check<V,T>,prefix:Text)->(C,u8){
    match result{Ok(value)=>(c.stdout(value),0),Err(e)=>(c.stderr(prefix,e),1)}
}
}
#[cfg(not(verus_keep_ghost))]
trait Console<V: ReportValue, T> {
    fn print(&mut self, value: &T);
    fn diagnostic(&mut self, prefix: &str, e: &V::Fault);
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures
    (*final(c),code)==displayed::<V,T,C>(*old(c),result,prefix@)
))]
fn output<V: ReportValue, T, C: Console<V, T>>(c: &mut C, result: Check<V, T>, prefix: &str) -> u8 {
    match result {
        Ok(value) => {
            c.print(&value);
            0
        }
        Err(e) => {
            c.diagnostic(prefix, &e);
            1
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait PlanFile<V:ReportValue,P>:Sized {
    spec fn loaded(self,path:P)->(Self,Check<V,Vec<u8>>);
    fn load(&mut self,path:P)->(r:Check<V,Vec<u8>>) ensures (*final(self),r)==old(self).loaded(path);
}
spec fn explicit_result<V:ReportValue,P,C:PlanFile<V,P>+Observations<V>>(c:C,path:P)->(C,Check<V,V>){
    let (c,data)=c.loaded(path);
    match data {
        Err(e)=>(c,Err(e)),
        Ok(bytes)=>match V::parsed_request(bytes@){
            Err(e)=>(c,Err(e)),
            Ok(request)=>composed(c,request,false),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait PlanFile<V: ReportValue, P> {
    fn load(&mut self, path: P) -> Check<V, Vec<u8>>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures ({
    let (next,result)=explicit_result::<V,P,C>(*old(c),path);
    (*final(c),code)==displayed::<V,V,C>(next,result,"report publication"@)
})))]
fn run<V: ReportValue, P, C: PlanFile<V, P> + Observations<V> + Console<V, V>>(
    c: &mut C,
    path: P,
) -> u8 {
    let result = match c.load(path) {
        Err(e) => Err(e),
        Ok(data) => match V::decode_request(&data) {
            Err(e) => Err(e),
            Ok(request) => compose(c, request, false),
        },
    };
    output::<V, _, _>(c, result, "report publication")
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn file_observation<V:ReportValue,P,C:PlanFile<V,P>+CheckoutIo<V>>(c:C,path:P)->(C,Check<V,V>){
    let (c,data)=c.loaded(path);
    match data {
        Err(e)=>(c,Err(e)),
        Ok(bytes)=>match V::parsed_checkout(bytes@){
            Err(e)=>(c,Err(e)),
            Ok(request)=>observed_result::<V,C>(c,request),
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==file_observation::<V,P,C>(*old(c),path)))]
fn read_checkout<V: ReportValue, P, C: PlanFile<V, P> + CheckoutIo<V>>(
    c: &mut C,
    path: P,
) -> Check<V, V> {
    let data = c.load(path)?;
    let request = V::decode_checkout(&data)?;
    observed::<V, _>(c, request)
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures ({
    let (next,result)=file_observation::<V,P,C>(*old(c),path);
    (*final(c),code)==displayed::<V,V,C>(next,result,"report publication"@)
})))]
fn observe<V: ReportValue, P, C: PlanFile<V, P> + CheckoutIo<V> + Console<V, V>>(
    c: &mut C,
    path: P,
) -> u8 {
    let result = read_checkout::<V, _, _>(c, path);
    output::<V, _, _>(c, result, "report publication")
}

#[cfg(verus_keep_ghost)]
verus! {
trait Publisher<V:ReportValue>:Sized {
    spec fn published(self,plan:V,layout:V)->(Self,Check<V,()>);
    spec fn serialized(self,plan:V)->(Self,Check<V,String>);
    fn publish_layout(&mut self,plan:&V,layout:&V)->(r:Check<V,()>)
        ensures (*final(self),r)==old(self).published(*plan,*layout);
    fn wire(&mut self,plan:&V)->(r:Check<V,String>) ensures (*final(self),r)==old(self).serialized(*plan);
}
spec fn publish_result<V:ReportValue,P,C:PlanFile<V,P>+CheckoutIo<V>+Publisher<V>>(c:C,path:P)
    ->(C,Check<V,String>){
    let (c,result)=file_observation::<V,P,C>(c,path);
    match result{
        Err(e)=>(c,Err(e)),
        Ok(v)=>{
            let plan=*v.at("plan"@);
            let (c,written)=c.published(plan,*v.at("layout"@));
            match written{Err(e)=>(c,Err(e)),Ok(())=>c.serialized(plan)}
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Publisher<V: ReportValue> {
    fn publish_layout(&mut self, plan: &V, layout: &V) -> Check<V, ()>;
    fn wire(&mut self, plan: &V) -> Check<V, String>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==publish_result::<V,P,C>(*old(c),path)))]
fn publish_plan<V: ReportValue, P, C: PlanFile<V, P> + CheckoutIo<V> + Publisher<V>>(
    c: &mut C,
    path: P,
) -> Check<V, String> {
    let v = read_checkout::<V, _, _>(c, path)?;
    let plan = v.field("plan");
    c.publish_layout(plan, v.field("layout"))?;
    c.wire(plan)
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures ({
    let (next,result)=publish_result::<V,P,C>(*old(c),path);
    (*final(c),code)==displayed::<V,String,C>(next,result,"publish report plan"@)
})))]
fn publish<
    V: ReportValue,
    P,
    C: PlanFile<V, P> + CheckoutIo<V> + Publisher<V> + Console<V, String>,
>(
    c: &mut C,
    path: P,
) -> u8 {
    let result = publish_plan::<V, _, _>(c, path);
    output::<V, _, _>(c, result, "publish report plan")
}

const NO_TEMP: &str = "missing runner temp";
const BAD_TEMP: &str = "expected an absolute runner temp directory";
const NO_MANIFEST: &str = "missing mathlib manifest";
#[cfg(verus_keep_ghost)]
verus! {
trait Runner<V:ReportValue>:Sized {
    type Path;
    spec fn capacity_result(self)->(Self,Check<V,u64>);
    spec fn source_result(self)->(Self,Check<V,String>);
    spec fn variable(self,key:Text)->(Self,Option<Self::Path>);
    spec fn absolute(path:Self::Path)->bool;
    spec fn directory(self,path:Self::Path)->(Self,bool);
    spec fn manifest(self)->(Self,Check<V,Option<(String,String)>>);
    spec fn checkout_targets(self)->(Self,Check<V,V>);
    fn capacity(&mut self)->(r:Check<V,u64>) ensures (*final(self),r)==old(self).capacity_result();
    fn source(&mut self)->(r:Check<V,String>) ensures (*final(self),r)==old(self).source_result();
    fn path(&mut self,key:&str)->(r:Option<Self::Path>) ensures (*final(self),r)==old(self).variable(key@);
    fn is_absolute(path:&Self::Path)->(r:bool) ensures r==Self::absolute(*path);
    fn is_dir(&mut self,path:&Self::Path)->(r:bool) ensures (*final(self),r)==old(self).directory(*path);
    fn mathlib(&mut self)->(r:Check<V,Option<(String,String)>>) ensures (*final(self),r)==old(self).manifest();
    fn targets(&mut self)->(r:Check<V,V>) ensures (*final(self),r)==old(self).checkout_targets();
}
spec fn runner_dir<V:ReportValue,C:Runner<V>>(c:C)->(C,Check<V,C::Path>){
    let (c,path)=c.variable("RUNNER_TEMP"@);
    match path{
        None=>(c,Err(V::error(NO_TEMP@))),
        Some(dir)=>if !C::absolute(dir){(c,Err(V::error(BAD_TEMP@)))}else{
            let (c,exists)=c.directory(dir);
            (c,if exists{Ok(dir)}else{Err(V::error(BAD_TEMP@))})
        }
    }
}
spec fn runner_request<V:ReportValue,C:Runner<V>>(c:C,capacity:u64)->(C,Check<V,Checkout<V::Rows>>){
    let (c,manifest)=c.manifest();
    match manifest{
        Err(e)=>(c,Err(e)),
        Ok(None)=>(c,Err(V::error(NO_MANIFEST@))),
        Ok(Some((mathlib,mathlib_version)))=>{
            let (c,document)=c.checkout_targets();
            (c,match document{
                Err(e)=>Err(e),
                Ok(v)=>match V::decoded(v.taken("targets"@).1){
                    Err(e)=>Err(e),
                    Ok(targets)=>Ok(Checkout{mathlib,mathlib_version,targets,base_version:None,capacity,workers:20})
                }
            })
        }
    }
}
spec fn job_input<V:ReportValue,C:Runner<V>>(c:C)->(C,Check<V,(String,C::Path,Checkout<V::Rows>)>){
    let (c,capacity)=c.capacity_result();
    match capacity{
        Err(e)=>(c,Err(e)),
        Ok(limit)=>{
            let (c,source)=c.source_result();
            match source{
                Err(e)=>(c,Err(e)),
                Ok(head)=>{
                    let (c,dir)=runner_dir::<V,C>(c);
                    match dir{
                        Err(e)=>(c,Err(e)),
                        Ok(temp)=>{
                            let (c,request)=runner_request::<V,C>(c,limit);
                            (c,match request{Err(e)=>Err(e),Ok(req)=>Ok((head,temp,req))})
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Runner<V: ReportValue> {
    type Path;
    fn capacity(&mut self) -> Check<V, u64>;
    fn source(&mut self) -> Check<V, String>;
    fn path(&mut self, key: &str) -> Option<Self::Path>;
    fn is_absolute(path: &Self::Path) -> bool;
    fn is_dir(&mut self, path: &Self::Path) -> bool;
    fn mathlib(&mut self) -> Check<V, Option<(String, String)>>;
    fn targets(&mut self) -> Check<V, V>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==runner_dir::<V,C>(*old(c))))]
fn temp_dir<V: ReportValue, C: Runner<V>>(c: &mut C) -> Check<V, C::Path> {
    let Some(dir) = c.path("RUNNER_TEMP") else {
        return Err(V::failure(NO_TEMP));
    };
    if !C::is_absolute(&dir) || !c.is_dir(&dir) {
        return Err(V::failure(BAD_TEMP));
    }
    Ok(dir)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==runner_request::<V,C>(*old(c),capacity)))]
fn checkout_request<V: ReportValue, C: Runner<V>>(
    c: &mut C,
    capacity: u64,
) -> Check<V, Checkout<V::Rows>> {
    let Some((mathlib, mathlib_version)) = c.mathlib()? else {
        return Err(V::failure(NO_MANIFEST));
    };
    let mut document = c.targets()?;
    let targets = V::decode(document.take_field("targets"))?;
    Ok(Checkout {
        mathlib,
        mathlib_version,
        targets,
        base_version: None,
        capacity,
        workers: 20,
    })
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==job_input::<V,C>(*old(c))))]
fn checkout_input<V: ReportValue, C: Runner<V>>(
    c: &mut C,
) -> Check<V, (String, C::Path, Checkout<V::Rows>)> {
    let capacity = c.capacity()?;
    let source = c.source()?;
    let dir = temp_dir::<V, _>(c)?;
    let input = checkout_request::<V, _>(c, capacity)?;
    Ok((source, dir, input))
}

const NO_LANES: &str = "missing report lanes";
const NO_JOB_SHARDS: &str = "missing report shards";
const WRONG_JOB: &str = "report plan differs from checkout or worker limit";
#[cfg(verus_keep_ghost)]
verus! {
spec fn counts<V:ReportValue>(plan:&V,source:Text)->Check<V,(usize,usize)>{
    match plan.at("lanes"@).array(){
        None=>Err(V::error(NO_LANES@)),
        Some(rows)=>match plan.at("shards"@).object(){
            None=>Err(V::error(NO_JOB_SHARDS@)),
            Some(map)=>{
                let n=V::object_keys(map).len();
                let current=match plan.at("source"@).as_name(){Some(s)=>s@==source,None=>false};
                if current && rows.len()<=20 && rows.len()<=n{
                    Ok((rows.len() as usize,n as usize))
                }else{Err(V::error(WRONG_JOB@))}
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==counts(plan,source@)))]
fn dimensions<V: ReportValue>(plan: &V, source: &str) -> Check<V, (usize, usize)> {
    let Some(work) = plan.field("lanes").list() else {
        return Err(V::failure(NO_LANES));
    };
    let Some(map) = plan.field("shards").fields() else {
        return Err(V::failure(NO_JOB_SHARDS));
    };
    let lanes = work.len();
    let shards = V::shard_count(map);
    if !job_plan(plan.field("source").source_matches(source), lanes, shards) {
        return Err(V::failure(WRONG_JOB));
    }
    Ok((lanes, shards))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Storage<V:ReportValue>:Runner<V>+Publisher<V>{
    type File;
    spec fn staged(dir:Self::Path)->Self::Path;
    spec fn created(self,path:Self::Path)->(Self,Check<V,Self::File>);
    spec fn written(self,file:Self::File,data:Text)->(Self,Check<V,Self::File>);
    spec fn synced(self,file:Self::File)->(Self,Check<V,()>);
    spec fn checked(self,source:Text)->(Self,Check<V,()>);
    spec fn renamed(self,path:Self::Path,dir:Self::Path,name:Text)->(Self,Check<V,()>);
    spec fn removed(self,path:Self::Path)->Self;
    fn partial(dir:&Self::Path)->(p:Self::Path) ensures p==Self::staged(*dir);
    fn create(&mut self,path:&Self::Path)->(r:Check<V,Self::File>) ensures (*final(self),r)==old(self).created(*path);
    fn write_line(&mut self,file:Self::File,data:&str)->(r:Check<V,Self::File>) ensures (*final(self),r)==old(self).written(file,data@);
    fn sync_close(&mut self,file:Self::File)->(r:Check<V,()>) ensures (*final(self),r)==old(self).synced(file);
    fn verify(&mut self,source:&str)->(r:Check<V,()>) ensures (*final(self),r)==old(self).checked(source@);
    fn rename(&mut self,path:&Self::Path,dir:&Self::Path,name:&str)->(r:Check<V,()>) ensures (*final(self),r)==old(self).renamed(*path,*dir,name@);
    fn cleanup(&mut self,path:&Self::Path) ensures *final(self)==old(self).removed(*path);
}
spec fn install_result<V:ReportValue,C:Storage<V>>(c:C,dir:C::Path,path:C::Path,source:Text,plan:V,layout:V)->(C,Check<V,()>){
    let (c,first)=c.checked(source);
    match first{
        Err(e)=>(c,Err(e)),
        Ok(())=>{
            let (c,published)=c.published(plan,layout);
            match published{
                Err(e)=>(c,Err(e)),
                Ok(())=>{
                    let (c,last)=c.checked(source);
                    match last{
                        Err(e)=>(c,Err(e)),
                        Ok(())=>c.renamed(path,dir,"module-plan.json"@)
                    }
                }
            }
        }
    }
}
spec fn saved_file<V:ReportValue,C:Storage<V>>(c:C,file:C::File,path:C::Path,dir:C::Path,data:Text,source:Text,plan:V,layout:V)->(C,Check<V,()>){
    let (c,write)=c.written(file,data);
    match write{
        Err(e)=>(c,Err(e)),
        Ok(open)=>{
            let (c,sync)=c.synced(open);
            match sync{
                Err(e)=>(c,Err(e)),
                Ok(())=>install_result::<V,C>(c,dir,path,source,plan,layout)
            }
        }
    }
}
spec fn persisted<V:ReportValue,C:Storage<V>>(c:C,dir:C::Path,data:Text,source:Text,plan:V,layout:V)->(C,Check<V,()>){
    let path=C::staged(dir);
    let (c,r)=c.created(path);
    match r{
        Err(e)=>(c,Err(e)),
        Ok(file)=>{
            let (c,saved)=saved_file::<V,C>(c,file,path,dir,data,source,plan,layout);
            match saved{Err(e)=>(c.removed(path),Err(e)),Ok(())=>(c,Ok(()))}
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Storage<V: ReportValue>: Runner<V> + Publisher<V> {
    type File;
    fn partial(dir: &Self::Path) -> Self::Path;
    fn create(&mut self, path: &Self::Path) -> Check<V, Self::File>;
    fn write_line(&mut self, file: Self::File, data: &str) -> Check<V, Self::File>;
    fn sync_close(&mut self, file: Self::File) -> Check<V, ()>;
    fn verify(&mut self, source: &str) -> Check<V, ()>;
    fn rename(&mut self, path: &Self::Path, dir: &Self::Path, name: &str) -> Check<V, ()>;
    fn cleanup(&mut self, path: &Self::Path);
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(c),r)==install_result::<V,C>(*old(c),*dir,*path,source@,*plan,*result.at("layout"@))
))]
fn install_plan<V: ReportValue, C: Storage<V>>(
    c: &mut C,
    dir: &C::Path,
    path: &C::Path,
    source: &str,
    plan: &V,
    result: &V,
) -> Check<V, ()> {
    c.verify(source)?;
    c.publish_layout(plan, result.field("layout"))?;
    c.verify(source)?;
    c.rename(path, dir, "module-plan.json")
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(c),r)==saved_file::<V,C>(*old(c),file,*path,*dir,data@,source@,*plan,*result.at("layout"@))
))]
fn write_plan<V: ReportValue, C: Storage<V>>(
    c: &mut C,
    file: C::File,
    path: &C::Path,
    dir: &C::Path,
    data: &str,
    source: &str,
    plan: &V,
    result: &V,
) -> Check<V, ()> {
    let file = c.write_line(file, data)?;
    c.sync_close(file)?;
    install_plan(c, dir, path, source, plan, result)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(c),r)==persisted::<V,C>(*old(c),*dir,data@,source@,*plan,*result.at("layout"@))
))]
fn persist<V: ReportValue, C: Storage<V>>(
    c: &mut C,
    dir: &C::Path,
    data: &str,
    source: &str,
    plan: &V,
    result: &V,
) -> Check<V, ()> {
    let partial = C::partial(dir);
    let file = c.create(&partial)?;
    let saved = write_plan(c, file, &partial, dir, data, source, plan, result);
    match saved {
        Err(e) => {
            c.cleanup(&partial);
            Err(e)
        }
        Ok(()) => Ok(()),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Actions<V:ReportValue>:Runner<V>{
    type Output;
    spec fn empty_path(path:Self::Path)->bool;
    spec fn opened(self,path:Self::Path)->(Self,Check<V,Self::Output>);
    spec fn appended(self,file:Self::Output,indices:Seq<usize>,work:bool)->(Self,Check<V,()>);
    fn is_empty_path(path:&Self::Path)->(r:bool) ensures r==Self::empty_path(*path);
    fn open_output(&mut self,path:Self::Path)->(r:Check<V,Self::Output>) ensures (*final(self),r)==old(self).opened(path);
    fn append(&mut self,file:Self::Output,indices:&Vec<usize>,work:bool)->(r:Check<V,()>)
        ensures (*final(self),r)==old(self).appended(file,indices@,work);
}
spec fn indices(n:usize)->Seq<usize>{Seq::new(n as nat,|i:int|i as usize)}
spec fn action_output<V:ReportValue,C:Actions<V>>(c:C,lanes:usize)->(C,Check<V,()>){
    let (c,path)=c.variable("GITHUB_OUTPUT"@);
    match path{
        None=>(c,Ok(())),
        Some(dest)=>if C::empty_path(dest){(c,Ok(()))}else{
            let (c,file)=c.opened(dest);
            match file{
                Err(e)=>(c,Err(e)),
                Ok(out)=>c.appended(out,indices(lanes),lanes>0)
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Actions<V: ReportValue>: Runner<V> {
    type Output;
    fn is_empty_path(path: &Self::Path) -> bool;
    fn open_output(&mut self, path: Self::Path) -> Check<V, Self::Output>;
    fn append(&mut self, file: Self::Output, indices: &Vec<usize>, work: bool) -> Check<V, ()>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r@==indices(lanes)))]
fn lane_numbers(lanes: usize) -> Vec<usize> {
    let mut numbers = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=lanes,numbers@.len()==i,forall|j:int|0<=j<i ==> #[trigger] numbers@[j]==j,
        decreases lanes-i,
    ))]
    while i < lanes {
        numbers.push(i);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(numbers@,indices(lanes));}
    numbers
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==action_output::<V,C>(*old(c),lanes)))]
fn emit_matrix<V: ReportValue, C: Actions<V>>(c: &mut C, lanes: usize) -> Check<V, ()> {
    if let Some(path) = c.path("GITHUB_OUTPUT") {
        if !C::is_empty_path(&path) {
            let file = c.open_output(path)?;
            let matrix = lane_numbers(lanes);
            c.append(file, &matrix, lanes > 0)?;
        }
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn written_plan<V:ReportValue,C:Storage<V>+Actions<V>>(c:C,dir:C::Path,source:Text,plan:V,result:V,lanes:usize,shards:usize)
    ->(C,Check<V,V>){
    let (c,json)=c.serialized(plan);
    match json{
        Err(e)=>(c,Err(e)),
        Ok(data)=>{
            let (c,saved)=persisted::<V,C>(c,dir,data@,source,plan,*result.at("layout"@));
            match saved{
                Err(e)=>(c,Err(e)),
                Ok(())=>{
                    let (c,appended)=action_output::<V,C>(c,lanes);
                    (c,match appended{Err(e)=>Err(e),Ok(())=>Ok(V::summary(shards,lanes))})
                }
            }
        }
    }
}
spec fn planned_checkout<V:ReportValue,C:Storage<V>+Actions<V>+CheckoutIo<V>>(c:C)->(C,Check<V,V>){
    let (c,input)=job_input::<V,C>(c);
    match input{
        Err(e)=>(c,Err(e)),
        Ok((source,dir,request))=>{
            let (c,observations)=observed_result::<V,C>(c,request);
            match observations{
                Err(e)=>(c,Err(e)),
                Ok(result)=>{
                    let plan=result.at("plan"@);
                    match counts(plan,source@){
                        Err(e)=>(c,Err(e)),
                        Ok((lanes,shards))=>written_plan::<V,C>(c,dir,source@,*plan,result,lanes,shards),
                    }
                }
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(c),r)==planned_checkout::<V,C>(*old(c))))]
fn checkout_plan<V: ReportValue, C: Storage<V> + Actions<V> + CheckoutIo<V>>(
    c: &mut C,
) -> Check<V, V> {
    let (source, dir, input) = checkout_input::<V, _>(c)?;
    let result = observed::<V, _>(c, input)?;
    let plan = result.field("plan");
    let (lanes, shards) = dimensions(plan, source.as_str())?;
    let bytes = c.wire(plan)?;
    persist(c, &dir, bytes.as_str(), source.as_str(), plan, &result)?;
    emit_matrix::<V, _>(c, lanes)?;
    Ok(V::job_summary(shards, lanes))
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures ({
    let (next,result)=planned_checkout::<V,C>(*old(c));
    (*final(c),code)==displayed::<V,V,C>(next,result,"report publication"@)
})))]
fn job<V: ReportValue, C: Storage<V> + Actions<V> + CheckoutIo<V> + Console<V, V>>(
    c: &mut C,
) -> u8 {
    let result = checkout_plan::<V, _>(c);
    output::<V, _, _>(c, result, "report publication")
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{validate_base, validate_layout};
    use crate::shard_plan::runtime::bind_report;
    use crate::staged_compiler::runtime::{fingerprint, matches_plan};
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, error::Error, ffi::OsStr, fs, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Rows = BTreeMap<String, Value>;
    type Request = super::Request<Value, Rows>;

    impl ReportValue for Value {
        // verus-boundary b93d45c9137274db2362bcf53fd1bf9c7b1a85c545faebe694d11b686b5d7c33 Serialize the supplied shard and lane counts in the original CLI summary.
        fn job_summary(shards: usize, lanes: usize) -> Self {
            json!({"shards":shards,"lanes":lanes})
        }
        // verus-boundary 7c0935bcb5f3e3f0ecdd9a905ce7fa92d94df74229f40ecd91bf915a413c6162 Return the number of entries in the native JSON object.
        fn shard_count(fields: &Self::Fields) -> usize {
            fields.len()
        }
        // verus-boundary e5ecbc4eff2ec4755cc378d6b74a6d3201fc56b9fd559315e7be3ac5df19c0c2 Compare the native JSON value directly with the source string, without coercion.
        fn source_matches(&self, source: &str) -> bool {
            self == source
        }
        // verus-boundary 572624fa6f72ae8fe2e8ac220f293d870d3ff45ab7c0db692cd4c80296c51dc0 Deserialize the checkout request from the original bytes, retaining serde field restrictions.
        fn decode_checkout(data: &Vec<u8>) -> Result<Checkout> {
            Ok(serde_json::from_slice(data)?)
        }
        // verus-boundary 2d8b5e234b4ec67d12334553c5909cbd492f00e33ec35fc6bacaec8dc1c55561 Deserialize the explicit report request directly from the original file bytes with serde.
        fn decode_request(data: &Vec<u8>) -> Result<Request> {
            Ok(serde_json::from_slice(data)?)
        }
        // verus-boundary 9a6bc961e91842aee917696b79df1d8d1d94569bc35e0a00bdb7ce9eaa0857ad Serialize the existing report publication inputs with the supplied base and projected targets.
        fn encode_publication(
            source: &str,
            mathlib: &str,
            revision: &str,
            capacity: u64,
            targets: &Rows,
            base: Self,
        ) -> Self {
            json!({"kind":"report","source":source,"mathlib":mathlib,"mathlib_version":revision,
        "capacity":capacity,"targets":targets,"base":base})
        }
        // verus-boundary ed43ca2460562ca38436429d3d064ac5daa38c1f428faea147502f5e1b500697 Deserialize the exact response bytes with the existing JSON codec.
        fn deserialize_value(bytes: &Vec<u8>) -> Result<Self> {
            serde_json::from_slice(bytes).map_err(Into::into)
        }
        // verus-boundary 27486312ca15e0db7b3c13ea9258d6fd7ddf63d6ff05f04dc6cb9868053a6072 Format the compiler release tag without the report suffix.
        fn compiler_tag(source: &str) -> String {
            format!("lean-modules-{source}")
        }
        // verus-boundary 0d93008ba19cb65fb592c41e3e7a1a1e6b54bc5dfe433b35110165d7eacaab61 Use the existing serde_json codec for the checkout target envelope.
        fn encode_targets(rows: &Rows) -> Result<Vec<u8>> {
            serde_json::to_vec(&json!({"targets":rows})).map_err(Into::into)
        }
        // verus-boundary 9316df51a48f6d6595df2a0fd5e8310adc8d61fa17627dfc2db720741c6bb64e Move a native JSON field out, replacing it with null as in Value::take.
        fn take_field(&mut self, key: &str) -> Self {
            self[key].take()
        }
        // verus-boundary 25cd2d494882cdc27a9a907f7db0b80805ad326084237c6d1d98332792a96e51 Apply the verified presence predicate in the native ordered table retain operation.
        fn retain_reports(rows: &mut Rows) {
            rows.retain(|_, row| has_inputs(row));
        }
        // verus-boundary 9946b641b635582a19fde0d4bc22a686a05e8e31ba93876bac72108e712ebb91 Decode stdout strictly as UTF-8 and trim Unicode whitespace, preserving the native decoding error.
        fn decode_head(bytes: &Vec<u8>) -> Result<String> {
            Ok(std::str::from_utf8(bytes)?.trim().to_owned())
        }
        // verus-boundary d08636d44c5154c1e5624b2e7e61f9c22e471de106e45807e314ce0a78045809 Construct the empty previous-shards object in the absence of a base.
        fn blank() -> Self {
            json!({})
        }
        // verus-boundary 20153469cd57e6439ec45f255e58dd44242a119d3e0ce8add55e39e0aab32b4b Encode the initial report request in the existing serde_json field order.
        fn request(
            source: &str,
            mathlib: &str,
            revision: &str,
            index: &Self,
            capacity: u64,
            workers: u64,
            targets: &Rows,
            previous: &Self,
        ) -> Self {
            json!({"source":source,"kind":"report","mathlib":mathlib,"mathlib_version":revision,
        "compiler_index":index,"capacity":capacity,"workers":workers,"targets":targets,"previous":previous})
        }
        // verus-boundary 5e578b5fa89d9914219f764bfb2ac1d2c162e393cbb917f15cd25a934dc9e862 Pass the unchanged request to the existing compiler-bound shard planner.
        fn bind(request: Self) -> Result<Self> {
            bind_report(request)
        }
        // verus-boundary d68b6667b394aadde73670a45e550d546ac65ddc628505e25b6fead52040c7d3 Encode exactly the ordered keys of the inherited receipt table.
        fn names(rows: &Rows) -> Self {
            json!(rows.keys().collect::<Vec<_>>())
        }
        // verus-boundary 4160a22680222288e6000d599e12be5f391d1535c862e1f00952fede8f91ded5 Fingerprint the original schema tuple, mathlib and ordered inputs using the staged codec.
        fn digest(mathlib: &str, inputs: &Vec<Self>) -> Result<String> {
            fingerprint(&json!([
                ["lean-module-shards-v1", "report"],
                mathlib,
                inputs
            ]))
        }
        // verus-boundary 2bca7b054ceafc5336ef30b2c1f53c5aa0316bf376b757b80f9684a68d678051 Serialize the new layout with its original metadata, capacity, partials and membership.
        fn encode_layout(
            version: &str,
            mathlib_version: &str,
            base: &Self,
            capacity: &Self,
            saved: &Rows,
            groups: &Rows,
            hash: &str,
        ) -> Self {
            json!({"version":version,"kind":"report","mathlib_version":mathlib_version,"base_version":base,
        "capacity":capacity,"partials":saved,"groups":groups,"fingerprint":hash})
        }
        // verus-boundary 3b03164364ce7de3972803222858dc80a103a56c8aa9123c242b2904a8e3d73c Construct the serde_json null sentinel.
        fn no_layout() -> Self {
            Value::Null
        }
        // verus-boundary 07a597c30c901a73ce5d9bf27f166353c6a48aaf16ea25a8a5bab1ad1d2345c9 Serialize the plan and layout using the existing report schema, field order and source-only flag.
        fn encode_plan(
            b: &Basis<'_, Self>,
            mathlib_version: &str,
            capacity: &Self,
            targets: &Rows,
            allocation: &Self,
            inherited: &Rows,
            layout: Self,
        ) -> Self {
            let plan = json!({"schema":"lean-module-shards-v1","source":b.source,"version":b.version,"kind":"report","mathlib":b.mathlib,
        "mathlib_version":mathlib_version,"base_version":b.base["version"],"compiler_version":allocation["compiler_version"],
        "source_only":true,"capacity":capacity,"targets":targets,"shards":allocation["shards"],
        "inherited":inherited,"lanes":allocation["lanes"]});
            json!({"plan":plan,"layout":layout})
        }
        // verus-boundary d6ad89bda2e5466a6fb16dc8fec5a2b961c5eca3bf45d46cfa9aa444060b1ac1 Encode the supplied shard name as a JSON string.
        fn encode_name(s: &str) -> Self {
            json!(s)
        }
        // verus-boundary 2600dafcc6a4edb326aa1d5aa4acdc10cd1b0fd5035c92c13d3ec5c2298956ce Borrow a mutable value at the exact target key without creating a missing target.
        fn target<'a>(rows: &'a mut Rows, name: &str) -> Option<&'a mut Self> {
            rows.get_mut(name)
        }
        // verus-boundary 211b64b90135a84bd6ec568cef687aec0224e46e9e3d16ae022c3eea75797c4e Decode the returned JSON table with serde_json, retaining its conversion diagnostic.
        fn decode(value: Self) -> Result<Rows> {
            serde_json::from_value(value).map_err(Into::into)
        }
        // verus-boundary bcb5516c767040f30dab1681ee7eb203f1f6d97eddd87fbd00ebe2c06165a4f5 Serialize the recovery request with the original schema, field names and order.
        fn recovery(
            version: &str,
            source: &str,
            mathlib: &str,
            missing: &Rows,
            base: &Self,
            source_only: bool,
        ) -> Self {
            json!({"schema":"lean-module-shards-v1","version":version,"kind":"report",
        "source":source,"mathlib":mathlib,"shards":missing,"base_version":base,"source_only":source_only})
        }
        // verus-boundary eb2daad09f6607151fbea5f7c23853816d26bbb58cbadbf5bbb98d1a11dac13a Borrow the native JSON map iterator in serialization order.
        fn shards(fields: &Self::Fields) -> Shards<'_> {
            fields.iter()
        }
        // verus-boundary 58c076a420bc89fd701077e8be3aae4ef84660021236a1ccb35abc3555db7838 Advance the borrowed JSON map iterator by one entry.
        fn step<'a>(it: &mut Shards<'a>) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
        // verus-boundary 165851453a07778287451e069d731af0af388ecfcbf57e8926151643f24fcb0f Construct an empty ordered report table.
        fn empty() -> Rows {
            Rows::new()
        }
        // verus-boundary 5911c9cc66f790f756528eb76a8d19ccd37a2607869d19fd9a2bb7c1252fc9e5 Copy one exact name and JSON value into the native ordered map.
        fn insert(rows: &mut Rows, name: &String, row: &Self) {
            rows.insert(name.clone(), row.clone());
        }
        // verus-boundary 95b194a3b6afc08a774529aed1db90d3075830321d9a22bd1a25fe9b12b0dcc8 Query the native map length without visiting its entries.
        fn is_empty_table(rows: &Rows) -> bool {
            rows.is_empty()
        }
        // verus-boundary 08e2514ac5e7d6e91dc5a7679c871c0e229c001fecdcb2ce2fee7d7291c2660d Forward the checkpoint, original request and release tag to the publication layout validator.
        fn validate_layout(&self, request: &Self, version: &str) -> Result<()> {
            validate_layout(self, request, version)
        }
        // verus-boundary a22d9dc38a04b1e1ac88dfb4995ef141fd0da9efa3f8e51fff02c678ef1e94ff Write one field of the native JSON object built by the report planner.
        fn set_field(&mut self, key: &str, v: Self) {
            self[key] = v;
        }
        // verus-boundary a9e29afb1f886813f62c86d380361c4a3425332ba2ba39c9463077c0dbfa8cd1 Preserve the complete serde_json value when a request or receipt is copied.
        fn copy_json(&self) -> Self {
            self.clone()
        }
        // verus-boundary ce70ca97b46eb639dbd33a22b57f42b9da99b1e64733597348be4c035dbb5d62 Borrow the serde_json array in its existing order.
        fn list(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary bd780d1fb61b3311f1c901ee6e57fb1172d44d0f99be1cc148ded40abc88f47a Encode one ordered target and key pair with the existing JSON codec.
        fn key_pair(key: &str, v: &Self) -> Self {
            json!([key, v])
        }
        // verus-boundary 5e4802750bc516ab46273c488971d5e3b9d6113eba9f40b717bcd7b03c3cc9da Iterate the existing target table in BTreeMap key order.
        fn iter(rows: &Self::Rows) -> Targets<'_> {
            rows.iter()
        }
        // verus-boundary 16cef9369aecf0add3f2dfb9593373c1ed2b08ab75ee49e0424168933496beeb Borrow the next key and value from the ordered map iterator.
        fn next<'a>(it: &mut Targets<'a>) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
        type Fault = Box<dyn Error>;
        type Fields = serde_json::Map<String, Value>;
        // verus-boundary e958b22ea01057db0313cf03903b904eebb7388c2527119c9a6c3f6591ad63e5 Box the supplied static diagnostic without changing its text.
        fn failure(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary 2cde7f96217bc0be5a84ff3ed9f5dd03d07e343441e0e02ff534c772dc939b65 Forward the base and kind to the existing publication validator.
        fn validate(&self, kind: &str) -> Result<()> {
            validate_base(self, kind)
        }
        // verus-boundary 67ad2b85c2eb490ae8eaa9d7683d93fa7b9ac062a84c5a135ec208e6112f4712 Borrow the native JSON object without reordering its entries.
        fn fields(&self) -> Option<&Self::Fields> {
            self.as_object()
        }
        // verus-boundary e188aec0f8e88bc5ad52c759d8325ab2e1f9a52f01c5767427194ecdad671d26 Compare the two ordered key iterators with Iterator::eq.
        fn same_keys(prior: &Self::Fields, targets: &Rows) -> bool {
            prior.keys().eq(targets.keys())
        }
        // verus-boundary 1c34cbcd6aa90b1f746a4548b9411c79e73868c49aee181198f9ff77013f567d Read the JSON null discriminant without treating empty maps as null.
        fn is_json_null(&self) -> bool {
            self.is_null()
        }
        // verus-boundary ae965d2795c4a776541b8b60926d3d0471bff8eaa3588253055dabf60687764c Format the exact release tag around the supplied source string.
        fn version(source: &str) -> String {
            format!("lean-modules-{source}-report")
        }
        type Rows = Rows;
        // verus-boundary 227e80fa2145bdc1f54d85751188ca713fd0a566abdb2e888920d8a5e2e470fe Preserve the difference between a missing JSON field and an explicit null.
        fn get_field(&self, key: &str) -> Option<&Self> {
            self.get(key)
        }
        // verus-boundary b8b9ef36ef01af937018873cdf15bbe7dfc1789968db8e592b8946fe1834412f Compare complete native JSON values, including receipt metadata.
        fn same(&self, other: &Self) -> bool {
            self == other
        }
        // verus-boundary 98d30b25312e02004f0585d4a2737028354e41a06335e6983d3caa1ae7701c37 Borrow the exact entry in the ordered observation table.
        fn find<'a>(rows: &'a Rows, key: &str) -> Option<&'a Self> {
            rows.get(key)
        }
        // verus-boundary efdad667ccdb5d378a813072a51c2f543c9526eac6edba74eabeb1d90b858fb2 Forward the requested mode and both JSON values to staged_compiler's plan comparison.
        fn matches(&self, shard: &Self, report: bool) -> bool {
            matches_plan(self, shard, report)
        }
        // verus-boundary ddeaaca825af0808c9423c5babaddca24d10a6b0f82bee1f2122e709cbee9dcb Index the native JSON value, retaining serde_json's null sentinel for absent fields.
        fn field(&self, key: &str) -> &Self {
            &self[key]
        }
        // verus-boundary 1f5b57213b2f67e600a05d87a866be48001338d1fa65887283ab8ac22de3f865 Borrow the native JSON string without coercing other variants.
        fn text(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary b8cbc06b3991f584466556d63d98ee588a2607fe04c254d77584c3ecea7dbd50 Read only an unsigned integer through serde_json.
        fn number(&self) -> Option<u64> {
            self.as_u64()
        }
    }

    struct Native;
    impl Observations<Value> for Native {
        // verus-boundary 2918d4f8896268b43797424eb1f07ced36f2c15850321f061e7ab20b79c34a31 Forward the candidate rows and the report flag to the release confirmation operation.
        fn confirm(&mut self, rows: &Rows, report: bool) -> Result<Rows> {
            crate::module_promotion::runtime::confirmed_rows(rows, report)
        }
        // verus-boundary 78fc5591241b7ffbeff3fa27ee1f57d2bb3a43bb71e48021f133e29d4818b717 Forward the exact recovery document to the existing release reader.
        fn recover(&mut self, request: &Value) -> Result<Value> {
            crate::module_promotion::runtime::recover_rows(request)
        }
    }
    type Checkout = super::Checkout<Rows>;
    impl Head<Value> for Native {
        // verus-boundary f259d5991f15899d036afb5f2796f0aca7cdbfec72ab1156cccd7517513dde2f Execute the supplied program and three arguments with Command::output and return its original status and stdout.
        fn run_head(
            &mut self,
            exe: &str,
            verb: &str,
            flag: &str,
            refname: &str,
        ) -> Result<(bool, Vec<u8>)> {
            let head = std::process::Command::new(exe)
                .args([verb, flag, refname])
                .output()?;
            Ok((head.status.success(), head.stdout))
        }
    }
    impl Projection<Value> for Native {
        // verus-boundary 4352ac73c156c14b78f89a1621bd29dac7acbd8e95dbe58828ba6097575724e0 Forward the encoded target envelope to the existing checkout report reader.
        fn project(&mut self, data: &Vec<u8>) -> Result<Value> {
            crate::compiler_keys::runtime::checkout_reports(data)
        }
    }
    impl Releases<Value> for Native {
        // verus-boundary 079c270d0b4b11b4acf48234b13b03b92fffcbf3d91ad2bd602d560bd1e321cb Encode the original kind and optional version as native OS arguments for baseline.
        fn read(&mut self, kind: &str, version: Option<String>) -> Result<Option<Vec<u8>>> {
            let mut args = vec![kind.into()];
            args.extend(version.into_iter().map(std::ffi::OsString::from));
            crate::module_promotion::runtime::baseline(&args)
        }
    }
    impl CheckoutIo<Value> for Native {
        // verus-boundary 5dbe987ef4ed732efad59601071e6fd66fdd500b6b9a179b6f10a580ec72f82a Forward the publication input document to the existing baseline and layout reader.
        fn restore_base(&mut self, request: Value) -> Result<Value> {
            crate::module_promotion::runtime::publication_inputs(request)
        }
    }

    // verus-boundary b3d407dc340ca675303b6eb630c5bbae8cc2072efcb6a8a3dc8b4b08cf716f63 Pass the original checkout file path through and convert the verified status to ExitCode.
    pub fn observe(path: &OsStr) -> ExitCode {
        ExitCode::from(super::observe::<Value, _, _>(&mut Native, path))
    }

    impl Publisher<Value> for Native {
        // verus-boundary 4ab444cd527dc0a91689d7378fb312f754a1e0f26e2779aa9f8e37fe29d46933 Send the observed plan and layout to the existing report layout publisher.
        fn publish_layout(&mut self, plan: &Value, layout: &Value) -> Result<()> {
            crate::module_promotion::runtime::publish_report_layout(plan, layout)
        }
        // verus-boundary 918efb9c9146e61c158297d233d2a60934d69c843b6ce5f88bbd694a68e0c4bf Delegate compact ASCII JSON encoding to the existing wire encoder.
        fn wire(&mut self, plan: &Value) -> Result<String> {
            crate::staged_compiler::runtime::wire_json(plan)
        }
    }
    // verus-boundary 0cc3f82b59a00496350ab5ce64945fe1f9642a478d9d164d6056e5db1953f85f Forward the original path and convert the verified publication status.
    pub fn publish(path: &OsStr) -> ExitCode {
        ExitCode::from(super::publish::<Value, _, _>(&mut Native, path))
    }

    impl Runner<Value> for Native {
        type Path = std::path::PathBuf;
        // verus-boundary da79a454f948d0faacec9204c610a5673dcd0209e326980cc88c8cd0cf1c6c5a Use the existing report capacity reader without changing units or fallback.
        fn capacity(&mut self) -> Result<u64> {
            crate::module_publication::runtime::report_capacity()
        }
        // verus-boundary c9b7db6abec14d5076930d1abb7fa066706d71d227be39db4643c470f9c9c6c6 Delegate publisher and checkout identification to the original report source reader.
        fn source(&mut self) -> Result<String> {
            crate::module_promotion::runtime::report_source()
        }
        // verus-boundary 1e62327beb796f080a547940326fecfceb85e3022d1a90881f8e8f7ebae5f7e0 Read the named OS variable without Unicode conversion.
        fn path(&mut self, key: &str) -> Option<Self::Path> {
            std::env::var_os(key).map(Self::Path::from)
        }
        // verus-boundary e5395d90c0f57bf105cb891a59788dfc856cace8d2bf7d8c2be587dfe54b1f85 Use the platform definition of an absolute path.
        fn is_absolute(path: &Self::Path) -> bool {
            path.is_absolute()
        }
        // verus-boundary 41e02ad1e76031f7fba2b9b63740783ce02374234dca732e028fd5b6d5d6f74f Preserve native is_dir metadata and failure semantics.
        fn is_dir(&mut self, path: &Self::Path) -> bool {
            path.is_dir()
        }
        // verus-boundary 32d7c7a0915a87c618d4eadd026d1282b11715b929c7272459c4dec2f8134d3f Delegate to the existing mathlib manifest reader.
        fn mathlib(&mut self) -> Result<Option<(String, String)>> {
            crate::module_page::runtime::mathlib()
        }
        // verus-boundary 83424dc2d85ed703df6a05f6b2763088661a480c4ea58772cdaf92b691910c5f Extract the checkout document from the original target reader.
        fn targets(&mut self) -> Result<Value> {
            Ok(crate::compiler_keys::runtime::checkout_targets()?.0)
        }
    }
    impl Storage<Value> for Native {
        type File = fs::File;
        // verus-boundary 6c8d684e8ee0769930935f02735aafb19123e8cb2685cd20593036a0e5e7ffc4 Construct the existing process-specific partial name in the selected directory.
        fn partial(dir: &Self::Path) -> Self::Path {
            dir.join(format!("module-plan.{}.partial", std::process::id()))
        }
        // verus-boundary 6f0c12e7bc135128d7f6ce85d1b603924865f0b656959b266fcd3da8d4af6482 Open a new file exclusively without replacing another writer's partial.
        fn create(&mut self, path: &Self::Path) -> Result<Self::File> {
            Ok(fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(path)?)
        }
        // verus-boundary 8877c40b744cf19386b243a8690a72c6ea532ecb209ec3dee4fa33045bf3aca8 Write the supplied wire document and one newline, returning the same open file.
        fn write_line(&mut self, mut file: Self::File, data: &str) -> Result<Self::File> {
            use std::io::Write;
            writeln!(file, "{data}")?;
            Ok(file)
        }
        // verus-boundary 4f0139c2e919aebc18c238124eaac338064e9ebedd157a89545f74e6e3695f3e Synchronize the native handle and release it on return, including on error.
        fn sync_close(&mut self, file: Self::File) -> Result<()> {
            file.sync_all().map_err(Into::into)
        }
        // verus-boundary d95dcb13524e355f43d67087b235ff56c0e8a778ce688132355519e3f6f70c51 Use the existing checkout verifier with the originally captured source.
        fn verify(&mut self, source: &str) -> Result<()> {
            crate::module_promotion::runtime::verify_checkout(source)
        }
        // verus-boundary cb0d7ded3db00c8054fb2d6cf4abdcee49aa0017b6a3edc2964bca8818908241 Rename the partial in place to the supplied final file name.
        fn rename(&mut self, path: &Self::Path, dir: &Self::Path, name: &str) -> Result<()> {
            fs::rename(path, dir.join(name)).map_err(Into::into)
        }
        // verus-boundary f4e1495695f625489349fcf0f7b85ebf40af6a1c6eb277f4a70386af6c0e74c6 Attempt removal of this partial, retaining the earlier failure.
        fn cleanup(&mut self, path: &Self::Path) {
            let _ = fs::remove_file(path);
        }
    }
    // verus-boundary 9e27b3cacb608078d2257428d30aacbf70c343f4f415fe9c38bab7a859bf7976 Format the original two workflow output lines and preserve write errors.
    fn write_matrix(mut file: impl std::io::Write, matrix: &Vec<usize>, work: bool) -> Result<()> {
        writeln!(file, "matrix={{\"lane\": {matrix:?}}}\nhas_work={work}")?;
        Ok(())
    }
    impl Actions<Value> for Native {
        type Output = fs::File;
        // verus-boundary 52fb2427191ec26981c44dd509aa282ef85e3739862a47adbbe8200c54eb6865 Test native path emptiness without normalization or Unicode conversion.
        fn is_empty_path(path: &Self::Path) -> bool {
            path.as_os_str().is_empty()
        }
        // verus-boundary 7a5ed0013e749f7ccdb2329d48c44d774b58f1b9d1f8e0c65c6cdc68d3e413c9 Open the original OS path with create and append semantics.
        fn open_output(&mut self, path: Self::Path) -> Result<Self::Output> {
            Ok(fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)?)
        }
        // verus-boundary ef51711acaa5cc7ffca0615c08581587d1cba1e33e92be441d301c51877044cc Forward the verified indices and work flag to the workflow output writer.
        fn append(&mut self, file: Self::Output, indices: &Vec<usize>, work: bool) -> Result<()> {
            write_matrix(file, indices, work)
        }
    }
    // verus-boundary db3ca6d6a76c6cafa2a1e284bc262935e4f5927bcb873e0ac407eec9d6e498b5 Convert the verified checkout job status to the platform ExitCode.
    pub fn job() -> ExitCode {
        ExitCode::from(super::job::<Value, _>(&mut Native))
    }

    impl PlanFile<Value, &OsStr> for Native {
        // verus-boundary 4903e917792567320ab708bc025665826323cc1f01b43f9353116780ba0a7d82 Read the exact supplied OS path using fs::read and retain its native error.
        fn load(&mut self, path: &OsStr) -> Result<Vec<u8>> {
            Ok(fs::read(path)?)
        }
    }
    // verus-boundary 10927104b796b196d8249a827d0e5ba880da62d9d38d1524ff058144d9471f75 Forward the explicit CLI input path and convert the verified status to ExitCode.
    pub fn run(path: &OsStr) -> ExitCode {
        ExitCode::from(super::run::<Value, _, _>(&mut Native, path))
    }

    impl<T: std::fmt::Display> Console<Value, T> for Native {
        // verus-boundary 5e26363dddcdb1ffecf894faed6676bcc841032c1750808d41b3eb8c857c346e Print the supplied native Display value on stdout with the original newline.
        fn print(&mut self, value: &T) {
            println!("{value}");
        }
        // verus-boundary e34e00b0d2476f08752e34c1c99b70f94c56bc862c5ebdeed953a5c0cdb3e530 Print the supplied diagnostic prefix and unchanged native error on stderr.
        fn diagnostic(&mut self, prefix: &str, e: &Box<dyn Error>) {
            eprintln!("{prefix}: {e}");
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        fn receipt() -> (Value, Value) {
            let shard = json!({"members":["A","B"],"fingerprint":"F","key":"report-key"});
            let mut row = shard.clone();
            row["version"] = json!("");
            row["bytes"] = json!(1);
            row["sha256"] = json!("b1".repeat(32));
            (row, shard)
        }
        #[test]
        fn eligibility_requires_report_identity_and_either_source_of_evidence() {
            let (mut row, mut shard) = receipt();
            for (confirmed, partial) in [(false, false), (true, false), (false, true), (true, true)]
            {
                assert_eq!(
                    eligible(&row, &shard, confirmed, partial),
                    confirmed || partial
                );
            }
            row["assembly"] = json!("old");
            assert!(eligible(&row, &shard, true, false));
            shard["assembly"] = json!("new");
            assert!(!eligible(&row, &shard, true, true));
            shard["assembly"] = json!("old");
            for (key, bad) in [
                ("members", json!(["B", "A"])),
                ("fingerprint", json!("G")),
                ("key", json!("other")),
            ] {
                let mut changed = row.clone();
                changed[key] = bad;
                assert!(!eligible(&changed, &shard, false, true), "{key}");
            }
            shard["key"] = Value::Null;
            row["key"] = Value::Null;
            assert!(!eligible(&row, &shard, true, true));
        }
        #[test]
        fn eligibility_checks_version_type_positive_integer_bytes_and_lowercase_digest() {
            let (row, shard) = receipt();
            for (field, values) in [
                ("version", vec![Value::Null, json!(0)]),
                (
                    "bytes",
                    vec![Value::Null, json!(0), json!(-1), json!(1.0), json!("1")],
                ),
                (
                    "sha256",
                    vec![
                        Value::Null,
                        json!(1),
                        json!("a".repeat(63)),
                        json!("b".repeat(65)),
                        json!("A".repeat(64)),
                        json!("g".repeat(64)),
                    ],
                ),
            ] {
                for value in values {
                    let mut bad = row.clone();
                    bad[field] = value;
                    assert!(!eligible(&bad, &shard, true, false), "{bad}");
                }
            }
            let mut largest = row;
            largest["bytes"] = json!(u64::MAX);
            assert!(eligible(&largest, &shard, false, true));
        }
        #[test]
        fn checkpoint_rows_override_previous_only_on_resume_and_even_when_null() {
            let previous = json!({"A":"base","B":"fallback","C":"prior"});
            let checkpoint = json!({"partials":{"A":"saved","C":null}});
            assert_eq!(original(false, &checkpoint, &previous, "A"), "base");
            assert_eq!(original(true, &checkpoint, &previous, "A"), "saved");
            assert_eq!(original(true, &checkpoint, &previous, "B"), "fallback");
            assert!(original(true, &checkpoint, &previous, "C").is_null());
            assert!(original(true, &checkpoint, &previous, "D").is_null());
        }
        #[test]
        fn selection_requires_the_exact_confirmed_row_before_falling_back_to_eligible_partials() {
            let (row, shard) = receipt();
            let mut replacement = row.clone();
            replacement["bytes"] = json!(2);
            let confirmed = Rows::from([("A".to_owned(), row.clone())]);
            let mut partials = Rows::from([("A".to_owned(), replacement.clone())]);
            assert_eq!(choose(&shard, &row, &confirmed, &partials, "A"), Some(&row));
            assert_eq!(
                choose(&shard, &replacement, &confirmed, &partials, "A"),
                Some(&replacement)
            );
            assert_eq!(
                choose(&shard, &Value::Null, &Rows::new(), &partials, "A"),
                Some(&replacement)
            );
            partials.get_mut("A").unwrap()["bytes"] = json!(0);
            assert!(choose(&shard, &replacement, &confirmed, &partials, "A").is_none());
            assert!(choose(&shard, &row, &confirmed, &partials, "absent").is_none());
        }
        fn report_base(source: &str, targets: Value) -> Value {
            json!({"schema":"lean-module-shards-v1","version":format!("lean-modules-{source}-report"),
    "kind":"report","source":source,"targets":targets,"shards":{}})
        }
        #[test]
        fn limits_and_source_precede_base_validation_and_accept_the_full_worker_range() {
            let source = "a".repeat(40);
            let rows = Rows::new();
            let mut invalid = report_base(&source, json!({}));
            invalid["shards"] = Value::Null;
            for (workers, cap, s) in [
                (0, 1, source.clone()),
                (257, 1, source.clone()),
                (1, 0, source.clone()),
                (1, 1, "A".repeat(40)),
                (1, 1, "a".repeat(39)),
            ] {
                assert_eq!(
                    begin(workers, cap, &s, &invalid, &rows, &Value::Null)
                        .unwrap_err()
                        .to_string(),
                    "invalid report source or planning limits"
                );
            }
            for n in [1, 256] {
                assert_eq!(
                    begin(n, u64::MAX, &source, &invalid, &rows, &Value::Null)
                        .unwrap_err()
                        .to_string(),
                    "invalid publication base"
                );
                assert_eq!(
                    begin(n, 1, &source, &Value::Null, &rows, &Value::Null).unwrap(),
                    (format!("lean-modules-{source}-report"), false, false)
                );
            }
        }
        #[test]
        fn finished_requires_same_source_and_exact_target_names_and_overrides_checkpoint() {
            let source = "a".repeat(40);
            let rows = Rows::from([("A".to_owned(), json!(1)), ("Z".to_owned(), json!(2))]);
            let checkpoint = json!({});
            let tag = format!("lean-modules-{source}-report");
            let base = report_base(&source, json!({"A":0,"Z":0}));
            assert_eq!(
                begin(2, 1, &source, &base, &rows, &checkpoint).unwrap(),
                (tag.clone(), true, false)
            );
            for other in [
                report_base(&source, json!({"A":0})),
                report_base(&source, json!({"A":0,"Y":2})),
                report_base(&source, json!({"A":0,"Z":0,"a":1})),
                report_base(&"b".repeat(40), json!({"A":0,"Z":0})),
            ] {
                assert_eq!(
                    begin(2, 1, &source, &other, &rows, &checkpoint).unwrap(),
                    (tag.clone(), false, true)
                );
            }
        }
        #[test]
        fn fingerprint_inputs_follow_target_key_order_without_sorting_the_values() {
            let rows = Rows::from([
                ("Z".into(), json!({"key":"A","report_inputs":[]})),
                ("A".into(), json!({"key":"Z","report_inputs":[1]})),
                ("a".into(), json!({"key":"","report_inputs":[]})),
            ]);
            assert_eq!(
                report_keys::<Value>(&rows).unwrap(),
                [json!(["A", "Z"]), json!(["Z", "A"]), json!(["a", ""])]
            );
            assert!(report_keys::<Value>(&Rows::new()).unwrap().is_empty());
        }
        #[test]
        fn every_target_requires_both_an_input_array_and_a_string_key() {
            for bad in [
                json!({"key":"x"}),
                json!({"key":"x","report_inputs":null}),
                json!({"key":0,"report_inputs":[]}),
                json!({"report_inputs":[]}),
            ] {
                let rows = Rows::from([
                    ("A".into(), json!({"key":"a","report_inputs":[]})),
                    ("B".into(), bad),
                ]);
                assert_eq!(
                    report_keys::<Value>(&rows).unwrap_err().to_string(),
                    "report keys are required for every target"
                );
            }
        }
        fn saved_layout() -> (Value, Value) {
            let request = json!({"kind":"report","targets":{"One":{"key":"k"}},"mathlib":"m","mathlib_version":"v1","capacity":8,"workers":5});
            let digest = fingerprint(&json!([
                ["lean-module-shards-v1", "report"],
                "m",
                [["One", "k"]]
            ]))
            .unwrap();
            let checkpoint = json!({"version":"tag","kind":"report","mathlib_version":"v1","capacity":3,"groups":{"A":["One"]},"partials":{},"base_version":null,"fingerprint":digest});
            (request, checkpoint)
        }
        #[test]
        fn resume_requires_an_explicit_original_base_and_restores_only_groups_and_capacity() {
            let (request, mut checkpoint) = saved_layout();
            let mut expected = request.clone();
            expected["groups"] = json!({"A":["One"]});
            expected["capacity"] = json!(3);
            assert_eq!(
                restore(true, request.clone(), &checkpoint, &Value::Null, "tag").unwrap(),
                expected
            );
            let base = json!({"version":"v0"});
            assert_eq!(
                restore(true, request.clone(), &checkpoint, &base, "tag")
                    .unwrap_err()
                    .to_string(),
                "original report base not restored"
            );
            checkpoint["base_version"] = json!("v0");
            assert_eq!(
                restore(true, request.clone(), &checkpoint, &base, "tag").unwrap(),
                expected
            );
            checkpoint.as_object_mut().unwrap().remove("base_version");
            assert_eq!(
                restore(true, request, &checkpoint, &Value::Null, "tag")
                    .unwrap_err()
                    .to_string(),
                "original report base not restored"
            );
        }
        #[test]
        fn layout_error_precedes_wrong_base_and_nonresume_ignores_both() {
            let (request, mut checkpoint) = saved_layout();
            checkpoint["base_version"] = json!("other");
            checkpoint["fingerprint"] = json!("invalid");
            assert_eq!(
                restore(true, request.clone(), &checkpoint, &Value::Null, "tag")
                    .unwrap_err()
                    .to_string(),
                "module publication layout differs from checkout"
            );
            assert_eq!(
                restore(false, request.clone(), &checkpoint, &Value::Null, "tag").unwrap(),
                request
            );
        }
        #[test]
        fn live_candidates_use_plan_identity_before_receipt_metadata_is_confirmed() {
            let (mut row, shard) = receipt();
            let planned = json!({"A":shard,"B":shard,"C":shard});
            let fields = planned.as_object().unwrap();
            let previous = json!({"A":row,"B":shard,"ignored":row});
            row["key"] = json!("wrong");
            let checkpoint = json!({"partials":{"A":row,"C":shard}});
            assert_eq!(
                candidates(fields, false, &checkpoint, &previous),
                Rows::from([
                    ("A".into(), previous["A"].clone()),
                    ("B".into(), shard.clone())
                ])
            );
            assert_eq!(
                candidates(fields, true, &checkpoint, &previous),
                Rows::from([("B".into(), shard.clone()), ("C".into(), shard)])
            );
        }
        #[test]
        fn live_missing_keeps_planned_shards_for_absent_or_ineligible_confirmations() {
            let (row, shard) = receipt();
            let planned = json!({"A":shard,"B":shard,"C":shard});
            let fields = planned.as_object().unwrap();
            let mut bad = row.clone();
            bad["bytes"] = json!(0);
            let confirmed = Rows::from([
                ("A".into(), row.clone()),
                ("C".into(), bad),
                ("other".into(), row),
            ]);
            assert_eq!(
                missing::<Value>(fields, &confirmed),
                Rows::from([("B".into(), shard.clone()), ("C".into(), shard)])
            );
        }
        #[derive(Default)]
        struct Reads {
            confirmed: Rows,
            fail: Option<&'static str>,
            reply: Value,
            calls: Vec<Value>,
        }
        impl Observations<Value> for Reads {
            fn confirm(&mut self, rows: &Rows, report: bool) -> Result<Rows> {
                self.calls.push(json!(["confirm", rows, report]));
                if self.fail == Some("confirm") {
                    return Err("confirmation failed".into());
                }
                Ok(self.confirmed.clone())
            }
            fn recover(&mut self, request: &Value) -> Result<Value> {
                self.calls.push(json!(["recover", request]));
                if self.fail == Some("recover") {
                    return Err("recovery failed".into());
                }
                Ok(self.reply.clone())
            }
        }
        fn basis<'a>(previous: &'a Value) -> Basis<'a, Value> {
            Basis {
                version: "tag",
                source: "src",
                mathlib: "m",
                base: &Value::Null,
                checkpoint: &Value::Null,
                previous,
                finished: false,
                resumed: false,
            }
        }
        #[test]
        fn live_recovery_uses_only_missing_shards_and_scans_history_only_for_new_layouts() {
            let (row, shard) = receipt();
            let previous = json!({"A":row});
            let allocation = json!({"shards":{"A":shard,"B":shard}});
            for (finished, resumed, only) in [
                (false, false, false),
                (true, false, true),
                (false, true, true),
            ] {
                let b = Basis {
                    finished,
                    resumed,
                    ..basis(&previous)
                };
                let mut reads = Reads {
                    confirmed: Rows::from([("A".into(), row.clone())]),
                    reply: json!({"B":row}),
                    ..Reads::default()
                };
                let (confirmed, partials) =
                    observe_rows(&mut reads, &b, true, &allocation, Default::default()).unwrap();
                assert_eq!(confirmed, reads.confirmed);
                assert_eq!(partials, Rows::from([("B".into(), row.clone())]));
                assert_eq!(
                    reads.calls,
                    [
                        json!(["confirm",{"A":row},true]),
                        json!(["recover",{
            "schema":"lean-module-shards-v1","version":"tag","kind":"report","source":"src","mathlib":"m",
            "shards":{"B":shard},"base_version":null,"source_only":only}])
                    ]
                );
            }
        }
        #[test]
        fn explicit_observations_skip_reads_and_complete_confirmation_keeps_the_supplied_partials()
        {
            let (row, shard) = receipt();
            let previous = json!({"A":row});
            let b = basis(&previous);
            let initial = (Rows::new(), Rows::from([("B".into(), shard.clone())]));
            let mut reads = Reads {
                confirmed: Rows::from([("A".into(), row)]),
                ..Reads::default()
            };
            assert_eq!(
                observe_rows(&mut reads, &b, false, &Value::Null, initial.clone()).unwrap(),
                initial
            );
            assert!(reads.calls.is_empty());
            let result = observe_rows(
                &mut reads,
                &b,
                true,
                &json!({"shards":{"A":shard}}),
                initial.clone(),
            )
            .unwrap();
            assert_eq!(result, (reads.confirmed, initial.1));
            assert_eq!(reads.calls, [json!(["confirm", previous, true])]);
        }
        #[test]
        fn live_observation_stops_at_shape_confirmation_recovery_or_decode_error() {
            let (_, shard) = receipt();
            let b = basis(&Value::Null);
            let allocation = json!({"shards":{"A":shard}});
            let mut reads = Reads::default();
            assert_eq!(
                observe_rows(&mut reads, &b, true, &Value::Null, Default::default())
                    .unwrap_err()
                    .to_string(),
                "missing planned shards"
            );
            assert!(reads.calls.is_empty());
            for (fail, expected, n) in [
                (Some("confirm"), "confirmation failed", 1),
                (Some("recover"), "recovery failed", 2),
                (None, "invalid type: null", 2),
            ] {
                let mut reads = Reads {
                    fail,
                    ..Reads::default()
                };
                let err = observe_rows(&mut reads, &b, true, &allocation, Default::default())
                    .unwrap_err();
                assert!(err.to_string().starts_with(expected), "{err}");
                assert_eq!(reads.calls.len(), n);
            }
        }
        #[test]
        fn member_assignment_changes_only_the_named_targets_and_replaces_prior_shards() {
            let mut targets = Rows::from([
                ("A".into(), json!({"key":"a","shard":"old"})),
                ("B".into(), json!({})),
                ("C".into(), json!({})),
            ]);
            assign(&mut targets, &json!(["B", "A", "B"]), "new").unwrap();
            assert_eq!(targets["A"], json!({"key":"a","shard":"new"}));
            assert_eq!(targets["B"], json!({"shard":"new"}));
            assert_eq!(targets["C"], json!({}));
        }
        #[test]
        fn members_stop_at_first_shape_type_or_lookup_error_after_the_assigned_prefix() {
            for (members, error) in [
                (Value::Null, "missing members"),
                (json!(["A", 0, "absent"]), "invalid member"),
                (json!(["A", "absent", 0]), "unknown member"),
            ] {
                let mut targets = Rows::from([("A".into(), json!({}))]);
                assert_eq!(
                    assign(&mut targets, &members, "X").unwrap_err().to_string(),
                    error
                );
                assert_eq!(
                    targets["A"],
                    if members.is_null() {
                        json!({})
                    } else {
                        json!({"shard":"X"})
                    }
                );
            }
        }
        #[test]
        fn distribution_saves_only_inherited_rows_different_from_the_original_base() {
            let (row, shard) = receipt();
            let mut changed = row.clone();
            changed["bytes"] = json!(9);
            let previous = json!({"X":row});
            let checkpoint = json!({"partials":{"X":changed}});
            let targets = Rows::from([("A".into(), json!({})), ("B".into(), json!({}))]);
            let plan = json!({"shards":{"X":shard}});
            let confirmed = Rows::from([("X".into(), row.clone())]);
            let same = distribute(
                targets.clone(),
                &plan,
                &basis(&previous),
                &confirmed,
                &Rows::new(),
            )
            .unwrap();
            assert_eq!(same.inherited, confirmed);
            assert!(same.saved.is_empty());
            assert_eq!(same.groups["X"], json!(["A", "B"]));
            assert_eq!(same.targets["B"]["shard"], "X");
            let b = Basis {
                resumed: true,
                checkpoint: &checkpoint,
                ..basis(&previous)
            };
            let confirmed = Rows::from([("X".into(), changed)]);
            let resumed = distribute(targets, &plan, &b, &confirmed, &Rows::new()).unwrap();
            assert_eq!(resumed.inherited, confirmed);
            assert_eq!(resumed.saved, confirmed);
        }
        #[test]
        fn distribution_checks_shards_in_map_order_before_selecting_receipts() {
            let b = basis(&Value::Null);
            for (allocation, message) in [
                (json!({}), "missing planned shards"),
                (
                    json!({"shards":{"B":{},"A":{"members":["absent"]}}}),
                    "unknown member",
                ),
            ] {
                let result = distribute(Rows::new(), &allocation, &b, &Rows::new(), &Rows::new());
                assert_eq!(result.err().unwrap().to_string(), message);
            }
        }
        fn unbound() -> Bound<Rows> {
            Bound {
                targets: Rows::new(),
                groups: Rows::new(),
                inherited: Rows::new(),
                saved: Rows::new(),
            }
        }
        #[test]
        fn only_new_layouts_fingerprint_ordered_inputs_and_keep_the_original_wire_fields() {
            let previous = json!({});
            let b = basis(&previous);
            let req = json!({"capacity":12});
            let plan = json!({"shards":{},"lanes":[],"compiler_version":"compiler"});
            let inputs = vec![json!(["A", "key"])];
            let out = finish(&b, "v1", &inputs, req.clone(), plan.clone(), unbound()).unwrap();
            let hash = fingerprint(&json!([
                ["lean-module-shards-v1", "report"],
                "m",
                [["A", "key"]]
            ]))
            .unwrap();
            assert_eq!(
                out,
                json!({"plan":{"schema":"lean-module-shards-v1","source":"src","version":"tag","kind":"report",
        "mathlib":"m","mathlib_version":"v1","base_version":null,"compiler_version":"compiler","source_only":true,
        "capacity":12,"targets":{},"shards":{},"inherited":{},"lanes":[]},
        "layout":{"version":"tag","kind":"report","mathlib_version":"v1","base_version":null,
        "capacity":12,"partials":{},"groups":{},"fingerprint":hash}})
            );
            for (finished, resumed) in [(false, true), (true, false)] {
                let b = Basis {
                    finished,
                    resumed,
                    ..basis(&previous)
                };
                let out = finish(&b, "v1", &inputs, req.clone(), plan.clone(), unbound()).unwrap();
                assert!(out["layout"].is_null());
            }
        }
        #[test]
        fn inherited_keys_are_ordered_and_force_rebinding_before_layout_creation() {
            let mut rows = unbound();
            rows.inherited.insert("Z".into(), json!(1));
            rows.inherited.insert("A".into(), json!(2));
            assert_eq!(Value::names(&rows.inherited), json!(["A", "Z"]));
            let request = json!({"capacity":12});
            let mut rebound = request.clone();
            rebound["confirmed"] = json!(["A", "Z"]);
            let expected = bind_report(rebound).unwrap_err().to_string();
            let error = finish(
                &basis(&Value::Null),
                "v1",
                &vec![],
                request,
                Value::Null,
                rows,
            )
            .unwrap_err();
            assert_eq!(error.to_string(), expected);
        }
        fn proposal() -> Value {
            let source = "a".repeat(40);
            let version = format!("lean-modules-{source}");
            json!({"source":source,"capacity":1024,"workers":2,"mathlib":"m","mathlib_version":"v1",
        "targets":{"One":{"deps":[],"key":"r1","compiler_input":"c1","report_inputs":["One"]},
                   "Two":{"deps":[],"key":"r2","compiler_input":"c2","report_inputs":["Two"]}},
        "compiler_index":{"source":source,"version":version,"mathlib":"m","kind":"compiler","schema":"lean-module-shards-v1",
            "targets":{"One":{"key":"c1","shard":"A"},"Two":{"key":"c2","shard":"B"}},
            "shards":{"A":{"key":"ac","members":["One"]},"B":{"key":"bc","members":["Two"]}}}})
        }
        fn explicit(input: &Value) -> Result<Value> {
            let mut reads = Reads::default();
            let r = compose(
                &mut reads,
                serde_json::from_value::<Request>(input.clone())?,
                false,
            );
            assert!(reads.calls.is_empty());
            r
        }
        #[test]
        fn compose_rebinds_partial_work_resumes_saved_capacity_and_elides_finished_layout() {
            let mut input = proposal();
            let cold = explicit(&input).unwrap();
            assert_eq!(cold["plan"]["lanes"], json!([["A"], ["B"]]));
            let mut partial = cold["plan"]["shards"]["A"].clone();
            partial["bytes"] = json!(4000);
            partial["version"] = cold["plan"]["version"].clone();
            partial["sha256"] = json!("b".repeat(64));
            input["partials"] = json!({"A":partial});
            let mixed = explicit(&input).unwrap();
            assert_eq!(mixed["plan"]["lanes"], json!([["B"]]));
            assert_eq!(mixed["layout"]["partials"]["A"], partial);
            input["partials"] = json!({});
            input["checkpoint"] = mixed["layout"].clone();
            input["capacity"] = json!(2048);
            assert_eq!(
                explicit(&input).unwrap()["plan"]["lanes"],
                cold["plan"]["lanes"]
            );
            input["confirmed"] = json!({"A":partial});
            let resumed = explicit(&input).unwrap();
            assert_eq!(resumed["plan"], mixed["plan"]);
            assert!(resumed["layout"].is_null());
            input["base"] = cold["plan"].clone();
            input["checkpoint"] = json!({"invalid":true});
            let error = explicit(&input).unwrap_err();
            assert!(
                error.to_string().contains("missing field `bytes`"),
                "{error}"
            );
            for group in ["A", "B"] {
                input["base"]["shards"][group]["bytes"] = json!(8);
                input["base"]["shards"][group]["version"] = cold["plan"]["version"].clone();
                input["base"]["shards"][group]["sha256"] = json!("d".repeat(64));
            }
            let finished = explicit(&input).unwrap();
            assert!(finished["layout"].is_null());
            assert_eq!(finished["plan"]["capacity"], 2048);
        }
        #[test]
        fn compose_live_ignores_supplied_confirmations_and_calls_recovery_after_binding() {
            let mut input = proposal();
            input["confirmed"] = json!({"unused":{"bytes":1}});
            let mut reads = Reads {
                reply: json!({}),
                ..Reads::default()
            };
            let got = compose(
                &mut reads,
                serde_json::from_value::<Request>(input.clone()).unwrap(),
                true,
            )
            .unwrap();
            assert_eq!(got, explicit(&input).unwrap());
            assert_eq!(reads.calls.len(), 2);
            assert_eq!(reads.calls[0], json!(["confirm", {}, true]));
            assert_eq!(reads.calls[1][1]["shards"], got["plan"]["shards"]);
        }
        #[test]
        fn compose_keeps_deserialization_and_first_planning_error_ahead_of_live_reads() {
            let mut input = proposal();
            input["surprise"] = json!(0);
            assert!(
                serde_json::from_value::<Request>(input.clone())
                    .err()
                    .unwrap()
                    .to_string()
                    .contains("unknown field")
            );
            input.as_object_mut().unwrap().remove("surprise");
            input["targets"]["One"]["key"] = Value::Null;
            input["checkpoint"] = json!({});
            input["compiler_index"] = Value::Null;
            let mut reads = Reads::default();
            let req = serde_json::from_value::<Request>(input).unwrap();
            assert_eq!(
                compose(&mut reads, req, true).unwrap_err().to_string(),
                "report keys are required for every target"
            );
            assert!(reads.calls.is_empty());
        }
        #[derive(Default)]
        struct Git {
            output: Option<(bool, Vec<u8>)>,
            calls: Vec<Vec<String>>,
        }
        impl Head<Value> for Git {
            fn run_head(
                &mut self,
                exe: &str,
                verb: &str,
                flag: &str,
                refname: &str,
            ) -> Result<(bool, Vec<u8>)> {
                self.calls
                    .push([exe, verb, flag, refname].map(str::to_owned).to_vec());
                self.output.take().ok_or_else(|| "cannot start git".into())
            }
        }
        #[test]
        fn checkout_limits_precede_git_and_the_original_head_command_runs_once() {
            let mut git = Git::default();
            for (workers, capacity) in [(0, 1), (257, 1), (2, 0)] {
                assert_eq!(
                    read_head::<Value, _>(&mut git, workers, capacity)
                        .unwrap_err()
                        .to_string(),
                    "invalid report planning limits"
                );
            }
            assert!(git.calls.is_empty());
            assert_eq!(
                read_head::<Value, _>(&mut git, 1, 1)
                    .unwrap_err()
                    .to_string(),
                "cannot start git"
            );
            assert_eq!(git.calls, [["git", "rev-parse", "--verify", "HEAD"]]);
        }
        #[test]
        fn head_decodes_before_status_and_requires_success_and_a_trimmed_lowercase_commit() {
            let source = "a".repeat(40);
            let mut git = Git {
                output: Some((false, vec![255])),
                ..Git::default()
            };
            let err = read_head::<Value, _>(&mut git, 1, 1).unwrap_err();
            assert!(err.downcast_ref::<std::str::Utf8Error>().is_some());
            for (ok, data) in [
                (false, source.clone()),
                (true, "b".repeat(39)),
                (true, "A".repeat(40)),
            ] {
                git.output = Some((ok, data.into_bytes()));
                assert_eq!(
                    read_head::<Value, _>(&mut git, 1, 1)
                        .unwrap_err()
                        .to_string(),
                    "invalid checkout HEAD"
                );
            }
            git.output = Some((true, format!("\u{2003}{source}\r\n").into_bytes()));
            assert_eq!(read_head::<Value, _>(&mut git, 256, 1).unwrap(), source);
        }
        struct Reader {
            reply: Option<Value>,
            bytes: Vec<u8>,
        }
        impl Projection<Value> for Reader {
            fn project(&mut self, data: &Vec<u8>) -> Result<Value> {
                self.bytes = data.clone();
                self.reply.take().ok_or_else(|| "projection failed".into())
            }
        }
        #[test]
        fn projection_preserves_null_and_wrong_type_inputs_until_target_validation() {
            let rows = Rows::from([("A".into(), json!({"key":"a"}))]);
            let reply = json!({"targets":{"A":{},"B":{"report_inputs":null},"C":{"report_inputs":0},"D":{"report_inputs":[]}}});
            let mut reader = Reader {
                reply: Some(reply),
                bytes: vec![],
            };
            let projected = project_targets::<Value, _>(&mut reader, &rows).unwrap();
            assert_eq!(reader.bytes, br#"{"targets":{"A":{"key":"a"}}}"#);
            assert_eq!(
                projected.keys().map(String::as_str).collect::<Vec<_>>(),
                ["B", "C", "D"]
            );
            assert!(projected["B"]["report_inputs"].is_null());
            assert_eq!(
                report_keys::<Value>(&projected).unwrap_err().to_string(),
                "report keys are required for every target"
            );
        }
        #[test]
        fn projection_errors_and_shape_failures_do_not_produce_empty_successes() {
            let mut reader = Reader {
                reply: None,
                bytes: vec![],
            };
            assert_eq!(
                project_targets::<Value, _>(&mut reader, &Rows::new())
                    .unwrap_err()
                    .to_string(),
                "projection failed"
            );
            reader.reply = Some(json!({"targets":[]}));
            assert!(
                project_targets::<Value, _>(&mut reader, &Rows::new())
                    .unwrap_err()
                    .to_string()
                    .starts_with("invalid type: sequence")
            );
            reader.reply = Some(json!({"targets":{}}));
            assert!(
                project_targets::<Value, _>(&mut reader, &Rows::new())
                    .unwrap()
                    .is_empty()
            );
        }
        #[derive(Default)]
        struct ReleasesMock {
            compiler: Option<Vec<u8>>,
            report: Option<Vec<u8>>,
            calls: Vec<(String, Option<String>)>,
        }
        impl Releases<Value> for ReleasesMock {
            fn read(&mut self, kind: &str, version: Option<String>) -> Result<Option<Vec<u8>>> {
                self.calls.push((kind.to_owned(), version));
                match kind {
                    "compiler" => Ok(self.compiler.take()),
                    "report" => Ok(self.report.take()),
                    _ => panic!("wrong kind"),
                }
            }
        }
        #[test]
        fn baselines_require_the_current_compiler_first_and_only_demand_explicit_reports() {
            let mut r = ReleasesMock::default();
            assert_eq!(
                read_bases::<Value, _>(&mut r, "src", Some("tag".into()))
                    .unwrap_err()
                    .to_string(),
                "missing published compiler index for checkout"
            );
            assert_eq!(
                r.calls,
                [("compiler".into(), Some("lean-modules-src".into()))]
            );
            r.compiler = Some(vec![255]);
            assert_eq!(
                read_bases::<Value, _>(&mut r, "src", None).unwrap(),
                (vec![255], Value::Null)
            );
            assert_eq!(r.calls.last().unwrap(), &("report".into(), None));
            r.compiler = Some(vec![]);
            assert_eq!(
                read_bases::<Value, _>(&mut r, "src", Some("".into()))
                    .unwrap_err()
                    .to_string(),
                "missing requested report baseline"
            );
            assert_eq!(r.calls.last().unwrap(), &("report".into(), Some("".into())));
        }
        #[test]
        fn report_baseline_decodes_before_the_compiler_and_keeps_explicit_version_bytes() {
            let mut r = ReleasesMock {
                compiler: Some(vec![255]),
                report: Some(b"{".to_vec()),
                ..ReleasesMock::default()
            };
            let e = read_bases::<Value, _>(&mut r, "src", Some(" v ".into())).unwrap_err();
            assert!(e.to_string().contains("EOF while parsing an object"), "{e}");
            assert_eq!(
                r.calls.last().unwrap(),
                &("report".into(), Some(" v ".into()))
            );
            r.compiler = Some(vec![255]);
            r.report = Some(br#"{"v":2}"#.to_vec());
            assert_eq!(
                read_bases::<Value, _>(&mut r, "src", None).unwrap(),
                (vec![255], json!({"v":2}))
            );
        }
        struct Workspace {
            input: Value,
            file: Option<Vec<u8>>,
            events: Vec<String>,
            compiler: Vec<u8>,
            recovered: Option<Value>,
            publication: Value,
            fail: Option<&'static str>,
            temp: Option<String>,
            output_path: Option<String>,
            document: Value,
            manifest: Option<(String, String)>,
            published: Value,
            encoded: Value,
            data: String,
            lines: Vec<u8>,
        }
        impl Workspace {
            fn new() -> Self {
                let input = proposal();
                let compiler = serde_json::to_vec(&input["compiler_index"]).unwrap();
                Self {
                    input,
                    file: None,
                    compiler,
                    events: vec![],
                    recovered: Some(json!({"base":null,"layout":null})),
                    publication: Value::Null,
                    fail: None,
                    temp: Some("/tmp/job".into()),
                    output_path: None,
                    document: json!({"targets":{}}),
                    manifest: Some(("m".into(), "v1".into())),
                    published: Value::Null,
                    encoded: Value::Null,
                    data: String::new(),
                    lines: vec![],
                }
            }
            fn request(&self) -> Checkout {
                Checkout {
                    targets: Rows::new(),
                    base_version: None,
                    mathlib: "m".into(),
                    mathlib_version: "v1".into(),
                    workers: 2,
                    capacity: 1024,
                }
            }
        }
        impl Head<Value> for Workspace {
            fn run_head(
                &mut self,
                exe: &str,
                verb: &str,
                flag: &str,
                refname: &str,
            ) -> Result<(bool, Vec<u8>)> {
                self.events.push([exe, verb, flag, refname].join(" "));
                Ok((
                    true,
                    self.input["source"].as_str().unwrap().as_bytes().to_vec(),
                ))
            }
        }
        impl Projection<Value> for Workspace {
            fn project(&mut self, data: &Vec<u8>) -> Result<Value> {
                assert_eq!(data.as_slice(), br#"{"targets":{}}"#);
                self.events.push("project".into());
                Ok(json!({"targets":self.input["targets"]}))
            }
        }
        impl Releases<Value> for Workspace {
            fn read(&mut self, kind: &str, version: Option<String>) -> Result<Option<Vec<u8>>> {
                self.events.push(kind.into());
                if kind == "compiler" {
                    assert_eq!(version.unwrap(), self.input["compiler_index"]["version"]);
                    Ok(Some(self.compiler.clone()))
                } else {
                    assert_eq!(kind, "report");
                    assert!(version.is_none());
                    Ok(None)
                }
            }
        }
        impl CheckoutIo<Value> for Workspace {
            fn restore_base(&mut self, request: Value) -> Result<Value> {
                self.events.push("restore".into());
                self.publication = request;
                self.recovered.take().ok_or_else(|| "restore failed".into())
            }
        }
        impl Observations<Value> for Workspace {
            fn confirm(&mut self, rows: &Rows, report: bool) -> Result<Rows> {
                self.events.push("confirm".into());
                assert!(rows.is_empty() && report);
                Ok(Rows::new())
            }
            fn recover(&mut self, request: &Value) -> Result<Value> {
                self.events.push("recover".into());
                assert_eq!(request["kind"], "report");
                Ok(json!({}))
            }
        }
        #[test]
        fn observed_restores_the_publication_before_decoding_the_compiler() {
            let mut w = Workspace::new();
            w.compiler = vec![255];
            w.recovered = None;
            let request = w.request();
            assert_eq!(
                observed::<Value, _>(&mut w, request)
                    .unwrap_err()
                    .to_string(),
                "restore failed"
            );
            assert_eq!(
                w.events,
                [
                    "git rev-parse --verify HEAD",
                    "project",
                    "compiler",
                    "report",
                    "restore"
                ]
            );
            w.recovered = Some(json!({}));
            let request = w.request();
            let err = observed::<Value, _>(&mut w, request).unwrap_err();
            assert!(err.downcast_ref::<serde_json::Error>().is_some());
            assert_eq!(w.events.last().unwrap(), "restore");
        }
        #[test]
        fn observed_passes_projected_targets_and_restored_layout_into_live_composition() {
            let mut w = Workspace::new();
            let request = w.request();
            let observed_plan = observed::<Value, _>(&mut w, request).unwrap();
            assert_eq!(observed_plan, explicit(&w.input).unwrap());
            assert_eq!(
                w.events,
                [
                    "git rev-parse --verify HEAD",
                    "project",
                    "compiler",
                    "report",
                    "restore",
                    "confirm",
                    "recover"
                ]
            );
            assert_eq!(
                w.publication,
                json!({"kind":"report","source":w.input["source"],"mathlib":"m","mathlib_version":"v1",
        "capacity":1024,"targets":w.input["targets"],"base":null})
            );
            let mut layout = observed_plan["layout"].clone();
            layout["fingerprint"] = json!("bad");
            w.recovered = Some(json!({"base":null,"layout":layout}));
            let request = w.request();
            assert_eq!(
                observed::<Value, _>(&mut w, request)
                    .unwrap_err()
                    .to_string(),
                "module publication layout differs from checkout"
            );
        }
        impl<T: std::fmt::Display> Console<Value, T> for Workspace {
            fn print(&mut self, value: &T) {
                self.events.push(format!("out {value}\n"));
            }
            fn diagnostic(&mut self, prefix: &str, e: &Box<dyn Error>) {
                self.events.push(format!("err {prefix}: {e}\n"));
            }
        }
        #[test]
        fn output_preserves_json_display_with_one_newline_on_success() {
            let mut w = Workspace::new();
            let reply = json!({"key":"a\nb"});
            assert_eq!(
                super::super::output::<Value, _, _>(&mut w, Ok(reply), "report publication"),
                0
            );
            assert_eq!(w.events, ["out {\"key\":\"a\\nb\"}\n"]);
        }
        #[test]
        fn output_preserves_the_diagnostic_and_failure_exit_without_stdout() {
            let mut w = Workspace::new();
            assert_eq!(
                super::super::output::<Value, Value, _>(
                    &mut w,
                    Err("first\nline".into()),
                    "report publication"
                ),
                1
            );
            assert_eq!(w.events, ["err report publication: first\nline\n"]);
        }
        impl PlanFile<Value, &str> for Workspace {
            fn load(&mut self, path: &str) -> Result<Vec<u8>> {
                self.events.push(format!("read {path}"));
                self.file.take().ok_or_else(|| "read failed".into())
            }
        }
        #[test]
        fn run_reads_the_path_once_and_composes_without_live_observations() {
            let mut w = Workspace::new();
            w.file = Some(serde_json::to_vec(&w.input).unwrap());
            let expected = explicit(&w.input).unwrap();
            assert_eq!(super::super::run::<Value, _, _>(&mut w, "a path"), 0);
            assert_eq!(
                w.events,
                ["read a path".to_owned(), format!("out {expected}\n")]
            );
        }
        #[test]
        fn run_reports_the_first_read_decode_or_planning_failure() {
            let mut w = Workspace::new();
            w.input["workers"] = json!(0);
            let bad = serde_json::to_vec(&w.input).unwrap();
            w.input["extra"] = json!(true);
            for (bytes, reason) in [
                (None, "read failed"),
                (
                    Some(serde_json::to_vec(&w.input).unwrap()),
                    "unknown field `extra`",
                ),
                (Some(bad), "invalid report source or planning limits"),
            ] {
                w.file = bytes;
                w.events.clear();
                assert_eq!(super::super::run::<Value, _, _>(&mut w, "p"), 1);
                assert_eq!(w.events.len(), 2);
                assert_eq!(w.events[0], "read p");
                assert!(
                    w.events[1].starts_with(&format!("err report publication: {reason}")),
                    "{:?}",
                    w.events
                );
            }
        }
        fn checkout_file() -> Vec<u8> {
            br#"{"mathlib":"m","mathlib_version":"v1","targets":{},"capacity":1024,"workers":2}"#
                .to_vec()
        }
        #[test]
        fn observe_reads_checkout_and_displays_both_the_plan_and_layout() {
            let mut w = Workspace::new();
            w.file = Some(checkout_file());
            let expected = explicit(&w.input).unwrap();
            assert_eq!(super::super::observe::<Value, _, _>(&mut w, "checkout"), 0);
            assert_eq!(
                &w.events[..8],
                [
                    "read checkout",
                    "git rev-parse --verify HEAD",
                    "project",
                    "compiler",
                    "report",
                    "restore",
                    "confirm",
                    "recover"
                ]
            );
            assert_eq!(w.events[8], format!("out {expected}\n"));
        }
        #[test]
        fn observe_stops_before_head_on_read_or_checkout_shape_failure() {
            let mut w = Workspace::new();
            let mut wrong = checkout_file();
            wrong.pop();
            wrong.extend_from_slice(br#","source":null}"#);
            for (bytes, reason) in [
                (None, "read failed"),
                (Some(wrong), "unknown field `source`"),
            ] {
                w.file = bytes;
                w.events.clear();
                assert_eq!(super::super::observe::<Value, _, _>(&mut w, "in"), 1);
                assert_eq!(w.events.len(), 2);
                assert_eq!(w.events[0], "read in");
                assert!(
                    w.events[1].starts_with(&format!("err report publication: {reason}")),
                    "{:?}",
                    w.events
                );
            }
        }
        impl Workspace {
            fn event(&mut self, name: &'static str) -> Result<()> {
                self.events.push(name.into());
                if self.fail == Some(name) {
                    return Err(name.into());
                }
                Ok(())
            }
        }
        impl Publisher<Value> for Workspace {
            fn publish_layout(&mut self, plan: &Value, layout: &Value) -> Result<()> {
                self.published = json!({"plan":plan,"layout":layout});
                self.event("publish")
            }
            fn wire(&mut self, plan: &Value) -> Result<String> {
                self.encoded = plan.clone();
                self.event("wire")?;
                Ok(r#"{"key":"\u03ba"}"#.into())
            }
        }
        #[test]
        fn publish_sends_the_layout_before_encoding_only_the_plan() {
            let mut w = Workspace::new();
            w.file = Some(checkout_file());
            let expected = explicit(&w.input).unwrap();
            assert_eq!(super::super::publish::<Value, _, _>(&mut w, "input"), 0);
            assert_eq!(w.published, expected);
            assert_eq!(w.encoded, expected["plan"]);
            assert_eq!(
                &w.events[7..],
                ["recover", "publish", "wire", "out {\"key\":\"\\u03ba\"}\n"]
            );
        }
        #[test]
        fn publish_keeps_the_first_error_and_never_encodes_after_publication_failure() {
            for failure in ["read failed", "restore failed", "publish", "wire"] {
                let mut w = Workspace::new();
                if failure != "read failed" {
                    w.file = Some(checkout_file())
                }
                if failure == "restore failed" {
                    w.recovered = None
                }
                w.fail = Some(failure);
                assert_eq!(super::super::publish::<Value, _, _>(&mut w, "in"), 1);
                assert_eq!(
                    w.events.last().unwrap(),
                    &format!("err publish report plan: {failure}\n")
                );
                let end = w.events.len() - 2;
                assert_eq!(
                    w.events[end],
                    match failure {
                        "read failed" => "read in",
                        "restore failed" => "restore",
                        _ => failure,
                    }
                );
                assert_eq!(!w.encoded.is_null(), failure == "wire");
                assert_eq!(
                    !w.published.is_null(),
                    matches!(failure, "publish" | "wire")
                );
            }
        }
        impl Runner<Value> for Workspace {
            type Path = String;
            fn capacity(&mut self) -> Result<u64> {
                self.event("capacity")?;
                Ok(1024)
            }
            fn source(&mut self) -> Result<String> {
                self.event("source")?;
                Ok(self.input["source"].as_str().unwrap().to_owned())
            }
            fn path(&mut self, key: &str) -> Option<String> {
                self.events.push(key.into());
                match key {
                    "RUNNER_TEMP" => self.temp.clone(),
                    "GITHUB_OUTPUT" => self.output_path.clone(),
                    _ => panic!("{key}"),
                }
            }
            fn is_absolute(path: &String) -> bool {
                path.starts_with('/')
            }
            fn is_dir(&mut self, path: &String) -> bool {
                self.events.push(format!("stat {path}"));
                path == "/tmp/job"
            }
            fn mathlib(&mut self) -> Result<Option<(String, String)>> {
                self.event("mathlib")?;
                Ok(self.manifest.clone())
            }
            fn targets(&mut self) -> Result<Value> {
                self.event("targets")?;
                Ok(self.document.clone())
            }
        }
        fn input_failure(w: &mut Workspace) -> String {
            checkout_input::<Value, _>(w).err().unwrap().to_string()
        }
        #[test]
        fn checkout_reads_capacity_and_source_before_validating_the_temp_directory() {
            for (fail, count) in [("capacity", 1), ("source", 2)] {
                let mut w = Workspace::new();
                w.fail = Some(fail);
                w.temp = None;
                assert_eq!(input_failure(&mut w), fail);
                assert_eq!(w.events, ["capacity", "source"][..count]);
            }
            for (path, error, stat) in [
                (None, "missing runner temp", false),
                (
                    Some(""),
                    "expected an absolute runner temp directory",
                    false,
                ),
                (
                    Some("job"),
                    "expected an absolute runner temp directory",
                    false,
                ),
                (
                    Some("/missing"),
                    "expected an absolute runner temp directory",
                    true,
                ),
            ] {
                let mut w = Workspace::new();
                w.temp = path.map(str::to_owned);
                assert_eq!(input_failure(&mut w), error);
                assert_eq!(&w.events[..3], ["capacity", "source", "RUNNER_TEMP"]);
                if stat {
                    assert_eq!(&w.events[3..], ["stat /missing"])
                } else {
                    assert_eq!(w.events.len(), 3)
                }
            }
        }
        #[test]
        fn checkout_requires_mathlib_then_decodes_targets_and_sets_twenty_workers() {
            let mut w = Workspace::new();
            w.manifest = None;
            w.fail = Some("targets");
            assert_eq!(input_failure(&mut w), "missing mathlib manifest");
            assert_eq!(w.events.last().unwrap(), "mathlib");
            w.manifest = Some(("abc".into(), "v2".into()));
            assert_eq!(input_failure(&mut w), "targets");
            w.fail = None;
            w.document = json!({"targets":42});
            assert!(input_failure(&mut w).contains("expected a map"));
            w.document = json!({"targets":{"N":123},"ignored":1});
            w.events.clear();
            let (head, path, req) = checkout_input::<Value, _>(&mut w).unwrap();
            assert_eq!(
                w.events,
                [
                    "capacity",
                    "source",
                    "RUNNER_TEMP",
                    "stat /tmp/job",
                    "mathlib",
                    "targets"
                ]
            );
            assert_eq!(head, "a".repeat(40));
            assert_eq!(path, "/tmp/job");
            assert_eq!(req.mathlib, "abc");
            assert_eq!(req.mathlib_version, "v2");
            assert_eq!(req.targets, Rows::from([("N".to_owned(), json!(123))]));
            assert_eq!(
                (req.base_version, req.capacity, req.workers),
                (None, 1024, 20)
            );
        }
        #[test]
        fn dimensions_check_lane_shape_then_shard_shape_before_source() {
            let mut p = json!({"source":"x","lanes":false,"shards":[]});
            assert_eq!(
                dimensions(&p, "s").unwrap_err().to_string(),
                "missing report lanes"
            );
            p["lanes"] = json!([]);
            assert_eq!(
                dimensions(&p, "s").unwrap_err().to_string(),
                "missing report shards"
            );
            p["shards"] = json!({});
            for source in [json!("x"), json!("S"), Value::Null] {
                p["source"] = source;
                assert_eq!(
                    dimensions(&p, "s").unwrap_err().to_string(),
                    "report plan differs from checkout or worker limit"
                );
            }
            p["source"] = json!("s");
            assert_eq!(dimensions(&p, "s").unwrap(), (0, 0));
        }
        #[test]
        fn dimensions_accept_twenty_lanes_but_reject_extra_or_unbacked_lanes() {
            let mut p = json!({"source":"s","lanes":vec![0;20],"shards":{}});
            for i in 0..19 {
                p["shards"][i.to_string()] = json!(null)
            }
            assert!(dimensions(&p, "s").is_err());
            p["shards"]["more"] = json!(1);
            assert_eq!(dimensions(&p, "s").unwrap(), (20, 20));
            p["shards"]["extra"] = json!(1);
            assert_eq!(dimensions(&p, "s").unwrap(), (20, 21));
            p["lanes"] = json!(vec![0; 21]);
            assert!(dimensions(&p, "s").is_err());
        }
        impl Storage<Value> for Workspace {
            type File = String;
            fn partial(dir: &String) -> String {
                format!("{dir}/module-plan.123.partial")
            }
            fn create(&mut self, path: &String) -> Result<String> {
                assert_eq!(path, "/tmp/job/module-plan.123.partial");
                self.event("create")?;
                Ok(path.clone())
            }
            fn write_line(&mut self, file: String, data: &str) -> Result<String> {
                assert_eq!(file, "/tmp/job/module-plan.123.partial");
                self.event("write")?;
                self.data = format!("{data}\n");
                Ok(file)
            }
            fn sync_close(&mut self, file: String) -> Result<()> {
                assert_eq!(file, "/tmp/job/module-plan.123.partial");
                self.event("sync")
            }
            fn verify(&mut self, source: &str) -> Result<()> {
                assert_eq!(source, self.input["source"]);
                let second = self.events.iter().any(|e| e == "verify before");
                self.event(if second {
                    "verify after"
                } else {
                    "verify before"
                })
            }
            fn rename(&mut self, path: &String, dir: &String, name: &str) -> Result<()> {
                assert_eq!(path, "/tmp/job/module-plan.123.partial");
                assert_eq!(dir, "/tmp/job");
                assert_eq!(name, "module-plan.json");
                self.event("rename")
            }
            fn cleanup(&mut self, path: &String) {
                assert_eq!(path, "/tmp/job/module-plan.123.partial");
                self.events.push("cleanup".into());
            }
        }
        fn save(w: &mut Workspace) -> Result<()> {
            let result = json!({"plan":{"id":1},"layout":{"id":2}});
            persist(
                w,
                &"/tmp/job".to_string(),
                "wire",
                &"a".repeat(40),
                &result["plan"],
                &result,
            )
        }
        #[test]
        fn persist_never_removes_an_unowned_partial_or_a_successfully_renamed_file() {
            let mut w = Workspace::new();
            w.fail = Some("create");
            assert_eq!(save(&mut w).unwrap_err().to_string(), "create");
            assert_eq!(w.events, ["create"]);
            w.fail = None;
            w.events.clear();
            save(&mut w).unwrap();
            assert_eq!(
                w.events,
                [
                    "create",
                    "write",
                    "sync",
                    "verify before",
                    "publish",
                    "verify after",
                    "rename"
                ]
            );
            assert_eq!(w.data, "wire\n");
            assert_eq!(w.published, json!({"plan":{"id":1},"layout":{"id":2}}));
        }
        #[test]
        fn persist_returns_each_first_error_and_removes_only_its_new_partial() {
            let steps = [
                "create",
                "write",
                "sync",
                "verify before",
                "publish",
                "verify after",
                "rename",
            ];
            for i in 1..steps.len() {
                let mut w = Workspace::new();
                w.fail = Some(steps[i]);
                assert_eq!(save(&mut w).unwrap_err().to_string(), steps[i]);
                assert_eq!(w.events[..=i], steps[..=i]);
                assert_eq!(&w.events[i + 1..], ["cleanup"]);
            }
        }
        impl Actions<Value> for Workspace {
            type Output = String;
            fn is_empty_path(path: &String) -> bool {
                path.is_empty()
            }
            fn open_output(&mut self, path: String) -> Result<String> {
                self.event("open output")?;
                assert_eq!(path, " out ");
                Ok(path)
            }
            fn append(&mut self, file: String, indices: &Vec<usize>, work: bool) -> Result<()> {
                assert_eq!(file, " out ");
                self.event("append")?;
                write_matrix(&mut self.lines, indices, work)
            }
        }
        #[test]
        fn matrix_omits_only_unset_or_empty_paths_and_keeps_output_errors() {
            for path in [None, Some(String::new())] {
                let mut w = Workspace::new();
                w.output_path = path;
                emit_matrix::<Value, _>(&mut w, 2).unwrap();
                assert_eq!(w.events, ["GITHUB_OUTPUT"]);
                assert!(w.lines.is_empty());
            }
            for fail in ["open output", "append"] {
                let mut w = Workspace::new();
                w.output_path = Some(" out ".into());
                w.fail = Some(fail);
                assert_eq!(
                    emit_matrix::<Value, _>(&mut w, 2).unwrap_err().to_string(),
                    fail
                );
                assert_eq!(w.events.last().unwrap(), fail);
                assert!(w.lines.is_empty());
            }
        }
        #[test]
        fn matrix_appends_zero_based_lane_numbers_and_the_exact_work_flag() {
            let mut w = Workspace::new();
            w.output_path = Some(" out ".into());
            emit_matrix::<Value, _>(&mut w, 0).unwrap();
            emit_matrix::<Value, _>(&mut w, 1).unwrap();
            emit_matrix::<Value, _>(&mut w, 2).unwrap();
            assert_eq!(w.lines,b"matrix={\"lane\": []}\nhas_work=false\nmatrix={\"lane\": [0]}\nhas_work=true\nmatrix={\"lane\": [0, 1]}\nhas_work=true\n");
            assert_eq!(lane_numbers(20), (0..20).collect::<Vec<_>>());
        }
        #[test]
        fn checkout_commits_the_observed_wire_plan_before_workflow_output() {
            let mut w = Workspace::new();
            w.output_path = Some(" out ".into());
            let summary = checkout_plan::<Value, _>(&mut w).unwrap();
            assert_eq!(summary, json!({"shards":2,"lanes":2}));
            assert_eq!(
                w.events,
                [
                    "capacity",
                    "source",
                    "RUNNER_TEMP",
                    "stat /tmp/job",
                    "mathlib",
                    "targets",
                    "git rev-parse --verify HEAD",
                    "project",
                    "compiler",
                    "report",
                    "restore",
                    "confirm",
                    "recover",
                    "wire",
                    "create",
                    "write",
                    "sync",
                    "verify before",
                    "publish",
                    "verify after",
                    "rename",
                    "GITHUB_OUTPUT",
                    "open output",
                    "append"
                ]
            );
            assert_eq!(w.data, "{\"key\":\"\\u03ba\"}\n");
            assert_eq!(w.encoded, w.published["plan"]);
            assert_eq!(w.published, explicit(&w.input).unwrap());
            assert_eq!(w.lines, b"matrix={\"lane\": [0, 1]}\nhas_work=true\n");
        }
        #[test]
        fn checkout_never_appends_before_rename_and_never_cleans_up_after_it() {
            for failure in ["restore failed", "wire", "rename", "open output", "append"] {
                let mut w = Workspace::new();
                w.output_path = Some(" out ".into());
                w.fail = Some(failure);
                if failure == "restore failed" {
                    w.recovered = None
                }
                assert_eq!(
                    checkout_plan::<Value, _>(&mut w).unwrap_err().to_string(),
                    failure
                );
                let called = |op: &str| w.events.iter().any(|s| s == op);
                assert_eq!(
                    called("create"),
                    !matches!(failure, "restore failed" | "wire")
                );
                assert_eq!(
                    called("GITHUB_OUTPUT"),
                    matches!(failure, "open output" | "append")
                );
                assert_eq!(called("cleanup"), failure == "rename");
            }
        }
        #[test]
        fn job_displays_only_the_summary_after_a_successful_checkout() {
            let mut w = Workspace::new();
            assert_eq!(super::super::job::<Value, _>(&mut w), 0);
            let summary = json!({"shards":2,"lanes":2});
            assert_eq!(w.events.last().unwrap(), &format!("out {summary}\n"));
            assert_eq!(
                &w.events[w.events.len() - 3..w.events.len() - 1],
                ["rename", "GITHUB_OUTPUT"]
            );
            assert!(w.lines.is_empty());
        }
        #[test]
        fn job_reports_the_first_failure_with_the_original_report_prefix() {
            for failure in ["capacity", "verify after", "append"] {
                let mut w = Workspace::new();
                w.fail = Some(failure);
                w.output_path = Some(" out ".into());
                assert_eq!(super::super::job::<Value, _>(&mut w), 1);
                assert_eq!(
                    w.events.last().unwrap(),
                    &format!("err report publication: {failure}\n")
                );
                assert!(!w.events.iter().any(|e| e.starts_with("out ")));
            }
        }
    }
}
