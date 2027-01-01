//! Generation checkpoint receipts may cover only part of the requested graph.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(end => ensures
    end.is_some() == (size > 0 && 0 < length && start + length <= size && size <= 1610612736),
    end.is_some() ==> end.unwrap() == start + length
))]
fn extent(start: u64, length: u64, size: u64) -> Option<u64> {
    if size > 1610612736 || start >= size || length == 0 || length > size - start {
        None
    } else {
        Some(start + length)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (prior <= start)
))]
fn disjoint(prior: u64, start: u64) -> bool {
    prior <= start
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (repository && dev && publisher && (manual || scheduled) && source@==advertised@)
))]
fn trusted(
    repository: bool,
    dev: bool,
    publisher: bool,
    manual: bool,
    scheduled: bool,
    source: &[u8],
    advertised: &[u8],
) -> bool {
    repository && dev && publisher && (manual || scheduled) && equal_bytes(source, advertised)
}

use crate::publication_policy::lowercase_hex;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
const BAD_PRODUCER: &str = "invalid checkpoint producer";
#[cfg(verus_keep_ghost)]
verus! {
trait Field:Sized{
    type Error;
    spec fn text(&self)->Option<&str>;
    spec fn array(&self)->Option<&[Self]>;
    spec fn reason(s:Seq<char>)->Self::Error;
    fn string(&self)->(r:Option<&str>) ensures r==self.text();
    fn elements(&self)->(r:Option<&[Self]>) ensures r==self.array();
    fn error(s:&'static str)->(e:Self::Error) ensures e==Self::reason(s@);
}
spec fn hexadecimal(s:&str,n:int)->bool{
    s.spec_bytes().len()==n && forall |i:int|0<=i<n==>
        (48<=#[trigger] s.spec_bytes()[i]<=57 || 97<=s.spec_bytes()[i]<=102)
}
spec fn address<V:Field>(v:&V)->Option<&str>{
    match v.text(){Some(s) if hexadecimal(s,64)=>Some(s),_=>None}
}
spec fn producer(s:&str)->bool{
    s.spec_bytes().len()>0 && s.spec_bytes()[0]!=48 &&
        forall |i:int|0<=i<s.spec_bytes().len()==>48<=#[trigger] s.spec_bytes()[i]<=57
}
spec fn identifier<V:Field>(v:&V)->Result<&str,V::Error>{
    match v.text(){Some(s) if producer(s)=>Ok(s),_=>Err(V::reason(BAD_PRODUCER@))}
}
spec fn string_values<V:Field>(rows:&[V])->Option<Seq<&str>>{
    if forall|i:int|0<=i<rows.len()==>(#[trigger] rows@[i].text()).is_some(){
        Some(rows@.map(|i:int,v:V|rows@[i].text().unwrap()))
    }else{None}
}
spec fn list<V:Field>(v:&V)->Option<Seq<&str>>{
    match v.array(){None=>None,Some(rows)=>string_values(rows)}
}
}
#[cfg(not(verus_keep_ghost))]
trait Field: Sized {
    type Error;
    fn string(&self) -> Option<&str>;
    fn elements(&self) -> Option<&[Self]>;
    fn error(s: &'static str) -> Self::Error;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==address(v)))]
fn digest<V: Field>(v: &V) -> Option<&str> {
    let s = v.string()?;
    if lowercase_hex(s.as_bytes(), 64) {
        Some(s)
    } else {
        None
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==identifier(v)))]
fn valid_id<V: Field>(v: &V) -> Result<&str, V::Error> {
    if let Some(s) = v.string() {
        let bytes = s.as_bytes();
        if !bytes.is_empty() && bytes[0] != b'0' && crate::utility_inputs::digits_only(bytes) {
            return Ok(s);
        }
    }
    Err(V::error(BAD_PRODUCER))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (match out{None=>None,Some(xs)=>Some(xs@)})==list(v),
))]
fn strings<V: Field>(v: &V) -> Option<Vec<&str>> {
    let rows = v.elements()?;
    let mut values = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),values.len()==i,v.array()==Some(rows),
            forall |j:int|0<=j<i==>rows@[j].text()==Some(#[trigger] values@[j]),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        values.push(rows[i].string()?);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j:int|0<=j<rows.len() implies (#[trigger] rows@[j].text()).is_some() by {assert(rows@[j].text()==Some(values@[j]));}
        vstd::assert_seqs_equal!(values@,rows@.map(|i:int,x:V|rows@[i].text().unwrap()));
    }
    Some(values)
}

const CONFLICT: &str = "conflicting artifacts for one input key";
const MISSING_SOURCE: &str = "missing source";
const NO_ADVERTISED: &str = "missing advertised source";
const UNTRUSTED: &str = "untrusted checkpoint producer";
const PUBLISHER: &str = ".github/workflows/cache-release-publish.yml";
enum Inventory<'a> {
    Keys(Vec<&'a str>),
    Conflict,
}
#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Receipt:Field{
    spec fn field(&self,k:Text)->Self;
    spec fn hash(bytes:Seq<u8>)->Text;
    spec fn decoded(bytes:Seq<u8>)->Option<Self>;
    spec fn sorted(keys:Seq<&str>)->Seq<&str>;
    fn at(&self,k:&str)->(v:&Self) ensures *v==self.field(k@);
    fn sha(bytes:&[u8])->(s:String) ensures s@==Self::hash(bytes@);
    fn parse(bytes:&[u8])->(r:Option<Self>) ensures r==Self::decoded(bytes@);
    fn sort(xs:&mut Vec<&str>) ensures final(xs)@==Self::sorted(old(xs)@);
    fn same(a:&[&str],b:&[&str])->(r:bool) ensures r==(a@==b@);
}
trait Lookup<V:Receipt>:Sized{
    spec fn response(self,run:Text,attempt:Text)->Result<V,V::Error>;
    fn lookup(self,r:&str,a:&str)->(v:Result<V,V::Error>) ensures v==self.response(r@,a@);
}
spec fn matches_text<V:Receipt>(v:V,s:Text)->bool{match v.text(){Some(t)=>t.spec_bytes()==vstd::utf8::encode_utf8(s),None=>false}}
spec fn authority<V:Receipt>(run:V,repo:Text,branch:Text,source:&str,advertised:&str)->bool{
    matches_text(run.field("repository"@).field("full_name"@),repo) && matches_text(run.field("head_branch"@),branch)
    && matches_text(run.field("path"@),PUBLISHER@)
    && (matches_text(run.field("event"@),"workflow_dispatch"@) || matches_text(run.field("event"@),"schedule"@))
    && source.spec_bytes()==advertised.spec_bytes()
}
spec fn authenticated<V:Receipt,L:Lookup<V>>(index:V,meta:V,l:L,repo:Text,branch:Text)->Result<Option<V>,V::Error>{
    let producer=index.field("producer"@);
    match identifier(&producer.field("run"@)){
        Err(e)=>Err(e),
        Ok(r)=>match identifier(&producer.field("attempt"@)){
            Err(e)=>Err(e),
            Ok(a)=>match l.response(r@,a@){
                Err(e)=>Err(e),
                Ok(run)=>match index.field("source"@).text(){
                    None=>Err(V::reason(MISSING_SOURCE@)),
                    Some(s)=>match meta.field("source"@).text(){
                        None=>Err(V::reason(NO_ADVERTISED@)),
                        Some(t)=>if authority(run,repo,branch,s,t){Ok(Some(index))}else{Err(V::reason(UNTRUSTED@))}
                    }
                }
            }
        }
    }
}
spec fn index_result<V:for<'a> Catalog<'a>,L:Lookup<V>>(m:V,b:Seq<u8>,l:L,repo:Text,branch:Text)->Result<Option<V>,V::Error>{
    if b.len()>134217728 || !(address(&m.field("digest"@)) matches Some(d) && d.spec_bytes()==vstd::utf8::encode_utf8(V::hash(b))){
        Ok(None)
    }else{match V::decoded(b){
        None=>Ok(None),
        Some(index)=>match listed(&index){
            None=>Ok(None),
            Some(Err(()))=>Err(V::reason(CONFLICT@)),
            Some(Ok(keys))=>match list(&m.field("advertised"@)){
                Some(xs) if V::sorted(xs).len()>0 && V::sorted(xs)==keys=>authenticated(index,m,l,repo,branch),
                _=>Ok(None),
            },
        }
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait Receipt: Field {
    fn at(&self, k: &str) -> &Self;
    fn sha(bytes: &[u8]) -> String;
    fn parse(bytes: &[u8]) -> Option<Self>;
    fn sort(xs: &mut Vec<&str>);
    fn same(a: &[&str], b: &[&str]) -> bool;
}
#[cfg(not(verus_keep_ghost))]
trait Lookup<V: Receipt>: Sized {
    fn lookup(self, r: &str, a: &str) -> Result<V, V::Error>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==matches_text(*v,s@)))]
fn equal<V: Receipt>(v: &V, s: &str) -> bool {
    match v.string() {
        Some(t) => equal_bytes(t.as_bytes(), s.as_bytes()),
        None => false,
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==authenticated(index,*meta,lookup,repo@,branch@)))]
fn authenticate<V: Receipt, L: Lookup<V>>(
    index: V,
    meta: &V,
    lookup: L,
    repo: &str,
    branch: &str,
) -> Result<Option<V>, V::Error> {
    let producer = index.at("producer");
    let run = lookup.lookup(
        valid_id(producer.at("run"))?,
        valid_id(producer.at("attempt"))?,
    )?;
    let repository = equal(run.at("repository").at("full_name"), repo);
    let head = equal(run.at("head_branch"), branch);
    let publisher = equal(run.at("path"), PUBLISHER);
    let manual = equal(run.at("event"), "workflow_dispatch");
    let scheduled = equal(run.at("event"), "schedule");
    let Some(source) = index.at("source").string() else {
        return Err(V::error(MISSING_SOURCE));
    };
    let Some(advertised) = meta.at("source").string() else {
        return Err(V::error(NO_ADVERTISED));
    };
    if !trusted(
        repository,
        head,
        publisher,
        manual,
        scheduled,
        source.as_bytes(),
        advertised.as_bytes(),
    ) {
        return Err(V::error(UNTRUSTED));
    }
    Ok(Some(index))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==index_result(*meta,bytes@,lookup,repo@,branch@)))]
fn read_index<V: for<'a> Catalog<'a>, L: Lookup<V>>(
    meta: &V,
    bytes: &[u8],
    lookup: L,
    repo: &str,
    branch: &str,
) -> Result<Option<V>, V::Error> {
    if bytes.len() as u64 > LIMIT {
        return Ok(None);
    }
    let wanted = digest(meta.at("digest"));
    let actual = V::sha(bytes);
    let Some(d) = wanted else { return Ok(None) };
    if !equal_bytes(d.as_bytes(), actual.as_str().as_bytes()) {
        return Ok(None);
    }
    let Some(index) = V::parse(bytes) else {
        return Ok(None);
    };
    let keys = match inventory(&index) {
        None => return Ok(None),
        Some(Inventory::Conflict) => return Err(V::error(CONFLICT)),
        Some(Inventory::Keys(keys)) => keys,
    };
    let Some(mut advertised) = strings(meta.at("advertised")) else {
        return Ok(None);
    };
    V::sort(&mut advertised);
    if advertised.is_empty() || !V::same(&advertised, &keys) {
        return Ok(None);
    }
    authenticate(index, meta, lookup, repo, branch)
}

struct Artifact<'a> {
    key: &'a str,
    volume: &'a str,
    sha: &'a str,
    start: u64,
    size: u64,
    end: u64,
    deps: Vec<&'a str>,
    paths: Vec<&'a str>,
}
#[cfg(verus_keep_ghost)]
verus! {
trait Table:Receipt{
    type Object;
    spec fn number(&self)->Option<u64>;
    spec fn object(&self)->Option<&Self::Object>;
    spec fn member(m:&Self::Object,k:Text)->Option<&Self>;
    spec fn distinct(xs:Seq<&str>)->nat;
    fn uint(&self)->(r:Option<u64>) ensures r==self.number();
    fn table(&self)->(r:Option<&Self::Object>) ensures r==self.object();
    fn get<'a>(m:&'a Self::Object,k:&str)->(r:Option<&'a Self>) ensures r==Self::member(m,k@);
    fn count_distinct(xs:&[&str])->(n:usize) ensures n==Self::distinct(xs@);
}
spec fn item<'a,V:Table>(row:&'a V,name:Text,volumes:&V::Object,a:Artifact<'a>)->bool{
    address(&row.field("key"@))==Some(a.key) &&
    address(&row.field("volume"@))==Some(a.volume) &&
    address(&row.field("sha256"@))==Some(a.sha) &&
    row.field("offset"@).number()==Some(a.start) && row.field("bytes"@).number()==Some(a.size) &&
    (V::member(volumes,a.volume@) matches Some(v) && v.number() matches Some(n) &&
        0<a.size && a.start+a.size==a.end && a.end<=n<=1610612736) &&
    list(&row.field("deps"@))==Some(a.deps@) && V::distinct(a.deps@)==a.deps@.len() &&
    (list(&row.field("paths"@)) matches Some(paths) && paths.len()>0 && a.paths@==V::sorted(paths)) &&
    name.len()>0
}
spec fn available<V:Table>(row:&V,name:Text,volumes:&V::Object)->bool{
    let vol=address(&row.field("volume"@));
    let offset=row.field("offset"@).number();
    let size=row.field("bytes"@).number();
    let deps=list(&row.field("deps"@));
    let paths=list(&row.field("paths"@));
    address(&row.field("key"@)).is_some() && vol.is_some() && address(&row.field("sha256"@)).is_some() &&
    offset.is_some() && size.is_some() && size.unwrap()>0 &&
    (V::member(volumes,vol.unwrap()@) matches Some(v) && v.number() matches Some(n) &&
        offset.unwrap()+size.unwrap()<=n<=1610612736) &&
    deps.is_some() && V::distinct(deps.unwrap())==deps.unwrap().len() &&
    paths.is_some() && paths.unwrap().len()>0 && name.len()>0
}
}
#[cfg(not(verus_keep_ghost))]
trait Table: Receipt {
    type Object;
    fn uint(&self) -> Option<u64>;
    fn table(&self) -> Option<&Self::Object>;
    fn get<'a>(m: &'a Self::Object, k: &str) -> Option<&'a Self>;
    fn count_distinct(xs: &[&str]) -> usize;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.is_some()==available(row,name@,volumes),
    out matches Some(a) ==> item(row,name@,volumes,a),
))]
fn artifact<'a, V: Table>(name: &str, row: &'a V, volumes: &V::Object) -> Option<Artifact<'a>> {
    let key = digest(row.at("key"))?;
    let volume = digest(row.at("volume"))?;
    let sha = digest(row.at("sha256"))?;
    let start = row.at("offset").uint()?;
    let size = row.at("bytes").uint()?;
    let end = extent(start, size, V::get(volumes, volume)?.uint()?)?;
    let deps = strings(row.at("deps"))?;
    let mut paths = strings(row.at("paths"))?;
    if name.is_empty() || paths.is_empty() || V::count_distinct(&deps) != deps.len() {
        return None;
    }
    V::sort(&mut paths);
    Some(Artifact {
        key,
        volume,
        sha,
        start,
        size,
        end,
        deps,
        paths,
    })
}

#[cfg(verus_keep_ghost)]
verus! {struct Components<'a>(Ghost<&'a str>);struct Prefixes<'a>(Ghost<&'a str>);}
#[cfg(not(verus_keep_ghost))]
type Components<'a> = std::str::Split<'a, char>;
#[cfg(not(verus_keep_ghost))]
type Prefixes<'a> = (&'a str, std::str::MatchIndices<'a, char>);
type Owners<'a> = std::collections::BTreeSet<&'a str>;
type OwnedPaths<'a, 'b> = std::collections::btree_set::Iter<'a, &'b str>;
#[cfg(verus_keep_ghost)]
verus! {
trait Paths:Table{
    spec fn split(s:Text)->Seq<Text>;
    spec fn rest(it:&Components)->Seq<Text>;
    spec fn ancestors(s:Text)->Seq<Text>;
    spec fn before(it:&Prefixes)->Seq<Text>;
    spec fn owners(o:&Owners)->Set<Text>;
    spec fn path_order(owners:Set<Text>)->Seq<Text>;
    spec fn remaining(it:&OwnedPaths)->Seq<Text>;
    fn components(s:&str)->(it:Components) ensures Self::rest(&it)==Self::split(s@);
    fn part<'a>(it:&mut Components<'a>)->(r:Option<&'a str>) ensures
        match r{None=>Self::rest(old(it)).len()==0,
            Some(p)=>Self::rest(old(it)).len()>0 && Self::rest(old(it))[0]==p@ && Self::rest(final(it))==Self::rest(old(it)).drop_first()};
    fn prefixes(s:&str)->(it:Prefixes) ensures Self::before(&it)==Self::ancestors(s@);
    fn prefix<'a>(it:&mut Prefixes<'a>)->(r:Option<&'a str>) ensures
        match r{None=>Self::before(old(it)).len()==0,
            Some(p)=>Self::before(old(it)).len()>0 && Self::before(old(it))[0]==p@ && Self::before(final(it))==Self::before(old(it)).drop_first()};
    fn claim<'a>(o:&mut Owners<'a>,s:&'a str)->(fresh:bool)
        ensures fresh== !Self::owners(old(o)).contains(s@),Self::owners(final(o))==Self::owners(old(o)).insert(s@);
    fn contains(o:&Owners,s:&str)->(r:bool) ensures r==Self::owners(o).contains(s@);
    fn iter<'a,'b>(o:&'a Owners<'b>)->(it:OwnedPaths<'a,'b>) ensures Self::remaining(&it)==Self::path_order(Self::owners(o));
    fn next<'a,'b>(it:&mut OwnedPaths<'a,'b>)->(r:Option<&'b str>) ensures
        match r{None=>Self::remaining(old(it)).len()==0,
            Some(p)=>Self::remaining(old(it)).len()>0 && Self::remaining(old(it))[0]==p@ && Self::remaining(final(it))==Self::remaining(old(it)).drop_first()};
}
spec fn clean(parts:Seq<Text>)->bool decreases parts.len(){
    parts.len()==0 || (parts[0].len()>0 && vstd::utf8::encode_utf8(parts[0])!=".".spec_bytes() && vstd::utf8::encode_utf8(parts[0])!="..".spec_bytes() && clean(parts.drop_first()))
}
spec fn claimable<V:Paths>(seen:Set<Text>,paths:Seq<&str>)->Option<Set<Text>> decreases paths.len(){
    if paths.len()==0{Some(seen)}
    else if !clean(V::split(paths[0]@)) || seen.contains(paths[0]@){None}
    else{claimable::<V>(seen.insert(paths[0]@),paths.drop_first())}
}
spec fn separate(xs:Seq<Text>,owned:Set<Text>)->bool decreases xs.len(){
    xs.len()==0 || (!owned.contains(xs[0]) && separate(xs.drop_first(),owned))
}
spec fn independent<V:Paths>(xs:Seq<Text>,owned:Set<Text>)->bool decreases xs.len(){
    xs.len()==0 || (separate(V::ancestors(xs[0]),owned) && independent::<V>(xs.drop_first(),owned))
}
}
#[cfg(not(verus_keep_ghost))]
trait Paths: Table {
    fn components(s: &str) -> Components<'_>;
    fn part<'a>(it: &mut Components<'a>) -> Option<&'a str>;
    fn prefixes(s: &str) -> Prefixes<'_>;
    fn prefix<'a>(it: &mut Prefixes<'a>) -> Option<&'a str>;
    fn claim<'a>(o: &mut Owners<'a>, s: &'a str) -> bool;
    fn contains(o: &Owners, s: &str) -> bool;
    fn iter<'a, 'b>(o: &'a Owners<'b>) -> OwnedPaths<'a, 'b>;
    fn next<'a, 'b>(it: &mut OwnedPaths<'a, 'b>) -> Option<&'b str>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==clean(V::split(s@))))]
fn valid_path<V: Paths>(s: &str) -> bool {
    let mut it = V::components(s);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant clean(V::rest(&it))==clean(V::split(s@)),
        decreases V::rest(&it).len(),
    ))]
    loop {
        let Some(p) = V::part(&mut it) else {
            return true;
        };
        if p.is_empty()
            || equal_bytes(p.as_bytes(), ".".as_bytes())
            || equal_bytes(p.as_bytes(), "..".as_bytes())
        {
            return false;
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    (if ok{Some(V::owners(final(owners)))}else{None})==claimable::<V>(V::owners(old(owners)),paths@),
))]
fn claim_all<'a, V: Paths>(owners: &mut Owners<'a>, paths: &[&'a str]) -> bool {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(paths@.skip(0),paths@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=paths.len(),claimable::<V>(V::owners(owners),paths@.skip(i as int))==claimable::<V>(V::owners(old(owners)),paths@),
        decreases paths.len()-i,
    ))]
    while i < paths.len() {
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(paths@.skip(i as int).drop_first(),paths@.skip(i+1));}
        if !valid_path::<V>(paths[i]) || !V::claim(owners, paths[i]) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==separate(V::ancestors(s@),V::owners(o))))]
fn no_parent<V: Paths>(s: &str, o: &Owners) -> bool {
    let mut it = V::prefixes(s);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant separate(V::before(&it),V::owners(o))==separate(V::ancestors(s@),V::owners(o)),
        decreases V::before(&it).len(),
    ))]
    loop {
        let Some(p) = V::prefix(&mut it) else {
            return true;
        };
        if V::contains(o, p) {
            return false;
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==independent::<V>(V::path_order(V::owners(o)),V::owners(o))))]
fn separate_paths<V: Paths>(o: &Owners) -> bool {
    let mut it = V::iter(o);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant independent::<V>(V::remaining(&it),V::owners(o))==independent::<V>(V::path_order(V::owners(o)),V::owners(o)),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some(p) = V::next(&mut it) else {
            return true;
        };
        if !no_parent::<V>(p, o) {
            return false;
        }
    }
}

type Frames = Vec<(u64, u64)>;
type Ranges<'a> = std::collections::BTreeMap<&'a str, Frames>;
#[cfg(verus_keep_ghost)]
verus! {struct Groups<'a,'b>(Ghost<(&'a (),&'b ())>);}
#[cfg(not(verus_keep_ghost))]
type Groups<'a, 'b> = std::collections::btree_map::ValuesMut<'a, &'b str, Frames>;
#[cfg(verus_keep_ghost)]
verus! {
type Spans=Seq<(u64,u64)>;
trait Layout:Paths{
    spec fn ordered(f:Spans)->Spans;
    spec fn ranges(m:&Ranges)->Volumes;
    spec fn volume_order(m:Volumes)->Seq<Spans>;
    spec fn pending(it:&Groups)->Seq<Spans>;
    fn groups<'a,'b>(m:&'a mut Ranges<'b>)->(it:Groups<'a,'b>) ensures Self::pending(&it)==Self::volume_order(Self::ranges(old(m)));
    fn group<'a,'b>(it:&mut Groups<'a,'b>)->(r:Option<&'a mut Frames>) ensures match r{
        None=>Self::pending(old(it)).len()==0,
        Some(v)=>Self::pending(old(it)).len()>0 && v@==Self::pending(old(it))[0]
            && Self::pending(final(it))==Self::pending(old(it)).drop_first(),
    };
    fn order(f:&mut Frames) ensures final(f)@==Self::ordered(old(f)@);
    fn owned(s:&str)->(r:String) ensures r@==s@;
    fn includes(m:&Self::Object,s:&str)->(ok:bool) ensures ok==Self::member(m,s@).is_some();
}
spec fn separated(xs:Spans)->bool{forall |j:int|1<=j<xs.len()==>xs[j-1].1<=(#[trigger] xs[j]).0}
spec fn ranges_ok<V:Layout>(xs:Seq<Spans>)->bool decreases xs.len(){
    xs.len()==0 || (separated(V::ordered(xs[0])) && ranges_ok::<V>(xs.drop_first()))
}
spec fn retained<V:Layout>(m:&V::Object,ds:Seq<&str>,out:Seq<Text>)->Seq<Text> decreases ds.len(){
    if ds.len()==0{out}else{retained::<V>(m,ds.drop_first(),if V::member(m,ds[0]@).is_some(){out.push(ds[0]@)}else{out})}
}
}
#[cfg(not(verus_keep_ghost))]
trait Layout: Paths {
    fn groups<'a, 'b>(m: &'a mut Ranges<'b>) -> Groups<'a, 'b>;
    fn group<'a, 'b>(it: &mut Groups<'a, 'b>) -> Option<&'a mut Frames>;
    fn order(f: &mut Frames);
    fn owned(s: &str) -> String;
    fn includes(m: &Self::Object, s: &str) -> bool;
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==separated(frames@)))]
fn disjoint_frames(frames: &[(u64, u64)]) -> bool {
    let mut i = 1usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 1<=i,forall |j:int|1<=j<i==>frames@[j-1].1<=(#[trigger] frames@[j]).0,
        decreases frames.len()-i,
    ))]
    while i < frames.len() {
        if !disjoint(frames[i - 1].1, frames[i].0) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ranges_ok::<V>(V::volume_order(V::ranges(old(m))))))]
fn verify_ranges<V: Layout>(m: &mut Ranges) -> bool {
    let mut it = V::groups(m);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant ranges_ok::<V>(V::pending(&it))==ranges_ok::<V>(V::volume_order(V::ranges(old(m)))),
        decreases V::pending(&it).len(),
    ))]
    loop {
        let Some(f) = V::group(&mut it) else {
            return true;
        };
        V::order(f);
        if !disjoint_frames(f) {
            return false;
        }
    }
}
// External dependencies can be supplied by another receipt.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.deep_view()==retained::<V>(rows,deps@,Seq::empty()),
))]
fn local<V: Layout>(rows: &V::Object, deps: &[&str]) -> Vec<String> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(deps@.skip(0),deps@);vstd::assert_seqs_equal!(out.deep_view(),Seq::<Text>::empty());}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=deps.len(),retained::<V>(rows,deps@.skip(i as int),out.deep_view())==retained::<V>(rows,deps@,Seq::empty()),
        decreases deps.len()-i,
    ))]
    while i < deps.len() {
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(deps@.skip(i as int).drop_first(),deps@.skip(i+1));}
        if V::includes(rows, deps[i]) {
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Seq<Text>> = verus_exec_expr!(Ghost(out.deep_view()));
            out.push(V::owned(deps[i]));
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(out.deep_view(),prior@.push(deps@[i as int]@));}
        }
        i += 1;
    }
    out
}

type Content<'a> = (&'a str, u64, Vec<&'a str>);
type Contents<'a> = std::collections::BTreeMap<&'a str, Content<'a>>;
type Graph = std::collections::BTreeMap<String, Vec<String>>;
struct Collected<'a> {
    owners: Owners<'a>,
    ranges: Ranges<'a>,
    contents: Contents<'a>,
    graph: Graph,
    keys: Vec<&'a str>,
}
const SCHEMA: &str = "lean-cache-generation-v1";
#[cfg(verus_keep_ghost)]
verus! {
type Pairs<'a,V>=Seq<(&'a String,&'a V)>;
type Descriptions<'a>=Map<Text,(Seq<u8>,u64,Seq<&'a str>)>;
type Volumes=Map<Text,Spans>;
type Edges=Map<Text,Seq<Text>>;
struct Data<'a>{
    owners:Set<Text>,ranges:Volumes,contents:Descriptions<'a>,graph:Edges,keys:Seq<&'a str>,
}
trait Catalog<'a>:Layout+'a{
    type Iter;
    spec fn schema(&self)->Option<Self>;
    spec fn entries(m:&Self::Object)->Pairs<'a,Self>;
    spec fn left(it:&Self::Iter)->Pairs<'a,Self>;
    spec fn size(m:&Self::Object)->nat;
    spec fn labels(c:&Contents<'a>)->Descriptions<'a>;
    spec fn edges(g:&Graph)->Edges;
    spec fn sorted_graph(g:Edges)->bool;
    fn schema_field(&self)->(v:Option<&Self>) ensures (match v{None=>None,Some(s)=>Some(*s)})==self.schema();
    fn rows(m:&'a Self::Object)->(it:Self::Iter) ensures Self::left(&it)==Self::entries(m);
    fn row(it:&mut Self::Iter)->(r:Option<(&'a String,&'a Self)>) ensures match r{
        None=>Self::left(old(it)).len()==0,
        Some(v)=>Self::left(old(it)).len()>0 && v==Self::left(old(it))[0] && Self::left(final(it))==Self::left(old(it)).drop_first(),
    };
    fn start()->(r:Collected<'a>) ensures Self::owners(&r.owners)==Set::empty(),Self::ranges(&r.ranges)==Map::empty(),Self::labels(&r.contents)==Map::empty(),Self::edges(&r.graph)==Map::empty(),r.keys@==Seq::empty();
    fn prior<'b>(m:&'b Contents<'a>,k:&str)->(p:Option<&'b Content<'a>>) ensures match p{
        None=> !Self::labels(m).contains_key(k@),
        Some(c)=>Self::labels(m).contains_key(k@) && Self::labels(m)[k@]==(c.0.spec_bytes(),c.1,c.2@),
    };
    fn save(m:&mut Contents<'a>,k:&'a str,sha:&'a str,n:u64,p:&Vec<&'a str>)
        ensures Self::labels(final(m))==Self::labels(old(m)).insert(k@,(sha.spec_bytes(),n,p@));
    fn add(m:&mut Ranges<'a>,k:&'a str,a:u64,b:u64)
        ensures Self::ranges(final(m))==appended(Self::ranges(old(m)),k@,(a,b));
    fn link(g:&mut Graph,name:&String,deps:Vec<String>)
        ensures Self::edges(final(g))==Self::edges(old(g)).insert(name@,deps.deep_view());
    fn count(m:&Ranges)->(n:usize) ensures n==Self::ranges(m).dom().len();
    fn length(m:&Self::Object)->(n:usize) ensures n==Self::size(m);
    fn order_graph(g:&Graph)->(success:bool) ensures success==Self::sorted_graph(Self::edges(g));
}
spec fn view<'a,V:Catalog<'a>>(c:&Collected<'a>)->Data<'a>{
    Data{owners:V::owners(&c.owners),ranges:V::ranges(&c.ranges),contents:V::labels(&c.contents),graph:V::edges(&c.graph),keys:c.keys@}
}
spec fn initial<'a>()->Data<'a>{
    Data{owners:Set::empty(),ranges:Map::empty(),contents:Map::empty(),graph:Map::empty(),keys:Seq::empty()}
}
spec fn appended(m:Volumes,key:Text,pair:(u64,u64))->Volumes{
    m.insert(key,if m.contains_key(key){m[key].push(pair)}else{seq![pair]})
}
}
#[cfg(not(verus_keep_ghost))]
trait Catalog<'a>: Layout + 'a {
    type Iter;
    fn schema_field(&self) -> Option<&Self>;
    fn rows(m: &'a Self::Object) -> Self::Iter;
    fn row(it: &mut Self::Iter) -> Option<(&'a String, &'a Self)>;
    fn start() -> Collected<'a>;
    fn prior<'b>(m: &'b Contents<'a>, k: &str) -> Option<&'b Content<'a>>;
    fn save(m: &mut Contents<'a>, k: &'a str, sha: &'a str, n: u64, p: &Vec<&'a str>);
    fn add(m: &mut Ranges<'a>, k: &'a str, a: u64, b: u64);
    fn link(g: &mut Graph, name: &String, deps: Vec<String>);
    fn count(m: &Ranges) -> usize;
    fn length(m: &Self::Object) -> usize;
    fn order_graph(g: &Graph) -> bool;
}
#[cfg(verus_keep_ghost)]
verus! {
type Outcome<'a>=Option<Result<Seq<&'a str>,()>>;
spec fn result<'a>(i:Option<Inventory<'a>>)->Outcome<'a>{
    match i{None=>None,Some(Inventory::Conflict)=>Some(Err(())),Some(Inventory::Keys(keys))=>Some(Ok(keys@))}
}
spec fn finish<'a,V:Catalog<'a>>(volumes:&V::Object,d:Data<'a>)->Outcome<'a>{
    if !independent::<V>(V::path_order(d.owners),d.owners) || d.ranges.dom().len()!=V::size(volumes)
        || !ranges_ok::<V>(V::volume_order(d.ranges)) || !V::sorted_graph(d.graph){None}
    else{Some(Ok(V::sorted(d.keys)))}
}
spec fn inventory_rows<'a,V:Catalog<'a>>(rows:&V::Object,volumes:&V::Object,xs:Pairs<'a,V>,d:Data<'a>)->Outcome<'a>
    decreases xs.len()
{
    if xs.len()==0{finish::<V>(volumes,d)}else{
        let (name,row)=xs[0];
        if !available(row,name@,volumes){None}else{
            let key=address(&row.field("key"@)).unwrap();
            let volume=address(&row.field("volume"@)).unwrap();
            let sha=address(&row.field("sha256"@)).unwrap();
            let size=row.field("bytes"@).number().unwrap();
            let offset=row.field("offset"@).number().unwrap();
            let deps=list(&row.field("deps"@)).unwrap();
            let paths=V::sorted(list(&row.field("paths"@)).unwrap());
            let content=(sha.spec_bytes(),size,paths);
            if d.contents.contains_key(key@) && d.contents[key@]!=content{Some(Err(()))}
            else{match claimable::<V>(d.owners,paths){
                None=>None,
                Some(owners)=>inventory_rows::<V>(rows,volumes,xs.drop_first(),Data{
                    owners,
                    ranges:appended(d.ranges,volume@,(offset,(offset+size) as u64)),
                    contents:d.contents.insert(key@,content),
                    graph:d.graph.insert(name@,retained::<V>(rows,deps,Seq::empty())),
                    keys:d.keys.push(key),
                }),
            }}
        }
    }
}
spec fn listed<'a,V:Catalog<'a>>(v:&'a V)->Outcome<'a>{
    if !(v.field("source"@).text() matches Some(s) && hexadecimal(s,40))
        || (v.schema() matches Some(t) && !matches_text(t,SCHEMA@)){None}
    else{match (v.field("targets"@).object(),v.field("volumes"@).object()){
        (Some(rows),Some(volumes))=>inventory_rows::<V>(rows,volumes,V::entries(rows),initial()),
        _=>None,
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures result(out)==finish::<V>(volumes,view::<V>(&input))))]
fn complete<'a, V: Catalog<'a>>(
    input: Collected<'a>,
    volumes: &V::Object,
) -> Option<Inventory<'a>> {
    let Collected {
        owners,
        mut ranges,
        graph,
        mut keys,
        ..
    } = input;
    if !separate_paths::<V>(&owners) {
        return None;
    }
    if V::count(&ranges) != V::length(volumes) {
        return None;
    }
    if !verify_ranges::<V>(&mut ranges) {
        return None;
    }
    if !V::order_graph(&graph) {
        return None;
    }
    V::sort(&mut keys);
    Some(Inventory::Keys(keys))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures result(out)==inventory_rows::<V>(rows,volumes,V::entries(rows),initial())))]
fn collect<'a, V: Catalog<'a>>(rows: &'a V::Object, volumes: &V::Object) -> Option<Inventory<'a>> {
    let mut c = V::start();
    let mut it = V::rows(rows);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant inventory_rows::<V>(rows,volumes,V::left(&it),view::<V>(&c))==inventory_rows::<V>(rows,volumes,V::entries(rows),initial()),
        decreases V::left(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::row(&mut it) else {
            return complete::<V>(c, volumes);
        };
        let Artifact {
            key,
            volume,
            sha,
            start,
            size,
            end,
            deps,
            paths,
        } = artifact(name.as_str(), row, volumes)?;
        if let Some(prior) = V::prior(&c.contents, key) {
            if !equal_bytes(prior.0.as_bytes(), sha.as_bytes())
                || prior.1 != size
                || !V::same(&prior.2, &paths)
            {
                return Some(Inventory::Conflict);
            }
        }
        V::save(&mut c.contents, key, sha, size, &paths);
        if !claim_all::<V>(&mut c.owners, &paths) {
            return None;
        }
        V::add(&mut c.ranges, volume, start, end);
        c.keys.push(key);
        V::link(&mut c.graph, name, local::<V>(rows, &deps));
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures result(out)==listed(index)))]
fn inventory<'a, V: Catalog<'a>>(index: &'a V) -> Option<Inventory<'a>> {
    if !lowercase_hex(index.at("source").string()?.as_bytes(), 40) {
        return None;
    }
    if let Some(schema) = index.schema_field() {
        if !equal(schema, SCHEMA) {
            return None;
        }
    }
    let rows = index.at("targets").table()?;
    let volumes = index.at("volumes").table()?;
    collect::<V>(rows, volumes)
}

// Validate the selected subset in its own right. Authentication of the
// original receipt belongs to discovery, not to this derived inventory.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == (listed(index) matches Some(Ok(_))),
))]
fn valid_selection<'a, V: Catalog<'a>>(index: &'a V) -> bool {
    matches!(inventory(index), Some(Inventory::Keys(_)))
}

const LIMIT: u64 = 128 * 1024 * 1024;
const CHECKPOINT: &str = "generation checkpoint: ";
#[cfg(verus_keep_ghost)]
verus! {
trait Input<P>:Sized{
    type Item:Field;
    type Reader;
    spec fn opened(self,path:P)->(Self,Result<Self::Reader,<Self::Item as Field>::Error>);
    spec fn parsed(self,r:Self::Reader,n:u64)->(Self,Result<Self::Item,<Self::Item as Field>::Error>);
    spec fn bytes(self,r:Self::Reader,n:u64)->(Self,Result<Vec<u8>,<Self::Item as Field>::Error>);
    spec fn checked(self,m:Self::Item,b:Seq<u8>)->(Self,Result<Option<Self::Item>,<Self::Item as Field>::Error>);
    spec fn printed(self,v:Option<Self::Item>)->Self;
    spec fn diagnostic(self,p:Seq<char>,e:<Self::Item as Field>::Error)->Self;
    fn open(&mut self,path:P)->(r:Result<Self::Reader,<Self::Item as Field>::Error>)
        ensures (*final(self),r)==old(self).opened(path);
    fn metadata(&mut self,r:Self::Reader,n:u64)->(x:Result<Self::Item,<Self::Item as Field>::Error>)
        ensures (*final(self),x)==old(self).parsed(r,n);
    fn read(&mut self,r:Self::Reader,n:u64)->(x:Result<Vec<u8>,<Self::Item as Field>::Error>)
        ensures (*final(self),x)==old(self).bytes(r,n);
    fn check(&mut self,m:&Self::Item,b:&[u8])->(r:Result<Option<Self::Item>,<Self::Item as Field>::Error>)
        ensures (*final(self),r)==old(self).checked(*m,b@);
    fn output(&mut self,v:Option<Self::Item>) ensures *final(self)==old(self).printed(v);
    fn failure(&mut self,p:&str,e:<Self::Item as Field>::Error)
        ensures *final(self)==old(self).diagnostic(p@,e);
}
spec fn verification<P,I:Input<P>>(io:I,descriptor:P,path:P)->(I,Result<Option<I::Item>,<I::Item as Field>::Error>){
    let (a,r)=io.opened(descriptor);
    match r{
        Err(e)=>(a,Err(e)),
        Ok(f)=>{
            let (b,r)=a.parsed(f,134217729);
            match r{
                Err(e)=>(b,Err(e)),
                Ok(m)=>{
                    let (c,r)=b.opened(path);
                    match r{
                        Err(e)=>(c,Err(e)),
                        Ok(g)=>{
                            let (d,r)=c.bytes(g,134217729);
                            match r{Err(e)=>(d,Err(e)),Ok(payload)=>d.checked(m,payload@)}
                        }
                    }
                }
            }
        }
    }
}
spec fn command<P,I:Input<P>>(io:I,descriptor:P,path:P)->(I,u8){
    let (after,r)=verification(io,descriptor,path);
    match r{Ok(v)=>(after.printed(v),0u8),Err(e)=>(after.diagnostic(CHECKPOINT@,e),1u8)}
}
}
#[cfg(not(verus_keep_ghost))]
trait Input<P>: Sized {
    type Item: Field;
    type Reader;
    fn open(&mut self, path: P) -> Result<Self::Reader, <Self::Item as Field>::Error>;
    fn metadata(
        &mut self,
        r: Self::Reader,
        n: u64,
    ) -> Result<Self::Item, <Self::Item as Field>::Error>;
    fn read(&mut self, r: Self::Reader, n: u64) -> Result<Vec<u8>, <Self::Item as Field>::Error>;
    fn check(
        &mut self,
        m: &Self::Item,
        b: &[u8],
    ) -> Result<Option<Self::Item>, <Self::Item as Field>::Error>;
    fn output(&mut self, v: Option<Self::Item>);
    fn failure(&mut self, p: &str, e: <Self::Item as Field>::Error);
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==verification(*old(io),descriptor,path)))]
fn verify<P, I: Input<P>>(
    descriptor: P,
    path: P,
    io: &mut I,
) -> Result<Option<I::Item>, <I::Item as Field>::Error> {
    let f = io.open(descriptor)?;
    let meta = io.metadata(f, LIMIT + 1)?;
    let g = io.open(path)?;
    let bytes = io.read(g, LIMIT + 1)?;
    io.check(&meta, &bytes)
}
#[cfg_attr(verus_keep_ghost,verus_spec(code=>ensures (*final(io),code)==command(*old(io),descriptor,path)))]
fn run<P, I: Input<P>>(descriptor: P, path: P, io: &mut I) -> u8 {
    match verify(descriptor, path, io) {
        Ok(v) => {
            io.output(v);
            0
        }
        Err(e) => {
            io.failure(CHECKPOINT, e);
            1
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::sparse_manifest::{ArrayReader, ObjectReader, unique_array, unique_object};
    use serde::{
        Deserialize, Deserializer,
        de::{self, MapAccess, SeqAccess, Visitor},
    };
    use serde_json::{Map, Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::BTreeSet, error::Error, ffi::OsStr, fmt, fs, io::Read, process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    // serde_json::Value alone keeps the last duplicate. Enforce uniqueness
    // even in extension objects that are not used by this reader.
    struct Unique(Value);
    impl<'de> Deserialize<'de> for Unique {
        // verus-boundary 101c998227a05048d9b8df634b7ec53d2ecda16bae924f79f1dfbce5f9132983 Direct serde tokens to the recursive index visitor and wrap the resulting JSON value.
        fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
            d.deserialize_any(Reader).map(Self)
        }
    }
    // Keep recursive decoding and the index diagnostic specific to this
    // visitor. The manifest reader supplies the duplicate-before-value order.
    struct IndexAccess<A>(A);
    impl<'de, M: MapAccess<'de>> ObjectReader<'de, Value, M::Error> for IndexAccess<M> {
        type Object = Map<String, Value>;
        // verus-boundary e85e1bbbc934a9545297326003fb1b6bc8d60504f8944f7308ac62466828b8bb Create an empty native serde_json object.
        fn empty() -> Self::Object {
            Map::new()
        }
        // verus-boundary 981865465ce0266d1099bf549f5b6b0adfbd049cf347338e8d79051de33669a6 Request the next decoded string key from serde without consuming its value.
        fn key(&mut self) -> std::result::Result<Option<String>, M::Error> {
            self.0.next_key::<String>()
        }
        // verus-boundary 8260f949b6f03fbede49127fb3ffc4b6f4f4755a9da86fc3c0b5556f6e52cf2a Read the pending value with the same recursive Unique visitor.
        fn value(&mut self) -> std::result::Result<Value, M::Error> {
            self.0.next_value::<Unique>().map(|u| u.0)
        }
        // verus-boundary 31f2ceb4ff835c8216822832aafa26f503549d80d5dd7f9df58487ac79ebf0d8 Observe native JSON map membership of the supplied decoded name.
        fn contains(object: &Self::Object, key: &String) -> bool {
            object.contains_key(key)
        }
        // verus-boundary d737bc1835017a8f0f67966311a85af0dc30d2713e15af9d2af3405baca406d9 Insert the supplied name and value into the native JSON object.
        fn insert(object: &mut Self::Object, key: String, value: Value) {
            object.insert(key, value);
        }
        // verus-boundary 0963ac2b143e7562d433a4114d3ec9a7b6f0e0fe23b4ebfeabad562c229c6ee1 Construct the original serde diagnostic for a repeated index name.
        fn duplicate(_: &String) -> M::Error {
            de::Error::custom("duplicate index field")
        }
    }
    impl<'de, S: SeqAccess<'de>> ArrayReader<'de, Value, S::Error> for IndexAccess<S> {
        // verus-boundary 4f227b2a8835c1b6a36de63124ac3b13dff3397d56f7681f69e064d0dc8006a8 Read one recursively decoded element or the original array error from serde.
        fn element(&mut self) -> std::result::Result<Option<Value>, S::Error> {
            self.0.next_element::<Unique>().map(|v| v.map(|u| u.0))
        }
    }
    struct Reader;
    impl<'de> Visitor<'de> for Reader {
        type Value = Value;
        // verus-boundary 1a6bfa6340fd03735c5ba2218726bd2b853643a64ea54917a543ccf7bddf8ddd Write the original index value description to the native formatter.
        fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
            f.write_str("a unique-key JSON value")
        }
        // verus-boundary 66eed64409d3f4b2c81f670078a4cda1d21521032d444cadd2e785b080d1b956 Forward the index map adapter to the verified unique_object traversal and wrap its result.
        fn visit_map<M: MapAccess<'de>>(self, m: M) -> std::result::Result<Value, M::Error> {
            unique_object::<Value, M::Error, _>(&mut IndexAccess(m)).map(Value::Object)
        }
        // verus-boundary d62e28c473e4c10ac6a9bd49d2aef43a20fe66ede8bb6c6178a1c064eea47cae Forward the index array adapter to the verified unique_array traversal and wrap its result.
        fn visit_seq<S: SeqAccess<'de>>(self, s: S) -> std::result::Result<Value, S::Error> {
            unique_array::<Value, S::Error, _>(&mut IndexAccess(s)).map(Value::Array)
        }
        // verus-boundary e0e4f9a8b081ba2f160749ee382969af5d12fd56fdba8af6bea0a4348444fb08 Construct the native serde_json string.
        fn visit_str<E: de::Error>(self, s: &str) -> std::result::Result<Value, E> {
            Ok(json!(s))
        }
        // verus-boundary eee4ee0429aeb18b65f60f816f2eedaa55e8679f02083100fa57393be8e7a843 Use the native serde_json unsigned integer conversion.
        fn visit_u64<E: de::Error>(self, n: u64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        // verus-boundary 54479f2906df48fc59dc41334c2a0b2c79a404fd56af97b86c9658bd7dba57b5 Use the native serde_json signed integer conversion.
        fn visit_i64<E: de::Error>(self, n: i64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        // verus-boundary 7305716a5e89d325afd4165640d0adedae15c495f87ab9db85782bddc74ad380 Use the native serde_json floating point conversion.
        fn visit_f64<E: de::Error>(self, n: f64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        // verus-boundary 0821f79d9295a2a3ade603809db310b26910afa5a1288b0abf0048e7c515410a Use the native serde_json boolean conversion.
        fn visit_bool<E: de::Error>(self, b: bool) -> std::result::Result<Value, E> {
            Ok(json!(b))
        }
        // verus-boundary b36156a437a1f4144ac32750e839019e1ee7186b8838f083de6b59a2c69af1b5 Return the JSON null token for a unit value.
        fn visit_unit<E: de::Error>(self) -> std::result::Result<Value, E> {
            Ok(Value::Null)
        }
    }

    impl Field for Value {
        type Error = Box<dyn Error>;
        // verus-boundary 5dfbbfc86e57d1566e500706a70516686a9be8c8cc6391468554f8edfe251f7b Borrow a JSON string without converting other JSON types.
        fn string(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary 5d5dc384f074c55cf1348c07e5b41cbc17939ec4112d5a129fabcefc5442bf36 Borrow the native JSON array as a slice.
        fn elements(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary e29680ffe243fa81e430662529b4f1603d751b024f2c6dda8d61fa8278b641b8 Convert the supplied static message to the original boxed error.
        fn error(s: &'static str) -> Self::Error {
            s.into()
        }
    }
    impl Table for Value {
        type Object = Map<String, Value>;
        // verus-boundary 6fa5e8db7bd6594963186a712efa0d2b714d48528a35b3914c30cb51f98040a8 Borrow a native unsigned integer from the serde_json value.
        fn uint(&self) -> Option<u64> {
            self.as_u64()
        }
        // verus-boundary 3325393720fead4de6b2e78a2aa069dec22f46ecdebc1750b8047c95988a9cb0 Observe the native JSON object, if present.
        fn table(&self) -> Option<&Map<String, Value>> {
            self.as_object()
        }
        // verus-boundary 3aa60240c44cc7f34c515727e91900b80a031db4ed450aac51895520676ad964 Look up the supplied volume name in the native JSON map.
        fn get<'a>(m: &'a Map<String, Value>, k: &str) -> Option<&'a Self> {
            m.get(k)
        }
        // verus-boundary bfe2d896a8a8e6df83fa58f31b7a4ebaa546bb7de6a17fe82b2517a8d366f6c2 Count distinct strings in the original native BTreeSet.
        fn count_distinct(xs: &[&str]) -> usize {
            xs.iter().collect::<BTreeSet<_>>().len()
        }
    }
    impl Paths for Value {
        // verus-boundary e59756637f0873cef4a2006a2c6d2637a3d52aa3e3d270b7bb51851aa38f20be Borrow the slash-separated components using native str::split.
        fn components(s: &str) -> Components<'_> {
            s.split('/')
        }
        // verus-boundary 3954156748ef478fa383b3caea392f47692cb4a5c9ee76362efb39053ea88647 Observe one component or exhaustion from the borrowed iterator.
        fn part<'a>(it: &mut Components<'a>) -> Option<&'a str> {
            it.next()
        }
        // verus-boundary a492b1a0faeeafd487a3384ad8f4fa17d5813ad39f05ca9bd0da08fda1ca8773 Borrow the original string with its slash match iterator.
        fn prefixes(s: &str) -> Prefixes<'_> {
            (s, s.match_indices('/'))
        }
        // verus-boundary cb43b6b15681e17d629ab5d744a66523b7e10b6214bc1dac8cbbdb9260f84720 Observe the next native slash prefix at the matched byte boundary.
        fn prefix<'a>(it: &mut Prefixes<'a>) -> Option<&'a str> {
            it.1.next().map(|(i, _)| &it.0[..i])
        }
        // verus-boundary 4298f51d9253022ac25f5c16383ae380efa5677b42502c22b5af72e99ac8a21e Observe the fresh-key flag returned by native BTreeSet insertion.
        fn claim<'a>(o: &mut Owners<'a>, s: &'a str) -> bool {
            o.insert(s)
        }
        // verus-boundary 1d76e53a38b4383ea2bd5ac550f1a7a953e43802c12d0fb970317e172e132174 Check native membership for a borrowed prefix.
        fn contains(o: &Owners, s: &str) -> bool {
            o.contains(s)
        }
        // verus-boundary 780b748c54bf5b508bd65cfea6910944b87aa3ae9d1c615ae4810a60cb7055ec Borrow the ordered set iterator over claimed paths.
        fn iter<'a, 'b>(o: &'a Owners<'b>) -> OwnedPaths<'a, 'b> {
            o.iter()
        }
        // verus-boundary 3cd3063cada0c784221306455b04ad4d703ed80adb87301182a491f6989d2ddb Observe one path from the native set iterator.
        fn next<'a, 'b>(it: &mut OwnedPaths<'a, 'b>) -> Option<&'b str> {
            it.next().copied()
        }
    }
    impl Layout for Value {
        // verus-boundary f7f10af54b6e5a342f6462115be4054fde6d5f9e7ae5b2721072bdaccc33655f Borrow range lists in the native volume map order.
        fn groups<'a, 'b>(m: &'a mut Ranges<'b>) -> Groups<'a, 'b> {
            m.values_mut()
        }
        // verus-boundary 81b89fc9fa7aa241c9d7fc9f41a01ba649f8eaf0ef088e9b48bb1ddc5b101c9a Advance the mutable values iterator by one volume.
        fn group<'a, 'b>(it: &mut Groups<'a, 'b>) -> Option<&'a mut Frames> {
            it.next()
        }
        // verus-boundary 43fad99fcc989cc56f852377e09fb9c5e19c0c962f15efe8d71f2a33e8963293 Apply the original native pair sort by start then end offset.
        fn order(f: &mut Frames) {
            f.sort_unstable()
        }
        // verus-boundary 30ec288ff65f8aef885b73aaed15aaeb073f71a52ecaa87291770c06afbf833e Copy the borrowed dependency name into a native string.
        fn owned(s: &str) -> String {
            s.to_owned()
        }
        // verus-boundary 2773d2dc2e374cee7bf884d881aa8526fe50b75b236a15e104dad0995b9ac2f1 Read membership of a supplied dependency in the native target map.
        fn includes(m: &Map<String, Value>, s: &str) -> bool {
            m.contains_key(s)
        }
    }
    impl<'a> Catalog<'a> for Value {
        type Iter = serde_json::map::Iter<'a>;
        // verus-boundary 8b635ea45fd9d9b94fcc2f1f7768325b0d67a257487787ff69e36d8e63674037 Read the optional schema property with serde_json Value::get.
        fn schema_field(&self) -> Option<&Self> {
            self.get("schema")
        }
        // verus-boundary 298f338d537f05513597edbddc53eeaadfaa604351d40dd69516539b439faf6d Borrow the serde_json map iterator in the original input order.
        fn rows(m: &'a Map<String, Value>) -> Self::Iter {
            m.iter()
        }
        // verus-boundary faed85473c652f06ab34e2a876731d9bafe487ee237adff02225d8c9bb3fd40b Advance the native row iterator by one target or observe exhaustion.
        fn row(it: &mut Self::Iter) -> Option<(&'a String, &'a Self)> {
            it.next()
        }
        // verus-boundary 8486ac2d550f1bed361eec29f620f756fcfbaf9c4600cd40ac2fccec1c369914 Construct the original empty maps, path set and output key vector.
        fn start() -> Collected<'a> {
            Collected {
                ranges: Ranges::new(),
                owners: Owners::new(),
                contents: Contents::new(),
                graph: Graph::new(),
                keys: Vec::new(),
            }
        }
        // verus-boundary e7293cdb69a9a14bbe4d9ebca7bd3968fd651671e3f29819af087385b734794a Borrow the previously stored native content tuple by input key.
        fn prior<'b>(m: &'b Contents<'a>, k: &str) -> Option<&'b Content<'a>> {
            m.get(k)
        }
        // verus-boundary 4f6cf2f8f253aafa7abff2bdab80ca90511701e05c952238f937377296b150b7 Insert the supplied digest, length and cloned path list into the native map.
        fn save(m: &mut Contents<'a>, k: &'a str, sha: &'a str, n: u64, p: &Vec<&'a str>) {
            m.insert(k, (sha, n, p.clone()));
        }
        // verus-boundary 50c256315ba04b0018a7d841b1b4226b306ad98a84d2d7694a4ac405fbc59edd Append the supplied range in its native per-volume vector.
        fn add(m: &mut Ranges<'a>, k: &'a str, a: u64, b: u64) {
            m.entry(k).or_default().push((a, b))
        }
        // verus-boundary 24e7f71b867641bd57b695a8c96f09dd939071526f3d0f573f9d5adbed83f6ec Insert the supplied target and local dependency vector into the native graph.
        fn link(g: &mut Graph, name: &String, deps: Vec<String>) {
            g.insert(name.clone(), deps);
        }
        // verus-boundary 6beb2f71be994a29b88b2bbc2c23ced43331a31fa1cfa11622aa31fef84d553f Observe the native volume map length.
        fn count(m: &Ranges) -> usize {
            m.len()
        }
        // verus-boundary 686259f6b671b9bf517efee8f7b5cf993bd631b2a5bdb5d15cc0f60e1d1925d9 Observe the original JSON object length.
        fn length(m: &Map<String, Value>) -> usize {
            m.len()
        }
        // verus-boundary 3815852e079f0536d712db691dca961e3de074164d2ed69066da810c2b121576 Forward the local target graph to compiler_keys::dependency_order and expose its Result status.
        fn order_graph(g: &Graph) -> bool {
            crate::compiler_keys::runtime::dependency_order(g).is_ok()
        }
    }
    impl Receipt for Value {
        // verus-boundary 756de0146ed854cd3b43c8cf4f3f4da2f5a129c0114bcd3df3f8bb110f7d7afb Borrow the named serde JSON field using original indexing.
        fn at(&self, k: &str) -> &Self {
            &self[k]
        }
        // verus-boundary dfcee7a8eb5b99ff20d639c4839465432aa7ad4dc29bc40454302386face6e3b Compute the original lowercase SHA-256 digest with sha2.
        fn sha(bytes: &[u8]) -> String {
            format!("{:x}", Sha256::digest(bytes))
        }
        // verus-boundary 0681aed9442c7b032287ec0fc4bc57503264100aa18ff73731767842088ea8fb Deserialize the unique-key payload and discard serde errors as in the original reader.
        fn parse(bytes: &[u8]) -> Option<Self> {
            serde_json::from_slice::<Unique>(bytes).ok().map(|u| u.0)
        }
        // verus-boundary c381d7830935994608f4cac6d20c7bc1a953faca6657cfc1aec749664739ae0c Use the original lexicographic slice sort on borrowed string contents.
        fn sort(xs: &mut Vec<&str>) {
            xs.sort_unstable()
        }
        // verus-boundary d7bd9427f41a3ff050b5cbc4fec8e0a131661a8933a21091340b8e80d03b5d55 Observe native slice equality including order and duplicates.
        fn same(a: &[&str], b: &[&str]) -> bool {
            a == b
        }
    }
    impl<L: FnOnce(&str, &str) -> Result<Value>> Lookup<Value> for L {
        // verus-boundary 00e48ddf4b571e59c32da09a49468827c3d922497d98c5ee75e2cd71b0294631 Invoke the caller-supplied run and attempt lookup once with both original identifiers.
        fn lookup(self, r: &str, a: &str) -> Result<Value> {
            self(r, a)
        }
    }
    // verus-boundary 3cfe461a272938dc01a627c97379b409f3134d2b79a2b6c06dcf3ad57990c401 Bind the native reader and compile-time repository and branch to the verified index checks.
    pub(crate) fn read_index(
        meta: &Value,
        bytes: &[u8],
        lookup: impl FnOnce(&str, &str) -> Result<Value>,
    ) -> Result<Option<Value>> {
        super::read_index(
            meta,
            bytes,
            lookup,
            crate::publication_policy::REPO,
            crate::publication_policy::BRANCH,
        )
    }
    // verus-boundary 14dde613f8c1c4a22eae4507810213ced5328d6537f040f3d96d34d70bff2e5e Supply the native JSON table to the verified legacy inventory traversal.
    pub(crate) fn valid_selection(index: &Value) -> bool {
        super::valid_selection(index)
    }

    struct Native;
    impl Input<&OsStr> for Native {
        type Item = Value;
        type Reader = fs::File;
        // verus-boundary bed5cd7084e77aa3803758fe64ddedcb28e0df3b2662fdacc59e5a0ec54f1012 Open the supplied native path and preserve the file error.
        fn open(&mut self, path: &OsStr) -> Result<fs::File> {
            Ok(fs::File::open(path)?)
        }
        // verus-boundary 8e542647e7a5333b5c9861540ce688257dc5f73649faf4357c54e274d4ab8e7f Apply the given read limit and deserialize the original unique-key descriptor via serde.
        fn metadata(&mut self, file: fs::File, n: u64) -> Result<Value> {
            Ok(serde_json::from_reader::<_, Unique>(file.take(n))?.0)
        }
        // verus-boundary b4ff709de6697e693443730a0f22bee07399c4e239280005699480d1db37ddec Read to the supplied limit with std::io and preserve the I/O error.
        fn read(&mut self, file: fs::File, n: u64) -> Result<Vec<u8>> {
            let mut bytes = Vec::new();
            file.take(n).read_to_end(&mut bytes)?;
            Ok(bytes)
        }
        // verus-boundary 57de1426dd16b8ed42f20a58ad715458aedb29c457e99f68b9c046edf4c3455c Delegate to read_index using the original descriptor run as the local lookup.
        fn check(&mut self, m: &Value, b: &[u8]) -> Result<Option<Value>> {
            read_index(m, b, |_, _| Ok(m["run"].clone()))
        }
        // verus-boundary f2daeb718a5bce53ccc7cdab48fb041d9c7f0199803e2a9e64a1e58df300827e Write the serde JSON option, including null, with a trailing newline.
        fn output(&mut self, v: Option<Value>) {
            println!("{}", json!(v));
        }
        // verus-boundary 5c0a8b2d481893bf79ab7c5c6ef6057dc38ef2d0040310734f20d5ab55ceba05 Write the supplied diagnostic prefix and native error to stderr with a newline.
        fn failure(&mut self, prefix: &str, e: Box<dyn Error>) {
            eprintln!("{prefix}{e}");
        }
    }
    // verus-boundary 500e41c77d1a5be843915ab4576753ce422ba4bfc0295603ba730e5825443545 Bind the original native OS paths and convert the verified exit byte to ExitCode.
    pub fn run(descriptor: &OsStr, path: &OsStr) -> ExitCode {
        ExitCode::from(super::run(descriptor, path, &mut Native))
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn index_fields_require_exact_digest_and_preserve_string_order() {
            let d = "0e".repeat(32);
            assert_eq!(digest(&json!(d)), Some(d.as_str()));
            for bad in [
                json!(d.to_uppercase()),
                json!("a".repeat(63)),
                json!("a".repeat(65)),
                json!(["f".repeat(64)]),
                json!(0),
            ] {
                assert_eq!(digest(&bad), None);
            }
            assert_eq!(strings(&json!([])), Some(vec![]));
            assert_eq!(
                strings(&json!(["b", "", "α", "b"])),
                Some(vec!["b", "", "α", "b"])
            );
            for bad in [
                json!("a"),
                json!(["ok", null]),
                json!(["ok", 2]),
                json!([[]]),
            ] {
                assert_eq!(strings(&bad), None);
            }
        }
        #[test]
        fn producer_ids_accept_unbounded_decimal_text_but_never_zero_or_leading_zero() {
            for id in ["1", "10", "18446744073709551616000000000000000"] {
                assert_eq!(valid_id(&json!(id)).unwrap(), id);
            }
            for bad in [
                json!(0),
                json!(1),
                Value::Null,
                json!(""),
                json!("0"),
                json!("01"),
                json!("-1"),
                json!("+1"),
                json!("1 "),
                json!("2０"),
            ] {
                assert_eq!(
                    valid_id(&bad).unwrap_err().to_string(),
                    "invalid checkpoint producer"
                );
            }
        }
        struct Files {
            descriptor: Result<Vec<u8>>,
            payload: Result<Vec<u8>>,
            events: Vec<String>,
        }
        impl Input<&OsStr> for Files {
            type Item = Value;
            type Reader = std::io::Cursor<Vec<u8>>;
            fn open(&mut self, path: &OsStr) -> Result<Self::Reader> {
                let p = path.to_str().unwrap();
                self.events.push(format!("open {p}"));
                let bytes = match p {
                    "meta" => &mut self.descriptor,
                    "payload" => &mut self.payload,
                    _ => panic!("unexpected path"),
                };
                std::mem::replace(bytes, Err("reopened".into())).map(std::io::Cursor::new)
            }
            fn metadata(&mut self, file: Self::Reader, n: u64) -> Result<Value> {
                self.events.push(format!("metadata {n}"));
                Ok(serde_json::from_reader::<_, Unique>(file.take(n))?.0)
            }
            fn read(&mut self, file: Self::Reader, n: u64) -> Result<Vec<u8>> {
                self.events.push(format!("read {n}"));
                Ok(file.take(n).bytes().collect::<std::io::Result<_>>()?)
            }
            fn check(&mut self, m: &Value, b: &[u8]) -> Result<Option<Value>> {
                self.events.push("check".into());
                read_index(m, b, |_, _| Ok(m["run"].clone()))
            }
            fn output(&mut self, v: Option<Value>) {
                self.events.push(format!("stdout {}\n", json!(v)))
            }
            fn failure(&mut self, prefix: &str, e: Box<dyn Error>) {
                self.events.push(format!("stderr {prefix}{e}\n"))
            }
        }
        fn invoke_files(
            descriptor: Result<Vec<u8>>,
            payload: Result<Vec<u8>>,
        ) -> (u8, Vec<String>) {
            let mut files = Files {
                descriptor,
                payload,
                events: vec![],
            };
            let code = super::super::run(OsStr::new("meta"), OsStr::new("payload"), &mut files);
            (code, files.events)
        }
        #[test]
        fn receipt_cli_never_reads_the_payload_after_a_descriptor_failure() {
            let (code, events) = invoke_files(
                Err("missing descriptor".into()),
                Err("missing payload".into()),
            );
            assert_eq!(code, 1);
            assert_eq!(
                events,
                [
                    "open meta",
                    "stderr generation checkpoint: missing descriptor\n"
                ]
            );
            let (code, events) = invoke_files(
                Ok(br#"{"run":1,"run":}"#.to_vec()),
                Err("missing payload".into()),
            );
            assert_eq!(code, 1);
            assert_eq!(&events[..2], ["open meta", "metadata 134217729"]);
            assert_eq!(events.len(), 3);
            assert!(events[2].starts_with("stderr generation checkpoint: duplicate index field"));
        }
        #[test]
        fn receipt_cli_bounds_both_reads_and_distinguishes_miss_from_io_failure() {
            let (code, events) = invoke_files(Ok(b"{}".to_vec()), Err("unreadable".into()));
            assert_eq!(code, 1);
            assert_eq!(
                events,
                [
                    "open meta",
                    "metadata 134217729",
                    "open payload",
                    "stderr generation checkpoint: unreadable\n"
                ]
            );
            let (code, events) = invoke_files(Ok(b"{}".to_vec()), Ok(b"not json".to_vec()));
            assert_eq!(code, 0);
            assert_eq!(
                events,
                [
                    "open meta",
                    "metadata 134217729",
                    "open payload",
                    "read 134217729",
                    "check",
                    "stdout null\n"
                ]
            );
        }
        fn checkpoint() -> Value {
            let volume = "5".repeat(64);
            json!({"producer":{"run":"1","attempt":"2"},"source":"b".repeat(40),"volumes":{(volume.clone()):8},
                "targets":{"A":{"key":"1".repeat(64),"deps":["Unavailable"],"paths":["A"],"volume":volume,"sha256":"a".repeat(64),"bytes":4,"offset":0},
                "B":{"key":"2".repeat(64),"deps":["A"],"paths":["B"],"volume":volume,"sha256":"b".repeat(64),"bytes":4,"offset":4}}})
        }
        fn advertised(bytes: &[u8]) -> Value {
            json!({"source":"b".repeat(40),"digest":format!("{:x}",Sha256::digest(bytes)),
                "advertised":["2".repeat(64),"1".repeat(64)],
                "run":{"repository":{"full_name":crate::publication_policy::REPO},"event":"schedule",
                "head_branch":crate::publication_policy::BRANCH,"path":".github/workflows/cache-release-publish.yml"}})
        }
        #[test]
        fn receipt_stops_before_lookup_for_bad_bytes_keys_or_producer() {
            let index = checkpoint();
            let bytes = index.to_string().into_bytes();
            let reject = |_: &str, _: &str| -> Result<Value> { panic!("publisher queried") };
            let duplicate = index
                .to_string()
                .replace(r#""offset":0"#, r#""offset":0,"offset":0"#);
            let duplicate = duplicate.as_bytes();
            assert!(
                read_index(&advertised(duplicate), duplicate, reject)
                    .unwrap()
                    .is_none()
            );
            let mut meta = advertised(&bytes);
            meta["digest"] = json!("0".repeat(64));
            assert!(read_index(&meta, &bytes, reject).unwrap().is_none());
            for a in [
                json!([]),
                json!(["1".repeat(64)]),
                json!(["1".repeat(64), "1".repeat(64)]),
                json!([null]),
            ] {
                let mut meta = advertised(&bytes);
                meta["advertised"] = a;
                assert!(read_index(&meta, &bytes, reject).unwrap().is_none());
            }
            for bad in [
                json!({"run":"0","attempt":"2"}),
                json!({"run":"1","attempt":2}),
            ] {
                let mut input = index.clone();
                input["producer"] = bad;
                let payload = input.to_string();
                let bytes = payload.as_bytes();
                assert_eq!(
                    read_index(&advertised(bytes), bytes, reject)
                        .unwrap_err()
                        .to_string(),
                    "invalid checkpoint producer"
                );
            }
            let mut conflict = index;
            conflict["targets"]["B"]["key"] = json!("1".repeat(64));
            let bytes = conflict.to_string().into_bytes();
            let mut meta = advertised(&bytes);
            meta["advertised"] = Value::Null;
            assert_eq!(
                read_index(&meta, &bytes, reject).unwrap_err().to_string(),
                "conflicting artifacts for one input key"
            );
        }
        #[test]
        fn receipt_binds_publisher_event_branch_and_source_after_ordered_lookup() {
            let index = checkpoint();
            let bytes = index.to_string().into_bytes();
            let meta = advertised(&bytes);
            for event in ["schedule", "workflow_dispatch"] {
                let mut run = meta["run"].clone();
                run["event"] = json!(event);
                let mut calls = vec![];
                assert_eq!(
                    read_index(&meta, &bytes, |r, a| {
                        calls.push((r.to_owned(), a.to_owned()));
                        Ok(run)
                    })
                    .unwrap(),
                    Some(index.clone())
                );
                assert_eq!(calls, [("1".to_owned(), "2".to_owned())]);
            }
            for field in ["event", "head_branch", "path", "repository"] {
                let mut run = meta["run"].clone();
                run[field] = Value::Null;
                assert_eq!(
                    read_index(&meta, &bytes, |_, _| Ok(run))
                        .unwrap_err()
                        .to_string(),
                    "untrusted checkpoint producer"
                );
            }
            let mut wrong = meta.clone();
            wrong["source"] = json!("e".repeat(40));
            assert_eq!(
                read_index(&wrong, &bytes, |_, _| Ok(meta["run"].clone()))
                    .unwrap_err()
                    .to_string(),
                "untrusted checkpoint producer"
            );
            wrong["source"] = Value::Null;
            assert_eq!(
                read_index(&wrong, &bytes, |_, _| Err("lookup failed".into()))
                    .unwrap_err()
                    .to_string(),
                "lookup failed"
            );
            assert_eq!(
                read_index(&wrong, &bytes, |_, _| Ok(Value::Null))
                    .unwrap_err()
                    .to_string(),
                "missing advertised source"
            );
            let (code, events) = invoke_files(Ok(meta.to_string().into_bytes()), Ok(bytes));
            assert_eq!(code, 0);
            assert_eq!(events.last(), Some(&format!("stdout {index}\n")));
        }
        #[test]
        fn inventory_checks_original_frame_boundaries_and_rejects_invalid_rows() {
            let mut index = checkpoint();
            let volume = "5".repeat(64);
            for (k, v) in [
                ("offset", json!(3)),
                ("bytes", json!(0)),
                ("offset", json!(u64::MAX)),
                ("bytes", json!(u64::MAX)),
                ("key", json!("C".repeat(64))),
                ("volume", json!("a".repeat(64))),
                ("sha256", Value::Null),
                ("paths", json!([])),
                ("paths", json!([1])),
                ("deps", json!(["A", "A"])),
                ("deps", json!([null])),
            ] {
                let mut wrong = index.clone();
                wrong["targets"]["B"][k] = v;
                assert!(inventory(&wrong).is_none(), "{wrong}");
            }
            index["volumes"][&volume] = json!(1_610_612_736u64);
            index["targets"]["B"]["offset"] = json!(1_610_612_732u64);
            assert!(matches!(inventory(&index), Some(Inventory::Keys(_))));
            index["volumes"][&volume] = json!(1_610_612_737u64);
            assert!(inventory(&index).is_none());
        }
        #[test]
        fn inventory_distinguishes_same_content_in_different_order_from_a_conflict() {
            let mut index = checkpoint();
            index["targets"]["A"]["paths"] = json!(["z", "x"]);
            index["targets"]["B"]["paths"] = json!(["x", "z"]);
            index["targets"]["B"]["key"] = json!("1".repeat(64));
            index["targets"]["B"]["sha256"] = json!("a".repeat(64));
            assert!(
                inventory(&index).is_none(),
                "same content but repeated owners"
            );
            index["targets"]["B"]["paths"] = json!(["x", ".."]);
            assert!(
                matches!(inventory(&index), Some(Inventory::Conflict)),
                "conflict before path validity"
            );
            index["targets"]["B"]["deps"] = json!(["A", "A"]);
            assert!(
                inventory(&index).is_none(),
                "duplicate deps before conflict"
            );
        }
        #[test]
        fn inventory_rejects_aliased_paths_uncovered_volumes_and_local_cycles() {
            let index = checkpoint();
            for path in ["", "/B", "B/", "B//C", "B/./C", "../B", "A", "A/B"] {
                let mut bad = index.clone();
                bad["targets"]["B"]["paths"] = json!([path]);
                assert!(inventory(&bad).is_none(), "{path}");
            }
            let mut good = index.clone();
            good["targets"]["B"]["paths"] = json!(["α/β", "a..b", "A.b"]);
            assert!(matches!(inventory(&good), Some(Inventory::Keys(_))));
            good["targets"]["A"]["deps"] = json!(["B"]);
            assert!(inventory(&good).is_none());
            let mut extra = index.clone();
            extra["volumes"]["unused"] = json!(8);
            assert!(inventory(&extra).is_none());
            let mut wrong = index;
            wrong["schema"] = Value::Null;
            assert!(inventory(&wrong).is_none());
            wrong["schema"] = json!("lean-cache-generation-v1");
            assert!(matches!(inventory(&wrong), Some(Inventory::Keys(_))));
        }
        #[test]
        fn inventory_compares_offsets_after_sort_and_checks_every_volume() {
            let mut index = checkpoint();
            index["targets"]["B"]["offset"] = json!(0);
            index["targets"]["A"]["offset"] = json!(4);
            assert!(matches!(inventory(&index), Some(Inventory::Keys(_))));
            index["targets"]["A"]["offset"] = json!(3);
            assert!(inventory(&index).is_none());
            let second = "6".repeat(64);
            index["volumes"][&second] = json!(8);
            index["targets"]["A"]["volume"] = json!(second);
            assert!(matches!(inventory(&index), Some(Inventory::Keys(_))));
            index["targets"]["C"] = index["targets"]["A"].clone();
            index["targets"]["C"]["key"] = json!("3".repeat(64));
            index["targets"]["C"]["paths"] = json!(["C"]);
            assert!(inventory(&index).is_none());
        }
        #[test]
        fn local_dependencies_keep_input_order_and_drop_only_external_names() {
            let index = checkpoint();
            let rows = index["targets"].as_object().unwrap();
            assert_eq!(local::<Value>(rows, &["B", "External", "A"]), ["B", "A"]);
            assert!(local::<Value>(rows, &["External"]).is_empty());
            let mut cyclic = index;
            cyclic["targets"]["B"]["deps"] = json!(["External", "B"]);
            assert!(inventory(&cyclic).is_none());
        }
        #[test]
        fn inventory_rejects_missing_maps_unused_volumes_and_malformed_sources() {
            let mut index = checkpoint();
            for (key, value) in [
                ("source", json!("A".repeat(40))),
                ("schema", json!("lean-cache-generation-v2")),
                ("targets", json!([])),
                ("volumes", Value::Null),
            ] {
                let mut wrong = index.clone();
                wrong[key] = value;
                assert!(inventory(&wrong).is_none());
            }
            index["targets"] = json!({});
            assert!(inventory(&index).is_none());
            index["volumes"] = json!({});
            assert!(matches!(inventory(&index),Some(Inventory::Keys(k)) if k.is_empty()));
        }
        #[test]
        fn inventory_keeps_the_first_invalid_row_or_content_conflict_and_sorted_keys() {
            let mut index = checkpoint();
            index["targets"]["A"]["key"] = json!("3".repeat(64));
            let Some(Inventory::Keys(k)) = inventory(&index) else {
                panic!("valid index")
            };
            assert_eq!(k, ["2".repeat(64), "3".repeat(64)]);
            index["targets"]["B"]["key"] = json!("3".repeat(64));
            index["targets"]["Z"] = Value::Null;
            assert!(matches!(inventory(&index), Some(Inventory::Conflict)));
            index["targets"]["0"] = Value::Null;
            assert!(inventory(&index).is_none());
        }
        #[test]
        fn unique_rejects_decoded_duplicate_names_before_reading_the_second_value() {
            for text in [
                r#"{"x":1,"x":2}"#,
                r#"{"offset":0,"off\u0073et":}"#,
                r#"{"extension":[{},{"name":1,"name":2}]}"#,
            ] {
                let err = serde_json::from_str::<Unique>(text).err().unwrap();
                assert!(
                    err.to_string().starts_with("duplicate index field"),
                    "{err}"
                );
            }
            for bad in [r#"{"x":}"#, r#"{"x":0,"y":[}"#, r#"{"x":1,2:1}"#] {
                let err = serde_json::from_str::<Unique>(bad).err().unwrap();
                assert!(!err.to_string().contains("duplicate index field"), "{err}");
            }
        }
        #[test]
        fn unique_preserves_nested_values_and_the_original_type_diagnostic() {
            let text = r#"{"nested":[{"x":"\u2603"},{"x":null},[1,-1,1.25,true,false],18446744073709551615]}"#;
            let Unique(decoded) = serde_json::from_str(text).unwrap();
            assert_eq!(decoded, serde_json::from_str::<Value>(text).unwrap());
            let expected: &dyn de::Expected = &Reader;
            assert_eq!(expected.to_string(), "a unique-key JSON value");
        }
    }
}
