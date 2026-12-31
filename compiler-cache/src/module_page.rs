//! Release notes for verified compiler and report indexes.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == ((current_title && current_body) || (old_title && (old_body || old_without_link)))
))]
fn keep_page(
    current_title: bool,
    current_body: bool,
    old_title: bool,
    old_body: bool,
    old_without_link: bool,
) -> bool {
    (current_title && current_body) || (old_title && (old_body || old_without_link))
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count <= total, count <= limit, count == total || count == limit
))]
fn visible(total: usize, limit: usize) -> usize {
    if total < limit { total } else { limit }
}

// The manifest adapter supplies the original strip_prefix / split_once /
// split projections. A fourth component suffices to reject a longer stem.
pub(crate) struct Version<'a> {
    prefixed: bool,
    components: [&'a [u8]; 3],
    extra: bool,
    tag: Option<&'a [u8]>,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn component(bytes: Seq<u8>, tag: bool) -> bool {
    bytes.len() > 0 && forall|j:int| 0 <= j < bytes.len() ==> (
        48 <= (#[trigger] bytes[j]) <= 57 ||
        (tag && (65 <= bytes[j] <= 90 || 97 <= bytes[j] <= 122 || bytes[j] == 45 || bytes[j] == 46))
    )
}

pub(crate) closed spec fn release(v: &Version) -> bool {
    v.prefixed && (match v.tag { Some(t) => component(t@,true), None => true })
    && !v.extra
    && forall|j:int| 0 <= j < 3 ==> component((#[trigger] v.components@[j])@,false)
}

pub(crate) open spec fn revision(bytes: Seq<u8>) -> bool {
    bytes.len() == 40 && forall|j:int| 0 <= j < 40 ==>
        (48 <= (#[trigger] bytes[j]) <= 57 || 97 <= bytes[j] <= 102)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == component(bytes@,tag),
))]
fn version_component(bytes: &[u8], tag: bool) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i <= bytes.len(), bytes.len() > 0,
            forall|j:int| 0 <= j < i ==> (
                48 <= (#[trigger] bytes@[j]) <= 57 ||
                (tag && (65 <= bytes@[j] <= 90 || 97 <= bytes@[j] <= 122 || bytes@[j] == 45 || bytes@[j] == 46))
            ),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        let digit = b'0' <= b && b <= b'9';
        if !(digit
            || tag && (b'A' <= b && b <= b'Z' || b'a' <= b && b <= b'z' || b == b'.' || b == b'-'))
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == release(v)))]
pub(crate) fn version(v: &Version) -> bool {
    if !v.prefixed {
        return false;
    }
    if let Some(tag) = v.tag {
        if !version_component(tag, true) {
            return false;
        }
    }
    let parts = &v.components;
    !v.extra
        && version_component(parts[0], false)
        && version_component(parts[1], false)
        && version_component(parts[2], false)
}

#[cfg_attr(verus_keep_ghost,verus_spec(result => ensures
    !objects ==> result == Err::<usize,&str>("invalid package"),
    result is Ok ==> objects && result->Ok_0 < names.len() &&
        names@[result->Ok_0 as int]@ == "mathlib".spec_bytes() &&
        forall|j:int| 0 <= j < names.len() && j != result->Ok_0 ==>
            (#[trigger] names@[j])@ != "mathlib".spec_bytes(),
    objects && result is Err ==> result == Err::<usize,&str>("expected one mathlib package"),
))]
fn lock_index(objects: bool, names: &[&[u8]]) -> Result<usize, &'static str> {
    if !objects {
        return Err("invalid package");
    }
    match crate::publication_policy::resolved_mathlib(names) {
        Some(i) => Ok(i),
        None => Err("expected one mathlib package"),
    }
}

// Lake permits a Git lock without inputRev. Only the compiler can use the
// resolved commit as its shard prefix in that case. Keep explicit labels exact.
#[cfg_attr(verus_keep_ghost,verus_spec(result => ensures
    result == if !revision(rev.spec_bytes()) {
        Err::<&str,&str>("invalid mathlib revision")
    } else if compiler && git && url@ != ""@ && absent {
        Ok::<&str,&str>(rev)
    } else if release(parts) || input.spec_bytes() == rev.spec_bytes() {
        Ok::<&str,&str>(input)
    } else {
        Err::<&str,&str>("expected a mathlib release version")
    },
))]
fn mathlib_label<'a>(
    rev: &'a str,
    input: &'a str,
    parts: &Version,
    compiler: bool,
    git: bool,
    url: &str,
    absent: bool,
) -> Result<&'a str, &'static str> {
    if !crate::publication_policy::commit_id(rev.as_bytes()) {
        return Err("invalid mathlib revision");
    }
    if compiler && git && url != "" && absent {
        return Ok(rev);
    }
    if !version(parts)
        && !crate::publication_policy::approved_producer(input.as_bytes(), rev.as_bytes())
    {
        return Err("expected a mathlib release version");
    }
    Ok(input)
}

// This is a partition and shard filename prefix, never a revision or a release.
// It cannot collide with a validated commit or a v-prefixed Mathlib release.
const NO_PACKAGES: &str = "no-packages";

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires observe.requires(()),
    ensures
        !compiler || count != Some(0usize) ==> out == Ok::<Option<&str>,E>(None),
        compiler && count == Some(0usize) ==> match out {
            Ok(Some(key)) => key@ == "no-packages"@ && observe.ensures((),Ok((false,0usize))),
            Ok(None) => false,
            Err(e) => observe.ensures((),Err(e)) || (e == invalid &&
                exists |facts:(bool,usize)| #[trigger] observe.ensures((),Ok(facts))
                    && (facts.0 || facts.1 != 0)),
        },
))]
fn standalone<E, F: FnOnce() -> Result<(bool, usize), E>>(
    compiler: bool,
    count: Option<usize>,
    observe: F,
    invalid: E,
) -> Result<Option<&'static str>, E> {
    if !compiler || !matches!(count, Some(0)) {
        return Ok(None);
    }
    let (executable_config, requirements) = observe()?;
    if executable_config || requirements != 0 {
        return Err(invalid);
    }
    Ok(Some(NO_PACKAGES))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    match standalone {
        Some(id) => out == Ok::<&str,&str>(id),
        None => match resolved {
            Some(rev) => if revision(rev.spec_bytes()) { out == Ok::<&str,&str>(rev) }
                else { out == Err::<&str,&str>("invalid resolved mathlib revision") },
            None => out == Err::<&str,&str>("invalid resolved mathlib revision"),
        },
    },
))]
pub(crate) fn compiler_revision<'a>(
    standalone: Option<&'a str>,
    resolved: Option<&'a str>,
) -> Result<&'a str, &'static str> {
    if let Some(key) = standalone {
        return Ok(key);
    }
    if let Some(rev) = resolved {
        if crate::publication_policy::commit_id(rev.as_bytes()) {
            return Ok(rev);
        }
    }
    Err("invalid resolved mathlib revision")
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires locked.requires(()),
    ensures match standalone {
        Some(id) => out matches Ok((rev, prefix)) && rev@ == id@ && prefix@ == id@,
        None => locked.ensures((),out),
    },
))]
fn publication_pair<E, F: FnOnce() -> Result<(String, String), E>>(
    standalone: Option<&str>,
    locked: F,
) -> Result<(String, String), E> {
    match standalone {
        Some(key) => Ok((key.to_string(), key.to_string())),
        None => locked(),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn complete_lock(id:Option<&str>)->bool {
    id matches Some(s) && s.spec_bytes().len()==64 &&
        forall|i:int| 0<=i<64 ==> (48 <= (#[trigger] s.spec_bytes()[i]) <= 57 || 97 <= s.spec_bytes()[i] <= 102)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==complete_lock(id)))]
fn complete_lock_id(id: Option<&str>) -> bool {
    match id {
        Some(s) => crate::publication_policy::lowercase_hex(s.as_bytes(), 64),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == if same && rev@ != "no-packages"@ && !complete_lock(Some(rev)) { Some(input) } else { None },
))]
fn release_label(rev: &str, input: String, same: bool) -> Option<String> {
    if same && rev != NO_PACKAGES && !complete_lock_id(Some(rev)) {
        Some(input)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn groups(value:usize, right:nat) -> Seq<char>
    decreases value
{
    let leading = if value<10 {Seq::empty()} else {
        let more=groups(value/10,((right+1)%3) as nat);
        if right%3==2 {more.push(',')} else {more}
    };
    leading.push(((48+value%10) as u8) as char)
}
spec fn uppercase(n:u8)->char {
    (if n<10 {(48+n) as u8} else {(55+n) as u8}) as char
}
spec fn escaped(bytes:Seq<u8>,end:nat)->Seq<char>
    decreases end
{
    if end==0 {Seq::empty()} else {
        let prev=escaped(bytes,(end-1) as nat);
        let c=bytes[end-1];
        if 65<=c<=90 || 97<=c<=122 || 48<=c<=57 || c==45 || c==46 || c==95 || c==126 || c==47 {
            prev.push(c as char)
        } else {prev.push('%').push(uppercase(c/16)).push(uppercase(c%16))}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(text=>
    requires right<=2,
    ensures text@==groups(value,right as nat),
    decreases value,
))]
fn decimal_group(value: usize, right: u8) -> String {
    let mut text = if value < 10 {
        String::new()
    } else {
        let mut prefix = decimal_group(value / 10, (right + 1) % 3);
        if right == 2 {
            prefix.push(',');
        }
        prefix
    };
    text.push((b'0' + (value % 10) as u8) as char);
    text
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==groups(value,0)))]
fn grouped(value: usize) -> String {
    decimal_group(value, 0)
}

#[cfg_attr(verus_keep_ghost,verus_spec(c=>requires n<16,ensures c==uppercase(n)))]
fn hex(n: u8) -> char {
    (if n < 10 { n + b'0' } else { n + 55 }) as char
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==escaped(name.spec_bytes(),name.spec_bytes().len())))]
fn quote(name: &str) -> String {
    let bytes = name.as_bytes();
    let mut encoded = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(),encoded@==escaped(bytes@,i as nat),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' | b'-' | b'.' | b'_' | b'~' | b'/' => {
                encoded.push(b as char)
            }
            _ => {
                encoded.push('%');
                encoded.push(hex(b / 16));
                encoded.push(hex(b % 16));
            }
        }
        i += 1;
    }
    encoded
}

struct Page {
    title: String,
    navigation: String,
    content: String,
}
impl Page {
    #[cfg_attr(verus_keep_ghost,verus_spec(text=>ensures text@==
        if self.navigation@.len()==0 { self.content@ } else { self.navigation@+" · "@+self.content@ }
    ))]
    fn body(&self) -> String {
        if self.navigation.is_empty() {
            return self.content.clone();
        }
        let mut text = self.navigation.clone();
        text.push_str(" · ");
        text.push_str(&self.content);
        text
    }
}


type Sources<'a> = std::collections::BTreeMap<&'a str, (usize, usize)>;
type Source<'a> = (&'a str, (usize, usize));
type PageResult<V, T> = Result<T, <V as Fields>::Error>;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
type Totals=Map<Text,(usize,usize)>;
type Entries<'a,V>=Seq<(&'a str,&'a V)>;
trait Fields:Sized{
    type Error;
    spec fn message(s:Text)->Self::Error;
    spec fn field(&self,k:Text)->Option<&str>;
    spec fn present(&self,k:Text)->bool;
    spec fn size(&self)->Option<u64>;
    spec fn members(&self)->Option<usize>;
    spec fn targets(&self)->Option<usize>;
    spec fn removed<'a>(s:&'a str,suffix:Text)->&'a str;
    spec fn segments(s:&str)->Version<'_>;
    spec fn part(s:&str)->Option<&str>;
    spec fn rounded(n:u64)->PageResult<Self,(usize,String)>;
    spec fn range(s:&str,i:usize,j:usize)->&str;
    spec fn ordered<'a>(counts:Totals)->Seq<Source<'a>>;

    fn error(s:&'static str)->(e:Self::Error) ensures e==Self::message(s@);
    fn text(&self,k:&str)->(out:Option<&str>) ensures out==self.field(k@);
    fn has(&self,k:&str)->(b:bool) ensures b==self.present(k@);
    fn byte_size(&self)->(n:Option<u64>) ensures n==self.size();
    fn member_count(&self)->(n:Option<usize>) ensures n==self.members();
    fn target_count(&self)->(n:Option<usize>) ensures n==self.targets();
    fn trim<'a>(s:&'a str,suffix:&str)->(r:&'a str) ensures r==Self::removed(s,suffix@);
    fn split(s:&str)->(v:Version<'_>) ensures v==Self::segments(s);
    fn part_number(s:&str)->(p:Option<&str>) ensures p==Self::part(s);
    fn mib(n:u64)->(r:PageResult<Self,(usize,String)>) ensures r==Self::rounded(n);
    fn slice(s:&str,i:usize,j:usize)->(r:&str) ensures r==Self::range(s,i,j);
    fn empty<'a>()->(m:Sources<'a>) ensures m.deep_view()==Map::empty();
    fn lookup(m:&Sources,key:&str)->(v:Option<(usize,usize)>) ensures
        v==if m.deep_view().contains_key(key@){Some(m.deep_view()[key@])}else{None};
    fn store<'a>(m:&mut Sources<'a>,key:&'a str,v:(usize,usize))
        ensures final(m).deep_view()==old(m).deep_view().insert(key@,v);
    fn sort(counts:Sources)->(r:Vec<Source>) ensures
        r@==Self::ordered(counts.deep_view()),
        r@.len()==counts.deep_view().len(),
        forall|j:int|0<=j<r@.len()==>(counts.deep_view().contains_key((#[trigger] r@[j]).0@) &&
            counts.deep_view()[r@[j].0@]==r@[j].1),
        forall|i:int,j:int|0<=i<j<r@.len()==>
            (#[trigger]r@[i]).0@!= (#[trigger]r@[j]).0@ &&
            (r@[i].1.0>r@[j].1.0 || r@[i].1.0==r@[j].1.0 && r@[i].1.1<=r@[j].1.1);
}
trait PageIndex<'a>:Fields+'a {
    type Rows;
    spec fn entries(&'a self)->Option<Entries<'a,Self>>;
    spec fn left(it:&Self::Rows)->Entries<'a,Self>;
    fn shards(&'a self)->(out:Option<(usize,Self::Rows)>) ensures
        match out {
            None=>self.entries() is None,
            Some((n,it))=> self.entries()==Some(Self::left(&it)) && n==Self::left(&it).len(),
        };
    fn next(it:&mut Self::Rows)->(r:Option<(&'a str,&'a Self)>) ensures
        match r{
            None=>Self::left(old(it)).len()==0,
            Some(pair)=>Self::left(old(it)).len()>0 && pair==Self::left(old(it))[0]
                && Self::left(final(it))==Self::left(old(it)).drop_first(),
        };
}
}

#[cfg(not(verus_keep_ghost))]
trait Fields: Sized {
    type Error;
    fn error(s: &'static str) -> Self::Error;
    fn text(&self, k: &str) -> Option<&str>;
    fn has(&self, k: &str) -> bool;
    fn byte_size(&self) -> Option<u64>;
    fn member_count(&self) -> Option<usize>;
    fn target_count(&self) -> Option<usize>;
    fn trim<'a>(s: &'a str, suffix: &str) -> &'a str;
    fn split(s: &str) -> Version<'_>;
    fn part_number(s: &str) -> Option<&str>;
    fn mib(n: u64) -> PageResult<Self, (usize, String)>;
    fn slice(s: &str, i: usize, j: usize) -> &str;
    fn empty<'a>() -> Sources<'a>;
    fn lookup(m: &Sources, key: &str) -> Option<(usize, usize)>;
    fn store<'a>(m: &mut Sources<'a>, key: &'a str, v: (usize, usize));
    fn sort(counts: Sources<'_>) -> Vec<Source<'_>>;
}
#[cfg(not(verus_keep_ghost))]
trait PageIndex<'a>: Fields + 'a {
    type Rows;
    fn shards(&'a self) -> Option<(usize, Self::Rows)>;
    fn next(it: &mut Self::Rows) -> Option<(&'a str, &'a Self)>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(
    prefix.spec_bytes().len()<=s.spec_bytes().len() &&
    s.spec_bytes().take(prefix.spec_bytes().len() as int)==prefix.spec_bytes()
)))]
fn begins(s: &str, prefix: &str) -> bool {
    let bytes = s.as_bytes();
    let p = prefix.as_bytes();
    p.len() <= bytes.len() && crate::publication_policy::equal_bytes(&bytes[..p.len()], p)
}

#[cfg_attr(verus_keep_ghost,verus_spec(rank=>ensures
    rank.0==usize::MAX-count,rank.1==first
))]
fn source_rank(count: usize, first: usize) -> (usize, usize) {
    (usize::MAX - count, first)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn required<V:Fields>(v:&V,k:Text,err:Text)->PageResult<V,&str>{
    match v.field(k){Some(s)=>Ok(s),None=>Err(V::message(err))}
}
spec fn selected<'a,V:Fields>(row:&'a V,name:&str,label:Option<&'a str>)->PageResult<V,Option<&'a str>>{
    let key=if row.present("assembly"@){"key"@}else{"asset"@};
    match required(row,key,"missing shard file"@){
        Err(e)=>Err(e),
        Ok(file)=>{
            let s=V::removed(V::removed(file,"-report"@),"-"@+name@+".tar.gz"@);
            Ok(if release(&V::segments(s)){Some(s)}else{label})
        }
    }
}
spec fn current(owner:&str,tag:&str,prefix:Text)->bool{
    let bytes=vstd::utf8::encode_utf8(prefix);
    owner@==tag@ || (bytes.len()<=owner.spec_bytes().len() && owner.spec_bytes().take(bytes.len() as int)==bytes)
}
spec fn increment(m:Totals,k:Text,i:usize)->Totals{
    m.insert(k,if m.contains_key(k){((m[k].0+1) as usize,m[k].1)}else{(1usize,i)})
}
type Selection<'a,V>=(Option<&'a str>,Seq<&'a V>,Totals);
spec fn scan<'a,V:Fields+'a>(rows:Entries<'a,V>,tag:&str,i:usize,state:Selection<'a,V>)
    -> PageResult<V,Selection<'a,V>> decreases rows.len(){
    if rows.len()==0 {Ok(state)}else{
        let (name,row)=rows[0];
        match required(row,"version"@,"missing shard tag"@){
            Err(e)=>Err(e),
            Ok(owner)=>match selected(row,name,state.0){
                Err(e)=>Err(e),
                Ok(label)=>{
                    let here=current(owner,tag,tag@+"-part-"@);
                    scan(rows.drop_first(),tag,(i+1) as usize,(label,
                        if here {state.1.push(row)}else{state.1},
                        if here {state.2}else{increment(state.2,owner@,i)}))
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==required(v,key@,err@)))]
fn field<'a, V: Fields>(v: &'a V, key: &str, err: &'static str) -> PageResult<V, &'a str> {
    match v.text(key) {
        Some(s) => Ok(s),
        None => Err(V::error(err)),
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==selected(row,name,label)))]
fn detect_version<'a, V: Fields>(
    row: &'a V,
    name: &str,
    label: Option<&'a str>,
) -> PageResult<V, Option<&'a str>> {
    let key = if row.has("assembly") { "key" } else { "asset" };
    let file = field(row, key, "missing shard file")?;
    let mut suffix = "-".to_string();
    suffix.push_str(name);
    suffix.push_str(".tar.gz");
    let candidate = V::trim(V::trim(file, "-report"), &suffix);
    if version(&V::split(candidate)) {
        Ok(Some(candidate))
    } else {
        Ok(label)
    }
}

struct Shards<'a, V> {
    label: Option<&'a str>,
    downloads: Vec<&'a V>,
    sources: Sources<'a>,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires V::left(&rows).len()==_total,
    ensures scan(V::left(&rows),tag,0,(checkout,Seq::empty(),Map::empty()))==match out{
        Err(e)=>Err(e),Ok(v)=>Ok((v.label,v.downloads@,v.sources.deep_view())),
    },out matches Ok(v)==>v.downloads@.len()<=_total,
))]
fn classify<'a, V: PageIndex<'a>>(
    rows: V::Rows,
    _total: usize,
    tag: &str,
    checkout: Option<&'a str>,
) -> PageResult<V, Shards<'a, V>> {
    let mut it = rows;
    let mut label = checkout;
    let mut downloads = Vec::new();
    let mut sources = V::empty();
    let mut prefix = tag.to_string();
    prefix.push_str("-part-");
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant prefix@==tag@+"-part-"@, i+V::left(&it).len()==_total, downloads@.len()<=i,
            forall|k:Text|#[trigger] sources.deep_view().contains_key(k)==>sources.deep_view()[k].0<=i,
            scan(V::left(&rows),tag,0,(checkout,Seq::empty(),Map::empty()))==
                scan(V::left(&it),tag,i,(label,downloads@,sources.deep_view())),
        decreases V::left(&it).len(),
    ))]
    loop {
        let Some((name, row)) = V::next(&mut it) else {
            return Ok(Shards {
                label,
                downloads,
                sources,
            });
        };
        let owner = field(row, "version", "missing shard tag")?;
        let here = owner == tag || begins(owner, &prefix);
        #[cfg(verus_keep_ghost)]
        proof! {assert(here==current(owner,tag,tag@+"-part-"@));}
        if here {
            downloads.push(row);
        } else {
            let info = match V::lookup(&sources, owner) {
                Some((count, first)) => (count + 1, first),
                None => (1, i),
            };
            V::store(&mut sources, owner, info);
        }
        label = detect_version(row, name, label)?;
        i += 1;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn digits(n:usize)->Text{groups(n,0)}
spec fn download<V:Fields>(row:&V,base:Text)->PageResult<V,Text>{
    match required(row,"asset"@,"missing asset"@){
        Err(e)=>Err(e),Ok(asset)=>match required(row,"version"@,"missing owner"@){
            Err(e)=>Err(e),Ok(owner)=>match row.size(){
                None=>Err(V::message("missing size"@)),
                Some(bytes)=>match V::rounded(bytes){
                    Err(e)=>Err(e),
                    Ok((whole,fraction))=>match row.members(){
                        None=>Err(V::message("missing members"@)),
                        Some(n)=>Ok("\n| ["@+asset@+"]("@+base+"/releases/download/"@+owner@+"/"@
                            +escaped(asset.spec_bytes(),asset.spec_bytes().len())+") | "@+digits(n)+" | "@
                            +digits(whole)+"."@+fraction@+" MiB |"@)
                    }
                }
            }
        }
    }
}
spec fn historical<V:Fields>(item:Source,base:Text)->Text{
    let (owner,(count,_))=item;
    let part=match V::part(owner){None=>Seq::empty(),Some(p)=>" / part "@+p@};
    "\n| ["@+V::range(owner,13,21)@+part+"]("@+base+"/releases/tag/"@+owner@+") | "@+digits(count)+" |"@
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    download(row,base@)==match out{ Ok(s)=>Ok(s@),Err(e)=>Err(e) },
))]
fn download_line<V: Fields>(row: &V, base: &str) -> PageResult<V, String> {
    let asset = field(row, "asset", "missing asset")?;
    let owner = field(row, "version", "missing owner")?;
    let Some(bytes) = row.byte_size() else {
        return Err(V::error("missing size"));
    };
    let (whole, fraction) = V::mib(bytes)?;
    let Some(n) = row.member_count() else {
        return Err(V::error("missing members"));
    };
    let mut line = "\n| [".to_string();
    line.push_str(asset);
    line.push_str("](");
    line.push_str(base);
    line.push_str("/releases/download/");
    line.push_str(owner);
    line.push_str("/");
    line.push_str(&quote(asset));
    line.push_str(") | ");
    line.push_str(&grouped(n));
    line.push_str(" | ");
    line.push_str(&grouped(whole));
    line.push_str(".");
    line.push_str(&fraction);
    line.push_str(" MiB |");
    Ok(line)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==historical::<V>(item,base@)))]
fn history_line<V: Fields>(item: Source, base: &str) -> String {
    let (owner, (count, _)) = item;
    let mut part = String::new();
    if let Some(p) = V::part_number(owner) {
        part.push_str(" / part ");
        part.push_str(p);
    }
    let mut line = "\n| [".to_string();
    line.push_str(V::slice(owner, 13, 21));
    line.push_str(&part);
    line.push_str("](");
    line.push_str(base);
    line.push_str("/releases/tag/");
    line.push_str(owner);
    line.push_str(") | ");
    line.push_str(&grouped(count));
    line.push_str(" |");
    line
}

const HERE: &str = "\n\n### Downloads for this release\n\n| File | Modules | Compressed size |";
const OLD_HERE: &str = "\n\n### 本版下载\n\n| 文件 | 模块数 | 压缩大小 |";
const HISTORY: &str = "\n\n### Sources of reused shards\n\n| Release | Reused shards |";
const OLD_HISTORY: &str = "\n\n### 历史分片来源\n\n| Release | 复用分片数 |";
const MORE: &str = "\n\nSee the [full index](";

#[cfg(verus_keep_ghost)]
verus! {
spec fn overflow(legacy:bool,here:bool,n:usize,link:Text)->Text{
    if n==0 {Seq::empty()}else if legacy{
        "\n\n其余 "@+digits(n)+(if here{" 个本版分片可通过[完整索引]("@}else{" 个来源见[完整索引]("@})
            +link+(if here{")定位。"@}else{")。"@})
    }else{
        MORE@+link+") for the remaining "@+digits(n)+(if here{" shards."@}else{" source releases."@})
    }
}
spec fn first_lines<V:Fields>(rows:Seq<&V>,base:Text,n:nat)->PageResult<V,Text> decreases n {
    if n==0 {Ok(Seq::empty())}else{match first_lines(rows,base,(n-1) as nat){
        Err(e)=>Err(e),Ok(text)=>match download(rows[n-1],base){Err(e)=>Err(e),Ok(line)=>Ok(text+line)}
    }}
}
proof fn first_failure<V:Fields>(rows:Seq<&V>,base:Text,start:nat,n:nat,e:V::Error)
    requires start<=n,first_lines(rows,base,start)==Err::<Text,V::Error>(e),
    ensures first_lines(rows,base,n)==Err::<Text,V::Error>(e),
    decreases n-start
{
    if start<n{first_failure(rows,base,start,(n-1) as nat,e);}
}
spec fn first_sources<V:Fields>(rows:Seq<Source>,base:Text,n:nat)->Text decreases n {
    if n==0 {Seq::empty()}else{first_sources::<V>(rows,base,(n-1) as nat)+historical::<V>(rows[n-1],base)}
}
spec fn downloads<V:Fields>(rows:Seq<&V>,base:Text,legacy:bool,link:Text)->PageResult<V,Text>{
    let n=if rows.len()<32{rows.len()}else{32nat};
    if n==0{Ok(Seq::empty())}else{match first_lines(rows,base,n){
        Err(e)=>Err(e),Ok(lines)=>Ok((if legacy{OLD_HERE@}else{HERE@})+"\n| --- | ---: | ---: |"@
            +lines+overflow(legacy,true,(rows.len()-n) as usize,link))
    }}
}
spec fn sources<V:Fields>(rows:Seq<Source>,base:Text,legacy:bool,link:Text)->Text {
    let n=if rows.len()<16{rows.len()}else{16nat};
    if n==0{Seq::empty()}else{(if legacy{OLD_HISTORY@}else{HISTORY@})+"\n| --- | ---: |"@
        +first_sources::<V>(rows,base,n)+overflow(legacy,false,(rows.len()-n) as usize,link)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==overflow(legacy,here,n,link@)))]
fn more(legacy: bool, here: bool, n: usize, link: &str) -> String {
    if n == 0 {
        return String::new();
    }
    if legacy {
        let mut s = "\n\n其余 ".to_string();
        s.push_str(&grouped(n));
        s.push_str(if here {
            " 个本版分片可通过[完整索引]("
        } else {
            " 个来源见[完整索引]("
        });
        s.push_str(link);
        s.push_str(if here { ")定位。" } else { ")。" });
        s
    } else {
        let mut s = MORE.to_string();
        s.push_str(link);
        s.push_str(") for the remaining ");
        s.push_str(&grouped(n));
        s.push_str(if here {
            " shards."
        } else {
            " source releases."
        });
        s
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    downloads(rows@,base@,legacy,link@)==match out{Ok(s)=>Ok(s@),Err(e)=>Err(e)},
))]
fn download_table<V: Fields>(
    rows: &[&V],
    base: &str,
    legacy: bool,
    link: &str,
) -> PageResult<V, String> {
    if rows.is_empty() {
        return Ok(String::new());
    }
    let mut text = (if legacy { OLD_HERE } else { HERE }).to_string();
    text.push_str("\n| --- | ---: | ---: |");
    let shown = visible(rows.len(), 32);
    let mut lines = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=shown<=rows.len(),shown<=32,shown==32 || shown==rows.len(),first_lines(rows@,base@,i as nat)==Ok::<Text,V::Error>(lines@),
        decreases shown-i,
    ))]
    while i < shown {
        match download_line(rows[i], base) {
            Ok(s) => lines.push_str(&s),
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {first_failure(rows@,base@,(i+1) as nat,shown as nat,e);}
                return Err(e);
            }
        }
        i += 1;
    }
    text.push_str(&lines);
    text.push_str(&more(legacy, true, rows.len() - shown, link));
    Ok(text)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==sources::<V>(rows@,base@,legacy,link@)))]
fn source_table<V: Fields>(rows: &[Source], base: &str, legacy: bool, link: &str) -> String {
    if rows.is_empty() {
        return String::new();
    }
    let mut text = (if legacy { OLD_HISTORY } else { HISTORY }).to_string();
    text.push_str("\n| --- | ---: |");
    let shown = visible(rows.len(), 16);
    let mut lines = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=shown<=rows.len(),lines@==first_sources::<V>(rows@,base@,i as nat),
        decreases shown-i,
    ))]
    while i < shown {
        lines.push_str(&history_line::<V>(rows[i], base));
        i += 1;
    }
    text.push_str(&lines);
    text.push_str(&more(legacy, false, rows.len() - shown, link));
    text
}

const END: &str = "\n\nTo download a module, find `targets[module].shard` in the index. Use `shards[shard].version` and `.asset` to locate its file.";
const OLD_END: &str = "\n\n按模块下载时，在索引中查 `targets[模块].shard`，再用 `shards[分片].version` 和 `.asset` 定位文件。";

#[cfg(verus_keep_ghost)]
verus! {
spec fn caption(report:bool,legacy:bool,label:Option<&str>,short:Text)->Text{
    let product=if legacy{if report{"Lean 模块报告"@}else{"Lean 编译缓存"@}}
        else if report{"Lean module report"@}else{"Lean compilation cache"@};
    let name=match label{Some(v)=>product+" · mathlib "@+v@,None=>product};
    name+" · "@+short
}
spec fn jump(base:Text,report:bool,bound:bool,legacy:bool)->Text{
    if !report && bound{Seq::empty()}else{
        (if legacy{"[下载最新 Truth 与 DAG]("@}else{"[Download the latest Truth snapshot and DAG]("@})
            +base+"/releases/latest)"@
    }
}
spec fn links(base:Text,link:Text,source:Text,short:Text,legacy:bool)->Text{
    (if legacy{"[下载完整索引（index.json）]("@}else{"[Download the full index (index.json)]("@})+link+
        (if legacy{") · [查看源码（"@}else{") · [View source ("@})+short+
        (if legacy{"）]("@}else{")]("@})+base+"/tree/"@+source+")\n\n"@
}
spec fn summary(legacy:bool,targets:usize,total:usize,here:usize)->Text{
    let reused=digits((total-here) as usize);
    if legacy {
        "覆盖 **"@+digits(targets)+"** 个模块，共 **"@+digits(total)+"** 个分片。本版发布 **"@
            +digits(here)+"** 个，复用历史分片 **"@+reused+"** 个。"@
    }else{
        "**"@+digits(targets)+"** modules across **"@+digits(total)+"** shards. This release publishes **"@
            +digits(here)+"** and reuses **"@+reused+"** from earlier releases."@
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==caption(report,legacy,label,short@)))]
fn heading(report: bool, legacy: bool, label: Option<&str>, short: &str) -> String {
    let product = match (report, legacy) {
        (true, false) => "Lean module report",
        (false, false) => "Lean compilation cache",
        (true, true) => "Lean 模块报告",
        (false, true) => "Lean 编译缓存",
    };
    let mut name = product.to_string();
    if let Some(v) = label {
        name.push_str(" · mathlib ");
        name.push_str(v);
    }
    name.push_str(" · ");
    name.push_str(short);
    name
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==jump(base@,report,bound,legacy)))]
fn navigation(base: &str, report: bool, bound: bool, legacy: bool) -> String {
    if !report && bound {
        return String::new();
    }
    let mut text = (if legacy {
        "[下载最新 Truth 与 DAG]("
    } else {
        "[Download the latest Truth snapshot and DAG]("
    })
    .to_string();
    text.push_str(base);
    text.push_str("/releases/latest)");
    text
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==links(base@,link@,source@,short@,legacy)))]
fn introduction(base: &str, link: &str, source: &str, short: &str, legacy: bool) -> String {
    let mut text = (if legacy {
        "[下载完整索引（index.json）]("
    } else {
        "[Download the full index (index.json)]("
    })
    .to_string();
    text.push_str(link);
    text.push_str(if legacy {
        ") · [查看源码（"
    } else {
        ") · [View source ("
    });
    text.push_str(short);
    text.push_str(if legacy { "）](" } else { ")](" });
    text.push_str(base);
    text.push_str("/tree/");
    text.push_str(source);
    text.push_str(")\n\n");
    text
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires here<=total,
    ensures out@==summary(legacy,targets,total,here),
))]
fn totals(legacy: bool, targets: usize, total: usize, here: usize) -> String {
    let history = grouped(total - here);
    let mut text = (if legacy { "覆盖 **" } else { "**" }).to_string();
    text.push_str(&grouped(targets));
    text.push_str(if legacy {
        "** 个模块，共 **"
    } else {
        "** modules across **"
    });
    text.push_str(&grouped(total));
    text.push_str(if legacy {
        "** 个分片。本版发布 **"
    } else {
        "** shards. This release publishes **"
    });
    text.push_str(&grouped(here));
    text.push_str(if legacy {
        "** 个，复用历史分片 **"
    } else {
        "** and reuses **"
    });
    text.push_str(&history);
    text.push_str(if legacy {
        "** 个。"
    } else {
        "** from earlier releases."
    });
    text
}

// promotion_commit and promotion_identity supply the forty-byte source;
// group_index_shards validates every physical owner before plan_page.
struct Style<'a> {
    repo: &'a str,
    bound: bool,
    report: bool,
    legacy: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
type Printed=(Text,Text,Text);
impl Page{
    spec fn printed(&self)->Printed{(self.title@,self.navigation@,self.content@)}
}
spec fn layout<V:Fields>(style:Style,tag:&str,source:&str,n:usize,state:Selection<V>,targets:Option<usize>)
    ->PageResult<V,Printed>{
    let base="https://github.com/"@+style.repo@;
    let link=base+"/releases/download/"@+tag@+"/index.json"@;
    let short=V::range(source,0,8)@;
    let legacy=style.legacy;
    match targets{
        None=>Err(V::message("missing targets"@)),
        Some(t)=>match downloads(state.1,base,legacy,link){
            Err(e)=>Err(e),Ok(table)=>Ok((
                caption(style.report,legacy,state.0,short),
                jump(base,style.report,style.bound,legacy),
                links(base,link,source@,short,legacy)+summary(legacy,t,n,state.1.len() as usize)+table
                    +sources::<V>(V::ordered(state.2),base,legacy,link)+(if legacy{OLD_END@}else{END@}),
            ))
        }
    }
}
spec fn rendered<'a,V:PageIndex<'a>>(index:&'a V,style:Style,checkout:Option<&'a str>)->PageResult<V,Printed>{
    match required(index,"version"@,"missing version"@){
        Err(e)=>Err(e),Ok(tag)=>match required(index,"source"@,"missing source"@){
            Err(e)=>Err(e),Ok(source)=>match index.entries(){
                None=>Err(V::message("missing shards"@)),
                Some(rows)=>match scan(rows,tag,0,(checkout,Seq::empty(),Map::empty())){
                    Err(e)=>Err(e),Ok(s)=>{
                        let label=if !style.report && complete_lock(index.field("mathlib"@)){None}else{s.0};
                        layout(style,tag,source,rows.len() as usize,(label,s.1,s.2),index.targets())
                    }
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    rendered(index,style,checkout)==match out{Ok(page)=>Ok(page.printed()),Err(e)=>Err(e)},
))]
fn render_page<'a, V: PageIndex<'a>>(
    index: &'a V,
    style: Style,
    checkout: Option<&'a str>,
) -> PageResult<V, Page> {
    let tag = field(index, "version", "missing version")?;
    let source = field(index, "source", "missing source")?;
    let short = V::slice(source, 0, 8);
    let Some((total, rows)) = index.shards() else {
        return Err(V::error("missing shards"));
    };
    let shards = classify::<V>(rows, total, tag, checkout)?;
    let legacy = style.legacy;
    // An inherited shard may still have a v-prefixed physical filename.
    let label = if !style.report && complete_lock_id(index.text("mathlib")) {
        None
    } else {
        shards.label
    };
    let title = heading(style.report, legacy, label, short);
    let mut base = "https://github.com/".to_string();
    base.push_str(style.repo);
    let mut link = base.clone();
    link.push_str("/releases/download/");
    link.push_str(tag);
    link.push_str("/index.json");
    let navigation = navigation(&base, style.report, style.bound, legacy);
    let mut content = introduction(&base, &link, source, short, legacy);
    let Some(targets) = index.target_count() else {
        return Err(V::error("missing targets"));
    };
    content.push_str(&totals(legacy, targets, total, shards.downloads.len()));
    content.push_str(&download_table(&shards.downloads, &base, legacy, &link)?);
    let history = V::sort(shards.sources);
    content.push_str(&source_table::<V>(&history, &base, legacy, &link));
    content.push_str(if legacy { OLD_END } else { END });
    Ok(Page {
        title,
        navigation,
        content,
    })
}

#[cfg(verus_keep_ghost)]
verus! {
trait PageRead<V:Fields>:Sized{
    spec fn checked(self)->(Self,PageResult<V,Option<String>>);
    spec fn image(self,report:bool,label:Option<Text>,legacy:bool)->(Self,PageResult<V,Page>);
    fn read(&mut self)->(out:PageResult<V,Option<String>>) ensures
        (*final(self),out)==old(self).checked();
    fn draw(&mut self,report:bool,label:Option<&str>,legacy:bool)->(out:PageResult<V,Page>) ensures
        (*final(self),out)==old(self).image(report,optional(label),legacy);
}
spec fn optional(s:Option<&str>)->Option<Text>{
    match s{None=>None,Some(v)=>Some(v@)}
}
spec fn original(name:Option<&str>)->bool{
    match name{
        None=>false,
        Some(t)=>{
            let b=t.spec_bytes();
            let c="Lean 编译缓存 · ".spec_bytes();
            let r="Lean 模块报告 · ".spec_bytes();
            (b.len()>=c.len() && b.take(c.len() as int)==c) ||
            (b.len()>=r.len() && b.take(r.len() as int)==r)
        }
    }
}
spec fn full(p:Page)->Text{
    if p.navigation@.len()==0 {p.content@}else{p.navigation@+" · "@+p.content@}
}
spec fn revision_for<V:Fields>(row:&V,page:Page,prior:Option<Page>)->Option<(Text,Text)>{
    let name=optional(row.field("name"@));
    let body=optional(row.field("body"@));
    let exact=name==Some(page.title@)&&body==Some(full(page));
    let stored=match prior{None=>false, Some(p)=>name==Some(p.title@) &&
        (body==Some(full(p)) || body==Some(p.content@))};
    if exact || stored {None}else{Some((page.title@,full(page)))}
}
spec fn planned<V:Fields,I:PageRead<V>>(io:I,row:&V,report:bool)
    ->(I,PageResult<V,Option<(Text,Text)>>){
    match io.checked(){
        (a,Err(e))=>(a,Err(e)),
        (a,Ok(v))=>{
            let label=match v{None=>None,Some(s)=>Some(s@)};
            match a.image(report,label,false){
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(p))=>if original(row.field("name"@)){
                    match b.image(report,label,true){
                        (c,Err(e))=>(c,Err(e)),
                        (c,Ok(prior))=>(c,Ok(revision_for(row,p,Some(prior)))),
                    }
                }else{(b,Ok(revision_for(row,p,None)))}
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PageRead<V: Fields> {
    fn read(&mut self) -> PageResult<V, Option<String>>;
    fn draw(&mut self, report: bool, label: Option<&str>, legacy: bool) -> PageResult<V, Page>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes=>ensures yes==original(name)))]
fn old_title(name: Option<&str>) -> bool {
    match name {
        None => false,
        Some(s) => begins(s, "Lean 编译缓存 · ") || begins(s, "Lean 模块报告 · "),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    planned(*old(io),row,report)==(*final(io),match out{
        Err(e)=>Err(e),Ok(None)=>Ok(None),Ok(Some((name,body)))=>Ok(Some((name@,body@))),
    }),
))]
fn plan_update<V: Fields, I: PageRead<V>>(
    io: &mut I,
    row: &V,
    report: bool,
) -> PageResult<V, Option<(String, String)>> {
    let lock = io.read()?;
    let label = match &lock {
        None => None,
        Some(s) => Some(s.as_str()),
    };
    let page = io.draw(report, label, false)?;
    let body = page.body();
    let name = row.text("name");
    let prior = if old_title(name) {
        Some(io.draw(report, label, true)?)
    } else {
        None
    };
    let stored = row.text("body");
    let (title, with_link, without_link) = match prior {
        Some(p) => (
            name == Some(p.title.as_str()),
            stored == Some(p.body().as_str()),
            stored == Some(p.content.as_str()),
        ),
        None => (false, false, false),
    };
    if keep_page(
        name == Some(page.title.as_str()),
        stored == Some(body.as_str()),
        title,
        with_link,
        without_link,
    ) {
        Ok(None)
    } else {
        Ok(Some((page.title, body)))
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde_json::Value;
    use std::{error::Error, fs, path::Path};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    // verus-boundary ae9beedf87a9053d6491781b02c5f5c525c93fb87776b63be9b5a169d716c78b Split the input at its v prefix, first hyphen and dots, reporting any fourth part. version checks the observed bytes and arity.
    pub(crate) fn version_fields(input: &str) -> Version<'_> {
        let v = input.strip_prefix('v');
        let data = v.unwrap_or_default();
        let (stem, tag) = data
            .split_once('-')
            .map_or((data, None), |(s, t)| (s, Some(t.as_bytes())));
        let mut parts = stem.split('.');
        Version {
            prefixed: v.is_some(),
            tag,
            components: std::array::from_fn(|_| parts.next().unwrap_or_default().as_bytes()),
            extra: parts.next().is_some(),
        }
    }

    #[derive(serde::Deserialize)]
    struct Requirements {
        #[serde(default)]
        require: Vec<toml::Value>,
    }

    // verus-boundary 21b1dd459fbf10d0ef5bdbbdaf26b2bb7e226fa2e6e636f9bc0ed390d2005a31 Supply the same lock to the disjoint empty and nonempty partition readers and observe TOML count and Lake DSL presence for the empty case.
    pub(crate) fn standalone_partition(
        root: &Path,
        compiler: bool,
        manifest: &Value,
    ) -> Result<Option<String>> {
        let count = manifest["packages"].as_array().map(Vec::len);
        let empty = standalone::<Box<dyn Error>, _>(
            compiler,
            count,
            || {
                let config: Requirements =
                    toml::from_str(&fs::read_to_string(root.join("lakefile.toml"))?)?;
                Ok((
                    root.join("lakefile.lean").try_exists()?,
                    config.require.len(),
                ))
            },
            "empty manifest cannot resolve Lake dependencies".into(),
        )?;
        let git = crate::compiler_keys::runtime::git_root_partition(root, compiler, manifest)?;
        Ok(empty.map(str::to_owned).or(git))
    }

    // verus-boundary 8b2d5222a03b978b009848c60ec001be9676cc00b0b7d03c7493107f708d2412 Forward the original report reader to the Mathlib-only form of publication_lock.
    pub(crate) fn mathlib() -> Result<Option<(String, String)>> {
        publication_lock(false)
    }

    // verus-boundary 815a5aef1719fa05070cac7fdd103df5b5144dbc80cb1421568baedb029ba9c9 Read the manifest and package count, forwarding the caller's compiler flag to both lock readers.
    pub(crate) fn publication_lock(compiler: bool) -> Result<Option<(String, String)>> {
        let path = Path::new("lake-manifest.json");
        if !path.is_file() {
            return Ok(None);
        }
        let manifest: Value = serde_json::from_slice(&fs::read(path)?)?;
        let standalone = standalone_partition(Path::new("."), compiler, &manifest)?;
        publication_pair(standalone.as_deref(), || {
            locked_mathlib(&manifest, compiler)
        })
        .map(Some)
    }

    // verus-boundary a82e94409d703122f2862f98d1c711139408caf3f8bb3c0a85b969b4dd8f9ced Decode package names, Git fields and inputRev nullness with serde_json. lock_index and mathlib_label decide acceptance.
    fn locked_mathlib(manifest: &Value, compiler: bool) -> Result<(String, String)> {
        let packages = manifest["packages"]
            .as_array()
            .ok_or("missing manifest packages")?;
        let names: Vec<_> = packages
            .iter()
            .map(|p| p["name"].as_str().unwrap_or_default().as_bytes())
            .collect();
        let package = &packages[lock_index(packages.iter().all(Value::is_object), &names)?];
        let rev = package["rev"].as_str().unwrap_or_default();
        let input = package["inputRev"].as_str().unwrap_or_default();
        let label = mathlib_label(
            rev,
            input,
            &version_fields(input),
            compiler,
            package["type"] == "git",
            package["url"].as_str().unwrap_or_default(),
            package["inputRev"].is_null(),
        )?;
        Ok((rev.to_owned(), label.to_owned()))
    }

    #[cfg(test)]
    #[test]
    fn optional_git_label_is_compiler_only_and_never_repairs_invalid_locks() {
        use serde_json::json;
        let rev = "b".repeat(40);
        let mut lock = json!({"packages":[{
            "name":"mathlib", "type":"git", "url":"https://github.com/leanprover-community/mathlib4",
            "rev":rev, "inherited":false
        }]});
        for label in [None, Some(Value::Null)] {
            if let Some(value) = label {
                lock["packages"][0]["inputRev"] = value;
            }
            assert_eq!(
                locked_mathlib(&lock, true).unwrap(),
                (rev.clone(), rev.clone())
            );
            assert!(locked_mathlib(&lock, false).is_err());
            for (field, value) in [
                ("rev", json!(&rev[..39])),
                ("rev", Value::Null),
                ("type", json!("path")),
                ("url", json!("")),
                ("url", Value::Null),
                ("inputRev", json!("")),
                ("inputRev", json!(false)),
                ("inputRev", json!("main")),
                ("inputRev", json!("a".repeat(40))),
            ] {
                let mut bad = lock.clone();
                bad["packages"][0][field] = value;
                assert!(locked_mathlib(&bad, true).is_err(), "{bad}");
            }
        }
        for label in [&rev[..], "v4.35.0"] {
            lock["packages"][0]["inputRev"] = json!(label);
            for compiler in [false, true] {
                assert_eq!(
                    locked_mathlib(&lock, compiler).unwrap(),
                    (rev.clone(), label.to_owned())
                );
            }
        }
    }

    #[cfg(test)]
    #[test]
    fn mathlib_allows_only_the_resolved_commit_or_release() {
        use serde_json::json;
        let rev = "b".repeat(40);
        let mut lock = json!({"packages":[
            {"name":"other"}, {"name":"mathlib", "rev":rev, "inputRev":rev}
        ]});
        for input in [&rev[..], "v4.35.0", "v4.35.0-rc.1", "v1.0.0-RC-2"] {
            lock["packages"][1]["inputRev"] = json!(input);
            assert_eq!(
                locked_mathlib(&lock, false).unwrap(),
                (rev.clone(), input.to_owned())
            );
        }
        for input in [
            "main",
            "",
            "4.34.1",
            "v1..2",
            "v1.2",
            "v1.2.3.4",
            "v1.2.3-",
            "v1.2.3-a_b",
            "v1.2.3-β",
            &rev[..39],
            &"a".repeat(40),
            &rev.to_uppercase(),
        ] {
            lock["packages"][1]["inputRev"] = json!(input);
            assert!(locked_mathlib(&lock, false).is_err(), "{input}");
        }
        lock["packages"][1]["inputRev"] = json!(rev);
        lock["packages"][1]["rev"] = json!("main");
        assert!(locked_mathlib(&lock, false).is_err());
        lock["packages"][1]["rev"] = json!(rev);
        lock["packages"][0] = lock["packages"][1].clone();
        assert!(locked_mathlib(&lock, false).is_err());
        assert!(locked_mathlib(&json!({"packages":[]}), false).is_err());
    }

    #[cfg(test)]
    #[test]
    fn no_packages_requires_an_explicit_empty_compiler_lock() {
        for (compiler, count) in [(false, Some(0)), (true, None), (true, Some(1))] {
            assert_eq!(standalone(compiler, count, || panic!(), "bad"), Ok(None));
        }
        for facts in [(true, 0), (false, 1)] {
            assert_eq!(standalone(true, Some(0), || Ok(facts), "bad"), Err("bad"));
        }
        let id = standalone(true, Some(0), || Ok((false, 0)), "bad").unwrap();
        let (rev, prefix) = publication_pair::<(), _>(id, || panic!()).unwrap();
        assert_eq!(rev, "no-packages");
        assert_eq!(compiler_revision(id, None), Ok(rev.as_str()));
        assert!(compiler_revision(None, Some(&rev)).is_err());
        assert_eq!(release_label(&rev, prefix, true), None);
        assert_eq!(publication_pair(None, || Err("invalid")), Err("invalid"));
    }

    // verus-boundary 79e25a126832f09ac8584468322f8f53fed5c23134aa0341485f34a177b66b27 Read the local lock and project the compiler kind and revision equality from the index for release_label.
    fn checkout(index: &Value) -> Result<Option<String>> {
        let lock = publication_lock(index["kind"] == "compiler")?;
        Ok(lock.and_then(|(rev, input)| release_label(&rev, input, index["mathlib"] == rev)))
    }

    impl Fields for Value {
        type Error = Box<dyn Error>;
        // verus-boundary e29680ffe243fa81e430662529b4f1603d751b024f2c6dda8d61fa8278b641b8 Box the static page diagnostic through the native Error conversion.
        fn error(s: &'static str) -> Self::Error {
            s.into()
        }
        // verus-boundary 96940a8571106bae0318df5e1f5ef2f033f36193eab5cf5a22fab1c65b09c737 Borrow the named JSON string, preserving non-string absence.
        fn text(&self, k: &str) -> Option<&str> {
            self[k].as_str()
        }
        // verus-boundary 311f291d3d597bafa62db99dfe685d90a099273dd066ad050e4a1c8864eee0cc Observe JSON key presence even for a literal null.
        fn has(&self, k: &str) -> bool {
            self.get(k).is_some()
        }
        // verus-boundary 6c322571084c9a31aa2084eac134894a42f15514737f2fb714e3561671657aac Read the native unsigned archive byte count.
        fn byte_size(&self) -> Option<u64> {
            self["bytes"].as_u64()
        }
        // verus-boundary b12536b58e17d3309a7972b4e7a3b34579f3c82bff544d522c73997ce6dad2db Read the length of the native JSON members array.
        fn member_count(&self) -> Option<usize> {
            self["members"].as_array().map(Vec::len)
        }
        // verus-boundary 30fe2dc7565abdbe28685ca5f420a598b30ecdeb907f9161893b8fb90a2a3bb7 Read the length of the native targets object.
        fn target_count(&self) -> Option<usize> {
            self["targets"].as_object().map(serde_json::Map::len)
        }
        // verus-boundary fa769d8545fa0a4291b9705eb7a4b80fcae8bea323308087942e33787dfe9f47 Strip one exact suffix with the standard string operation, retaining an unmatched input.
        fn trim<'a>(s: &'a str, suffix: &str) -> &'a str {
            s.strip_suffix(suffix).unwrap_or(s)
        }
        // verus-boundary a30611af8a1281f39b9a6e4f85dc96c905c4e3ba3f066e500c3715c30bea96b4 Forward the borrowed stem to the existing native version_fields projection.
        fn split(s: &str) -> Version<'_> {
            version_fields(s)
        }
        // verus-boundary 09ba0a6fef12bb59553effcf5c5283583e4b4252dac3a09fde2e7e3e0c34e638 Borrow the suffix at the first physical part delimiter.
        fn part_number(s: &str) -> Option<&str> {
            s.split_once("-part-").map(|(_, p)| p)
        }
        // verus-boundary 41436c49da141ce7e4e30da398960110a694db374e78ab0f98bca4a8ca3fc1ef Use the original floating point MiB formatting and integer parser with their native errors.
        fn mib(n: u64) -> Result<(usize, String)> {
            let size = n as f64 / 1048576.0;
            let formatted = format!("{size:.2}");
            let (whole, fraction) = formatted.split_once('.').ok_or("invalid compressed size")?;
            Ok((whole.parse()?, fraction.to_string()))
        }
        // verus-boundary 6d25b881a77c03120eb01dd2a749a57583826dd2d67ba3847c32689f6eb70483 Native byte range on source and owner strings prevalidated by module promotion.
        fn slice(s: &str, i: usize, j: usize) -> &str {
            &s[i..j]
        }
        // verus-boundary 942cd9bfecc9c537875721794a8b066e45a510d111feb614ba770091c68c9848 Construct the empty borrowed-key native map.
        fn empty<'a>() -> Sources<'a> {
            Sources::new()
        }
        // verus-boundary 8a49279d0928406bfadd08e4c1093840c5abdd8f6cb530bd0c165321edac8772 Copy the count and first offset for a borrowed owner from the native map.
        fn lookup(m: &Sources, key: &str) -> Option<(usize, usize)> {
            m.get(key).copied()
        }
        // verus-boundary 77c653a3d2dca233283e4abf6088399e6bd615323e223d44f68de9d95d9fe57d Insert the count and first offset supplied by classify under the borrowed owner.
        fn store<'a>(m: &mut Sources<'a>, key: &'a str, v: (usize, usize)) {
            m.insert(key, v);
        }
        // verus-boundary c5a1a82d247f400b6c1cd8df30e3f2b6d8aa9636c9dc1cdb79a5bb71dc0cc711 Collect the native map and sort by the verified descending count and ascending first offset.
        fn sort(counts: Sources<'_>) -> Vec<Source<'_>> {
            let mut sources: Vec<_> = counts.into_iter().collect();
            sources.sort_unstable_by_key(|(_, (count, first))| source_rank(*count, *first));
            sources
        }
    }

    impl<'a> PageIndex<'a> for Value {
        type Rows = serde_json::map::Iter<'a>;
        // verus-boundary 6ccc9d1d22574be86b922409faf9d461a4efc34aedfbf3732727977e524a7415 Open the native shards object once and retain its size and original traversal order.
        fn shards(&'a self) -> Option<(usize, Self::Rows)> {
            self["shards"].as_object().map(|m| (m.len(), m.iter()))
        }
        // verus-boundary 5d31a19ea19503d6195ee772cb1be6a83556f31f33b1600b0b99f7d356138ab9 Borrow the next native shard key and value without collecting a second index.
        fn next(it: &mut Self::Rows) -> Option<(&'a str, &'a Value)> {
            it.next().map(|(k, v)| (k.as_str(), v))
        }
    }

    // verus-boundary 32d4042387de43ef17832bf2358cc57844f035a07ab9134b1715ce3b4ad9f8b3 Bind the original build-time repository and override presence to the verified page renderer.
    fn render(index: &Value, report: bool, checkout: Option<&str>, old: bool) -> Result<Page> {
        render_page(
            index,
            Style {
                repo: crate::publication_policy::REPO,
                bound: option_env!("LEAN_CACHE_REPOSITORY").is_some(),
                report,
                legacy: old,
            },
            checkout,
        )
    }

    #[cfg(test)]
    #[test]
    fn compiler_links_belong_to_the_bound_repository() {
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}");
        let input = serde_json::json!({"version":tag,"source":source,"shards":{},"targets":{}});
        let repo = crate::publication_policy::REPO;
        for old in [false, true] {
            let page = render(&input, false, None, old).unwrap().body();
            assert!(page.contains(&format!(
                "https://github.com/{repo}/releases/download/{tag}/index.json"
            )));
            assert!(page.contains(&format!("https://github.com/{repo}/tree/{source}")));
            assert_eq!(
                page.contains("Truth"),
                option_env!("LEAN_CACHE_REPOSITORY").is_none()
            );
            assert_eq!(
                page.contains("/releases/latest"),
                option_env!("LEAN_CACHE_REPOSITORY").is_none()
            );
            assert!(page.starts_with('['));
        }
    }

    #[cfg(test)]
    #[test]
    fn report_overflow_preserves_published_pages() {
        use serde_json::json;
        use sha2::{Digest, Sha256};
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}-report");
        let mut shards = json!({});
        for i in 0..52 {
            let owner = match i {
                1 => tag.clone(),
                0..34 => format!("{tag}-part-2"),
                _ => format!("lean-modules-{:040x}-report-part-3", i % 17),
            };
            shards[i.to_string()] = json!({"members":["A"],"version":owner,"asset":format!("foo x+{i}π"),"bytes":1400000000+i});
        }
        shards["1"]["assembly"] = json!(true);
        shards["1"]["key"] = json!("v4.36.0-rc.1-1.tar.gz-report");
        let index =
            json!({"source":source,"version":tag,"shards":shards,"targets":{},"kind":"report"});
        let page = render(&index, true, Some("v4.33.0"), false).unwrap();
        let legacy = render(&index, true, Some("v4.33.0"), true).unwrap();
        assert_eq!(
            page.title,
            "Lean module report · mathlib v4.36.0-rc.1 · aaaaaaaa"
        );
        assert_eq!(
            legacy.title,
            "Lean 模块报告 · mathlib v4.36.0-rc.1 · aaaaaaaa"
        );
        // Byte identities from the Tools release_page renderer at 48c0fad3d406.
        for (title, body, hash) in [
            (
                &page.title,
                page.body(),
                "8c22689eb6687db631d71c7b0f614ab83d8b18242d3cf52726a1030bd6ce5ea2",
            ),
            (
                &legacy.title,
                legacy.body(),
                "b9af5b1242d2ae49870a9593d4e7fa1c3604a5d285aae52ccde7e392f1752740",
            ),
            (
                &legacy.title,
                legacy.content,
                "2d50de06a2441387b90e69fc25451050ca477120899a32139cb49a3db44c7a07",
            ),
        ] {
            assert_eq!(format!("{:x}", Sha256::digest(body.as_bytes())), hash);
            let stored = json!({"name":title,"body":body});
            assert!(update(&index, &stored, true).unwrap().is_none());
        }
        assert!(
            update(&index, &json!({"name":legacy.title,"body":"stale"}), true)
                .unwrap()
                .is_some()
        );
    }

    impl PageRead<Value> for &Value {
        // verus-boundary a527a6a41073f1e2c3e10a4f47aa57623f01b9f58ad7813b06bb4fe7eeaafd5b Read the original checkout label for this native index.
        fn read(&mut self) -> Result<Option<String>> {
            checkout(self)
        }
        // verus-boundary 19554e3a8481eedef3eac85f4840a8286201770641549032af163993da069149 Supply this index and the selected edition and checkout label to render.
        fn draw(&mut self, report: bool, label: Option<&str>, legacy: bool) -> Result<Page> {
            render(self, report, label, legacy)
        }
    }

    // verus-boundary 0ea39f284632f2e7a217d296c0593cdbe1eee65f2af0b580a1f4fbcb9b387e4b Bind the native JSON references to plan_update and return its unchanged result.
    pub(crate) fn update(
        index: &Value,
        release: &Value,
        report: bool,
    ) -> Result<Option<(String, String)>> {
        let mut reader = index;
        plan_update(&mut reader, release, report)
    }

    #[cfg(test)]
    #[test]
    fn page_groups_decimal_triples_from_the_right() {
        for (n, s) in [
            (0, "0"),
            (7, "7"),
            (999, "999"),
            (1000, "1,000"),
            (10_003, "10,003"),
            (999_999, "999,999"),
            (1_000_000, "1,000,000"),
            (12_345_678, "12,345,678"),
        ] {
            assert_eq!(grouped(n), s);
        }
        let digits = usize::MAX.to_string();
        let mut parts: Vec<_> = digits
            .as_bytes()
            .rchunks(3)
            .map(|s| std::str::from_utf8(s).unwrap())
            .collect();
        parts.reverse();
        assert_eq!(grouped(usize::MAX), parts.join(","));
    }
    #[cfg(test)]
    #[test]
    fn page_escapes_utf8_bytes_with_uppercase_hex_and_keeps_slashes() {
        assert_eq!(quote(""), "");
        assert_eq!(
            quote("aZ09-._~/ π+%?#\n🎯"),
            "aZ09-._~/%20%CF%80%2B%25%3F%23%0A%F0%9F%8E%AF"
        );
        for b in 0..=127u8 {
            let s = (b as char).to_string();
            let expected = if b.is_ascii_alphanumeric() || b"-._~/".contains(&b) {
                s.clone()
            } else {
                format!("%{b:02X}")
            };
            assert_eq!(quote(&s), expected);
        }
    }
    #[cfg(test)]
    #[test]
    fn page_joins_only_nonempty_navigation_without_trimming() {
        for (navigation, content, expected) in [
            ("", "text\n", "text\n"),
            (" ", "", "  · "),
            ("Go", " 源", "Go ·  源"),
        ] {
            let p = Page {
                title: "ignored".into(),
                navigation: navigation.into(),
                content: content.into(),
            };
            assert_eq!(p.body(), expected);
        }
    }

    #[cfg(test)]
    fn page_index(report: bool) -> Value {
        let source = "0123456789abcdefabcd".repeat(2);
        let tag = format!(
            "lean-modules-{source}{}",
            if report { "-report" } else { "" }
        );
        serde_json::json!({"source":source,"version":tag,"kind":if report{"report"}else{"compiler"},"shards":{},"targets":{}})
    }
    #[cfg(test)]
    fn page_row(owner: &str, asset: &str) -> Value {
        serde_json::json!({"version":owner,"asset":asset,"bytes":1_400_000_000,"members":["A","B"]})
    }

    #[cfg(test)]
    #[test]
    fn page_checks_header_then_each_shard_before_targets() {
        use serde_json::json;
        let good = page_index(false);
        let mut index = json!({});
        let fails = |index: &Value| render(index, false, None, false).err().unwrap().to_string();
        assert_eq!(fails(&index), "missing version");
        index["version"] = good["version"].clone();
        assert_eq!(fails(&index), "missing source");
        index["source"] = good["source"].clone();
        assert_eq!(fails(&index), "missing shards");
        index["shards"] = json!({"x":{},"y":{}});
        assert_eq!(fails(&index), "missing shard tag");
        index["shards"]["x"]["version"] = index["version"].clone();
        assert_eq!(fails(&index), "missing shard file");
        index["shards"]["x"]["asset"] = json!("x");
        assert_eq!(fails(&index), "missing shard tag");
        index["shards"]["y"] = page_row(index["version"].as_str().unwrap(), "y");
        assert_eq!(fails(&index), "missing targets");
        index["targets"] = json!({});
        assert_eq!(fails(&index), "missing size");
    }
    #[cfg(test)]
    #[test]
    fn page_uses_keys_even_for_null_assembly_and_preserves_checkout_on_no_match() {
        use serde_json::json;
        let mut index = page_index(true);
        let mut row = page_row(index["version"].as_str().unwrap(), "v9.9.9-x.tar.gz-report");
        for assembly in [json!(null), json!(false), json!({})] {
            row["assembly"] = assembly;
            index["shards"]["x"] = row.clone();
            assert_eq!(
                render(&index, true, None, false).err().unwrap().to_string(),
                "missing shard file"
            );
            index["shards"]["x"]["key"] = json!("v1.2.3-wrong.tar.gz_report");
            let p = render(&index, true, Some("checkout"), false).unwrap();
            assert_eq!(p.title, "Lean module report · mathlib checkout · 01234567");
            assert!(p.content.contains("[v9.9.9-x.tar.gz-report]"));
        }
        index["shards"]["x"]
            .as_object_mut()
            .unwrap()
            .remove("assembly");
        assert_eq!(
            render(&index, true, None, false).unwrap().title,
            "Lean module report · mathlib v9.9.9 · 01234567"
        );
    }
    #[cfg(test)]
    #[test]
    fn page_last_recognized_release_wins_across_current_and_reused_rows() {
        use serde_json::json;
        let mut index = page_index(true);
        let history = format!("lean-modules-{}-report", "f".repeat(40));
        let tag = index["version"].as_str().unwrap().to_string();
        index["shards"]["a"] = page_row(&tag, "v2.3.4-a.tar.gz-report");
        index["shards"]["b"] =
            json!({"version":history,"assembly":null,"key":"v1.0.1-rc.2-b.tar.gz-report"});
        index["shards"]["c"] = page_row(&tag, "v3.4-c.tar.gz-report");
        let page = render(&index, true, Some("ignored"), true).unwrap();
        assert_eq!(page.title, "Lean 模块报告 · mathlib v1.0.1-rc.2 · 01234567");
        assert!(
            page.content
                .contains("本版发布 **2** 个，复用历史分片 **1** 个。")
        );
        index["shards"]["c"]["asset"] = json!("v4.5.6-report");
        assert_eq!(
            render(&index, true, None, false).unwrap().title,
            "Lean module report · mathlib v4.5.6 · 01234567"
        );
        let mut compiler = page_index(false);
        let owner = format!("lean-modules-{}", "b".repeat(40));
        compiler["shards"]["old"] = page_row(&owner, "v4.5.6-old.tar.gz");
        compiler["mathlib"] = json!("c".repeat(40));
        assert_eq!(
            render(&compiler, false, None, false).unwrap().title,
            "Lean compilation cache · mathlib v4.5.6 · 01234567"
        );
        let digest = "c".repeat(64);
        compiler["mathlib"] = json!(digest);
        assert_eq!(release_label(&digest, digest.clone(), true), None);
        let page = render(&compiler, false, Some("v1.2.3"), false).unwrap();
        assert_eq!(page.title, "Lean compilation cache · 01234567");
        assert!(page.content.contains(&owner));
    }
    #[cfg(test)]
    #[test]
    fn page_downloads_preserve_order_owners_counts_escaping_and_mib_rounding() {
        use serde_json::json;
        let mut index = page_index(false);
        let tag = index["version"].as_str().unwrap().to_string();
        let part = format!("{tag}-part-10");
        index["shards"]["a"] = page_row(&part, "x /π+");
        index["shards"]["b"] = page_row(&tag, "simple");
        index["shards"]["b"]["bytes"] = json!(1048575);
        index["targets"] = Value::Object((0..1001).map(|i| (i.to_string(), json!(null))).collect());
        let p = render(&index, false, None, false).unwrap();
        assert!(p.content.contains(
            "**1,001** modules across **2** shards. This release publishes **2** and reuses **0**"
        ));
        let repo =
            option_env!("LEAN_CACHE_REPOSITORY").unwrap_or("the-omega-institute/trureturing");
        let base = format!("https://github.com/{repo}/releases/download/");
        assert!(p.content.contains(&format!("\n| [x /π+]({base}{part}/x%20/%CF%80%2B) | 2 | 1,335.14 MiB |\n| [simple]({base}{tag}/simple) | 2 | 1.00 MiB |")));
        assert!(!p.content.contains("Sources of reused shards"));
    }
    #[cfg(test)]
    #[test]
    fn page_download_metadata_errors_stop_at_the_first_visible_row() {
        use serde_json::json;
        let mut row = json!({});
        for (k, v, e) in [
            ("asset", json!("x"), "missing asset"),
            ("version", json!("v"), "missing owner"),
            ("bytes", json!(0), "missing size"),
            ("members", json!([]), "missing members"),
        ] {
            assert_eq!(download_line(&row, "base").unwrap_err().to_string(), e);
            row[k] = v;
        }
        assert!(
            download_line(&row, "base")
                .unwrap()
                .ends_with("| 0 | 0.00 MiB |")
        );
        let mut index = page_index(false);
        let tag = index["version"].clone();
        index["shards"] = json!({"a":{"version":tag,"asset":"x","bytes":0},
            "b":{"version":tag,"assembly":false,"key":"x"}});
        assert_eq!(
            render(&index, false, None, false)
                .err()
                .unwrap()
                .to_string(),
            "missing members"
        );
        index["shards"]["a"]["members"] = json!([]);
        assert_eq!(
            render(&index, false, None, false)
                .err()
                .unwrap()
                .to_string(),
            "missing asset"
        );
    }
    #[cfg(test)]
    #[test]
    fn page_current_limit_skips_only_display_fields_after_row_32() {
        use serde_json::json;
        let mut index = page_index(false);
        let tag = index["version"].as_str().unwrap().to_string();
        for i in 0..32 {
            index["shards"][format!("{i:02}")] = page_row(&tag, &format!("file{i}"));
        }
        let first = render(&index, false, None, false).unwrap();
        assert!(!first.content.contains("remaining"));
        index["shards"]["32"] = json!({"version":tag,"assembly":null,"key":"v1.2.3-32.tar.gz"});
        let p = render(&index, false, None, false).unwrap();
        assert_eq!(
            p.title,
            "Lean compilation cache · mathlib v1.2.3 · 01234567"
        );
        assert_eq!(p.content.matches("\n| [file").count(), 32);
        assert!(p.content.contains("for the remaining 1 shards."));
        index["shards"]["32"]["key"] = json!(null);
        assert_eq!(
            render(&index, false, None, false)
                .err()
                .unwrap()
                .to_string(),
            "missing shard file"
        );
    }
    #[cfg(test)]
    #[test]
    fn page_history_ranks_counts_then_first_seen_and_limits_to_16_owners() {
        use serde_json::json;
        let mut index = page_index(false);
        for i in 0..17 {
            let owner = format!(
                "lean-modules-{:08x}{}-part-{}",
                17 - i,
                "a".repeat(32),
                i + 1
            );
            index["shards"][format!("{i:02}")] = json!({"version":owner,"asset":"file"});
        }
        index["shards"]["17"] = index["shards"]["03"].clone();
        index["shards"]["18"] = index["shards"]["00"].clone();
        index["shards"]["19"] = index["shards"]["16"].clone();
        index["shards"]["20"] = index["shards"]["16"].clone();
        let p = render(&index, false, None, false).unwrap();
        assert!(!p.content.contains("Downloads for this release"));
        let lines: Vec<_> = p.content.lines().filter(|s| s.starts_with("| [")).collect();
        assert_eq!(lines.len(), 16);
        for (j, i) in [16, 0, 3, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
            .into_iter()
            .enumerate()
        {
            assert!(
                lines[j].starts_with(&format!("| [{:08x} / part {}](", 17 - i, i + 1)),
                "{}",
                lines[j]
            );
            assert!(lines[j].ends_with(match j {
                0 => " | 3 |",
                1 | 2 => " | 2 |",
                _ => " | 1 |",
            }));
        }
        assert!(p.content.contains("for the remaining 1 source releases."));
        index["shards"].as_object_mut().unwrap().remove("15");
        assert!(
            !render(&index, false, None, true)
                .unwrap()
                .body()
                .contains("个来源见")
        );
    }
    #[cfg(test)]
    #[test]
    fn page_headers_route_truth_by_product_and_build_binding() {
        let repo = option_env!("LEAN_CACHE_REPOSITORY").unwrap_or("the-omega-institute/trureturing");
        for (report, old, product) in [
            (false, false, "Lean compilation cache"),
            (false, true, "Lean 编译缓存"),
            (true, false, "Lean module report"),
            (true, true, "Lean 模块报告"),
        ] {
            let index = page_index(report);
            let p = render(&index, report, None, old).unwrap();
            assert_eq!(p.title, format!("{product} · 01234567"));
            let show = report || option_env!("LEAN_CACHE_REPOSITORY").is_none();
            assert_eq!(p.navigation.contains("Truth"), show);
            assert_eq!(
                p.body()
                    .matches(&format!("https://github.com/{repo}/"))
                    .count(),
                if show { 3 } else { 2 }
            );
            assert!(p.content.contains(if old {
                "查看源码（01234567）"
            } else {
                "View source (01234567)"
            }));
            assert!(!p.content.contains("###"));
            assert!(p.content.ends_with(if old {
                "定位文件。"
            } else {
                "to locate its file."
            }));
        }
    }

    #[cfg(test)]
    struct PageProbe {
        lock: Option<String>,
        fail: usize,
        calls: Vec<String>,
    }
    #[cfg(test)]
    impl PageRead<Value> for PageProbe {
        fn read(&mut self) -> Result<Option<String>> {
            self.calls.push("lock".to_string());
            if self.fail == 1 {
                return Err("lock failed".into());
            }
            Ok(self.lock.clone())
        }
        fn draw(&mut self, report: bool, label: Option<&str>, legacy: bool) -> Result<Page> {
            self.calls.push(format!("{report}:{label:?}:{legacy}"));
            if self.fail == self.calls.len() {
                return Err(if legacy {
                    "legacy failed"
                } else {
                    "render failed"
                }
                .into());
            }
            Ok(Page {
                title: if legacy {
                    "Lean 编译缓存 · old"
                } else {
                    "new"
                }
                .into(),
                navigation: "nav".into(),
                content: "x".into(),
            })
        }
    }

    #[cfg(test)]
    #[test]
    fn page_update_checks_lock_then_current_then_legacy_and_keeps_the_first_error() {
        use serde_json::json;
        let row = json!({"name":"Lean 编译缓存 · old","body":"x"});
        let log = ["lock", "true:Some(\"v2\"):false", "true:Some(\"v2\"):true"];
        for fail in 1..=3 {
            let mut io = PageProbe {
                fail,
                lock: Some("v2".into()),
                calls: vec![],
            };
            let e = plan_update(&mut io, &row, true).unwrap_err();
            assert_eq!(
                e.to_string(),
                ["lock failed", "render failed", "legacy failed"][fail - 1]
            );
            assert_eq!(io.calls, &log[..fail]);
        }
    }
    #[cfg(test)]
    #[test]
    fn page_update_requests_only_exact_legacy_prefixes_and_reuses_the_same_label() {
        use serde_json::json;
        for (name, legacy) in [
            (json!("Lean 编译缓存 · "), true),
            (json!("Lean 模块报告 · unknown"), true),
            (json!("Lean 模块报告 ·"), false),
            (json!(" Lean 编译缓存 · old"), false),
            (json!("Lean 编译缓存"), false),
            (json!("Lean module report · old"), false),
            (json!(true), false),
            (json!(null), false),
        ] {
            let mut io = PageProbe {
                fail: 0,
                lock: None,
                calls: vec![],
            };
            let patch = plan_update(&mut io, &json!({"name":name}), false).unwrap();
            assert_eq!(patch, Some(("new".into(), "nav · x".into())));
            let mut log = vec!["lock", "false:None:false"];
            if legacy {
                log.push("false:None:true");
            }
            assert_eq!(io.calls, log);
        }
    }
    #[cfg(test)]
    #[test]
    fn page_update_keeps_only_matching_pairs_and_legacy_content_without_navigation() {
        use serde_json::json;
        for report in [true, false] {
            let index = page_index(report);
            let page = render(&index, report, None, false).unwrap();
            let old = render(&index, report, None, true).unwrap();
            for (name, body, keep) in [
                (json!(page.title), json!(page.body()), true),
                (
                    json!(page.title),
                    json!(page.content),
                    page.navigation.is_empty(),
                ),
                (json!(old.title), json!(old.body()), true),
                (json!(old.title), json!(old.content), true),
                (json!(old.title), json!(page.body()), false),
                (json!(page.title), json!(old.content), false),
                (json!(format!("{} ", old.title)), json!(old.content), false),
                (json!(old.title), json!(format!("{}\n", old.body())), false),
                (json!(page.title), json!(null), false),
                (json!(false), json!(page.body()), false),
            ] {
                let patch = update(&index, &json!({"name":name,"body":body}), report).unwrap();
                assert_eq!(patch, (!keep).then(|| (page.title.clone(), page.body())));
            }
        }
    }

    #[cfg(test)]
    #[test]
    fn page_report_overflow_uses_the_build_repository_and_preserves_all_three_editions() {
        use serde_json::json;
        use sha2::{Digest, Sha256};
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}-report");
        let mut shards = json!({});
        for i in 0..52 {
            let owner = match i {
                1 => tag.clone(),
                0..34 => format!("{tag}-part-2"),
                _ => format!("lean-modules-{:040x}-report-part-3", i % 17),
            };
            shards[i.to_string()] = json!({"members":["A"],"version":owner,"asset":format!("foo x+{i}π"),"bytes":1400000000+i});
        }
        shards["1"]["assembly"] = json!(true);
        shards["1"]["key"] = json!("v4.36.0-rc.1-1.tar.gz-report");
        let index = json!({"source":source,"version":tag,"shards":shards,"targets":{},"kind":"report"});
        let page = render(&index, true, Some("v4.33.0"), false).unwrap();
        let legacy = render(&index, true, Some("v4.33.0"), true).unwrap();

        let original = "https://github.com/the-omega-institute/trureturing/";
        let repo = option_env!("LEAN_CACHE_REPOSITORY").unwrap_or("the-omega-institute/trureturing");
        let expected = format!("https://github.com/{repo}/");
        for (title, body, links, hash) in [
            (
                &page.title,
                page.body(),
                53,
                "8c22689eb6687db631d71c7b0f614ab83d8b18242d3cf52726a1030bd6ce5ea2",
            ),
            (
                &legacy.title,
                legacy.body(),
                53,
                "b9af5b1242d2ae49870a9593d4e7fa1c3604a5d285aae52ccde7e392f1752740",
            ),
            (
                &legacy.title,
                legacy.content.clone(),
                52,
                "2d50de06a2441387b90e69fc25451050ca477120899a32139cb49a3db44c7a07",
            ),
        ] {
            assert_eq!(body.matches("https://github.com/").count(), links);
            assert_eq!(body.matches(&expected).count(), links);
            assert_eq!(
                format!(
                    "{:x}",
                    Sha256::digest(body.replace(&expected, original).as_bytes())
                ),
                hash
            );
            let stored = json!({"name":title,"body":body});
            assert_eq!(update(&index, &stored, true).unwrap(), None);
            let stale = json!({"name":title,"body":format!("{body} ")});
            assert_eq!(
                update(&index, &stale, true).unwrap(),
                Some((page.title.clone(), page.body()))
            );
        }
    }
}
