//! Bind the downloaded manifest to one published Release before inspecting its producer.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (partition@ == requested@ && tag@ == expected@ && same_key && valid_commit && valid_id)
))]
fn attributed(
    partition: &[u8],
    requested: &[u8],
    tag: &[u8],
    expected: &[u8],
    same_key: bool,
    valid_commit: bool,
    valid_id: bool,
) -> bool {
    equal_bytes(partition, requested)
        && equal_bytes(tag, expected)
        && same_key
        && valid_commit
        && valid_id
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (verification && ci && valid_name && integration)
))]
fn named_scope(verification: bool, ci: bool, valid_name: bool, integration: bool) -> bool {
    verification && ci && valid_name && integration
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (!present || text)))]
fn candidate_scope(present: bool, text: bool) -> bool {
    !present || text
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.is_some() == (prior <= 99 * 1_610_612_736 && 0 < size && size <= 1_610_612_736),
    next.is_some() ==> next.unwrap() == prior + size && next.unwrap() <= 100 * 1_610_612_736
))]
fn add_part(prior: u64, size: u64) -> Option<u64> {
    // At most 99 earlier chunks of 1.5 GiB each.
    if prior <= 99 * 1_610_612_736 && size > 0 && size <= 1_610_612_736 {
        Some(prior + size)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (claimed@ == computed@ && !has_parts && 0 < size && size <= 100 * 1_610_612_736)
))]
fn physical_volume(claimed: &[u8], computed: &[u8], has_parts: bool, size: u64) -> bool {
    equal_bytes(claimed, computed) && !has_parts && size > 0 && size <= 100 * 1_610_612_736
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (0 < size && size <= 32 * 1024 * 1024)
))]
fn index_size(size: u64) -> bool {
    size > 0 && size <= 32 * 1024 * 1024
}

// MapAccess exposes a name before its value. A duplicate must stop here,
// even when reading that value would also fail.
#[cfg(verus_keep_ghost)]
verus! {
type Fields<V,E> = Seq<Result<(String,Result<V,E>),E>>;
trait ObjectReader<'de,V,E>{
    type Object;
    spec fn fields(&self)->Fields<V,E>;
    spec fn current(&self)->Result<V,E>;
    spec fn members(object:&Self::Object)->Map<Seq<char>,V>;
    spec fn repeated(name:Seq<char>)->E;
    fn empty()->(r:Self::Object) ensures Self::members(&r)==Map::empty();
    fn key(&mut self)->(r:Result<Option<String>,E>)
        ensures if old(self).fields().len()==0 { r==Ok(None) }
            else { match old(self).fields()[0] {
                Err(e)=>r==Err(e),
                Ok((k,v))=>r==Ok(Some(k)) && final(self).current()==v &&
                    final(self).fields()==old(self).fields().drop_first(),
            }};
    fn value(&mut self)->(r:Result<V,E>)
        ensures r==old(self).current(),final(self).fields()==old(self).fields();
    fn contains(obj:&Self::Object,k:&String)->(b:bool)
        ensures b==Self::members(obj).contains_key(k@);
    fn insert(obj:&mut Self::Object,k:String,v:V)
        ensures Self::members(final(obj))==Self::members(old(obj)).insert(k@,v);
    fn duplicate(k:&String)->(e:E) ensures e==Self::repeated(k@);
}
spec fn object_result<'de,V,E,A:ObjectReader<'de,V,E>>(fields:Fields<V,E>,seen:Map<Seq<char>,V>)
    ->Result<Map<Seq<char>,V>,E>
    decreases fields.len()
{
    if fields.len()==0 {Ok(seen)}else{
        match fields[0] {
            Err(e)=>Err(e),
            Ok((k,entry))=>if seen.contains_key(k@){Err(A::repeated(k@))}else{
                match entry{
                    Err(e)=>Err(e),
                    Ok(value)=>object_result::<V,E,A>(fields.drop_first(),seen.insert(k@,value)),
                }
            },
        }
    }
}
trait ArrayReader<'de,V,E>{
    spec fn elements(&self)->Seq<Result<V,E>>;
    fn element(&mut self)->(r:Result<Option<V>,E>)
        ensures if old(self).elements().len()==0 {r==Ok(None)}
            else {final(self).elements()==old(self).elements().drop_first() &&
                match old(self).elements()[0]{
                    Err(e)=>r==Err(e),Ok(v)=>r==Ok(Some(v)),
                }};
}
spec fn array_result<V,E>(elements:Seq<Result<V,E>>,values:Seq<V>)->Result<Seq<V>,E>
    decreases elements.len()
{
    if elements.len()==0 {Ok(values)}else{
        match elements[0] {
            Err(e)=>Err(e),Ok(v)=>array_result(elements.drop_first(),values.push(v)),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ObjectReader<'de, V, E> {
    type Object;
    fn empty() -> Self::Object;
    fn key(&mut self) -> Result<Option<String>, E>;
    fn value(&mut self) -> Result<V, E>;
    fn contains(obj: &Self::Object, k: &String) -> bool;
    fn insert(obj: &mut Self::Object, k: String, v: V);
    fn duplicate(k: &String) -> E;
}
#[cfg(not(verus_keep_ghost))]
trait ArrayReader<'de, V, E> {
    fn element(&mut self) -> Result<Option<V>, E>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    object_result::<V,E,A>(old(map).fields(),Map::empty())==
        match out{Ok(obj)=>Ok(A::members(&obj)),Err(e)=>Err(e)},
))]
fn unique_object<'de, V, E, A: ObjectReader<'de, V, E>>(map: &mut A) -> Result<A::Object, E> {
    let mut object = A::empty();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant object_result::<V,E,A>(map.fields(),A::members(&object))==object_result::<V,E,A>(old(map).fields(),Map::empty()),
        decreases map.fields().len(),
    ))]
    loop {
        let Some(key) = map.key()? else {
            return Ok(object);
        };
        if A::contains(&object, &key) {
            return Err(A::duplicate(&key));
        }
        A::insert(&mut object, key, map.value()?);
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    array_result(old(seq).elements(),Seq::empty())==match out{Ok(a)=>Ok(a@),Err(e)=>Err(e)},
))]
fn unique_array<'de, V, E, A: ArrayReader<'de, V, E>>(seq: &mut A) -> Result<Vec<V>, E> {
    let mut array = Vec::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant array_result(seq.elements(),array@)==array_result(old(seq).elements(),Seq::empty()),
        decreases seq.elements().len(),
    ))]
    loop {
        let Some(item) = seq.element()? else {
            return Ok(array);
        };
        array.push(item);
    }
}

// Keep the four-byte BOM checks ahead of the overlapping UTF-16 prefixes.
// Offsets are bytes in the original, already measured and hashed input.
#[cfg(verus_keep_ghost)]
verus! {
spec fn detection(b:Seq<u8>)->(usize,bool,usize){
    let n=b.len();
    if n>=4 && b[0]==0 && b[1]==0 && b[2]==254 && b[3]==255 {(4,false,4)}
    else if n>=4 && b[0]==255 && b[1]==254 && b[2]==0 && b[3]==0 {(4,true,4)}
    else if n>=2 && b[0]==254 && b[1]==255 {(2,false,2)}
    else if n>=2 && b[0]==255 && b[1]==254 {(2,true,2)}
    else if n>=4 && b[0]==0 && b[1]==0 {(4,false,0)}
    else if n>=4 && b[1]==0 && b[2]==0 && b[3]==0 {(4,true,0)}
    else if n>=2 && b[0]==0 {(2,false,0)}
    else if n>=2 && b[1]==0 {(2,true,0)}
    else if n>=3 && b[0]==239 && b[1]==187 && b[2]==191 {(1,false,3)}
    else {(1,false,0)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==detection(bytes@),out.2<=bytes.len(),out.0==1 || out.0==2 || out.0==4,
))]
fn encoding(bytes: &[u8]) -> (usize, bool, usize) {
    let n = bytes.len();
    if n >= 4 && bytes[0] == 0 && bytes[1] == 0 && bytes[2] == 0xfe && bytes[3] == 0xff {
        (4, false, 4)
    } else if n >= 4 && bytes[0] == 0xff && bytes[1] == 0xfe && bytes[2] == 0 && bytes[3] == 0 {
        (4, true, 4)
    } else if n >= 2 && bytes[0] == 0xfe && bytes[1] == 0xff {
        (2, false, 2)
    } else if n >= 2 && bytes[0] == 0xff && bytes[1] == 0xfe {
        (2, true, 2)
    } else if n >= 4 && bytes[0] == 0 && bytes[1] == 0 {
        (4, false, 0)
    } else if n >= 4 && bytes[1] == 0 && bytes[2] == 0 && bytes[3] == 0 {
        (4, true, 0)
    } else if n >= 2 && bytes[0] == 0 {
        (2, false, 0)
    } else if n >= 2 && bytes[1] == 0 {
        (2, true, 0)
    } else if n >= 3 && bytes[0] == 0xef && bytes[1] == 0xbb && bytes[2] == 0xbf {
        (1, false, 3)
    } else {
        (1, false, 0)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Wire:Sized {
    type Error;
    spec fn message(reason:Seq<char>)->Self::Error;
    spec fn utf8(bytes:Seq<u8>)->Result<Self,Self::Error>;
    spec fn text(bytes:Seq<u8>,width:usize,little:bool)->Result<String,Self::Error>;
    spec fn json(text:Seq<char>)->Result<Self,Self::Error>;
    fn error(reason:&'static str)->(e:Self::Error) ensures e==Self::message(reason@);
    fn parse_bytes(data:&[u8])->(v:Result<Self,Self::Error>) ensures v==Self::utf8(data@);
    fn parse_text(s:&str)->(v:Result<Self,Self::Error>) ensures v==Self::json(s@);
    fn le16(data:&[u8])->(r:Result<String,Self::Error>) requires data.len()%2==0, ensures r==Self::text(data@,2,true);
    fn be16(data:&[u8])->(r:Result<String,Self::Error>) requires data.len()%2==0, ensures r==Self::text(data@,2,false);
    fn le32(data:&[u8])->(r:Result<String,Self::Error>) requires data.len()%4==0, ensures r==Self::text(data@,4,true);
    fn be32(data:&[u8])->(r:Result<String,Self::Error>) requires data.len()%4==0, ensures r==Self::text(data@,4,false);
}
spec fn decoded<V:Wire>(wire:Seq<u8>)->Result<V,V::Error>{
    let (width,little,offset)=detection(wire);
    let data=wire.skip(offset as int);
    if width==1 {V::utf8(data)}
    else if data.len() as nat%width as nat!=0 {Err(V::message("truncated manifest code unit"@))}
    else {match V::text(data,width,little){
        Err(e)=>Err(e),
        Ok(s)=>V::json(s@),
    }}
}
}
#[cfg(not(verus_keep_ghost))]
trait Wire: Sized {
    type Error;
    fn error(reason: &'static str) -> Self::Error;
    fn parse_bytes(data: &[u8]) -> Result<Self, Self::Error>;
    fn parse_text(s: &str) -> Result<Self, Self::Error>;
    fn le16(data: &[u8]) -> Result<String, Self::Error>;
    fn be16(data: &[u8]) -> Result<String, Self::Error>;
    fn le32(data: &[u8]) -> Result<String, Self::Error>;
    fn be32(data: &[u8]) -> Result<String, Self::Error>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==decoded::<V>(bytes@)))]
fn decode_wire<V: Wire>(bytes: &[u8]) -> Result<V, V::Error> {
    let (width, little, offset) = encoding(bytes);
    let data = &bytes[offset..bytes.len()];
    if width == 1 {
        return V::parse_bytes(data);
    }
    if data.len() % width != 0 {
        return Err(V::error("truncated manifest code unit"));
    }
    let text = if width == 2 {
        if little { V::le16(data) } else { V::be16(data) }
    } else if little {
        V::le32(data)
    } else {
        V::be32(data)
    }?;
    V::parse_text(text.as_str())
}

use crate::publication_policy::{commit_id, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

const MANIFEST: &str = "manifest.json";
const ATTRIBUTION: &str = "snapshot partition or source attribution mismatch";
const INVENTORY: &str = "snapshot asset set is incomplete";
const PARTS: &str = "invalid archive parts inventory";
const SCOPE: &str = "test volume scope requires a named protected integration publication";
const DIGEST: &str = "transferred asset digest mismatch";

#[cfg(verus_keep_ghost)]
verus! {
type Name=Seq<char>;
spec fn digit(b:u8)->bool{48<=b<=57}
spec fn ascii_alnum(b:u8)->bool{digit(b) || 65<=b<=90 || 97<=b<=122}
spec fn allowed(b:u8)->bool{ascii_alnum(b) || b==46 || b==95 || b==45}
spec fn valid_chars(s:Seq<u8>,slash:bool)->bool{
    forall|i:int|0<=i<s.len() ==> allowed(#[trigger] s[i]) || slash && s[i]==47
}
spec fn decimal(s:Seq<u8>)->bool{
    s.len()>0 && s[0]!=48 && forall|i:int|0<=i<s.len() ==> digit(#[trigger] s[i])
}
spec fn stamped(s:Seq<u8>)->bool{
    s.len()==22 && forall|i:int|0<=i<s.len() ==> {
        let b=#[trigger] s[i];
        if i==8{b==84}else if i==21{b==90}else{digit(b)}
    }
}
spec fn hex(s:Seq<u8>,width:nat)->bool{
    s.len()==width && forall|i:int|0<=i<s.len() ==> digit(#[trigger] s[i]) || 97<=s[i]<=102
}
trait Document:Wire {
    spec fn count(&self)->Option<usize>;
    spec fn array(&self)->Option<&[Self]>;
    spec fn number(&self)->Option<u64>;
    spec fn missing_or_null(&self)->bool;
    spec fn present(&self,key:Name)->bool;
    spec fn numbered(asset:Name,i:usize)->Name;
    fn object_len(&self)->(n:Option<usize>) ensures n==self.count();
    fn items(&self)->(xs:Option<&[Self]>) ensures xs==self.array();
    fn unsigned(&self)->(n:Option<u64>) ensures n==self.number();
    fn null(&self)->(b:bool) ensures b==self.missing_or_null();
    fn has(&self,k:&str)->(b:bool) ensures b==self.present(k@);
    fn part(asset:&str,i:usize)->(s:String) ensures s@==Self::numbered(asset@,i);
    spec fn rendered(tag:Name,partition:Name,format:Name,execution:Name)->String;
    spec fn suffix(branch:Name,test:Name)->Result<String,Self::Error>;
    fn render(tag:&str,partition:&str,format:&str,execution:&str)->(s:String) ensures s==Self::rendered(tag@,partition@,format@,execution@);
    fn test_suffix(branch:&str,test:&str)->(r:Result<String,Self::Error>) ensures r==Self::suffix(branch@,test@);
    type Month;
    spec fn at(&self,k:Name)->Self;
    spec fn string(&self)->Option<&str>;
    spec fn parts<'a>(id:&'a str,kind:Name)->Option<(&'a str,&'a str)>;
    spec fn year_of(stamp:&str)->Result<i32,Self::Error>;
    spec fn month_of(stamp:&str)->Result<Self::Month,Self::Error>;
    spec fn calendar(stamp:&str,year:i32,month:Self::Month)->Result<(),Self::Error>;
    spec fn clock(stamp:&str)->Result<(),Self::Error>;
    fn field(&self,k:&str)->(v:&Self) ensures *v==self.at(k@);
    fn as_text(&self)->(s:Option<&str>) ensures s==self.string();
    fn split<'a>(id:&'a str,kind:&str)->(pair:Option<(&'a str,&'a str)>) ensures pair==Self::parts(id,kind@);
    fn year(stamp:&str)->(r:Result<i32,Self::Error>) requires stamped(stamp.spec_bytes()), ensures r==Self::year_of(stamp);
    fn month(stamp:&str)->(r:Result<Self::Month,Self::Error>) requires stamped(stamp.spec_bytes()), ensures r==Self::month_of(stamp);
    fn date(stamp:&str,y:i32,m:Self::Month)->(r:Result<(),Self::Error>) requires stamped(stamp.spec_bytes()), ensures r==Self::calendar(stamp,y,m);
    fn time(stamp:&str)->(r:Result<(),Self::Error>) requires stamped(stamp.spec_bytes()), ensures r==Self::clock(stamp);
}
}
#[cfg(not(verus_keep_ghost))]
trait Document: Wire {
    fn object_len(&self) -> Option<usize>;
    fn items(&self) -> Option<&[Self]>;
    fn unsigned(&self) -> Option<u64>;
    fn null(&self) -> bool;
    fn has(&self, k: &str) -> bool;
    fn part(asset: &str, i: usize) -> String;
    fn render(tag: &str, partition: &str, format: &str, execution: &str) -> String;
    fn test_suffix(branch: &str, test: &str) -> Result<String, Self::Error>;
    type Month;
    fn field(&self, k: &str) -> &Self;
    fn as_text(&self) -> Option<&str>;
    fn split<'a>(id: &'a str, kind: &str) -> Option<(&'a str, &'a str)>;
    fn year(stamp: &str) -> Result<i32, Self::Error>;
    fn month(stamp: &str) -> Result<Self::Month, Self::Error>;
    fn date(stamp: &str, y: i32, m: Self::Month) -> Result<(), Self::Error>;
    fn time(stamp: &str) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==decimal(value.spec_bytes())))]
fn positive(value: &str) -> bool {
    let bytes = value.as_bytes();
    if bytes.len() == 0 || bytes[0] == b'0' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant bytes@==value.spec_bytes(),bytes.len()>0,bytes[0]!=48,i<=bytes.len(),forall|j:int|0<=j<i ==> digit(#[trigger] bytes@[j]),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        if bytes[i] < b'0' || bytes[i] > b'9' {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==stamped(bytes@)))]
fn stamp_shape(bytes: &[u8]) -> bool {
    if bytes.len() != 22 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant bytes.len()==22,i<=bytes.len(),forall|j:int|0<=j<i ==> {
            let b=#[trigger] bytes@[j];
            if j==8{b==84}else if j==21{b==90}else{digit(b)}
        },
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        let valid = match i {
            8 => b == b'T',
            21 => b == b'Z',
            _ => b'0' <= b && b <= b'9',
        };
        if !valid {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==prefix@.is_prefix_of(bytes@)))]
fn starts(bytes: &[u8], prefix: &[u8]) -> bool {
    prefix.len() <= bytes.len() && equal_bytes(&bytes[0..prefix.len()], prefix)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn is_text<V:Document>(v:&V,text:&str)->bool{
    match v.string(){Some(s)=>s@==text@,None=>false}
}
spec fn ci_id(id:&str)->bool{"ci-".spec_bytes().is_prefix_of(id.spec_bytes())}
spec fn publication<V:Document>(id:&str)->bool{
    if ci_id(id){match V::parts(id,"ci-"@){
        Some((run,attempt))=>decimal(run.spec_bytes()) && decimal(attempt.spec_bytes()),None=>false,
    }}else{match V::parts(id,"local-"@){
        Some((sha,stamp))=>hex(sha.spec_bytes(),12) && stamped(stamp.spec_bytes()),None=>false,
    }}
}
spec fn identity<V:Document>(v:&V,id:&str,commit:&str)->Result<(),V::Error>{
    let invalid=Err(V::message(ATTRIBUTION@));
    if ci_id(id){match V::parts(id,"ci-"@){
        Some((run,attempt))=>if is_text(&v.at("workflow_run_id"@),run) && is_text(&v.at("workflow_run_attempt"@),attempt){Ok(())}else{invalid},
        None=>invalid,
    }}else{match V::parts(id,"local-"@){
        None=>invalid,
        Some((sha,stamp))=>if !sha.spec_bytes().is_prefix_of(commit.spec_bytes()){invalid}else{
            match V::year_of(stamp){
                Err(e)=>Err(e),Ok(year)=>match V::month_of(stamp){
                    Err(e)=>Err(e),Ok(month)=>if year==0{Err(V::message("invalid local publication year"@))}
                    else{match V::calendar(stamp,year,month){
                        Err(e)=>Err(e),Ok(())=>V::clock(stamp),
                    }},
                },
            }
        },
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==publication::<V>(id)))]
fn valid_id<V: Document>(id: &str) -> bool {
    if starts(id.as_bytes(), "ci-".as_bytes()) {
        let Some((run, attempt)) = V::split(id, "ci-") else {
            return false;
        };
        return positive(run) && positive(attempt);
    }
    let Some((sha, stamp)) = V::split(id, "local-") else {
        return false;
    };
    lowercase_hex(sha.as_bytes(), 12) && stamp_shape(stamp.as_bytes())
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==is_text(v,text)))]
fn text_is<V: Document>(v: &V, text: &str) -> bool {
    match v.as_text() {
        Some(s) => s == text,
        None => false,
    }
}
// Tag enumeration checks only the shape. The manifest also binds the actual date.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires publication::<V>(id),
    ensures out==identity(manifest,id,commit),
))]
fn check_identity<V: Document>(manifest: &V, id: &str, commit: &str) -> Result<(), V::Error> {
    if starts(id.as_bytes(), "ci-".as_bytes()) {
        let Some((run, attempt)) = V::split(id, "ci-") else {
            return Err(V::error(ATTRIBUTION));
        };
        if !text_is(manifest.field("workflow_run_id"), run)
            || !text_is(manifest.field("workflow_run_attempt"), attempt)
        {
            return Err(V::error(ATTRIBUTION));
        }
    } else {
        let Some((sha, stamp)) = V::split(id, "local-") else {
            return Err(V::error(ATTRIBUTION));
        };
        if !starts(commit.as_bytes(), sha.as_bytes()) {
            return Err(V::error(ATTRIBUTION));
        }
        let year = V::year(stamp)?;
        let month = V::month(stamp)?;
        if year == 0 {
            return Err(V::error("invalid local publication year"));
        }
        V::date(stamp, year, month)?;
        V::time(stamp)?;
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ascii_alnum(b)))]
fn alnum(b: u8) -> bool {
    b'0' <= b && b <= b'9' || b'A' <= b && b <= b'Z' || b'a' <= b && b <= b'z'
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==allowed(b)))]
fn name_byte(b: u8) -> bool {
    alnum(b) || matches!(b, b'.' | b'_' | b'-')
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid_chars(s@,slash)))]
fn name_chars(s: &[u8], slash: bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),forall|j:int|0<=j<i ==> allowed(#[trigger] s@[j]) || slash && s@[j]==47,
        decreases s.len()-i,
    ))]
    while i < s.len() {
        let b = s[i];
        if !(name_byte(b) || slash && b == b'/') {
            return false;
        }
        i += 1;
    }
    true
}

const INTEGRATION: &str = "refs/heads/integration-";
#[cfg(verus_keep_ghost)]
verus! {
spec fn integration(b:Seq<u8>)->bool{
    let p=INTEGRATION.spec_bytes();
    p.is_prefix_of(b) && b.len()>p.len() && valid_chars(b.skip(p.len() as int),true)
}
spec fn test_name(b:Seq<u8>)->bool{
    0<b.len()<=80 && ascii_alnum(b[0]) && valid_chars(b,false)
}
spec fn stem(verify:bool,layout:u8)->Option<&'static str>{
    match (verify,layout){
        (false,4)=>Some("lean-cache-v2-"),(false,5)=>Some("lean-cache-v3-"),(false,6)=>Some("lean-cache-v4-"),
        (true,4)=>Some("lean-cache-verify-v1-"),(true,5)=>Some("lean-cache-verify-v2-"),(true,6)=>Some("lean-cache-verify-v3-"),
        _=>None,
    }
}
spec fn prefix_result<V:Document>(partition:&str,key:&V,verify:bool,layout:u8)->Result<String,V::Error>{
    match stem(verify,layout){
        None=>Err(V::message("unsupported snapshot layout"@)),
        Some(tag)=>match key.at("report_format"@).string(){
            None=>Err(V::message("missing report format"@)),
            Some(format)=>match key.at("execution_sha256"@).string(){
                None=>Err(V::message("missing execution digest"@)),
                Some(execution)=>Ok(V::rendered(tag@,partition@,format@,execution@)),
            }
        }
    }
}
spec fn namespace_result<V:Document>(partition:&str,key:&V,verify:bool,id:&str,test:Option<&str>,source:Option<&str>)
    ->Result<Name,V::Error>
{
    match prefix_result(partition,key,verify,6){
        Err(e)=>Err(e),
        Ok(addr)=>{
            let base=addr@+if ci_id(id){"ci-"@}else{"local-"@};
            match test {
                None=>Ok(base),
                Some(t)=>match source{
                    None=>Err(V::message(SCOPE@)),
                    Some(branch)=>if verify && ci_id(id) && test_name(t.spec_bytes()) && integration(branch.spec_bytes()){
                        match V::suffix(branch@,t@){
                            Err(e)=>Err(e),Ok(end)=>Ok(base+end@),
                        }
                    }else{Err(V::message(SCOPE@))},
                }
            }
        },
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==integration(branch.spec_bytes())))]
fn integration_ref(branch: &str) -> bool {
    let bytes = branch.as_bytes();
    let p = INTEGRATION.as_bytes();
    starts(bytes, p) && bytes.len() > p.len() && name_chars(&bytes[p.len()..bytes.len()], true)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==prefix_result(partition,key,verification,layout)))]
fn manifest_prefix<V: Document>(
    partition: &str,
    key: &V,
    verification: bool,
    layout: u8,
) -> Result<String, V::Error> {
    let stem = match (verification, layout) {
        (false, 4) => "lean-cache-v2-",
        (false, 5) => "lean-cache-v3-",
        (false, 6) => "lean-cache-v4-",
        (true, 4) => "lean-cache-verify-v1-",
        (true, 5) => "lean-cache-verify-v2-",
        (true, 6) => "lean-cache-verify-v3-",
        _ => return Err(V::error("unsupported snapshot layout")),
    };
    let Some(format) = key.field("report_format").as_text() else {
        return Err(V::error("missing report format"));
    };
    let Some(execution) = key.field("execution_sha256").as_text() else {
        return Err(V::error("missing execution digest"));
    };
    Ok(V::render(stem, partition, format, execution))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    namespace_result(partition,key,verification,identity,test_id,source_ref)==match out{Ok(s)=>Ok(s@),Err(e)=>Err(e)},
))]
fn manifest_namespace<V: Document>(
    partition: &str,
    key: &V,
    verification: bool,
    identity: &str,
    test_id: Option<&str>,
    source_ref: Option<&str>,
) -> Result<String, V::Error> {
    let mut address = manifest_prefix(partition, key, verification, 6)?;
    // The selector asks for the CI namespace using the sentinel "ci-publisher".
    let ci = starts(identity.as_bytes(), "ci-".as_bytes());
    address.push_str(if ci { "ci-" } else { "local-" });
    if let Some(test) = test_id {
        let Some(branch) = source_ref else {
            return Err(V::error(SCOPE));
        };
        let b = test.as_bytes();
        let valid_name = b.len() <= 80 && b.len() > 0 && alnum(b[0]) && name_chars(b, false);
        if !named_scope(verification, ci, valid_name, integration_ref(branch)) {
            return Err(V::error(SCOPE));
        }
        let suffix = V::test_suffix(branch, test)?;
        address.push_str(suffix.as_str());
    }
    Ok(address)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn digest_text<V:Document>(v:&V)->bool{
    match v.string(){None=>false,Some(s)=>hex(s.spec_bytes(),64)}
}
spec fn size_of_entry<V:Document>(entry:&V,name:Name)->Option<u64>{
    if entry.count()==Some(3usize) && (match entry.at("name"@).string(){Some(s)=>s@==name,None=>false}) &&
        digest_text(&entry.at("sha256"@)){
        entry.at("bytes"@).number()
    }else{None}
}
spec fn sum_parts<V:Document>(rows:Seq<V>,asset:Name,i:nat,total:u64)->Option<u64>
    decreases rows.len()-i
{
    if i>=rows.len(){Some(total)}else{
        let n=if rows.len()==1{asset}else{V::numbered(asset,i as usize)};
        match size_of_entry(&rows[i as int],n){
            None=>None,
            Some(size)=>if total<=99*1610612736 && 0<size<=1610612736{
                sum_parts(rows,asset,i+1,(total+size) as u64)
            }else{None},
        }
    }
}
spec fn parts_result<V:Document>(manifest:&V,layout:u8)->Result<&[V],V::Error>{
    let asset=if layout==5{"lean-members"@}else{"lean-build.tgz"@};
    let invalid=Err(V::message(PARTS@));
    match manifest.at("parts"@).array(){
        None=>invalid,
        Some(rows)=>if !(1<=rows@.len()<=100){invalid}else{
            match sum_parts(rows@,asset,0,0){
                None=>invalid,
                Some(total)=>if manifest.at("archive_bytes"@).number()==Some(total){Ok(rows)}
                    else{Err(V::message("archive byte count does not match its parts"@))},
            }
        },
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==digest_text(value)))]
fn digest<V: Document>(value: &V) -> bool {
    match value.as_text() {
        Some(s) => lowercase_hex(s.as_bytes(), 64),
        None => false,
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==size_of_entry(entry,name@)))]
fn entry_size<V: Document>(entry: &V, name: &str) -> Option<u64> {
    if entry.object_len()? != 3
        || !text_is(entry.field("name"), name)
        || !digest(entry.field("sha256"))
    {
        return None;
    }
    entry.field("bytes").unsigned()
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==parts_result(manifest,layout),out matches Ok(xs) ==> 1<=xs.len()<=100,
))]
fn declared_parts<V: Document>(manifest: &V, layout: u8) -> Result<&[V], V::Error> {
    let asset = if layout == 5 {
        "lean-members"
    } else {
        "lean-build.tgz"
    };
    let Some(parts) = manifest.field("parts").items() else {
        return Err(V::error(PARTS));
    };
    if parts.len() == 0 || parts.len() > 100 {
        return Err(V::error(PARTS));
    }
    let mut total = 0u64;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 1<=parts.len()<=100,i<=parts.len(),manifest.at("parts"@).array()==Some(parts),
            asset@==if layout==5{"lean-members"@}else{"lean-build.tgz"@},
            sum_parts(parts@,asset@,i as nat,total)==sum_parts(parts@,asset@,0,0),
        decreases parts.len()-i,
    ))]
    while i < parts.len() {
        let name = if parts.len() == 1 {
            asset.to_owned()
        } else {
            V::part(asset, i)
        };
        let Some(size) = entry_size(&parts[i], name.as_str()) else {
            return Err(V::error(PARTS));
        };
        let Some(next) = add_part(total, size) else {
            return Err(V::error(PARTS));
        };
        total = next;
        i += 1;
    }
    if manifest.field("archive_bytes").unsigned() != Some(total) {
        return Err(V::error("archive byte count does not match its parts"));
    }
    Ok(parts)
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn volume_result<V:Document>(partition:&str,key:&V,verify:bool,id:&str,m:&V)->Result<(),V::Error>{
    let raw=m.at("volume_test_id"@);
    let test=if raw.missing_or_null(){None}else{raw.string()};
    if !raw.missing_or_null() && test.is_none(){Err(V::message(SCOPE@))}
    else{match namespace_result(partition,key,verify,id,test,m.at("source_ref"@).string()){
        Err(e)=>Err(e),
        Ok(scope)=>{
            let claimed=match m.at("volume_scope"@).string(){None=>""@,Some(s)=>s@};
            let bytes=match m.at("archive_bytes"@).number(){None=>0u64,Some(n)=>n};
            if vstd::utf8::encode_utf8(claimed)==vstd::utf8::encode_utf8(scope) && !m.present("parts"@) && 0<bytes<=100*1610612736 {Ok(())}
            else{Err(V::message("invalid physical volume namespace or snapshot size"@))}
        }
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==volume_result(partition,key,verification,id,manifest)))]
fn check_volume<V: Document>(
    partition: &str,
    key: &V,
    verification: bool,
    id: &str,
    manifest: &V,
) -> Result<(), V::Error> {
    let raw = manifest.field("volume_test_id");
    let test = if raw.null() {
        None
    } else {
        let Some(s) = raw.as_text() else {
            return Err(V::error(SCOPE));
        };
        Some(s)
    };
    let scope = manifest_namespace(
        partition,
        key,
        verification,
        id,
        test,
        manifest.field("source_ref").as_text(),
    )?;
    let claimed = manifest.field("volume_scope").as_text().unwrap_or("");
    if !physical_volume(
        claimed.as_bytes(),
        scope.as_str().as_bytes(),
        manifest.has("parts"),
        manifest.field("archive_bytes").unsigned().unwrap_or(0),
    ) {
        return Err(V::error(
            "invalid physical volume namespace or snapshot size",
        ));
    }
    Ok(())
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn valid_index<V:Document>(entry:&V)->bool{
    match size_of_entry(entry,"index.json.gz"@){Some(n)=>0<n<=32*1024*1024,None=>false}
}
spec fn entries_result<'a,V:Document>(manifest:&'a V,layout:u8,partition:&str,key:&V,verify:bool,id:&str)
    ->Result<Seq<&'a V>,V::Error>{
    let parts:Result<Seq<&V>,V::Error>=if layout==6{
        match volume_result(partition,key,verify,id,manifest){Err(e)=>Err(e),Ok(())=>Ok(Seq::empty())}
    }else{
        match parts_result(manifest,layout){
            Err(e)=>Err(e),
            Ok(xs)=>Ok(xs@.map_values(|v:V|&v)),
        }
    };
    match parts{
        Err(e)=>Err(e),
        Ok(rows)=>if layout<5{Ok(rows)}
        else if !digest_text(&manifest.at("archive_sha256"@)) || !digest_text(&manifest.at("lake_inputs_sha256"@)){
            Err(V::message("invalid indexed archive or workspace digest"@))
        }else if !valid_index(&manifest.at("index"@)){
            Err(V::message("invalid Release index asset"@))
        }else{Ok(rows.push(&manifest.at("index"@)))},
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    entries_result(manifest,layout,partition,key,verification,id)==match out{Ok(es)=>Ok(es@),Err(e)=>Err(e)},
    out matches Ok(es) ==> es.len()<=101,
))]
fn declared_entries<'a, V: Document>(
    manifest: &'a V,
    layout: u8,
    partition: &str,
    key: &V,
    verification: bool,
    id: &str,
) -> Result<Vec<&'a V>, V::Error> {
    let mut entries = Vec::new();
    if layout == 6 {
        check_volume(partition, key, verification, id, manifest)?;
    } else {
        let parts = declared_parts(manifest, layout)?;
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=parts.len()<=100,entries.len()==i,forall|j:int|0<=j<i ==> *(#[trigger] entries@[j])==parts@[j],
            decreases parts.len()-i,
        ))]
        while i < parts.len() {
            entries.push(&parts[i]);
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(entries@==parts@.map_values(|v:V|&v)); }
    }
    if layout >= 5 {
        if !digest(manifest.field("archive_sha256"))
            || !digest(manifest.field("lake_inputs_sha256"))
        {
            return Err(V::error("invalid indexed archive or workspace digest"));
        }
        let index = manifest.field("index");
        let Some(n) = entry_size(index, "index.json.gz") else {
            return Err(V::error("invalid Release index asset"));
        };
        if !index_size(n) {
            return Err(V::error("invalid Release index asset"));
        }
        entries.push(index);
    }
    Ok(entries)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;

    use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
    use serde_json::{Map, Value};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt;
    use time::{Date, Month, Time};

    pub(super) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    // verus-boundary dfb0a6bd025ad2de31928e99d9c747a3170fa0ec6a2239ada5471999e51a5ad4 Bind the public JSON arguments directly to the verified prefix function.
    pub(crate) fn prefix(
        partition: &str,
        key: &Value,
        verification: bool,
        layout: u8,
    ) -> Result<String> {
        manifest_prefix(partition, key, verification, layout)
    }

    // verus-boundary 41755a29f02ef5caad3759a28633022296c1a759621b92f82ec966ab84e483fb Pass all original parameters to the verified namespace computation.
    pub(crate) fn namespace(
        partition: &str,
        key: &Value,
        verification: bool,
        identity: &str,
        test_id: Option<&str>,
        source_ref: Option<&str>,
    ) -> Result<String> {
        manifest_namespace(partition, key, verification, identity, test_id, source_ref)
    }

    impl Document for Value {
        // verus-boundary 099d9ad54ea7c8e1bd901179c26f4378ad9a4de8784a79b57519117f961fc3d7 Read the native JSON object length only for the object variant.
        fn object_len(&self) -> Option<usize> {
            self.as_object().map(Map::len)
        }
        // verus-boundary 1dd61ad074feece22eeb5fc501ba90b3ed4ceca9b095d1ce0deaffac847f67b1 Borrow the native JSON array as an ordered slice.
        fn items(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary 52a254a041c2c451132eded99c41ad347076c87b4d180f69906c398e32bd5afd Use the serde_json unsigned integer projection with its existing type rules.
        fn unsigned(&self) -> Option<u64> {
            self.as_u64()
        }
        // verus-boundary c86a7a9c5fd1b928e13da44363e94a00394143ec0ca16920bd11971c96c47949 Observe the native JSON null variant.
        fn null(&self) -> bool {
            self.is_null()
        }
        // verus-boundary 311f291d3d597bafa62db99dfe685d90a099273dd066ad050e4a1c8864eee0cc Observe key presence in serde_json even when the associated value is null.
        fn has(&self, k: &str) -> bool {
            self.get(k).is_some()
        }
        // verus-boundary b26dd4b50fdf7ebefbe099a04e34095e01827fe215cb89ee79706916bfd16f8a Format the supplied asset and verified zero-based part number with two decimal digits.
        fn part(asset: &str, i: usize) -> String {
            format!("{asset}.part-{i:02}")
        }
        // verus-boundary 841110e4dd50a04184decf015d17f25d0afbe599e0ab062c7080a7ef5d0aff39 Apply the original partition replacement and twelve-character precision with Rust string formatting.
        fn render(stem: &str, partition: &str, format: &str, execution: &str) -> String {
            let partition = partition.replace('/', "-");
            format!("{stem}{partition}-report-{format}-env-{execution:.12}-")
        }
        // verus-boundary ff3927bbf55529520a2edefd918b64095526d1ab40aae248524c2a55cae1d005 Encode the original branch and test pair with serde_json and format its SHA-256 using the test prefix.
        fn test_suffix(branch: &str, test: &str) -> Result<String> {
            let digest = Sha256::digest(serde_json::to_vec(&[branch, test])?);
            Ok(format!("test-{digest:x}"))
        }
        type Month = Month;
        // verus-boundary 1eb4a82b3c8fca03cd8b28b17b8cb52083fd5f7d170c238b0970e0cf7dea041a Observe serde_json indexing, including the null returned on a missing key.
        fn field(&self, k: &str) -> &Self {
            &self[k]
        }
        // verus-boundary 97f314e11fe25e62dc14a04a0ee6bdbfd2fcfc75fc00cd08f448989ac7b1642a Borrow the native JSON string view if present.
        fn as_text(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary 227abab2cf9998cdb93fbcd921d7a23632d0571e71b99fb93c48f922fd6da512 Observe the standard strip_prefix and first dash split without changing either substring.
        fn split<'a>(id: &'a str, kind: &str) -> Option<(&'a str, &'a str)> {
            id.strip_prefix(kind)?.split_once('-')
        }
        // verus-boundary 555c85c2cb1860b8f88a3a0dbb750f1a4a8d95cf10500112fb28a4add5c57aef Parse the four ASCII year digits as i32 after verified timestamp shape.
        fn year(stamp: &str) -> Result<i32> {
            Ok(stamp[..4].parse()?)
        }
        // verus-boundary f4be1a54ab21b97654aeed5b7116b70d249369d91b2cc441646ac8644e83fdaf Convert the two ASCII month digits through the original time Month validator.
        fn month(stamp: &str) -> Result<Month> {
            Ok(Month::try_from(stamp[4..6].parse::<u8>()?)?)
        }
        // verus-boundary 8b5959375fc44f27c8a8dd0400b9d6eb4f14b7bfbf6075db069331f909887dc8 Validate the original calendar day with time after the verified year and month checks.
        fn date(stamp: &str, year: i32, month: Month) -> Result<()> {
            Date::from_calendar_date(year, month, stamp[6..8].parse()?)?;
            Ok(())
        }
        // verus-boundary 6619d8cf44d765b81b0e1e6a93723734043be0ae13761d9679c9c8a3749b6bf0 Validate the three two-digit clock fields with the original time constructor.
        fn time(stamp: &str) -> Result<()> {
            Time::from_hms(
                stamp[9..11].parse()?,
                stamp[11..13].parse()?,
                stamp[13..15].parse()?,
            )?;
            Ok(())
        }
    }
    // verus-boundary be88a8fcb868e614cf9852fd129fd77747272596db7244d4c25e5c6e46c60a90 Bind the native string operations for the verified publication shape check.
    pub(crate) fn valid_publication_id(id: &str) -> bool {
        valid_id::<Value>(id)
    }

    // Require unique decoded names at every depth, including unconsumed extensions.
    struct Unique(Value);

    impl<'de> Deserialize<'de> for Unique {
        // verus-boundary e6a9e421b5df260d0412ff1e73f2ebbcf418637f067079031b74c67f785a2912 Forward serde tokens to Reader and wrap the returned JSON value.
        fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
            decoder.deserialize_any(Reader).map(Self)
        }
    }

    impl<'de, M: MapAccess<'de>> ObjectReader<'de, Value, M::Error> for M {
        type Object = Map<String, Value>;
        // verus-boundary e85e1bbbc934a9545297326003fb1b6bc8d60504f8944f7308ac62466828b8bb Construct the native empty JSON object.
        fn empty() -> Self::Object {
            Map::new()
        }
        // verus-boundary 6fe997585a92376e30de7fca2d9e2054f25ee02487721611ae2a6e4cd8035941 Request only the next decoded string key from serde MapAccess, preserving its error.
        fn key(&mut self) -> std::result::Result<Option<String>, M::Error> {
            self.next_key::<String>()
        }
        // verus-boundary 3ee0539676a1d1f99e1bd182100e8f23e7fb36cac5c4e08ddfd75ad3d4d0b9e6 Ask serde for the pending value through the same recursive Unique visitor.
        fn value(&mut self) -> std::result::Result<Value, M::Error> {
            self.next_value::<Unique>().map(|v| v.0)
        }
        // verus-boundary fb0baf18196a9258a51f1b5bdd51bba82699c52108333ba62e37ef571d927b6e Observe serde_json map membership by decoded string content.
        fn contains(obj: &Self::Object, k: &String) -> bool {
            obj.contains_key(k)
        }
        // verus-boundary 58601be5029edf003fb1bf25fec1a98c333b071cdfdb863a722178ad516af197 Store the supplied decoded name and value in the native JSON map.
        fn insert(obj: &mut Self::Object, k: String, v: Value) {
            obj.insert(k, v);
        }
        // verus-boundary edb5144eef89fc0a97c734445557e7b9722491822b9ea4dda08c3c26b01225c0 Format the original duplicate field diagnostic for serde.
        fn duplicate(key: &String) -> M::Error {
            de::Error::custom(format!("{key}: duplicate JSON field"))
        }
    }
    impl<'de, S: SeqAccess<'de>> ArrayReader<'de, Value, S::Error> for S {
        // verus-boundary a9d3ea058119287af71ccbc6d3d3f4aaf31091457db2afc0bace130afa7b366b Observe the next recursively decoded element or error from serde SeqAccess.
        fn element(&mut self) -> std::result::Result<Option<Value>, S::Error> {
            self.next_element::<Unique>().map(|v| v.map(|u| u.0))
        }
    }

    struct Reader;

    impl<'de> Visitor<'de> for Reader {
        type Value = Value;

        // verus-boundary 1474d7f876a796c01b8b9a645ebdb0d1983210283bd15a46ac484cfbc26d48f4 Write the original serde type description to the native formatter.
        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a JSON value with unique object keys")
        }

        // verus-boundary 957dfb84e3ab5d9956ad681dc6a896be3ebfc8df06f47f21e6edbee0d4abfc2b Wrap the verified unique_object result with the JSON object constructor.
        fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<Value, M::Error> {
            unique_object::<Value, M::Error, M>(&mut map).map(Value::Object)
        }

        // verus-boundary 4c8acdeaaafba532e153dc45eb971e021ba331fab7198188d55ef5cf574c5264 Wrap the verified unique_array result with the JSON array constructor.
        fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> std::result::Result<Value, S::Error> {
            unique_array::<Value, S::Error, S>(&mut seq).map(Value::Array)
        }

        // verus-boundary b04c171d07d2d9b92806203045d9800680d7fa26665c4970ba96d83ffc3c5f5b Use the native JSON string conversion.
        fn visit_str<E>(self, s: &str) -> std::result::Result<Value, E> {
            Ok(s.into())
        }
        // verus-boundary 091424f20ac7ce4baf18717bc8b31932fec8b4b41bb14b91c11ac189ca577180 Use the native JSON unsigned integer conversion.
        fn visit_u64<E>(self, n: u64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        // verus-boundary 5a88ee684e2bb2473a2abb8d91e76ef5b2db3a0c4ea7486fa25c4a77fd6568bc Use the native JSON signed integer conversion.
        fn visit_i64<E>(self, n: i64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        // verus-boundary df0804ed80fd5bbf95d24fef9f4fd2d9345893dffcdaf0f05c846bd7d7889e79 Use the native serde_json floating point conversion.
        fn visit_f64<E>(self, n: f64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        // verus-boundary 11549eee6bc06dcc36059136ec09477262226d9be1a44fea5220c321e653b60f Wrap the serde boolean in a native JSON value.
        fn visit_bool<E>(self, b: bool) -> std::result::Result<Value, E> {
            Ok(b.into())
        }
        // verus-boundary 883583ed3bf49e97a1a38159ab0651bc577cf43d5f157054c68e0dd3a537f2b7 Return the native JSON null for the serde unit token.
        fn visit_unit<E>(self) -> std::result::Result<Value, E> {
            Ok(Value::Null)
        }
    }

    impl Wire for Value {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary fd46bce25cba812ad147bc657bb6c9bde2c987844c667f62021e12e5df7073f3 Box the original diagnostic supplied by decode_wire.
        fn error(reason: &'static str) -> Self::Error {
            reason.into()
        }
        // verus-boundary be99f80d3c11e76afcab295eb1bbea5389a342218e6b5028cdec982e66e23202 Decode the supplied UTF-8 bytes with the original recursive serde visitor and trailing-input check.
        fn parse_bytes(data: &[u8]) -> Result<Value> {
            Ok(serde_json::from_slice::<Unique>(data)?.0)
        }
        // verus-boundary e0cfa4840465402f49d114aa0add3cdde5628a415069ae3a8b923c1b0aa8d23c Parse the converted text with the same recursive serde visitor and trailing-input check.
        fn parse_text(text: &str) -> Result<Value> {
            Ok(serde_json::from_str::<Unique>(text)?.0)
        }
        // verus-boundary 4fdeeaeeb4416f19511b1ad1752592220039e3209fd9b47d8ce64b4532c2a4c9 On complete pairs, use native little-endian conversion and collect decode_utf16 through its first error.
        fn le16(data: &[u8]) -> Result<String> {
            let units = data
                .chunks_exact(2)
                .map(|p| u16::from_le_bytes([p[0], p[1]]));
            Ok(char::decode_utf16(units).collect::<std::result::Result<String, _>>()?)
        }
        // verus-boundary c75472ef79bde5da1b129cbd29363bc231400ca765e6ef56976f122450b5dfeb On complete pairs, use native big-endian conversion and collect decode_utf16 through its first error.
        fn be16(data: &[u8]) -> Result<String> {
            let units = data
                .chunks_exact(2)
                .map(|p| u16::from_be_bytes([p[0], p[1]]));
            Ok(char::decode_utf16(units).collect::<std::result::Result<String, _>>()?)
        }
        // verus-boundary a544c7e87063294c747464e6034d329f6ac7db319e010755381e6e483b35f71b On complete four-byte chunks, collect the native little-endian Unicode scalar conversions through their first error.
        fn le32(data: &[u8]) -> Result<String> {
            Ok(data
                .chunks_exact(4)
                .map(|p| char::try_from(u32::from_le_bytes([p[0], p[1], p[2], p[3]])))
                .collect::<std::result::Result<String, _>>()?)
        }
        // verus-boundary bb0c5e3ab41380bc54146e2d470d4a927fc4d7ee56b9513307ab4da784e9b1fe On complete four-byte chunks, collect the native big-endian Unicode scalar conversions through their first error.
        fn be32(data: &[u8]) -> Result<String> {
            Ok(data
                .chunks_exact(4)
                .map(|p| char::try_from(u32::from_be_bytes([p[0], p[1], p[2], p[3]])))
                .collect::<std::result::Result<String, _>>()?)
        }
    }

    // json.loads(bytes) also recognizes UTF-16/32 from a BOM or the first JSON
    // character. The caller hashes and measures the wire bytes before decoding.
    // Both decoders retain serde_json's default recursion guard. Including the
    // root, the 128th nested object or array is rejected even in unused fields.
    // verus-boundary 7427f3ba684a72163d728c85fd9b3690e7e2d499a948881f07699cca6653edd4 Bind the original serde_json result type to the verified byte decoder.
    pub(crate) fn decode(bytes: &[u8]) -> Result<Value> {
        decode_wire::<Value>(bytes)
    }

    fn inventory(metadata: &Value) -> Result<BTreeMap<&str, &Value>> {
        let mut assets = BTreeMap::new();
        if let Some(items) = metadata.as_object().ok_or(INVENTORY)?.get("assets") {
            for item in items.as_array().ok_or(INVENTORY)? {
                let name = item["name"].as_str().ok_or(INVENTORY)?;
                if assets.insert(name, item).is_some() {
                    return Err(INVENTORY.into());
                }
            }
        }
        Ok(assets)
    }

    /// Check asset list structure and unique names before downloading manifest.json.
    pub(crate) fn validate_assets(metadata: &Value) -> Result<()> {
        inventory(metadata).map(|_| ())
    }

    fn check_assets(
        assets: &BTreeMap<&str, &Value>,
        entries: &[&Value],
        indexed: bool,
        length: usize,
    ) -> Result<()> {
        // Declared names are distinct by construction, including the index and manifest.
        if assets.len() != entries.len() + 1
            || entries.iter().any(|e| {
                e["name"]
                    .as_str()
                    .is_none_or(|name| !assets.contains_key(name))
            })
        {
            return Err(INVENTORY.into());
        }
        if indexed {
            if assets[MANIFEST]["size"].as_u64() != Some(length as u64) {
                return Err("transferred manifest size mismatch".into());
            }
            let mut ids = BTreeSet::new();
            for asset in assets.values() {
                if !asset["id"]
                    .as_u64()
                    .is_some_and(|id| id > 0 && ids.insert(id))
                {
                    return Err("invalid indexed Release asset identities".into());
                }
            }
        }
        for entry in entries {
            let asset = assets[entry["name"].as_str().ok_or(INVENTORY)?];
            let sha = entry["sha256"].as_str().ok_or(DIGEST)?;
            if asset["digest"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                != Some(sha)
            {
                return Err(DIGEST.into());
            }
            if asset["size"].as_u64() != entry["bytes"].as_u64() {
                return Err("transferred asset size mismatch".into());
            }
        }
        Ok(())
    }

    /// Authenticate the manifest and its declared inventory without fetching archive or index bytes.
    pub(crate) fn snapshot(
        partition: &str,
        tag: &str,
        key: &Value,
        verification: bool,
        metadata: &Value,
        bytes: &[u8],
    ) -> Result<Value> {
        if metadata["draft"] != false || metadata["tag_name"] != tag {
            return Err("snapshot is not published".into());
        }
        let assets = inventory(metadata)?;
        let manifest_asset = assets.get(MANIFEST).ok_or(DIGEST)?;
        if manifest_asset["digest"] != format!("sha256:{:x}", Sha256::digest(bytes)) {
            return Err(DIGEST.into());
        }
        let manifest = decode(bytes)?;
        if !manifest.is_object() {
            return Err("snapshot manifest must be an object".into());
        }
        let layout = match manifest["schema"].as_str() {
            Some("lean-release-seed-v4") => 4,
            Some("lean-release-seed-v5") => 5,
            Some("lean-release-seed-v6") => 6,
            _ => return Err(ATTRIBUTION.into()),
        };
        let commit = manifest["producer_commit_sha"]
            .as_str()
            .ok_or(ATTRIBUTION)?;
        let id = manifest["publication_id"].as_str().ok_or(ATTRIBUTION)?;
        let expected = prefix(partition, key, verification, layout)? + id;
        if !attributed(
            manifest["partition"]
                .as_str()
                .ok_or(ATTRIBUTION)?
                .as_bytes(),
            partition.as_bytes(),
            tag.as_bytes(),
            expected.as_bytes(),
            &manifest["cache_key"] == key,
            commit_id(commit.as_bytes()),
            valid_publication_id(id),
        ) {
            return Err(ATTRIBUTION.into());
        }
        check_identity(&manifest, id, commit)?;
        let entries = declared_entries(&manifest, layout, partition, key, verification, id)?;
        check_assets(&assets, &entries, layout >= 5, bytes.len())?;
        // The observer sends a string for every candidate, defaulting only absent scopes.
        let scope = manifest.get("volume_scope");
        if !candidate_scope(scope.is_some(), scope.is_some_and(Value::is_string)) {
            return Err("candidate volume_scope must be a string".into());
        }
        Ok(manifest)
    }
}

#[cfg(test)]
mod tests {
    use super::runtime::*;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};

    const PARTITION: &str = "rev/linux-x64";
    const REF: &str = "refs/heads/integration-ci-a-tests";
    const TEST: &str = "packaged-fixture";
    const SCOPE: &str = concat!(
        "lean-cache-verify-v3-rev-linux-x64-report-raw-env-aaaaaaaaaaaa-ci-test-",
        "44b7f2d428a75bf7b5219ce5e0f82c0b187d55287797036c8bfdf8d256a1f492"
    );

    fn key() -> Value {
        json!({"report_format": "raw", "execution_sha256": "a".repeat(64)})
    }

    fn entry(name: &str, bytes: u64) -> Value {
        json!({"name": name, "sha256": "b".repeat(64), "bytes": bytes})
    }

    fn fixture(layout: u8) -> (String, Value) {
        let tag = prefix(PARTITION, &key(), true, layout).unwrap() + "ci-1-2";
        let mut manifest = json!({
            "schema": format!("lean-release-seed-v{layout}"), "partition": PARTITION,
            "cache_key": key(), "producer_commit_sha": "d".repeat(40), "publication_id": "ci-1-2",
            "workflow_run_id": "1", "workflow_run_attempt": "2", "archive_bytes": 3
        });
        if layout >= 5 {
            manifest["index"] = entry("index.json.gz", 32 * 1024 * 1024);
            manifest["archive_sha256"] = json!("a".repeat(64));
            manifest["lake_inputs_sha256"] = json!("c".repeat(64));
        }
        match layout {
            4 => manifest["parts"] = json!([entry("lean-build.tgz", 3)]),
            5 => {
                manifest["parts"] = json!([
                    entry("lean-members.part-00", 1),
                    entry("lean-members.part-01", 2)
                ])
            }
            _ => {
                manifest["source_ref"] = json!(REF);
                manifest["volume_test_id"] = json!(TEST);
                manifest["volume_scope"] = json!(SCOPE);
            }
        }
        (tag, manifest)
    }

    fn metadata(tag: &str, manifest: &Value, bytes: &[u8]) -> Value {
        let mut assets = vec![json!({
            "name": "manifest.json", "digest": format!("sha256:{:x}", Sha256::digest(bytes)),
            "size": bytes.len(), "id": 1
        })];
        let parts = manifest["parts"].as_array().into_iter().flatten();
        for part in parts.chain(manifest.get("index")) {
            assets.push(json!({
                "name": part["name"], "size": part["bytes"], "id": assets.len() + 1,
                "digest": format!("sha256:{}", part["sha256"].as_str().unwrap())
            }));
        }
        json!({"tag_name": tag, "draft": false, "assets": assets})
    }

    fn check(tag: &str, manifest: &Value) -> Result<Value> {
        let bytes = serde_json::to_vec(manifest)?;
        snapshot(
            PARTITION,
            tag,
            &key(),
            true,
            &metadata(tag, manifest, &bytes),
            &bytes,
        )
    }

    #[test]
    fn layouts_and_named_scope() {
        for layout in 4..=6 {
            let (tag, manifest) = fixture(layout);
            assert!(tag.starts_with(&format!("lean-cache-verify-v{}-", layout - 3)));
            assert!(
                prefix(PARTITION, &key(), false, layout)
                    .unwrap()
                    .starts_with(&format!("lean-cache-v{}-", layout - 2))
            );
            assert_eq!(check(&tag, &manifest).unwrap(), manifest);
        }
        assert_eq!(
            namespace(
                PARTITION,
                &key(),
                true,
                "ci-publisher",
                Some(TEST),
                Some(REF)
            )
            .unwrap(),
            SCOPE
        );
        for (verify, identity, test, branch) in [
            (false, "ci-1-1", TEST, REF),
            (true, "local-x", TEST, REF),
            (true, "ci-1-1", ".bad", REF),
            (true, "ci-1-1", TEST, "refs/heads/dev"),
        ] {
            assert!(
                namespace(
                    PARTITION,
                    &key(),
                    verify,
                    identity,
                    Some(test),
                    Some(branch)
                )
                .is_err()
            );
        }
    }

    #[test]
    fn asset_preflight_checks_names_before_manifest_download() {
        // Missing assets default to an empty list. The digest check needs the download.
        for meta in [
            json!({}),
            json!({"assets": []}),
            json!({"assets": [{"name": "manifest.json"}, {"name": "index.json.gz"}]}),
        ] {
            validate_assets(&meta).unwrap();
        }
        for assets in [
            Value::Null,
            json!({}),
            json!([null]),
            json!([{}]),
            json!([{"name": 1}]),
            json!([{"name": "manifest.json"}, {"name": "manifest.json"}]),
            json!([{"name": "other"}, {"name": "other"}]),
        ] {
            let meta = json!({"tag_name": "tag", "draft": false, "assets": assets});
            let reason = "snapshot asset set is incomplete";
            assert_eq!(validate_assets(&meta).unwrap_err().to_string(), reason);
            let result = snapshot(PARTITION, "tag", &key(), true, &meta, b"");
            assert_eq!(result.unwrap_err().to_string(), reason);
        }
    }

    #[test]
    fn compatible_candidate_scope_defaults_only_when_absent() {
        for layout in [4, 5] {
            let (tag, mut manifest) = fixture(layout);
            assert!(check(&tag, &manifest).is_ok());
            for scope in ["", "other"] {
                manifest["volume_scope"] = json!(scope);
                assert!(check(&tag, &manifest).is_ok());
            }
            for scope in [Value::Null, json!(false), json!(1), json!({}), json!([])] {
                manifest["volume_scope"] = scope;
                let error = check(&tag, &manifest).unwrap_err();
                assert!(error.to_string().contains("volume_scope"));
            }
        }
    }

    #[test]
    fn nested_extensions_keep_the_json_recursion_limit() {
        let (tag, manifest) = fixture(6);
        let text = manifest.to_string();
        // The root object consumes one level of serde_json's depth budget of 128.
        for depth in [126, 127] {
            let wire = format!(
                r#"{{"extension":{}0{},{}"#,
                "[".repeat(depth),
                "]".repeat(depth),
                &text[1..]
            );
            let bytes = wire.as_bytes();
            let meta = metadata(&tag, &manifest, bytes);
            let result = snapshot(PARTITION, &tag, &key(), true, &meta, bytes);
            if depth == 126 {
                result.unwrap();
            } else {
                assert!(result.unwrap_err().to_string().contains("recursion limit"));
            }
        }
    }

    #[test]
    fn rejects_nested_duplicate_even_with_matching_digest() {
        let (tag, manifest) = fixture(6);
        let text = format!(
            r#"{{"extension":[{{"x":1,"\u0078":2}}],{}"#,
            &manifest.to_string()[1..]
        );
        let bytes = text.as_bytes();
        let meta = metadata(&tag, &manifest, bytes);
        assert!(
            snapshot(PARTITION, &tag, &key(), true, &meta, bytes)
                .unwrap_err()
                .to_string()
                .contains("duplicate JSON field")
        );
    }

    #[test]
    fn original_bytes_determine_manifest_digest_and_size() {
        let (tag, manifest) = fixture(6);
        let text = manifest.to_string();
        let mut bom = vec![0xef, 0xbb, 0xbf];
        bom.extend_from_slice(text.as_bytes());
        let utf16 = text.encode_utf16().flat_map(u16::to_le_bytes).collect();
        let utf32 = text
            .chars()
            .flat_map(|c| (c as u32).to_be_bytes())
            .collect();
        for bytes in [bom, utf16, utf32] {
            let meta = metadata(&tag, &manifest, &bytes);
            assert_eq!(
                snapshot(PARTITION, &tag, &key(), true, &meta, &bytes).unwrap(),
                manifest
            );
            assert!(snapshot(PARTITION, &tag, &key(), true, &meta, text.as_bytes()).is_err());
        }
    }

    #[test]
    fn publication_shape_precedes_manifest_attribution() {
        for bad in [
            "ci-01-1",
            "ci-1-0",
            "ci-1-1-extra",
            "ci-1-1\n",
            "local-xxxxxxxxxxxx-20240229T235959123456Z",
        ] {
            assert!(!valid_publication_id(bad));
        }
        let (tag, mut manifest) = fixture(4);
        manifest["workflow_run_attempt"] = json!(2);
        assert!(check(&tag, &manifest).is_err());
        manifest["workflow_run_attempt"] = json!("3");
        assert!(check(&tag, &manifest).is_err());
        for (suffix, accepted) in [
            ("dddddddddddd-20240229T235959123456Z", true),
            ("dddddddddddd-20230229T235959123456Z", false),
            ("dddddddddddd-20240229T240000000000Z", false),
            ("aaaaaaaaaaaa-20240229T235959123456Z", false),
        ] {
            let id = format!("local-{suffix}");
            assert!(valid_publication_id(&id));
            manifest["publication_id"] = json!(id);
            let tag = prefix(PARTITION, &key(), true, 4).unwrap() + &id;
            assert_eq!(check(&tag, &manifest).is_ok(), accepted);
        }
    }

    #[test]
    fn parts_have_exact_numbers_fields_and_total() {
        let (tag, mut manifest) = fixture(4);
        let mut parts: Vec<_> = (0..100)
            .map(|i| entry(&format!("lean-build.tgz.part-{i:02}"), 1_610_612_736))
            .collect();
        manifest["archive_bytes"] = json!(161_061_273_600_u64);
        manifest["parts"] = json!(parts);
        assert!(check(&tag, &manifest).is_ok());
        parts.push(entry("lean-build.tgz.part-100", 1));
        manifest["parts"] = json!(parts);
        manifest["archive_bytes"] = json!(161_061_273_601_u64);
        assert!(check(&tag, &manifest).is_err());

        let (tag, good) = fixture(5);
        for (pointer, bad) in [
            ("/parts/0/name", json!("lean-members.part-02")),
            ("/parts/0/bytes", json!(true)),
            ("/parts/0/bytes", json!(1.0)),
            ("/archive_bytes", json!(4)),
            ("/index/bytes", json!(33_554_433)),
            ("/index/name", json!("other")),
            ("/archive_sha256", json!("A".repeat(64))),
            ("/lake_inputs_sha256", json!("a".repeat(63))),
        ] {
            let mut changed = good.clone();
            *changed.pointer_mut(pointer).unwrap() = bad;
            assert!(check(&tag, &changed).is_err(), "{pointer}");
        }
        for pointer in ["/parts/1", "/index"] {
            let mut changed = good.clone();
            changed.pointer_mut(pointer).unwrap()["extra"] = json!(0);
            assert!(check(&tag, &changed).is_err());
        }
    }

    #[test]
    fn volume_binds_scope_and_prohibits_parts_even_when_null() {
        let (tag, good) = fixture(6);
        for (name, bad) in [
            ("source_ref", json!("refs/heads/integration-other")),
            ("volume_test_id", json!(false)),
            ("volume_scope", json!("local-")),
            ("parts", Value::Null),
            ("archive_bytes", json!(0)),
            ("archive_bytes", json!(161_061_273_601_u64)),
            ("partition", json!("rev/darwin-arm64")),
            ("producer_commit_sha", json!("A".repeat(40))),
            (
                "cache_key",
                json!({"report_format":"raw", "execution_sha256":"a".repeat(12)}),
            ),
        ] {
            let mut changed = good.clone();
            changed[name] = bad;
            assert!(check(&tag, &changed).is_err(), "{name}");
        }
        let mut production = good;
        production["volume_test_id"] = Value::Null;
        production["source_ref"] = Value::Null;
        production["volume_scope"] =
            json!("lean-cache-v4-rev-linux-x64-report-raw-env-aaaaaaaaaaaa-ci-");
        let tag = prefix(PARTITION, &key(), false, 6).unwrap() + "ci-1-2";
        let bytes = serde_json::to_vec(&production).unwrap();
        let meta = metadata(&tag, &production, &bytes);
        assert_eq!(
            snapshot(PARTITION, &tag, &key(), false, &meta, &bytes).unwrap(),
            production
        );
    }

    #[test]
    fn exact_release_and_asset_metadata() {
        for layout in 4..=6 {
            let (tag, manifest) = fixture(layout);
            let bytes = serde_json::to_vec(&manifest).unwrap();
            let good = metadata(&tag, &manifest, &bytes);
            let read = |meta: &Value| snapshot(PARTITION, &tag, &key(), true, meta, &bytes);
            for (pointer, bad) in [
                ("/draft", json!(true)),
                ("/tag_name", json!("other")),
                ("/assets/0/digest", Value::Null),
                ("/assets/1/digest", json!("sha256:wrong")),
                ("/assets/1/size", json!(false)),
                ("/assets/1/name", json!("manifest.json")),
            ] {
                let mut meta = good.clone();
                *meta.pointer_mut(pointer).unwrap() = bad;
                assert!(read(&meta).is_err(), "{pointer}");
            }
            let mut extra = good.clone();
            extra["assets"]
                .as_array_mut()
                .unwrap()
                .push(json!({"name":"extra"}));
            assert!(read(&extra).is_err());
            let mut missing = good.clone();
            missing["assets"].as_array_mut().unwrap().pop();
            assert!(read(&missing).is_err());
            for (pointer, bad) in [
                ("/assets/0/size", json!(0)),
                ("/assets/0/id", json!(0)),
                ("/assets/1/id", json!(1)),
            ] {
                let mut meta = good.clone();
                *meta.pointer_mut(pointer).unwrap() = bad;
                assert_eq!(read(&meta).is_ok(), layout == 4, "{pointer}");
            }
        }
    }

    #[test]
    fn decode_keeps_bom_precedence_and_both_byte_orders() {
        let text = r#"{"tag":"𝄞β","values":[null,1,-2,0.25,true]}"#;
        let want: Value = serde_json::from_str(text).unwrap();
        for (mark, body) in [
            (&[0xef, 0xbb, 0xbf][..], text.as_bytes().to_vec()),
            (
                &[0xfe, 0xff][..],
                text.encode_utf16().flat_map(u16::to_be_bytes).collect(),
            ),
            (
                &[0xff, 0xfe][..],
                text.encode_utf16().flat_map(u16::to_le_bytes).collect(),
            ),
            (
                &[0, 0, 0xfe, 0xff][..],
                text.chars()
                    .flat_map(|c| (c as u32).to_be_bytes())
                    .collect(),
            ),
            (
                &[0xff, 0xfe, 0, 0][..],
                text.chars()
                    .flat_map(|c| (c as u32).to_le_bytes())
                    .collect(),
            ),
        ] {
            assert_eq!(decode(&body).unwrap(), want);
            assert_eq!(decode(&[mark, &body].concat()).unwrap(), want);
        }
        // Two leading zero bytes with fewer than four input bytes still select UTF-16.
        assert!(
            decode(&[0, 0])
                .unwrap_err()
                .to_string()
                .contains("expected value")
        );
        assert_eq!(decode(&[0, b'1']).unwrap(), json!(1));
        assert_eq!(decode(&[b'1', 0]).unwrap(), json!(1));
        for bytes in [
            &[0xfe, 0xff, 0][..],
            &[0xff, 0xfe, 0, 0, 0, 0],
            &[0, 0, 0, 0, 0],
            &[b'[', 0, 0],
            &[0, 0, 0xfe, 0xff, 0, 0, 0],
        ] {
            assert_eq!(
                decode(bytes).unwrap_err().to_string(),
                "truncated manifest code unit"
            );
        }
    }

    #[test]
    fn decode_orders_unit_errors_before_json_and_duplicate_keys_before_values() {
        // The first character cannot begin JSON. The conversion error still wins.
        for bytes in [
            &[0xfe, 0xff, 0, b'?', 0xd8, 0x00][..],
            &[0xff, 0xfe, b'?', 0, 0, 0xd8],
        ] {
            assert!(
                decode(bytes)
                    .unwrap_err()
                    .is::<std::char::DecodeUtf16Error>()
            );
        }
        for bytes in [
            &[0, 0, 0, b'?', 0, 0x11, 0, 0][..],
            &[b'?', 0, 0, 0, 0, 0xd8, 0, 0],
        ] {
            assert!(
                decode(bytes)
                    .unwrap_err()
                    .is::<std::char::CharTryFromError>()
            );
        }
        for src in [r#"{"x":1,"\u0078":!}"#, r#"[{"x":true,"x":[}"#] {
            let err = decode(src.as_bytes()).unwrap_err().to_string();
            assert!(err.starts_with("x: duplicate JSON field"), "{err}");
        }
        for src in [r#"{"x":!,"x":null}"#, r#"[true,!,{"x":1,"x":2}]"#] {
            assert!(
                decode(src.as_bytes())
                    .unwrap_err()
                    .to_string()
                    .contains("expected value")
            );
        }
        assert!(
            decode(b"{} {}")
                .unwrap_err()
                .to_string()
                .contains("trailing characters")
        );
    }

    #[test]
    fn publication_validates_shape_before_calendar_and_preserves_first_error() {
        for id in [
            "ci-1-1",
            "ci-999999999999999999999999-11",
            "local-0123456789af-20000229T000000999999Z",
        ] {
            assert!(valid_publication_id(id), "{id}");
        }
        for id in [
            "ci--1",
            "ci-1-",
            "ci-1-2-",
            "ci-0-1",
            "ci-1-02",
            "ci-1-+1",
            "ci-2-١",
            "CI-1-1",
            "local-0123456789AF-20240101T000000000000Z",
            "local-0123456789af-20240101t000000000000Z",
            "local-0123456789af-20240101T00000000000Z",
            "local-0123456789af-20240101T000000000000z",
        ] {
            assert!(!valid_publication_id(id), "{id}");
        }
        let (_, mut manifest) = fixture(4);
        let reject = |m: &mut Value, id: &str| {
            m["publication_id"] = json!(id);
            let tag = prefix(PARTITION, &key(), true, 4).unwrap() + id;
            check(&tag, m).unwrap_err().to_string()
        };
        assert_eq!(
            reject(&mut manifest, "local-aaaaaaaaaaaa-00000000T999999123456Z"),
            super::ATTRIBUTION
        );
        assert_eq!(
            reject(&mut manifest, "local-dddddddddddd-00000000T999999123456Z"),
            time::Month::try_from(0u8).unwrap_err().to_string()
        );
        assert_eq!(
            reject(&mut manifest, "local-dddddddddddd-00000100T999999123456Z"),
            "invalid local publication year"
        );
        assert_eq!(
            reject(&mut manifest, "local-dddddddddddd-20230229T999999123456Z"),
            time::Date::from_calendar_date(2023, time::Month::February, 29)
                .unwrap_err()
                .to_string()
        );
        assert_eq!(
            reject(&mut manifest, "local-dddddddddddd-20240229T240000123456Z"),
            time::Time::from_hms(24, 0, 0).unwrap_err().to_string()
        );
    }

    #[test]
    fn scope_keeps_original_prefix_order_and_ascii_name_limits() {
        let blank = json!({});
        let missing = json!({"report_format":"raw"});
        assert_eq!(
            prefix("a", &blank, true, 3).unwrap_err().to_string(),
            "unsupported snapshot layout"
        );
        assert_eq!(
            prefix("a", &blank, true, 4).unwrap_err().to_string(),
            "missing report format"
        );
        assert_eq!(
            namespace("a", &missing, false, "local", Some("!"), None)
                .unwrap_err()
                .to_string(),
            "missing execution digest"
        );
        let k = json!({"report_format":"raw","execution_sha256":"αβγδεζηθικλμν"});
        assert_eq!(
            prefix("a/b/c", &k, false, 6).unwrap(),
            "lean-cache-v4-a-b-c-report-raw-env-αβγδεζηθικλμ-"
        );
        let named = |id: &str, branch: &str| {
            namespace(
                PARTITION,
                &key(),
                true,
                "ci-publisher",
                Some(id),
                Some(branch),
            )
        };
        let b = "refs/heads/integration-";
        assert!(named(&"a".repeat(80), &format!("{b}group/a_.-")).is_ok());
        assert!(named(&"a".repeat(81), REF).is_err());
        for name in ["", ".start", "_start", "-start", "a/b", "ø", "a "] {
            assert_eq!(named(name, REF).unwrap_err().to_string(), super::SCOPE);
        }
        for branch in [
            b,
            "refs/heads/integration-a+",
            "refs/heads/integration-a\n",
            "refs/heads/other",
        ] {
            assert_eq!(
                named("9good", branch).unwrap_err().to_string(),
                super::SCOPE
            );
        }
    }

    #[test]
    fn parts_reject_first_fault_before_digests_and_index() {
        let (tag, mut m) = fixture(5);
        m["parts"][0]["bytes"] = json!(0);
        m["archive_bytes"] = json!(88);
        m["archive_sha256"] = Value::Null;
        m["index"]["bytes"] = json!(0);
        assert_eq!(check(&tag, &m).unwrap_err().to_string(), super::PARTS);
        m["parts"][0]["bytes"] = json!(1);
        assert_eq!(
            check(&tag, &m).unwrap_err().to_string(),
            "archive byte count does not match its parts"
        );
        m["archive_bytes"] = json!(3);
        assert_eq!(
            check(&tag, &m).unwrap_err().to_string(),
            "invalid indexed archive or workspace digest"
        );
        m["archive_sha256"] = json!("f".repeat(64));
        assert_eq!(
            check(&tag, &m).unwrap_err().to_string(),
            "invalid Release index asset"
        );
        m["index"]["bytes"] = json!(1);
        assert_eq!(check(&tag, &m).unwrap(), m);
        for parts in [
            json!([]),
            Value::Null,
            json!([entry("lean-members.part-00", 3)]),
            json!([entry("lean-members", 1610612737)]),
        ] {
            m["parts"] = parts;
            assert_eq!(check(&tag, &m).unwrap_err().to_string(), super::PARTS);
        }
        m["parts"] = json!([entry("lean-members", 3)]);
        assert_eq!(check(&tag, &m).unwrap(), m);
    }

    #[test]
    fn physical_scope_precedes_workspace_and_index_validation() {
        let (tag, mut m) = fixture(6);
        m["volume_test_id"] = json!(true);
        m["parts"] = Value::Null;
        m["lake_inputs_sha256"] = Value::Null;
        m["index"]["bytes"] = json!(0);
        assert_eq!(check(&tag, &m).unwrap_err().to_string(), super::SCOPE);
        m["volume_test_id"] = json!(TEST);
        assert_eq!(
            check(&tag, &m).unwrap_err().to_string(),
            "invalid physical volume namespace or snapshot size"
        );
        m.as_object_mut().unwrap().remove("parts");
        assert_eq!(
            check(&tag, &m).unwrap_err().to_string(),
            "invalid indexed archive or workspace digest"
        );
        m["lake_inputs_sha256"] = json!("a".repeat(64));
        assert_eq!(
            check(&tag, &m).unwrap_err().to_string(),
            "invalid Release index asset"
        );
        m["index"]["bytes"] = json!(1);
        m["archive_bytes"] = json!(161061273600u64);
        assert_eq!(check(&tag, &m).unwrap(), m);
    }
}
