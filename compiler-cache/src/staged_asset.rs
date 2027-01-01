//! Bounded, resumable GitHub downloads for staged compiler indexes.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Action {
    Body,
    Redirect,
    Api,
    Refresh,
    Retry,
    Reject,
}

// Rate-limit handling precedes this decision. A signed request never carries
// the API credential, and a second redirect from the CDN is not followed.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Body) == (200 <= status < 300),
    (action is Redirect) == (!signed && status == 302),
    (action is Api) == (public && !signed && (status == 401 || status == 403 || status == 404)),
    (action is Refresh) == (signed && !refreshed &&
        (status == 401 || status == 403 || status == 404 || status == 618)),
    (action is Retry) == (status == 500 || status == 502 || status == 503 || status == 504),
))]
fn route(status: u16, public: bool, signed: bool, refreshed: bool) -> Action {
    let denied = status == 401 || status == 403 || status == 404;
    if 200 <= status && status < 300 {
        Action::Body
    } else if !signed && status == 302 {
        Action::Redirect
    } else if public && !signed && denied {
        Action::Api
    } else if signed && !refreshed && (denied || status == 618) {
        Action::Refresh
    } else if status == 500 || status == 502 || status == 503 || status == 504 {
        Action::Retry
    } else {
        Action::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (range_matches && ((status == 200 && !resumed) || (status == 206 && resumed))),
))]
fn valid_range(resumed: bool, status: u16, range_matches: bool) -> bool {
    range_matches && status == if resumed { 206 } else { 200 }
}

// These unauthenticated error responses are decided entirely by their headers.
#[cfg_attr(verus_keep_ghost, verus_spec(allow => ensures
    allow == ((signed && status == 618 && exit == 18)
        || (public && (status == 403 || status == 404) && capped
            && (exit == 0 || exit == 18 || exit == 23))),
))]
fn headers_only(public: bool, signed: bool, status: u16, exit: i32, capped: bool) -> bool {
    (signed && status == 618 && exit == 18)
        || (public
            && (status == 403 || status == 404)
            && capped
            && (exit == 0 || exit == 18 || exit == 23))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allow => ensures
    allow == (api && trusted_api && valid_token),
))]
fn authorize(api: bool, trusted_api: bool, valid_token: bool) -> bool {
    api && trusted_api && valid_token
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay == if attempt == 0 { 1u8 } else if attempt == 1 { 2u8 }
        else if attempt == 2 { 4u8 } else if attempt == 3 { 8u8 } else { 0u8 },
))]
fn retry_seconds(attempt: u8) -> u8 {
    match attempt {
        0 => 1,
        1 => 2,
        2 => 4,
        3 => 8,
        _ => 0,
    }
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

const BAD_LENGTH: &str = "Release asset Content-Length mismatch";
const OVERSIZE: &str = "Release asset exceeded requested length";

// Express the byte limit as an exclusive end so the terminal cursor is
// representable even when the supplied asset length is u64::MAX.
#[cfg_attr(verus_keep_ghost,verus_spec(end=>ensures
    end is Some <==> 0 < length && offset as int + length as int <= size,
    end matches Some(n) ==> n as int == offset as int + length as int,
))]
fn legacy_end(size: u64, offset: u64, length: u64) -> Option<u64> {
    if length == 0 || offset > size || length > size - offset {
        None
    } else {
        Some(offset + length)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires cursor<end<=size,ensures
    (out is Ok) == (reply.code()==206
        && (reply.field("content-range"@) matches Some(value)
            && value@==R::formatted(cursor,(end-1) as u64,size))
        && length_ok(reply,(end-cursor) as u64)),
    (out is Err && out->Err_0 == BAD_LENGTH)
        == (reply.code()==206
            && (reply.field("content-range"@) matches Some(value)
                && value@==R::formatted(cursor,(end-1) as u64,size))
            && !length_ok(reply,(end-cursor) as u64)),
    (out matches Err(reason) && reason@=="Release asset range mismatch"@)
        == !(reply.code()==206 && (reply.field("content-range"@) matches Some(value)
            && value@==R::formatted(cursor,(end-1) as u64,size))),
))]
fn legacy_headers<R: Fragment>(
    reply: &R,
    cursor: u64,
    end: u64,
    size: u64,
) -> Result<(), &'static str> {
    let expected = R::range(cursor, end - 1, size);
    let matches = match reply.header("content-range") {
        Some(value) => value == expected.as_str(),
        None => false,
    };
    if !valid_range(true, reply.status(), matches) {
        return Err("Release asset range mismatch");
    }
    if let Some(value) = reply.header("content-length") {
        if !decimal_header(value.as_bytes()) || R::parse_length(value) != Some(end - cursor) {
            return Err(BAD_LENGTH);
        }
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(next=>requires cursor<end,ensures
    next is Some <==> 0 < n <= end-cursor,
    next matches Some(at) ==> at as int == cursor as int + n as int && at<=end,
))]
fn legacy_advance(cursor: u64, end: u64, n: u64) -> Option<u64> {
    if n == 0 || n > end - cursor {
        None
    } else {
        Some(cursor + n)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(short=>ensures short == (exit==Some(0) || exit==Some(18))))]
fn legacy_short_exit(exit: Option<i32>) -> bool {
    matches!(exit, Some(0 | 18))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Fragment:Sized {
    type Fault;
    spec fn code(&self)->u16;
    spec fn field(&self,name:Seq<char>)->Option<&str>;
    spec fn bytes(&self)->Seq<u8>;
    spec fn formatted(cursor:u64,end:u64,total:u64)->Seq<char>;
    spec fn number(value:Seq<char>)->Option<u64>;
    spec fn range_error(code:u16)->Self::Fault;
    spec fn error(message:Seq<char>)->Self::Fault;
    fn status(&self)->(status:u16) ensures status==self.code();
    fn header<'a>(&'a self,name:&str)->(out:Option<&'a str>) ensures out==self.field(name@);
    fn body(self)->(out:Vec<u8>) ensures out@==self.bytes();
    fn range(cursor:u64,end:u64,size:u64)->(s:String) ensures s@==Self::formatted(cursor,end,size);
    fn parse_length(s:&str)->(out:Option<u64>) ensures out==Self::number(s@);
    fn mismatch(status:u16)->(e:Self::Fault) ensures e==Self::range_error(status);
    fn failure(reason:&'static str)->(e:Self::Fault) ensures e==Self::error(reason@);
}

spec fn numeric(bytes:Seq<u8>)->bool{
    1<=bytes.len()<=18 && forall|i:int|0<=i<bytes.len() ==> 48<=(#[trigger] bytes[i])<=57
}
spec fn correct_range<R:Fragment>(reply:&R,cursor:u64,size:u64)->bool{
    if cursor==0 { reply.code()==200 && reply.field("content-range"@) is None }
    else {reply.code()==206 && match reply.field("content-range"@){
        None=>false,Some(value)=>value@==R::formatted(cursor,(size-1) as u64,size),
    }}
}
spec fn length_ok<R:Fragment>(reply:&R,remaining:u64)->bool{
    match reply.field("content-length"@){
        None=>true,
        Some(v)=>numeric(v.spec_bytes()) && R::number(v@)==Some(remaining)
    }
}
spec fn joined<R:Fragment>(prefix:Seq<u8>,size:u64,reply:&R)->(Seq<u8>,Result<bool,R::Fault>){
    let cursor=prefix.len() as u64;
    let left=(size-cursor) as u64;
    if !correct_range(reply,cursor,size){(prefix,Err(R::range_error(reply.code())))}
    else if !length_ok(reply,left){(prefix,Err(R::error(BAD_LENGTH@)))}
    else if reply.bytes().len()>left{(prefix,Err(R::error(OVERSIZE@)))}
    else {(prefix+reply.bytes(),Ok(prefix.len()+reply.bytes().len()==size))}
}
}

#[cfg(not(verus_keep_ghost))]
trait Fragment: Sized {
    type Fault;
    fn status(&self) -> u16;
    fn header<'a>(&'a self, name: &str) -> Option<&'a str>;
    fn body(self) -> Vec<u8>;
    fn range(cursor: u64, end: u64, size: u64) -> String;
    fn parse_length(s: &str) -> Option<u64>;
    fn mismatch(status: u16) -> Self::Fault;
    fn failure(reason: &'static str) -> Self::Fault;
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==numeric(bytes@)))]
fn decimal_header(bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes.len() > 18 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(),1<=bytes.len()<=18,
            forall|j:int|0<=j<i ==> 48<=(#[trigger] bytes@[j])<=57,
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

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires cursor<size, ensures ok==correct_range(reply,cursor,size)))]
fn range_ok<R: Fragment>(reply: &R, cursor: u64, size: u64) -> bool {
    let header = reply.header("content-range");
    let matches = if cursor == 0 {
        header.is_none()
    } else {
        let expected = R::range(cursor, size - 1, size);
        match header {
            Some(value) => value == expected.as_str(),
            None => false,
        }
    };
    valid_range(cursor != 0, reply.status(), matches)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(data)@.len()<size<=134217728,
    ensures (final(data)@,out)==joined(old(data)@,size,&reply),
        final(data)@.len()<=size,
        out is Err ==> final(data)@==old(data)@,
        out is Ok ==> final(data)@==old(data)@+reply.bytes() && out->Ok_0==(final(data)@.len()==size),
))]
fn append<R: Fragment>(data: &mut Vec<u8>, size: u64, reply: R) -> Result<bool, R::Fault> {
    let cursor = data.len() as u64;
    if !range_ok(&reply, cursor, size) {
        return Err(R::mismatch(reply.status()));
    }
    let remaining = size - cursor;
    if let Some(value) = reply.header("content-length") {
        if !decimal_header(value.as_bytes()) || R::parse_length(value) != Some(remaining) {
            return Err(R::failure(BAD_LENGTH));
        }
    }
    let body = reply.body();
    if body.len() as u64 > remaining {
        return Err(R::failure(OVERSIZE));
    }
    if data.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(data@+body@==body@);}
        *data = body;
    } else {
        data.extend_from_slice(&body);
    }
    Ok(data.len() as u64 == size)
}

#[cfg(verus_keep_ghost)]
verus! {
trait WireResponse:Fragment{
    spec fn empty_body(self)->Self;
    fn clear_body(self)->(out:Self)
        ensures out==self.empty_body(),out.code()==self.code(),out.bytes().len()==0;
    fn body_length(&self)->(len:usize) ensures len==self.bytes().len();
}

spec fn finished<R:WireResponse>(public:bool,signed:bool,remaining:u64,wire_len:u64,reply:Result<R,R::Fault>,code:Option<i32>,success:bool)->Result<Option<R>,R::Fault>{
    let capped=wire_len>remaining+131072;
    match reply {
        Err(_)=>if capped{Err(R::error(OVERSIZE@))}else{Ok(None)},
        Ok(r)=>{
            let status=r.code();
            let only_head=(signed && status==618 && code==Some(18)) ||
                (public && (status==403 || status==404) && capped &&
                 (code==Some(0) || code==Some(18) || code==Some(23)));
            if only_head{Ok(Some(r.empty_body()))}
            else if capped{Err(R::error(OVERSIZE@))}
            else if success || (status==200 || status==206) && r.bytes().len()<remaining{Ok(Some(r))}
            else{Ok(None)}
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait WireResponse: Fragment {
    fn clear_body(self) -> Self;
    fn body_length(&self) -> usize;
}

#[cfg_attr(verus_keep_ghost,verus_spec(limit=>requires remaining<=134217728,ensures limit==remaining+131072))]
fn wire_limit(remaining: u64) -> u64 {
    remaining + 128 * 1024
}

// The bounded reader permits one extra byte to distinguish truncation from
// a response exactly at the cap. A failed process can supply only a partial body.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires remaining<=134217728,
    ensures out==finished(public,signed,remaining,wire_len,parsed,code,success),
))]
fn finish_response<R: WireResponse>(
    public: bool,
    signed: bool,
    remaining: u64,
    wire_len: u64,
    parsed: Result<R, R::Fault>,
    code: Option<i32>,
    success: bool,
) -> Result<Option<R>, R::Fault> {
    let capped = wire_len > wire_limit(remaining);
    let Ok(reply) = parsed else {
        if capped {
            return Err(R::failure(OVERSIZE));
        }
        return Ok(None);
    };
    if let Some(exit) = code {
        if headers_only(public, signed, reply.status(), exit, capped) {
            return Ok(Some(reply.clear_body()));
        }
    }
    if capped {
        return Err(R::failure(OVERSIZE));
    }
    if !success && (!matches!(reply.status(), 200 | 206) || reply.body_length() as u64 >= remaining)
    {
        return Ok(None);
    }
    Ok(Some(reply))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn letter_or_number(b:u8)->bool{
    48<=b<=57 || 65<=b<=90 || 97<=b<=122
}
spec fn usable(part:&str)->bool{
    part@!=""@ && part@!="."@ && part@!=".."@ &&
    forall|i:int| 0<=i<part.spec_bytes().len() ==> {
        let b=#[trigger] part.spec_bytes()[i];
        letter_or_number(b) || b==45 || b==95 || b==46
    }
}
spec fn graphic(s:Seq<u8>,url:bool)->bool{
    forall|i:int| 0<=i<s.len() ==> 33<=(#[trigger] s[i])<=126 && (!url || s[i]!=92)
}
spec fn folded(b:u8)->u8{
    if 65<=b<=90{(b+32) as u8}else{b}
}
spec fn at(s:Seq<u8>,start:int,needle:Seq<u8>)->bool{
    0<=start && start+needle.len()<=s.len() &&
        forall|k:int|0<=k<needle.len() ==> folded(s[start+k])==(#[trigger] needle[k])
}
spec fn separator(b:u8)->bool{ b==47 || b==63 || b==35 }
spec fn end_of_authority(s:Seq<u8>,end:int)->bool{
    8<=end<=s.len() && (end==s.len() || separator(s[end])) &&
    forall|i:int|8<=i<end ==> !separator(#[trigger] s[i])
}
spec fn stop(s:Seq<u8>)->int{choose|i:int|end_of_authority(s,i)}
spec fn label_byte(s:Seq<u8>,i:int,end:int)->bool{
    let b=s[i];
    letter_or_number(b) ||
    (i>8 && i+1<end && (
        (b==46 && s[i-1]!=46) ||
        (b==45 && s[i-1]!=46 && s[i+1]!=46)
    ))
}
spec fn permitted_host(s:Seq<u8>,end:int)->bool{
    let suffix=".githubusercontent.com".spec_bytes();
    8+suffix.len()<=end && at(s,end-suffix.len(),suffix) &&
    forall|i:int| 8<=i<end ==> #[trigger] label_byte(s,i,end)
}
spec fn permitted_cdn(s:Seq<u8>)->bool{
    let end=stop(s);
    at(s,0,"https://".spec_bytes()) && graphic(s,true) &&
    permitted_host(s, if at(s,end-4,":443".spec_bytes()){end-4}else{end})
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==letter_or_number(b)))]
fn alphanumeric(b: u8) -> bool {
    (b'0' <= b && b <= b'9') || (b'a' <= b && b <= b'z') || (b'A' <= b && b <= b'Z')
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==usable(s)))]
fn segment(s: &str) -> bool {
    if s == "" || s == "." || s == ".." {
        return false;
    }
    let bytes = s.as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(), bytes@==s.spec_bytes(),
            forall|j:int|0<=j<i ==> letter_or_number(#[trigger] bytes@[j]) ||
                bytes@[j]==45 || bytes@[j]==95 || bytes@[j]==46,
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        if !alphanumeric(bytes[i]) && !matches!(bytes[i], b'-' | b'_' | b'.') {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==graphic(s@,url)))]
fn graphic_ascii(s: &[u8], url: bool) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),forall|j:int|0<=j<i ==> 33<=(#[trigger] s@[j])<=126 && (!url || s@[j]!=92),
        decreases s.len()-i,
    ))]
    while i < s.len() {
        if s[i] < 33 || s[i] > 126 || (url && s[i] == b'\\') {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==at(s@,start as int,needle@)))]
fn lowercase_at(s: &[u8], start: usize, needle: &[u8]) -> bool {
    if start > s.len() || needle.len() > s.len() - start {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant start+needle.len()<=s.len(),i<=needle.len(),
            forall|j:int|0<=j<i ==> folded(s@[start+j])==(#[trigger] needle@[j]),
        decreases needle.len()-i,
    ))]
    while i < needle.len() {
        let b = s[start + i];
        let lower = if b'A' <= b && b <= b'Z' { b + 32 } else { b };
        if lower != needle[i] {
            return false;
        }
        i += 1;
    }
    true
}

// Only the authority before the first slash, query or fragment can select the CDN.
#[cfg_attr(verus_keep_ghost,verus_spec(end=>requires s@.len()>=8,
    ensures end==stop(s@),end_of_authority(s@,end as int),
))]
fn authority_end(s: &[u8]) -> usize {
    let mut end = 8;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 8<=end<=s.len(), forall|j:int|8<=j<end ==> !separator(#[trigger] s@[j]),
        decreases s.len()-end,
    ))]
    while end < s.len() && !matches!(s[end], b'/' | b'?' | b'#') {
        end += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(end_of_authority(s@,end as int));
        assert(exists|k:int|end_of_authority(s@,k));
        assert(end_of_authority(s@,stop(s@)));
        if end<stop(s@){assert(!separator(s@[end as int]));}
        if stop(s@)<end{assert(!separator(s@[stop(s@)]));}
    }
    end
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires end<=s@.len(),ensures ok==permitted_host(s@,end as int)))]
fn cdn_host(s: &[u8], end: usize) -> bool {
    let suffix = ".githubusercontent.com".as_bytes();
    if end < 8 || suffix.len() > end - 8 || !lowercase_at(s, end - suffix.len(), suffix) {
        return false;
    }
    let mut i = 8;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 8<=i<=end<=s.len(), forall|j:int|8<=j<i ==> #[trigger] label_byte(s@,j,end as int),
        decreases end-i,
    ))]
    while i < end {
        let b = s[i];
        if !alphanumeric(b) {
            if i == 8
                || i + 1 == end
                || s[i - 1] == b'.'
                || !(b == b'.' || (b == b'-' && s[i + 1] != b'.'))
            {
                #[cfg(verus_keep_ghost)]
                proof! {assert(!label_byte(s@,i as int,end as int));}
                return false;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(label_byte(s@,i as int,end as int));}
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==permitted_cdn(url.spec_bytes())))]
fn signed_address(url: &str) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {reveal_strlit("https://"); vstd::string::is_ascii_spec_bytes("https://");}
    let s = url.as_bytes();
    if !lowercase_at(s, 0, "https://".as_bytes()) || !graphic_ascii(s, true) {
        return false;
    }
    let end = authority_end(s);
    let host_end = if lowercase_at(s, end - 4, ":443".as_bytes()) {
        end - 4
    } else {
        end
    };
    cdn_host(s, host_end)
}

const LIMIT: u64 = 128 * 1024 * 1024;
const INVALID_ID: &str = "invalid Release asset identity";
const INVALID_ADDRESS: &str = "invalid GitHub Release address";

struct Asset {
    id: u64,
    size: u64,
    public: String,
    api: String,
}

#[cfg(verus_keep_ghost)]
verus! {
trait AssetFields:Sized{
    type Fault;
    spec fn integer(&self,key:Seq<char>)->Option<u64>;
    spec fn filename(&self)->Option<&str>;
    spec fn split(repo:&str)->Option<(&str,&str)>;
    spec fn release_url(repo:&str,tag:&str,name:&str)->String;
    spec fn api_url(repo:&str,id:u64)->String;
    spec fn invalid(reason:Seq<char>)->Self::Fault;
    fn number(&self,key:&str)->(n:Option<u64>) ensures n==self.integer(key@);
    fn name(&self)->(s:Option<&str>) ensures s==self.filename();
    fn repository(repo:&str)->(parts:Option<(&str,&str)>) ensures parts==Self::split(repo);
    fn public(repo:&str,tag:&str,name:&str)->(s:String) ensures s==Self::release_url(repo,tag,name);
    fn api(repo:&str,id:u64)->(s:String) ensures s==Self::api_url(repo,id);
    fn failure(reason:&'static str)->(e:Self::Fault) ensures e==Self::invalid(reason@);
}
spec fn identity<I:AssetFields>(repo:&str,tag:&str,asset:&I)->Result<Asset,I::Fault>{
    let invalid=Err(I::invalid(INVALID_ID@));
    let bad_address=Err(I::invalid(INVALID_ADDRESS@));
    match (asset.integer("id"@),asset.integer("size"@),asset.filename()){
        (Some(id),Some(size),Some(name))=>
            if id==0 || size==0 || size>LIMIT || !usable(name) {invalid}
            else if !usable(tag){bad_address}
            else {match I::split(repo){
                Some((owner,project)) if usable(owner) && usable(project)=>
                    Ok(Asset{id,size,public:I::release_url(repo,tag,name),api:I::api_url(repo,id)}),
                _=>bad_address,
            }},
        _=>invalid,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait AssetFields: Sized {
    type Fault;
    fn number(&self, key: &str) -> Option<u64>;
    fn name(&self) -> Option<&str>;
    fn repository(repo: &str) -> Option<(&str, &str)>;
    fn public(repo: &str, tag: &str, name: &str) -> String;
    fn api(repo: &str, id: u64) -> String;
    fn failure(reason: &'static str) -> Self::Fault;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Asset {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out==identity(repo,tag,asset),
        out is Ok ==> 0<out->Ok_0.size<=LIMIT && out->Ok_0.id>0,
    ))]
    fn new<I: AssetFields>(repo: &str, tag: &str, asset: &I) -> Result<Self, I::Fault> {
        let Some(id) = asset.number("id") else {
            return Err(I::failure(INVALID_ID));
        };
        if id == 0 {
            return Err(I::failure(INVALID_ID));
        }
        let Some(size) = asset.number("size") else {
            return Err(I::failure(INVALID_ID));
        };
        if size == 0 || size > LIMIT {
            return Err(I::failure(INVALID_ID));
        }
        let Some(name) = asset.name() else {
            return Err(I::failure(INVALID_ID));
        };
        if !segment(name) {
            return Err(I::failure(INVALID_ID));
        }
        if !segment(tag) {
            return Err(I::failure(INVALID_ADDRESS));
        }
        let Some((owner, project)) = I::repository(repo) else {
            return Err(I::failure(INVALID_ADDRESS));
        };
        if !segment(owner) || !segment(project) {
            return Err(I::failure(INVALID_ADDRESS));
        }
        Ok(Self {
            id,
            size,
            public: I::public(repo, tag, name),
            api: I::api(repo, id),
        })
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Parser: WireResponse {
    spec fn line(wire:Seq<u8>,offset:int)->Seq<u8>;
    spec fn words(line:Seq<u8>)->Option<(usize,Seq<u8>)>;
    spec fn parsed(wire:Seq<u8>)->Result<Self,Self::Fault>;
    spec fn expired(self)->Self;
    fn read_line(wire:&[u8],offset:usize)->(out:&[u8])
        requires offset<wire.len(),
        ensures out@==Self::line(wire@,offset as int),0<out.len()<=wire.len()-offset,
            out@==wire@.subrange(offset as int,offset+out.len());
    fn fields(line:&[u8])->(parts:Option<(usize,&[u8])>)
        ensures match parts {
            None=>Self::words(line@) is None,
            Some((n,code))=> Self::words(line@)==Some((n,code@)) &&
                n+1+code.len()<=line.len() && code@==line@.subrange(n+1,n+1+code.len()),
        };
    fn parse(wire:Vec<u8>)->(r:Result<Self,Self::Fault>) ensures r==Self::parsed(wire@);
    fn mark_expired(self)->(r:Self) ensures r==self.expired(),r.code()==618,r.bytes().len()==0;
}

spec fn blank_line(line:Seq<u8>)->bool{
    (line.len()==1 && line[0]==10) || (line.len()==2 && line[0]==13 && line[1]==10)
}
spec fn interim(code:Seq<u8>)->bool{
    code.len()==3 && code[0]==49 && !(code[1]==48 && code[2]==49) && numeric(code)
}
spec fn expired_position<P:Parser>(wire:Seq<u8>,offset:int,header:bool)->Option<int>
    decreases wire.len()-offset
{
    if offset<0 || offset>=wire.len(){None}
    else{
        let line=P::line(wire,offset);
        let next=offset+line.len();
        if line.len()==0 || next>wire.len(){None}
        else if header{expired_position::<P>(wire,next,!blank_line(line))}
        else{match P::words(line){
            Some((n,code))=>{
                if code.len()==3 && code[0]==54 && code[1]==49 && code[2]==56{Some(offset+n+1)}
                else if interim(code){expired_position::<P>(wire,next,true)}
                else{None}
            },
            None=>None,
        }}
    }
}
spec fn decoded<P:Parser>(wire:Seq<u8>,signed:bool)->Result<P,P::Fault>{
    match if signed{expired_position::<P>(wire,0,false)}else{None}{
        None=>P::parsed(wire),
        Some(i)=>match P::parsed(wire.update(i,52)){
            Ok(r)=>Ok(r.expired()),Err(e)=>Err(e),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Parser: WireResponse {
    fn read_line(wire: &[u8], offset: usize) -> &[u8];
    fn fields(line: &[u8]) -> Option<(usize, &[u8])>;
    fn parse(wire: Vec<u8>) -> Result<Self, Self::Fault>;
    fn mark_expired(self) -> Self;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out{
        Some(pos)=>expired_position::<P>(wire@,0,false)==Some(pos as int) && pos<wire.len() && wire@[pos as int]==54,
        None=>expired_position::<P>(wire@,0,false) is None,
    },
))]
fn expired_code<P: Parser>(wire: &[u8]) -> Option<usize> {
    let mut offset = 0;
    let mut header = false;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant offset<=wire.len(),
            expired_position::<P>(wire@,0,false)==expired_position::<P>(wire@,offset as int,header),
        decreases wire.len()-offset,
    ))]
    while offset < wire.len() {
        let line = P::read_line(wire, offset);
        if header {
            header = !((line.len() == 1 && line[0] == b'\n')
                || (line.len() == 2 && line[0] == b'\r' && line[1] == b'\n'));
        } else {
            let Some((version, code)) = P::fields(line) else {
                return None;
            };
            if code.len() != 3 {
                return None;
            }
            if code[0] == b'6' && code[1] == b'1' && code[2] == b'8' {
                return Some(offset + version + 1);
            }
            if code[0] != b'1' || (code[1] == b'0' && code[2] == b'1') || !decimal_header(code) {
                return None;
            }
            header = true;
        }
        offset += line.len();
    }
    None
}

// Only normalize the status byte for the shared parser. It must still
// validate every header block before returning an empty CDN error response.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==decoded::<P>(wire@,signed)))]
fn decode_wire<P: Parser>(mut wire: Vec<u8>, signed: bool) -> Result<P, P::Fault> {
    if signed {
        if let Some(pos) = expired_code::<P>(&wire) {
            wire[pos] = b'4';
            let reply = P::parse(wire)?;
            return Ok(reply.mark_expired());
        }
    }
    P::parse(wire)
}

#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Origin {
    Public,
    Api,
    Signed,
}

struct Request<'a> {
    origin: Origin,
    url: &'a str,
    cursor: u64,
    size: u64,
    no_cache: bool,
}

const DEADLINE: &str = "Release operation deadline exhausted";
const BAD_API: &str = "invalid authenticated GitHub API request";
const LEAK: &str = "credential in GitHub request arguments";
const PUBLIC_TYPE: &str = "Accept: application/vnd.github+json";
const ASSET_TYPE: &str = "Accept: application/octet-stream";
const NO_CACHE: &str = "Cache-Control: no-cache";

// An explicit interval is streamed. Only inactivity, not progress, consumes
// a socket wait. Buffered whole-asset requests keep their existing total cap.
#[cfg_attr(verus_keep_ghost,verus_spec(ms=>ensures
    ms == if remaining > 120000 {120000u64} else {remaining as u64},
))]
fn wait_millis(remaining: u128) -> u64 {
    if remaining > 120_000 { 120_000 } else { remaining as u64 }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ms=>ensures
    ms == if streaming || remaining <= 120000 {remaining} else {120000u128},
))]
fn transfer_millis(remaining: u128, streaming: bool) -> u128 {
    if streaming { remaining } else { u128::from(wait_millis(remaining)) }
}

// A timeout ends the current stream without a successful child status.
// The existing block decision retains only previously committed bytes.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    *final(expired) == (*old(expired) || (result is Err && timeout)),
    out == if result is Err && timeout {Ok(0usize)} else {result},
))]
fn range_receive<E>(result: Result<usize, E>, timeout: bool, expired: &mut bool) -> Result<usize, E> {
    if result.is_err() && timeout {
        *expired = true;
        Ok(0)
    } else {
        result
    }
}

struct Options<T> {
    input: T,
    headers: Vec<&'static str>,
    range: Option<(u64, u64)>,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn intended<T>(req:&Request,token:&str,timeout:u128,trusted:bool,leaked:bool,piped:T,closed:T,out:Result<Options<T>,&str>)->bool{
    let api=req.origin is Api;
    if timeout==0{out is Err && out->Err_0@==DEADLINE@}
    else if api && !(trusted && token.spec_bytes().len()>0 && graphic(token.spec_bytes(),false)){
        out is Err && out->Err_0@==BAD_API@
    }else if token.spec_bytes().len()>0 && leaked{out is Err && out->Err_0@==LEAK@}
    else{
        let accept=if req.origin is Public{PUBLIC_TYPE}else{ASSET_TYPE};
        let head=seq!["--header",accept];
        let auth=if api{head+seq!["--header","@-"]}else{head};
        let all=if req.no_cache{auth+seq!["--header",NO_CACHE]}else{auth};
        match out{
            Err(_)=>false,
            Ok(p)=>p.input==(if api{piped}else{closed})
                && (p.headers@ =~= all)
                && p.range==(if req.cursor==0{None}else{Some((req.cursor,(req.size-1) as u64))}),
        }
    }
}
}

// Keep the credential out of the argument vector. Only a trusted API URL
// gets a pipe and curl's read-headers-from-stdin argument.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires req.cursor<req.size,
    ensures intended(req,token,timeout,trusted,leaked,piped,closed,out),
))]
fn options<T>(
    req: &Request<'_>,
    token: &str,
    timeout: u128,
    trusted: bool,
    leaked: bool,
    piped: T,
    closed: T,
) -> Result<Options<T>, &'static str> {
    if timeout == 0 {
        return Err(DEADLINE);
    }
    let bytes = token.as_bytes();
    let api = authorize(
        matches!(req.origin, Origin::Api),
        trusted,
        !bytes.is_empty() && graphic_ascii(bytes, false),
    );
    if matches!(req.origin, Origin::Api) && !api {
        return Err(BAD_API);
    }
    if !bytes.is_empty() && leaked {
        return Err(LEAK);
    }
    let mut headers = Vec::new();
    headers.push("--header");
    headers.push(if matches!(req.origin, Origin::Public) {
        PUBLIC_TYPE
    } else {
        ASSET_TYPE
    });
    if api {
        headers.push("--header");
        headers.push("@-");
    }
    if req.no_cache {
        headers.push("--header");
        headers.push(NO_CACHE);
    }
    let range = if req.cursor == 0 {
        None
    } else {
        Some((req.cursor, req.size - 1))
    };
    Ok(Options {
        input: if api { piped } else { closed },
        headers,
        range,
    })
}

// Each clock, fetch, advice and wait observation advances the transport.
// The rate limiter has its own eight calls per GET, separate from body retries.
#[cfg(verus_keep_ghost)]
verus! {
type Get=(Origin,Seq<char>,u64,u64,bool);
spec fn sent(req:&Request)->Get{(req.origin,req.url@,req.cursor,req.size,req.no_cache)}
trait Client<R:WireResponse>:Sized{
    spec fn clock(self)->(Self,u128);
    spec fn response(self,req:Get)->(Self,Result<Option<R>,R::Fault>);
    spec fn advice(self,r:&R,len:usize,attempt:u8)->(Self,Result<Option<u64>,R::Fault>);
    spec fn slept(self,seconds:u64)->Self;
    spec fn exhausted(seconds:u64)->R::Fault;
    fn remaining(&mut self)->(n:u128) ensures (*final(self),n)==old(self).clock();
    fn get(&mut self,req:&Request)->(out:Result<Option<R>,R::Fault>)
        requires req.cursor<req.size,
        ensures (*final(self),out)==old(self).response(sent(req));
    fn delay(&mut self,r:&R,len:usize,attempt:u8)->(out:Result<Option<u64>,R::Fault>)
        requires len<=r.bytes().len(), len<=8192, attempt<=7,
        ensures (*final(self),out)==old(self).advice(r,len,attempt);
    fn wait_rate(&mut self,seconds:u64) ensures *final(self)==old(self).slept(seconds);
    fn rate_error(seconds:u64)->(e:R::Fault) ensures e==Self::exhausted(seconds);
}

spec fn message_length<R:WireResponse>(r:&R,api:bool)->usize{
    if !api{0usize}else if r.bytes().len()<8192{r.bytes().len() as usize}else{8192usize}
}
spec fn requested<R:WireResponse,C:Client<R>>(io:C,req:Get,attempt:u8)->(C,Result<Option<R>,R::Fault>)
    decreases 7-attempt
{
    let (timed,nanos)=io.clock();
    if nanos==0{(timed,Err(R::error(DEADLINE@)))}
    else{
        let (read,reply)=timed.response(req);
        match reply{
            Ok(Some(r))=>{
                let len=message_length(&r,req.0 is Api);
                let (rated,advice)=read.advice(&r,len,attempt);
                match advice{
                    Err(e)=>(rated,Err(e)),
                    Ok(Some(seconds)) if attempt<7=>{
                        let (checked,available)=rated.clock();
                        if seconds*1000000000>=available{(checked,Err(C::exhausted(seconds)))}
                        else{requested::<R,C>(checked.slept(seconds),req,(attempt+1) as u8)}
                    },
                    _=>(rated,Ok(Some(r))),
                }
            },
            _=>(read,reply),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Client<R: WireResponse>: Sized {
    fn remaining(&mut self) -> u128;
    fn get(&mut self, req: &Request<'_>) -> Result<Option<R>, R::Fault>;
    fn delay(&mut self, r: &R, len: usize, attempt: u8) -> Result<Option<u64>, R::Fault>;
    fn wait_rate(&mut self, seconds: u64);
    fn rate_error(seconds: u64) -> R::Fault;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires req.cursor<req.size,
    ensures (*final(io),out)==requested::<R,C>(*old(io),sent(req),0),
))]
fn request<R: WireResponse, C: Client<R>>(
    req: &Request<'_>,
    io: &mut C,
) -> Result<Option<R>, R::Fault> {
    let mut attempt = 0u8;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant attempt<=7,req.cursor<req.size,
            requested::<R,C>(*old(io),sent(req),0)==requested::<R,C>(*io,sent(req),attempt),
        decreases 7-attempt,
    ))]
    loop {
        if io.remaining() == 0 {
            return Err(R::failure(DEADLINE));
        }
        let Some(reply) = io.get(req)? else {
            return Ok(None);
        };
        let len = if matches!(req.origin, Origin::Api) {
            let n = reply.body_length();
            if n > 8192 { 8192 } else { n }
        } else {
            0
        };
        let delay = io.delay(&reply, len, attempt)?;
        let Some(seconds) = delay else {
            return Ok(Some(reply));
        };
        if attempt == 7 {
            return Ok(Some(reply));
        }
        if seconds as u128 * 1_000_000_000 >= io.remaining() {
            return Err(C::rate_error(seconds));
        }
        io.wait_rate(seconds);
        attempt += 1;
    }
}

const NO_LOCATION: &str = "unexpected GitHub Release download origin";
const NO_SIGNED: &str = "missing Release asset redirect";
const INTERRUPTED: &str = "GitHub connection interrupted";
const SHORT_BODY: &str = "truncated Release asset";
const RETRY_BUDGET: &str = "remaining Release budget exhausted before asset retry";

struct Hop {
    origin: Origin,
    signed: Option<String>,
    refresh: String,
}
enum Failure {
    Interrupted,
    Truncated,
    Http(u16),
}
enum Progress {
    Done,
    Retry(Option<String>, Failure),
    Again(Hop),
}

#[cfg(verus_keep_ghost)]
verus! {
trait Downloader<R:WireResponse>:Client<R>{
    spec fn fresh(self,id:u64,status:u16)->(Self,Seq<char>);
    spec fn retry(self,id:u64,cursor:u64,seconds:u8)->Self;
    spec fn http(status:u16)->R::Fault;
    fn refresh(&mut self,id:u64,status:u16)->(s:String)
        ensures (*final(self),s@)==old(self).fresh(id,status),s@.len()>0;
    fn wait_retry(&mut self,id:u64,cursor:u64,seconds:u8)
        ensures *final(self)==old(self).retry(id,cursor,seconds);
    fn http_error(status:u16)->(e:R::Fault) ensures e==Self::http(status);
}
type Signed=Option<Seq<char>>;
type Address=(Origin,Signed,Seq<char>);
spec fn contents(s:Option<String>)->Signed{
    match s{None=>None,Some(v)=>Some(v@)}
}
spec fn address(h:&Hop)->Address{(h.origin,contents(h.signed),h.refresh@)}
spec fn start(s:Signed)->Address{(if s is Some{Origin::Signed}else{Origin::Public},s,Seq::empty())}
spec fn rank(h:Address)->int{
    (if h.2.len()==0{3int}else{0int})+match h.0{Origin::Public=>2int,Origin::Api=>1int,Origin::Signed=>0int}
}
enum Decision{Done,Retry(Signed,Failure),Again(Address)}
spec fn progress<E>(p:Result<Progress,E>)->Result<Decision,E>{
    match p{
        Err(e)=>Err(e),
        Ok(Progress::Done)=>Ok(Decision::Done),
        Ok(Progress::Retry(s,f))=>Ok(Decision::Retry(contents(s),f)),
        Ok(Progress::Again(h))=>Ok(Decision::Again(address(&h))),
    }
}
spec fn destination(a:&Asset,h:Address)->Option<Seq<char>>{
    match h.0{
        Origin::Public=>Some(a.public@+h.2),
        Origin::Api=>Some(a.api@+h.2),
        Origin::Signed=>h.1,
    }
}
spec fn response_step<R:WireResponse,C:Downloader<R>>(io:C,a:&Asset,h:Address,d:Seq<u8>,reply:R)
    ->(C,Seq<u8>,Result<Decision,R::Fault>){
    let status=reply.code();
    let denied=status==401 || status==403 || status==404;
    if 200<=status<300{
        let (next,out)=joined(d,a.size,&reply);
        (io,next,match out{
            Err(e)=>Err(e),
            Ok(true)=>Ok(Decision::Done),
            Ok(false)=>Ok(Decision::Retry(h.1,Failure::Truncated)),
        })
    }else if h.0 is Public && denied{
        (io,d,Ok(Decision::Again((Origin::Api,h.1,h.2))))
    }else if !(h.0 is Signed) && status==302{
        match reply.field("location"@){
            Some(s) if permitted_cdn(s.spec_bytes())=>(io,d,Ok(Decision::Again((Origin::Signed,Some(s@),h.2)))),
            _=>(io,d,Err(R::error(NO_LOCATION@))),
        }
    }else if h.0 is Signed && h.2.len()==0 && (denied || status==618){
        let (after,q)=io.fresh(a.id,status);
        (after,d,Ok(Decision::Again((Origin::Public,None,q))))
    }else if status==500 || status==502 || status==503 || status==504{
        (io,d,Ok(Decision::Retry(h.1,Failure::Http(status))))
    }else{(io,d,Err(C::http(status)))}
}
spec fn hop_result<R:WireResponse,C:Downloader<R>>(io:C,a:&Asset,h:Address,d:Seq<u8>)
    ->(C,Seq<u8>,Result<Decision,R::Fault>){
    match destination(a,h){
        None=>(io,d,Err(R::error(NO_SIGNED@))),
        Some(url)=>{
            let req=(h.0,url,d.len() as u64,a.size,h.2.len()>0 && !(h.0 is Signed));
            let (got,r)=requested::<R,C>(io,req,0);
            match r{
                Err(e)=>(got,d,Err(e)),
                Ok(None)=>(got,d,Ok(Decision::Retry(h.1,Failure::Interrupted))),
                Ok(Some(reply))=>{
                    let (timed,nanos)=got.clock();
                    if nanos==0{(timed,d,Err(R::error(DEADLINE@)))}
                    else{response_step::<R,C>(timed,a,h,d,reply)}
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Downloader<R: WireResponse>: Client<R> {
    fn refresh(&mut self, id: u64, status: u16) -> String;
    fn wait_retry(&mut self, id: u64, cursor: u64, seconds: u8);
    fn http_error(status: u16) -> R::Fault;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(data)@.len()<asset.size<=LIMIT,
    ensures (*final(io),final(data)@,progress(out))==response_step::<R,C>(*old(io),asset,address(&hop),old(data)@,reply),
        match out{
            Ok(Progress::Again(h))=>final(data)@==old(data)@ && rank(address(&h))<rank(address(&hop)),
            Ok(Progress::Done)=>final(data)@.len()==asset.size,
            Ok(Progress::Retry(_, _))=>final(data)@.len()<asset.size,
            Err(_)=>final(data)@==old(data)@,
        },
))]
fn respond<R: WireResponse, C: Downloader<R>>(
    io: &mut C,
    asset: &Asset,
    hop: Hop,
    data: &mut Vec<u8>,
    reply: R,
) -> Result<Progress, R::Fault> {
    let status = reply.status();
    let refreshed = !hop.refresh.is_empty();
    match route(
        status,
        matches!(hop.origin, Origin::Public),
        matches!(hop.origin, Origin::Signed),
        refreshed,
    ) {
        Action::Body => {
            if append(data, asset.size, reply)? {
                Ok(Progress::Done)
            } else {
                Ok(Progress::Retry(hop.signed, Failure::Truncated))
            }
        }
        Action::Api => Ok(Progress::Again(Hop {
            origin: Origin::Api,
            signed: hop.signed,
            refresh: hop.refresh,
        })),
        Action::Redirect => {
            let Some(url) = reply.header("location") else {
                return Err(R::failure(NO_LOCATION));
            };
            if !signed_address(url) {
                return Err(R::failure(NO_LOCATION));
            }
            Ok(Progress::Again(Hop {
                origin: Origin::Signed,
                signed: Some(url.to_owned()),
                refresh: hop.refresh,
            }))
        }
        Action::Refresh => Ok(Progress::Again(Hop {
            origin: Origin::Public,
            signed: None,
            refresh: io.refresh(asset.id, status),
        })),
        Action::Retry => Ok(Progress::Retry(hop.signed, Failure::Http(status))),
        Action::Reject => Err(C::http_error(status)),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires old(data)@.len()<asset.size<=LIMIT,
    ensures (*final(io),final(data)@,progress(out))==hop_result::<R,C>(*old(io),asset,address(&hop),old(data)@),
        match out{
            Ok(Progress::Again(h))=>final(data)@==old(data)@ && rank(address(&h))<rank(address(&hop)),
            Ok(Progress::Done)=>final(data)@.len()==asset.size,
            Ok(Progress::Retry(_, _))=>final(data)@.len()<asset.size,
            Err(_)=>final(data)@==old(data)@,
        },
))]
fn fetch_hop<R: WireResponse, C: Downloader<R>>(
    io: &mut C,
    asset: &Asset,
    hop: Hop,
    data: &mut Vec<u8>,
) -> Result<Progress, R::Fault> {
    let mut url = match hop.origin {
        Origin::Public => asset.public.clone(),
        Origin::Api => asset.api.clone(),
        Origin::Signed => match &hop.signed {
            Some(location) => location.clone(),
            None => return Err(R::failure(NO_SIGNED)),
        },
    };
    if !matches!(hop.origin, Origin::Signed) {
        url.push_str(hop.refresh.as_str());
    }
    let req = Request {
        origin: hop.origin,
        url: url.as_str(),
        cursor: data.len() as u64,
        size: asset.size,
        no_cache: !hop.refresh.is_empty() && !matches!(hop.origin, Origin::Signed),
    };
    let Some(reply) = request::<R, C>(&req, io)? else {
        return Ok(Progress::Retry(hop.signed, Failure::Interrupted));
    };
    if io.remaining() == 0 {
        return Err(R::failure(DEADLINE));
    }
    respond(io, asset, hop, data, reply)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn retry_delay_seconds(attempt:u8)->u8{
    match attempt{0=>1,1=>2,2=>4,3=>8,_=>0}
}
spec fn cause<R:WireResponse,C:Downloader<R>>(why:Failure)->R::Fault{
    match why{
        Failure::Interrupted=>R::error(INTERRUPTED@),
        Failure::Truncated=>R::error(SHORT_BODY@),
        Failure::Http(status)=>C::http(status),
    }
}
spec fn transferred<R:WireResponse,C:Downloader<R>>(io:C,a:&Asset,attempt:u8,h:Address,d:Seq<u8>)
    ->(C,Result<Seq<u8>,R::Fault>)
    decreases 4-attempt,rank(h)
{
    let (next,bytes,result)=hop_result::<R,C>(io,a,h,d);
    match result{
        Err(e)=>(next,Err(e)),
        Ok(Decision::Done)=>(next,Ok(bytes)),
        Ok(Decision::Again(dst))=>{
            if rank(dst)<rank(h){
                transferred::<R,C>(next,a,attempt,dst,bytes)
            }else{(next,Err(R::error(NO_LOCATION@)))}
        },
        Ok(Decision::Retry(s,f))=>{
            if attempt>=4{(next,Err(cause::<R,C>(f)))}
            else{
                let seconds=retry_delay_seconds(attempt);
                let (timed,nanos)=next.clock();
                if seconds*1000000000>=nanos{(timed,Err(R::error(RETRY_BUDGET@)))}
                else{
                    let slept=timed.retry(a.id,bytes.len() as u64,seconds);
                    transferred::<R,C>(slept,a,(attempt+1) as u8,start(s),bytes)
                }
            }
        }
    }
}
spec fn received<E>(out:Result<Vec<u8>,E>)->Result<Seq<u8>,E>{
    match out{Ok(bytes)=>Ok(bytes@),Err(e)=>Err(e)}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures address(&out)==start(contents(signed))))]
fn first_hop(signed: Option<String>) -> Hop {
    let origin = if signed.is_some() {
        Origin::Signed
    } else {
        Origin::Public
    };
    Hop {
        origin,
        signed,
        refresh: String::new(),
    }
}

enum RangeHop {
    Body(Option<String>),
    Again(Hop),
    Refresh(u16),
    Retry(Option<String>, Option<u16>),
    BadHeader(&'static str),
    BadLocation,
    Reject(u16),
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn range_hop_result<R: Fragment>(
    from: Address, reply: Option<&R>, cursor:u64, end:u64, size:u64, out:&RangeHop,
) -> bool {
    match reply {
        None => out matches RangeHop::Retry(next, None) && contents(*next)==from.1,
        Some(r) => {
            let code = r.code();
            let signed = from.0 is Signed;
            let denied = code==401 || code==403 || code==404;
            if 200<=code<300 {
                if !(code==206 && (r.field("content-range"@) matches Some(text)
                    && text@==R::formatted(cursor,(end-1) as u64,size))) {
                    out matches RangeHop::BadHeader(reason) && reason@=="Release asset range mismatch"@
                } else if !length_ok(r,(end-cursor) as u64) {
                    out matches RangeHop::BadHeader(reason) && reason@==BAD_LENGTH@
                } else {
                    out matches RangeHop::Body(next) && contents(*next)==from.1
                }
            } else if !signed && code==302 {
                match r.field("location"@) {
                    Some(url) if permitted_cdn(url.spec_bytes()) =>
                        out matches RangeHop::Again(next) && address(&next)==(Origin::Signed,Some(url@),from.2),
                    _ => out is BadLocation,
                }
            } else if from.0 is Public && denied {
                out matches RangeHop::Again(next) && address(&next)==(Origin::Api,from.1,from.2)
            } else if signed && from.2.len()==0 && (denied || code==618) {
                out matches RangeHop::Refresh(status) && status==code
            } else if code==500 || code==502 || code==503 || code==504 {
                out matches RangeHop::Retry(next,Some(status)) && contents(*next)==from.1 && status==code
            } else {
                out matches RangeHop::Reject(status) && status==code
            }
        }
    }
}

spec fn range_url(asset:&Asset, h:Address)->Option<Seq<char>> {
    match h.0 {
        Origin::Public => Some(asset.public@+h.2),
        Origin::Api => Some(asset.api@+h.2),
        Origin::Signed => h.1,
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires cursor<end<=size,
    ensures range_hop_result(address(&hop),reply,cursor,end,size,&out),
))]
fn range_hop<R: Fragment>(
    hop: Hop,
    reply: Option<&R>,
    cursor: u64,
    end: u64,
    size: u64,
) -> RangeHop {
    let Some(reply) = reply else {
        return RangeHop::Retry(hop.signed, None);
    };
    let status = reply.status();
    match route(status, matches!(hop.origin, Origin::Public), matches!(hop.origin, Origin::Signed), !hop.refresh.is_empty()) {
        Action::Body => match legacy_headers(reply, cursor, end, size) {
            Ok(()) => RangeHop::Body(hop.signed),
            Err(reason) => RangeHop::BadHeader(reason),
        },
        Action::Api => RangeHop::Again(Hop { origin: Origin::Api, ..hop }),
        Action::Redirect => {
            let Some(location) = reply.header("location") else {
                return RangeHop::BadLocation;
            };
            if !signed_address(location) {
                return RangeHop::BadLocation;
            }
            RangeHop::Again(Hop {
                origin: Origin::Signed,
                signed: Some(location.to_owned()),
                refresh: hop.refresh,
            })
        }
        Action::Refresh => RangeHop::Refresh(status),
        Action::Retry => RangeHop::Retry(hop.signed, Some(status)),
        Action::Reject => RangeHop::Reject(status),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures address(&out)==(Origin::Public,None,refresh@)))]
fn refresh_range_hop(refresh: String) -> Hop {
    Hop { origin: Origin::Public, signed: None, refresh }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match range_url(asset,address(hop)){
        None=>out matches Err(reason) && reason@==NO_SIGNED@,
        Some(expected)=>out matches Ok((url,bypass)) && url@==expected
            && bypass==(!(hop.origin is Signed) && hop.refresh@.len()!=0),
    },
))]
fn range_address(asset: &Asset, hop: &Hop) -> Result<(String, bool), &'static str> {
    let mut url = match hop.origin {
        Origin::Public => asset.public.clone(),
        Origin::Api => asset.api.clone(),
        Origin::Signed => match &hop.signed {
            Some(location) => location.clone(),
            None => return Err(NO_SIGNED),
        },
    };
    let bypass = !matches!(hop.origin, Origin::Signed) && !hop.refresh.is_empty();
    if bypass {
        url.push_str(hop.refresh.as_str());
    }
    Ok((url, bypass))
}

const RANGE_BLOCK: usize = 1024 * 1024;

struct RangeProgress {
    cursor: u64,
    end: u64,
    attempts: u8,
    retry_short: bool,
    available: usize,
    delivered: usize,
    failed: bool,
}

enum RangeRetry {
    Exhausted,
    Deadline,
    Wait(u8),
}

enum RangeRead {
    Failed,
    Eof,
    Fill,
    Copy(usize, usize),
}

enum BlockProbe {
    Prefix,
    Tail,
    Short,
    Reject,
}

enum RangeBlock {
    Prefix,
    Tail(Option<i32>),
    TailExtra,
    Short(Option<i32>),
}

enum BlockResult {
    Ready,
    RetryShort,
    RetryInterrupted,
    Reject,
}

enum RangeSource {
    Deadline,
    Open,
    Read,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn valid_range_progress(p:&RangeProgress)->bool {
    p.cursor<=p.end && p.attempts<=4
        && p.delivered<=p.available<=RANGE_BLOCK
        && (p.retry_short ==> p.cursor<p.end)
}

spec fn block_limit(p:&RangeProgress)->usize {
    if p.end-p.cursor<=RANGE_BLOCK {(p.end-p.cursor) as usize} else {RANGE_BLOCK}
}

spec fn block_probe(p:&RangeProgress, n:usize)->BlockProbe {
    if n>block_limit(p) {BlockProbe::Reject}
    else if n==p.end-p.cursor {BlockProbe::Tail}
    else if n<block_limit(p) {BlockProbe::Short}
    else {BlockProbe::Prefix}
}

spec fn block_result(p:&RangeProgress, n:usize, observed:RangeBlock)->BlockResult {
    match (block_probe(p,n), observed) {
        (BlockProbe::Prefix, RangeBlock::Prefix) => BlockResult::Ready,
        (BlockProbe::Tail, RangeBlock::Tail(Some(0))) => BlockResult::Ready,
        (BlockProbe::Tail, RangeBlock::Tail(_)) => BlockResult::RetryInterrupted,
        (BlockProbe::Short, RangeBlock::Short(exit)) =>
            if exit != Some(0) && exit != Some(18) {BlockResult::RetryInterrupted}
            else if n==0 {BlockResult::RetryShort}
            else {BlockResult::Ready},
        _ => BlockResult::Reject,
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_verify)]
impl RangeProgress {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires cursor<end,
        ensures valid_range_progress(&out),out==(RangeProgress {cursor,end,attempts:0,
            retry_short:false,available:0,delivered:0,failed:false}),
    ))]
    fn new(cursor: u64, end: u64) -> Self {
        Self { cursor, end, attempts: 0, retry_short: false, available: 0, delivered: 0, failed: false }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires valid_range_progress(old(self)), ensures
        valid_range_progress(final(self)),
        if old(self).attempts==4 {out is Exhausted && *final(self)==*old(self)}
        else if retry_delay_seconds(old(self).attempts)*1_000_000_000>=remaining {
            out is Deadline && *final(self)==*old(self)
        } else {
            out==RangeRetry::Wait(retry_delay_seconds(old(self).attempts))
                && *final(self)==(RangeProgress {attempts:(old(self).attempts+1) as u8,..*old(self)})
        },
    ))]
    fn retry(&mut self, remaining: u128) -> RangeRetry {
        let seconds = retry_seconds(self.attempts);
        if seconds == 0 {
            RangeRetry::Exhausted
        } else if u128::from(seconds) * 1_000_000_000 >= remaining {
            RangeRetry::Deadline
        } else {
            self.attempts += 1;
            RangeRetry::Wait(seconds)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
        valid_range_progress(old(self)),ensures valid_range_progress(final(self)),
        out==old(self).retry_short,*final(self)==(RangeProgress {retry_short:false,..*old(self)}),
    ))]
    fn take_short(&mut self) -> bool {
        let short = self.retry_short;
        self.retry_short = false;
        short
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.cursor<self.end,
        ensures out==block_limit(self),0<out<=RANGE_BLOCK,
    ))]
    fn block_length(&self) -> usize {
        (self.end - self.cursor).min(RANGE_BLOCK as u64) as usize
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires self.cursor<self.end,ensures out==block_probe(self,n)))]
    fn probe(&self, n: usize) -> BlockProbe {
        let limit = self.block_length();
        if n > limit {
            BlockProbe::Reject
        } else if n as u64 == self.end - self.cursor {
            BlockProbe::Tail
        } else if n < limit {
            BlockProbe::Short
        } else {
            BlockProbe::Prefix
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
        valid_range_progress(old(self)), old(self).cursor<old(self).end,
        old(self).delivered==old(self).available, !old(self).retry_short,
        ensures valid_range_progress(final(self)),out==block_result(old(self),n,observed),
        if out is Ready {
            *final(self)==(RangeProgress {cursor:(old(self).cursor+n) as u64,
                available:n,delivered:0,retry_short:observed is Short,..*old(self)})
        } else {*final(self)==*old(self)},
    ))]
    fn observe_block(&mut self, n: usize, observed: RangeBlock) -> BlockResult {
        match (self.probe(n), &observed) {
            (BlockProbe::Prefix, RangeBlock::Prefix) | (BlockProbe::Tail, RangeBlock::Tail(Some(0))) => {}
            (BlockProbe::Tail, RangeBlock::Tail(_)) => return BlockResult::RetryInterrupted,
            (BlockProbe::Short, RangeBlock::Short(exit)) => {
                if !legacy_short_exit(*exit) {
                    return BlockResult::RetryInterrupted;
                }
                if n == 0 {
                    return BlockResult::RetryShort;
                }
            }
            _ => return BlockResult::Reject,
        }
        let Some(cursor) = legacy_advance(self.cursor, self.end, n as u64) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(false); }
            return BlockResult::Reject;
        };
        self.cursor = cursor;
        self.available = n;
        self.delivered = 0;
        self.retry_short = matches!(observed, RangeBlock::Short(_));
        BlockResult::Ready
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>requires valid_range_progress(old(self)),ensures
        valid_range_progress(final(self)),
        if old(self).failed {out is Failed && *final(self)==*old(self)}
        else if wanted==0 || (old(self).delivered==old(self).available && old(self).cursor==old(self).end) {
            out is Eof && *final(self)==*old(self)
        } else if old(self).delivered==old(self).available {out is Fill && *final(self)==*old(self)}
        else {
            let start=old(self).delivered;
            let n=if wanted<old(self).available-start {wanted} else {(old(self).available-start) as usize};
            out==RangeRead::Copy(start,(start+n) as usize)
                && *final(self)==(RangeProgress {delivered:(start+n) as usize,..*old(self)})
        },
    ))]
    fn read(&mut self, wanted: usize) -> RangeRead {
        if self.failed {
            return RangeRead::Failed;
        }
        if wanted == 0 {
            return RangeRead::Eof;
        }
        if self.delivered == self.available {
            return if self.cursor == self.end { RangeRead::Eof } else { RangeRead::Fill };
        }
        let start = self.delivered;
        self.delivered += wanted.min(self.available - start);
        RangeRead::Copy(start, self.delivered)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ensures *final(self)==(RangeProgress {failed:true,..*old(self)})))]
    fn fail(&mut self) {
        self.failed = true;
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==(if expired {RangeSource::Deadline} else if active {RangeSource::Read} else {RangeSource::Open}),
))]
fn range_source(expired: bool, active: bool) -> RangeSource {
    if expired { RangeSource::Deadline } else if active { RangeSource::Read } else { RangeSource::Open }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(bytes!=0)))]
fn tail_exceeds_range(bytes: usize) -> bool {
    bytes != 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires used<=size, ensures
    out is Some <==> count<=size-used,
    out matches Some(next) ==> next==used+count && next<=size,
))]
fn record_range_bytes(used: usize, size: usize, count: usize) -> Option<usize> {
    if count > size - used { None } else { Some(used + count) }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures *final(child)==None,out==*old(child)))]
fn release_range_child<C>(child: &mut Option<C>) -> Option<C> {
    let mut owned = None;
    std::mem::swap(child, &mut owned);
    owned
}

// Public -> API -> signed, with at most one fresh redirect per attempt.
// Only a truncated body advances the cursor on the way to the next attempt.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires 0<asset.size<=LIMIT,
    ensures (*final(io),received(out))==transferred::<R,C>(*old(io),asset,0,start(None),Seq::empty()),
        out is Ok ==> out->Ok_0@.len()==asset.size,
))]
fn transfer_body<R: WireResponse, C: Downloader<R>>(
    asset: &Asset,
    io: &mut C,
) -> Result<Vec<u8>, R::Fault> {
    let mut data = Vec::new();
    let mut hop = first_hop(None);
    let mut attempt = 0u8;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant data@.len()<asset.size<=LIMIT,attempt<=4,
            transferred::<R,C>(*old(io),asset,0,start(None),Seq::empty())==
            transferred::<R,C>(*io,asset,attempt,address(&hop),data@),
        decreases 4-attempt,rank(address(&hop)),
    ))]
    loop {
        match fetch_hop::<R, C>(io, asset, hop, &mut data)? {
            Progress::Done => return Ok(data),
            Progress::Again(next) => hop = next,
            Progress::Retry(signed, failure) => {
                let seconds = retry_seconds(attempt);
                if seconds == 0 {
                    return Err(match failure {
                        Failure::Interrupted => R::failure(INTERRUPTED),
                        Failure::Truncated => R::failure(SHORT_BODY),
                        Failure::Http(status) => C::http_error(status),
                    });
                }
                if seconds as u128 * 1_000_000_000 >= io.remaining() {
                    return Err(R::failure(RETRY_BUDGET));
                }
                io.wait_retry(asset.id, data.len() as u64, seconds);
                attempt += 1;
                hop = first_hop(signed);
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match identity(repo,tag,row){
        Err(e)=>*final(io)==*old(io) && out==Err(e),
        Ok(a)=>(*final(io),received(out))==transferred::<R,C>(*old(io),&a,0,start(None),Seq::empty()) &&
            (out is Ok ==> out->Ok_0@.len()==a.size),
    },
))]
fn download_asset<R: WireResponse, I: AssetFields<Fault = R::Fault>, C: Downloader<R>>(
    repo: &str,
    tag: &str,
    row: &I,
    io: &mut C,
) -> Result<Vec<u8>, R::Fault> {
    let asset = Asset::new(repo, tag, row)?;
    transfer_body::<R, C>(&asset, io)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Running:Sized{
    type Status;
    type Fault;
    // The host clock is monotonic and a completed 1 ms sleep consumes
    // at least one tick of a live window. OS wait and join must return.
    spec fn ticks(self)->nat;
    spec fn expired(self)->(Self,bool);
    spec fn ready(self)->(Self,bool);
    spec fn poll(self)->(Self,Result<Option<Self::Status>,Self::Fault>);
    spec fn stopped(self)->(Self,Result<(),Self::Fault>);
    spec fn deadline(self)->(Self,bool);
    spec fn slept(self)->Self;
    spec fn joined(self)->(Self,Result<Vec<u8>,Self::Fault>);
    spec fn timeout()->Self::Fault;

    fn past_limit(&mut self)->(b:bool) ensures (*final(self),b)==old(self).expired(),
        !b ==> final(self).ticks()>0,final(self).ticks()<=old(self).ticks();
    fn reader_ready(&mut self)->(b:bool) ensures (*final(self),b)==old(self).ready(),final(self).ticks()<=old(self).ticks();
    fn try_wait(&mut self)->(r:Result<Option<Self::Status>,Self::Fault>)
        ensures (*final(self),r)==old(self).poll(),final(self).ticks()<=old(self).ticks();
    fn stop(&mut self)->(r:Result<(),Self::Fault>) ensures (*final(self),r)==old(self).stopped();
    fn exhausted(&mut self)->(b:bool) ensures (*final(self),b)==old(self).deadline();
    fn pause(&mut self) ensures *final(self)==old(self).slept(),final(self).ticks()<=old(self).ticks(),old(self).ticks()>0 ==> final(self).ticks()<old(self).ticks();
    fn join(&mut self)->(r:Result<Vec<u8>,Self::Fault>) ensures (*final(self),r)==old(self).joined();
    fn deadline_error()->(e:Self::Fault) ensures e==Self::timeout();
}

type Output<P>=Result<(Vec<u8>,Option<<P as Running>::Status>),<P as Running>::Fault>;
spec fn collected<P:Running>(p:P,first:Result<Option<P::Status>,P::Fault>)->(P,Output<P>){
    let (done,bytes)=p.joined();
    (done,match first{
        Err(e)=>Err(e),
        Ok(status)=>match bytes{Err(e)=>Err(e),Ok(wire)=>Ok((wire,status))},
    })
}
spec fn trip<P:Running>(p:P,bad_input:bool)->(P,Output<P>)
    decreases p.ticks()
{
    let (observed,limit)=p.expired();
    if limit || bad_input{
        let (killed,waited)=observed.stopped();
        let (timed,deadline)=killed.deadline();
        collected(timed,if deadline{Err(P::timeout())}else{match waited{Err(e)=>Err(e),Ok(())=>Ok(None)}})
    }else{
        let (checked,ready)=observed.ready();
        let (polled,status)=if ready{checked.poll()}else{(checked,Ok(None))};
        match status{
            Err(e)=>collected(polled.stopped().0,Err(e)),
            Ok(Some(code))=>collected(polled,Ok(Some(code))),
            Ok(None)=>{
                let next=polled.slept();
                if next.ticks()<p.ticks(){trip(next,bad_input)}else{collected(next,Err(P::timeout()))}
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Running: Sized {
    type Status;
    type Fault;
    fn past_limit(&mut self) -> bool;
    fn reader_ready(&mut self) -> bool;
    fn try_wait(&mut self) -> Result<Option<Self::Status>, Self::Fault>;
    fn stop(&mut self) -> Result<(), Self::Fault>;
    fn exhausted(&mut self) -> bool;
    fn pause(&mut self);
    fn join(&mut self) -> Result<Vec<u8>, Self::Fault>;
    fn deadline_error() -> Self::Fault;
}

// Always collect the reader before propagating a deadline or child-status
// error. A secondary cleanup error cannot replace an earlier transport error.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(p),out)==collected(*old(p),status),
    *final(p)==old(p).joined().0,
    status is Err ==> out==Err(status->Err_0),
))]
fn collect<P: Running>(
    p: &mut P,
    status: Result<Option<P::Status>, P::Fault>,
) -> Result<(Vec<u8>, Option<P::Status>), P::Fault> {
    let bytes = p.join();
    let code = status?;
    Ok((bytes?, code))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(p),out)==trip(*old(p),bad_input),
))]
fn supervise<P: Running>(
    p: &mut P,
    bad_input: bool,
) -> Result<(Vec<u8>, Option<P::Status>), P::Fault> {
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant trip(*old(p),bad_input)==trip(*p,bad_input),
        decreases p.ticks(),
    ))]
    loop {
        if p.past_limit() || bad_input {
            let waited = p.stop();
            let status = if p.exhausted() {
                Err(P::deadline_error())
            } else {
                match waited {
                    Ok(()) => Ok(None),
                    Err(e) => Err(e),
                }
            };
            return collect(p, status);
        }
        if p.reader_ready() {
            match p.try_wait() {
                Err(e) => {
                    let _ = p.stop();
                    return collect(p, Err(e));
                }
                Ok(Some(code)) => return collect(p, Ok(Some(code))),
                Ok(None) => {}
            }
        }
        p.pause();
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Exchange:Sized{
    type Job:Running;
    type Response;
    spec fn launch(self,req:Get,window:u64,cap:u64)->Result<(Self::Job,bool),<Self::Job as Running>::Fault>;
    spec fn finished(req:Get,wire:Vec<u8>,status:Option<<Self::Job as Running>::Status>)->Result<Option<Self::Response>,<Self::Job as Running>::Fault>;
    fn open(self,req:&Request,window:u64,cap:u64)->(out:Result<(Self::Job,bool),<Self::Job as Running>::Fault>)
        requires req.cursor<req.size<=LIMIT,window==120,cap==req.size-req.cursor+131073,
        ensures out==self.launch(sent(req),window,cap);
    fn finish(req:&Request,wire:Vec<u8>,status:Option<<Self::Job as Running>::Status>)->(out:Result<Option<Self::Response>,<Self::Job as Running>::Fault>)
        requires req.cursor<req.size<=LIMIT,
        ensures out==Self::finished(sent(req),wire,status);
}
spec fn response_for<X:Exchange>(x:X,q:Get)->Result<Option<X::Response>,<X::Job as Running>::Fault>{
    match x.launch(q,120,(q.3-q.2+131073) as u64){
        Err(e)=>Err(e),
        Ok((p,rejected))=>match trip(p,rejected).1{
            Err(e)=>Err(e),
            Ok((wire,status))=>X::finished(q,wire,status),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Exchange: Sized {
    type Job: Running;
    type Response;
    fn open(
        self,
        req: &Request<'_>,
        window: u64,
        cap: u64,
    ) -> Result<(Self::Job, bool), <Self::Job as Running>::Fault>;
    fn finish(
        req: &Request<'_>,
        wire: Vec<u8>,
        status: Option<<Self::Job as Running>::Status>,
    ) -> Result<Option<Self::Response>, <Self::Job as Running>::Fault>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires req.cursor<req.size<=LIMIT,
    ensures out==response_for(x,sent(req)),
))]
fn exchange<X: Exchange>(
    x: X,
    req: &Request<'_>,
) -> Result<Option<X::Response>, <X::Job as Running>::Fault> {
    let cap = wire_limit(req.size - req.cursor) + 1;
    let (mut running, bad_input) = x.open(req, 120, cap)?;
    let (wire, status) = supervise(&mut running, bad_input)?;
    X::finish(req, wire, status)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{
        Asset, AssetFields, BAD_LENGTH, BlockProbe, BlockResult, Client, DEADLINE, Downloader, Exchange,
        Fragment, INTERRUPTED, INVALID_ADDRESS, INVALID_ID, NO_LOCATION, OVERSIZE,
        Origin, Parser, RETRY_BUDGET, RangeBlock, RangeHop, RangeProgress, RangeRead, RangeRetry,
        RangeSource, Request, Running, SHORT_BODY, WireResponse, decode_wire, download_asset,
        exchange, finish_response, first_hop, legacy_end, options, range_address, range_hop,
        range_source, record_range_bytes, refresh_range_hop, release_range_child, request,
        segment, tail_exceeds_range, transfer_millis, wait_millis, range_receive,
    };
    #[cfg(test)]
    use super::{LIMIT, append, headers_only, signed_address};
    use crate::catalog_rate::runtime::retry_delay;
    use crate::catalog_transport::runtime::{Response, parse};
    use serde_json::Value;
    use std::{
        error::Error,
        io::{self, BufRead, BufReader, Read, Write},
        os::{fd::OwnedFd, unix::{net::UnixStream, process::CommandExt}},
        path::Path,
        process::{Child, Command, Stdio},
        thread,
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    impl AssetFields for Value {
        type Fault = Box<dyn Error>;
        // verus-boundary b36650e29645349d9fb63bec6a6077186386bf19e831c580431dc475c6b3bb11 Observe the named unsigned integer via serde_json.
        fn number(&self, key: &str) -> Option<u64> {
            self[key].as_u64()
        }
        // verus-boundary f27663f4f481b2c773ca4a1aa4b1e0ca06188a62a171269866eb5cb29f97b2bb Borrow the JSON asset name via serde_json.
        fn name(&self) -> Option<&str> {
            self["name"].as_str()
        }
        // verus-boundary cb01894165fcd2ce7749ad204083bfe19e40c2050277209cd98180ca9fee1643 Split the native repository string at its first slash.
        fn repository(repo: &str) -> Option<(&str, &str)> {
            repo.split_once('/')
        }
        // verus-boundary dd0697d32e1809f58d70d052adb43107da4d386a9c03ab6ad9e683aeda1e6a4b Format the GitHub public URL from the verified repository, tag and name.
        fn public(repo: &str, tag: &str, name: &str) -> String {
            format!("https://github.com/{repo}/releases/download/{tag}/{name}")
        }
        // verus-boundary 61ebf051e99635f86d86bd5599d370c9d11db6c7cad27d6dc45552ba8651670f Format the GitHub asset API URL with the verified repository and ID.
        fn api(repo: &str, id: u64) -> String {
            format!("https://api.github.com/repos/{repo}/releases/assets/{id}")
        }
        // verus-boundary 398a3d548fe0284af2cbb40240d3d3a3d23e96ad5bad4fd51adc427aeeb9861b Convert the selected diagnostic to the transport error type.
        fn failure(reason: &'static str) -> Self::Fault {
            reason.into()
        }
    }

    // verus-boundary c355808d54179fa6ddce4a5ea11a6bf228a72d6b9fd27a1b239d741136b92ae7 Observe the native URL and timeout, then marshal verified pipe, headers and range into Command.
    fn command(root: &Path, token: &str, req: &Request<'_>, timeout: Duration) -> Result<Command> {
        request_command(root, token, req, timeout, None)
    }

    // verus-boundary 3fe775f44a4a527c439b96d070409cee827e57d2dddba92da75e170af8a43d94 Bind checked request options to curl and format the explicit closed HTTP interval when supplied.
    fn request_command(
        root: &Path,
        token: &str,
        req: &Request<'_>,
        timeout: Duration,
        explicit: Option<(u64, u64)>,
    ) -> Result<Command> {
        let opts = options(
            req,
            token,
            timeout.as_millis(),
            req.url.starts_with("https://api.github.com/repos/"),
            req.url.contains(token),
            Stdio::piped(),
            Stdio::null(),
        )?;
        let millis = transfer_millis(timeout.as_millis(), explicit.is_some());
        let mut curl = Command::new("curl");
        curl.current_dir(root)
            .process_group(0)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .stdin(opts.input)
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .args([
                "-q",
                "--silent",
                "--globoff",
                "--proto",
                "=https",
                "--max-redirs",
                "0",
                "--suppress-connect-headers",
                "--include",
                "--max-time",
            ])
            .arg(format!("{}.{:03}", millis / 1000, millis % 1000))
            .args(explicit.map(|_| "--no-buffer"))
            .args([
                "--request",
                "GET",
                "--header",
                "User-Agent: trureturing-generation",
            ])
            .args(opts.headers)
            .args(explicit.or(opts.range).into_iter().flat_map(|(start, end)| {
                ["--header".to_owned(), format!("Range: bytes={start}-{end}")]
            }))
            .args(["--url", req.url]);
        Ok(curl)
    }

    impl Parser for Response {
        // verus-boundary ef35906d713d57504ed75cea454325d8d045a96c2bcc4b755f798182df5792d2 Observe the next inclusive LF-delimited slice from the native byte iterator.
        fn read_line(wire: &[u8], offset: usize) -> &[u8] {
            wire[offset..]
                .split_inclusive(|b| *b == b'\n')
                .next()
                .expect("nonempty wire suffix")
        }
        // verus-boundary b1c9eaa5049f25899bb590247a96e0bce8181f6a444fe93edcd7ccaf57c26030 Borrow the first two space-separated fields after native trailing ASCII trim.
        fn fields(line: &[u8]) -> Option<(usize, &[u8])> {
            let mut fields = line.trim_ascii_end().split(|b| *b == b' ');
            fields.next().zip(fields.next()).map(|(v, c)| (v.len(), c))
        }
        // verus-boundary a806e152f02d4cb992aa7101337144dd06505b725ba9ffd17a9e8f0610936480 Forward bytes to the original catalog transport parser, including its framing errors.
        fn parse(wire: Vec<u8>) -> Result<Self> {
            parse(wire)
        }
        // verus-boundary 85bd39354e30f6790e70cc48c13199814599d6c194a8bc7bb86cadca40433d5b Store the CDN status and clear the native response body without changing headers.
        fn mark_expired(mut self) -> Self {
            self.status = 618;
            self.body.clear();
            self
        }
    }

    // verus-boundary a6f0895df9824454a2e33c96c51250ee08d0661673f9ef8c12b9ad095dfe040b Forward the native origin observation and wire bytes to the verified decoder.
    fn parse_asset(wire: Vec<u8>, origin: Origin) -> Result<Response> {
        decode_wire(wire, origin == Origin::Signed)
    }

    struct Curl<'a> {
        root: &'a Path,
        token: &'a str,
        deadline: Instant,
    }
    struct Process {
        child: std::process::Child,
        reader: Option<thread::JoinHandle<std::io::Result<Vec<u8>>>>,
        until: Instant,
        deadline: Instant,
    }

    impl Exchange for Curl<'_> {
        type Job = Process;
        type Response = Response;
        // verus-boundary d18d88bd07f97ae52d9afca890380f644e9df3c0c5b78a3def4a96a44af0fe6a Bind the monotonic clock, checked command, credential pipe and bounded stdout reader to the native child.
        fn open(self, req: &Request<'_>, window: u64, cap: u64) -> Result<(Process, bool)> {
            let until = self
                .deadline
                .min(Instant::now() + Duration::from_secs(window));
            let mut curl = command(
                self.root,
                self.token,
                req,
                until.saturating_duration_since(Instant::now()),
            )?;
            let mut child = curl
                .spawn()
                .map_err(|_| "cannot start GitHub asset transport")?;
            let stdout = child.stdout.take().expect("piped curl output");
            let input = child.stdin.take();
            let authorization =
                input.map(|mut pipe| writeln!(pipe, "Authorization: Bearer {}", self.token));
            let reader = thread::spawn(move || {
                let mut wire = Vec::new();
                stdout.take(cap).read_to_end(&mut wire).map(|_| wire)
            });
            Ok((
                Process {
                    child,
                    reader: Some(reader),
                    until,
                    deadline: self.deadline,
                },
                matches!(authorization, Some(Err(_))),
            ))
        }
        // verus-boundary dd18b5194eee118f668122ef96004e081c271df03fe30e9b66ce7ab63bc22820 Pass the collected bytes and process status to the catalog transport adapter.
        fn finish(
            req: &Request<'_>,
            wire: Vec<u8>,
            status: Option<std::process::ExitStatus>,
        ) -> Result<Option<Response>> {
            finish_curl(req, wire, status)
        }
    }

    impl Running for Process {
        type Status = std::process::ExitStatus;
        type Fault = Box<dyn Error>;
        // verus-boundary 07cbe5b2bc926b313e2465f5e302486615051f2cac219b36490c801be15748eb Observe the local transport timeout using the OS monotonic clock.
        fn past_limit(&mut self) -> bool {
            Instant::now() >= self.until
        }
        // verus-boundary 31672e3454eb7dd72ae298352b622f91fae7566c6944366e3891e526a08e4418 Observe completion of the live stdout thread.
        fn reader_ready(&mut self) -> bool {
            self.reader.as_ref().expect("active reader").is_finished()
        }
        // verus-boundary 85e5312a6ce64057c1379276ac5e1162da7f7174ff87d76adb7cdca0c7c10f88 Observe child exit or the native status-read error.
        fn try_wait(&mut self) -> Result<Option<Self::Status>> {
            Ok(self.child.try_wait()?)
        }
        // verus-boundary 5a03d9d2269d48e317fb6122bfe09372319744d13ff0087ae229b58176e792e2 Signal the process group and child, then wait and return the native wait result.
        fn stop(&mut self) -> Result<()> {
            stop_child(&mut self.child)?;
            Ok(())
        }
        // verus-boundary 64dad7638dfd16b88e850a8936566d59f0b971c588af742ba902ec13aee2dd58 Read the OS monotonic clock against the overall operation deadline.
        fn exhausted(&mut self) -> bool {
            Instant::now() >= self.deadline
        }
        // verus-boundary c832f35b8b8881f55e6957912abdc3370a29107e2cfed94f126f6949ae47dbbe Sleep for one millisecond between checks of the native process handles.
        fn pause(&mut self) {
            thread::sleep(Duration::from_millis(1))
        }
        // verus-boundary aa882339aa9245e9ff90bb7f28a716c943323b0f0f2cd08263c79d1449c7e193 Consume the reader handle, returning its bytes, I/O error or thread failure.
        fn join(&mut self) -> Result<Vec<u8>> {
            Ok(self
                .reader
                .take()
                .expect("active reader")
                .join()
                .map_err(|_| INTERRUPTED)??)
        }
        // verus-boundary 30ec946c68827d97f5028db9c9c19849b1e6631b6fc66b9e44680bb3ad6b06b3 Convert the original deadline diagnostic into a native error.
        fn deadline_error() -> Self::Fault {
            DEADLINE.into()
        }
    }

    impl WireResponse for Response {
        // verus-boundary cffcd3fed5be6fa700c8239c5c9f811fa9f380dcf45b70422044504f5f769dda Clear the native byte vector, retaining transport status and headers.
        fn clear_body(mut self) -> Self {
            self.body.clear();
            self
        }
        // verus-boundary 4df2f064fef27d702d50c50c04b4722418fb95e2982e74e5bd5aec6bed6af9f3 Observe the native response byte count without consuming it.
        fn body_length(&self) -> usize {
            self.body.len()
        }
    }

    // verus-boundary daf50c7ab3dc8515a021bcf57d359063342e876292b5bc81465f638576206368 Pass parser output, native exit code and wire length to the verified response decision.
    fn finish_curl(
        req: &Request<'_>,
        wire: Vec<u8>,
        status: Option<std::process::ExitStatus>,
    ) -> Result<Option<Response>> {
        finish_response(
            req.origin == Origin::Public,
            req.origin == Origin::Signed,
            req.size - req.cursor,
            wire.len() as u64,
            parse_asset(wire, req.origin),
            status.and_then(|s| s.code()),
            status.is_some_and(|s| s.success()),
        )
    }

    struct Transport<F, S> {
        deadline: Instant,
        fetch: F,
        sleep: S,
    }
    impl<F, S> Client<Response> for Transport<F, S>
    where
        F: FnMut(&Request<'_>) -> Result<Option<Response>>,
        S: FnMut(Duration),
    {
        // verus-boundary 92bca2ea11cd7549c2e790f5dc79387d166a9bb502ac0ed00def34bf120e1a94 Read the monotonic deadline remainder as integer nanoseconds.
        fn remaining(&mut self) -> u128 {
            self.deadline
                .saturating_duration_since(Instant::now())
                .as_nanos()
        }
        // verus-boundary fa9380e2969784711e5f323815dcfc90a396e6c1831b121b29618526c0abe11d Forward this request to the original exchange or Rust test transport.
        fn get(&mut self, req: &Request<'_>) -> Result<Option<Response>> {
            (self.fetch)(req)
        }
        // verus-boundary 260d16d22669aaf972bda0ad8dc6ae4bd2dddb1e8e1f9d04754c700bdbbd889f Pass the verified response prefix to the existing catalog rate parser.
        fn delay(&mut self, r: &Response, len: usize, attempt: u8) -> Result<Option<u64>> {
            retry_delay(
                r.status,
                &r.headers,
                &String::from_utf8_lossy(&r.body[..len]),
                attempt,
            )
        }
        // verus-boundary 8fe98e2807f92513d6be238b3126c3644ccfb56f73c6f750f3e3574356ed9eec Emit the rate-limit notice and sleep through the injected clock.
        fn wait_rate(&mut self, seconds: u64) {
            eprintln!("GitHub rate limit: waiting {seconds}s before retrying GET");
            (self.sleep)(Duration::from_secs(seconds));
        }
        // verus-boundary 841a7216e8ddada56e32d94f3e5c8c21e8790489eb97094ab89d087540b77752 Format the original budget error with the observed wait.
        fn rate_error(seconds: u64) -> Box<dyn Error> {
            format!("GitHub rate limit requires {seconds}s beyond the remaining Release budget").into()
        }
    }

    impl<F, S> Downloader<Response> for Transport<F, S>
    where
        F: FnMut(&Request<'_>) -> Result<Option<Response>>,
        S: FnMut(Duration),
    {
        // verus-boundary d17d2744c52695f95e9d13e43cb55e6f6ff33318d243cd8f228e11080203301e Report the expired location and format a nonempty cache-busting query with a native UUID.
        fn refresh(&mut self, id: u64, status: u16) -> String {
            eprintln!("Refreshing Release asset {id} redirect after HTTP {status}");
            format!("?retry={}", uuid::Uuid::new_v4().simple())
        }
        // verus-boundary 6564db083164cac8edb18082e207248bb3c1088b74bb1fd99b36b0f60efeca66 Report the verified resume offset and invoke the supplied sleep with the selected seconds.
        fn wait_retry(&mut self, id: u64, cursor: u64, seconds: u8) {
            eprintln!("Retrying Release asset {id} at byte {cursor} in {seconds}s");
            (self.sleep)(Duration::from_secs(u64::from(seconds)));
        }
        // verus-boundary f47bea2ac02240d92df57d2995bbf3a2f67288ed925b47f98c8992e15527914b Format the existing HTTP failure with the observed status.
        fn http_error(status: u16) -> Box<dyn Error> {
            format!("HTTP {status}: Release asset request failed").into()
        }
    }

    impl Fragment for Response {
        type Fault = Box<dyn Error>;
        // verus-boundary 0570bfe355ab7df93f771b204d3e690d82108f450a5cb7343ebec14f75bc4cae Expose the transport status parsed by the catalog reader.
        fn status(&self) -> u16 {
            self.status
        }
        // verus-boundary a74e72afe180a36091f863ba7d23ec0a76ed9a70e9f52f829da85e5ffabe5154 Borrow a native BTreeMap header by its normalized key.
        fn header<'a>(&'a self, name: &str) -> Option<&'a str> {
            self.headers.get(name).map(String::as_str)
        }
        // verus-boundary e1d9d97466cd3e22a56b4f3c47c1af99f84e2e6a2a913ead2e371b815b27c684 Move the native response body without copying.
        fn body(self) -> Vec<u8> {
            self.body
        }
        // verus-boundary 63baef5245eb643a7c3bb8200038e2a0255dc4be5ea99832b379906071701d24 Format the HTTP byte range with the supplied start, inclusive end and total.
        fn range(cursor: u64, end: u64, size: u64) -> String {
            format!("bytes {cursor}-{end}/{size}")
        }
        // verus-boundary 76af92995ff7e5cd59ba556e06fde7df0fe85eb8edea350b52460a1c7ec40435 Use the standard unsigned decimal parser on the screened Content-Length string.
        fn parse_length(s: &str) -> Option<u64> {
            s.parse::<u64>().ok()
        }
        // verus-boundary 2582cbdc69a5cd459b6a3056e67b275687918f5a719fb7abe5ddd826b27816a4 Format the existing range diagnostic with the observed status.
        fn mismatch(status: u16) -> Self::Fault {
            format!("Release asset range mismatch (HTTP {status})").into()
        }
        // verus-boundary 398a3d548fe0284af2cbb40240d3d3a3d23e96ad5bad4fd51adc427aeeb9861b Convert the supplied static diagnostic into the transport error type.
        fn failure(reason: &'static str) -> Self::Fault {
            reason.into()
        }
    }

    #[cfg(test)]
    fn transfer(
        asset: &Asset,
        deadline: Instant,
        fetch: impl FnMut(&Request<'_>) -> Result<Option<Response>>,
        sleep: impl FnMut(Duration),
    ) -> Result<Vec<u8>> {
        super::transfer_body::<Response, _>(
            asset,
            &mut Transport {
                deadline,
                fetch,
                sleep,
            },
        )
    }

    // verus-boundary 7be90c0015ad6fd43601ecee724cc2e8fd258c8e6eb9df311f7c33c4db324233 Bind the native monotonic clock, sleep and exchange to the verified download entry.
    pub(crate) fn download(
        root: &Path,
        repo: &str,
        token: &str,
        deadline: Instant,
        tag: &str,
        asset: &Value,
    ) -> Result<Vec<u8>> {
        let mut io = Transport {
            deadline,
            fetch: |req: &Request<'_>| exchange(Curl { root, token, deadline }, req),
            sleep: thread::sleep,
        };
        download_asset::<Response, _, _>(repo, tag, asset, &mut io)
    }

    trait RangeBody: Read {
        fn finish(&mut self) -> io::Result<Option<i32>>;
    }

    // verus-boundary 1710efbc42e1f163eaf6f76083d6751627f1f61b090cf820735b0ea8f21954a0 Cancel a live private child process group and reap its leader.
    fn stop_child(child: &mut Child) -> io::Result<()> {
        use rustix::process::{Pid, Signal, kill_process_group};
        let _ = kill_process_group(Pid::from_child(child), Signal::KILL);
        let _ = child.kill();
        child.wait()?;
        Ok(())
    }

    trait RangeChild {
        fn wait_for_exit(&mut self) -> io::Result<Option<i32>>;
        fn cancel_and_reap(&mut self) -> io::Result<()>;
    }

    impl RangeChild for Child {
        // verus-boundary 696250eb7d554de67eaf451145deafaa26b8ca81406576408ab133f411e1e9f4 Observe the exact exit code from the native child wait.
        fn wait_for_exit(&mut self) -> io::Result<Option<i32>> {
            self.wait().map(|status| status.code())
        }

        // verus-boundary 39d2da64e9fb3510f114844f00d8d347b002211bf3cf2d0e34076cac69b9fc11 Stop and reap the still-owned native child process.
        fn cancel_and_reap(&mut self) -> io::Result<()> {
            stop_child(self)
        }
    }

    struct RangeGuard<C: RangeChild>(Option<C>);

    impl<C: RangeChild> RangeGuard<C> {
        // verus-boundary 2a0604d88c0738a86c67a3d0445271f16f689539881b458225ebf8059be453f1 Wait for the same child after stdout EOF and relinquish it only after a successful wait.
        fn finish(&mut self) -> io::Result<Option<i32>> {
            let status = self.0.as_mut().expect("active range child").wait_for_exit()?;
            release_range_child(&mut self.0);
            Ok(status)
        }
    }

    impl<C: RangeChild> Drop for RangeGuard<C> {
        // verus-boundary 57362e7dfb4a4443780c278f046a70bc1fc342c5e720282025bf15608f8289c8 Cancel and reap exactly the child still owned when abandoning the range.
        fn drop(&mut self) {
            if let Some(mut child) = release_range_child(&mut self.0) {
                let _ = child.cancel_and_reap();
            }
        }
    }

    struct RangeOutput<S> {
        stream: S,
        expired: bool,
    }

    impl<S: Read> Read for RangeOutput<S> {
        // verus-boundary 3922e7c541621e4b2711269111d88c35f844dedbb3d1a93c1a7efac15993515a Observe the native socket's receive result and its platform-dependent timeout error kind.
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            let result = self.stream.read(buffer);
            let timeout = matches!(result.as_ref().err().map(io::Error::kind),
                Some(io::ErrorKind::WouldBlock | io::ErrorKind::TimedOut));
            range_receive(result, timeout, &mut self.expired)
        }
    }

    struct RangeProcess<S, C: RangeChild> {
        child: RangeGuard<C>,
        output: BufReader<RangeOutput<S>>,
    }

    impl<S: Read, C: RangeChild> Read for RangeProcess<S, C> {
        // verus-boundary 6cd372f86bdb63b5bbd3898fc98eafefe91f64b0c986885d969ce85131cb34d1 Read the buffered unmodified curl output into the caller's bounded block.
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            self.output.read(buffer)
        }
    }

    impl<S: Read, C: RangeChild> RangeBody for RangeProcess<S, C> {
        // verus-boundary 0a1d52858e70991f66e519203b1cbf6b5585fc8b54ad40d0076208044f2dca38 Wait only after real EOF. On timeout the still-owned process is stopped by RangeGuard on drop.
        fn finish(&mut self) -> io::Result<Option<i32>> {
            if self.output.get_ref().expired { Ok(None) } else { self.child.finish() }
        }
    }

    const HEAD_LIMIT: usize = 128 * 1024;

    // verus-boundary 5ae5ea2fbe4a2abcf9e321b8759f3ebd486345198d90ea4c49ce1c797e01bb3d Consume complete HTTP header blocks from the buffered pipe, retaining any following body bytes in the same reader.
    fn response_head(input: &mut impl BufRead, origin: Origin) -> Result<Option<Response>> {
        let mut bytes = Vec::new();
        let mut first = 0;
        let mut interim = false;
        loop {
            let start = bytes.len();
            let cap = HEAD_LIMIT - start;
            if cap == 0 {
                return Err("Release asset response headers exceeded limit".into());
            }
            (&mut *input).take(cap as u64).read_until(b'\n', &mut bytes)?;
            let line = &bytes[start..];
            if line.last() != Some(&b'\n') {
                return if bytes.len() == HEAD_LIMIT {
                    Err("Release asset response headers exceeded limit".into())
                } else {
                    Ok(None)
                };
            }
            if start == first {
                interim = Response::fields(line).is_some_and(|(_, code)| {
                    code.len() == 3 && code[0] == b'1' && code != b"101" && super::decimal_header(code)
                });
            }
            if line == b"\n" || line == b"\r\n" {
                if !interim {
                    return Ok(parse_asset(bytes, origin).ok());
                }
                first = bytes.len();
            }
        }
    }

    // verus-boundary 6e5b9e310f783fc51921f31d4481a9964ec95b220e1e3ce3ede00c3c86de0f75 Bind the remaining deadline and per-receive timeout to curl and a local socket pair, then read its HTTP head and bounded error prefix.
    fn fetch_range(
        root: &Path,
        token: &str,
        req: &Request<'_>,
        end: u64,
        deadline: Instant,
    ) -> Result<Option<(Response, Option<RangeProcess<UnixStream, Child>>)>> {
        let remaining = deadline.saturating_duration_since(Instant::now());
        let mut command = request_command(
            root,
            token,
            req,
            remaining,
            Some((req.cursor, end - 1)),
        )?;
        let (stream, writer) = UnixStream::pair()?;
        stream.set_read_timeout(Some(Duration::from_millis(wait_millis(remaining.as_millis()))))?;
        command.stdout(OwnedFd::from(writer));
        let mut child = command.spawn().map_err(|_| "cannot start GitHub asset transport")?;
        // Command retains the writer after spawn. Close that copy before any read.
        drop(command);
        let input = child.stdin.take();
        let mut process = RangeProcess {
            child: RangeGuard(Some(child)),
            output: BufReader::new(RangeOutput { stream, expired: false }),
        };
        if let Some(mut pipe) = input {
            if writeln!(pipe, "Authorization: Bearer {token}").is_err() {
                return Ok(None);
            }
        }
        let Some(mut reply) = response_head(&mut process.output, req.origin)? else {
            return Ok(None);
        };
        if (200..300).contains(&reply.status) {
            return Ok(Some((reply, Some(process))));
        }
        if req.origin == Origin::Api && reply.status >= 400 {
            (&mut process).take(8192).read_to_end(&mut reply.body)?;
            if process.output.get_ref().expired {
                return Ok(None);
            }
        }
        Ok(Some((reply, None)))
    }

    // verus-boundary f7d18883957d6b47ceb40b666fea4b0718632124ca2f03612106ba1ef623bf4d Format the status and the bounded error prefix returned by the authenticated transport.
    fn range_http_error(status: u16, reply: &Response) -> Box<dyn Error> {
        format!("HTTP {status}: {}", String::from_utf8_lossy(&reply.body)).into()
    }

    // verus-boundary 55ce4bc7bcbcc9f4dc5c1f08949cc617384673dcc3d3aaab2bdaaff202687f1d Format the checked header diagnostic and include the observed status and Content-Range in a range mismatch.
    fn range_header_error(reason: &str, reply: &Response) -> Box<dyn Error> {
        if reason == BAD_LENGTH {
            return reason.into();
        }
        let range = reply.header("content-range").map_or_else(
            || "None".to_owned(),
            |value| format!("'{}'", value.escape_debug()),
        );
        format!("{reason} (HTTP {}, Content-Range {range})", reply.status).into()
    }

    // Only a successful, checked RangeHop can populate this assignment-local map.
    #[derive(Default, Clone)]
    pub(crate) struct Redirects(
        std::rc::Rc<std::cell::RefCell<std::collections::BTreeMap<u64, String>>>,
    );

    struct RangeReader<B, F, S> {
        asset: Asset,
        progress: RangeProgress,
        deadline: Instant,
        body: Option<B>,
        redirects: Redirects,
        block: Vec<u8>,
        fetch: F,
        sleep: S,
    }

    impl<B, F, S> RangeReader<B, F, S>
    where
        B: RangeBody,
        F: FnMut(&Request<'_>, u64, Instant) -> Result<Option<(Response, Option<B>)>>,
        S: FnMut(Duration),
    {
        // verus-boundary e0e3e17271fe50f5ccafdb41a54c62aea6614d1d89732cd85679710a1739f858 Pair the verified initial range state with the native deadline, fetch and sleep and open the first body.
        fn open(redirects: Redirects, asset: Asset, cursor: u64, end: u64, deadline: Instant, fetch: F, sleep: S) -> Result<Self> {
            let mut reader = Self {
                asset,
                progress: RangeProgress::new(cursor, end),
                deadline,
                body: None,
                redirects,
                block: Vec::new(),
                fetch,
                sleep,
            };
            reader.open_body()?;
            Ok(reader)
        }

        // verus-boundary e4dac5c51ba1681dc8cc7f09191c3b2e42402c7aa5eb3f779babfbcb1ed0d12e Read the available monotonic time, and report or wait exactly as selected by the verified retry transition.
        fn retry(&mut self, failure: Box<dyn Error>) -> Result<()> {
            let remaining = self.deadline.saturating_duration_since(Instant::now()).as_nanos();
            match self.progress.retry(remaining) {
                RangeRetry::Exhausted => Err(failure),
                RangeRetry::Deadline => Err(RETRY_BUDGET.into()),
                RangeRetry::Wait(seconds) => {
                    eprintln!("Retrying Release asset {} at byte {} in {seconds}s", self.asset.id, self.progress.cursor);
                    (self.sleep)(Duration::from_secs(u64::from(seconds)));
                    Ok(())
                }
            }
        }

        // verus-boundary fa692150f1faa53f7948e5457fc5e3ce498607c4f1839bed777fcb12fdfa6ee3 Make the selected GitHub request and bind range_hop decisions to the native response, signed URL, body handle and time budget.
        fn open_body(&mut self) -> Result<()> {
            let mut hop = first_hop(self.redirects.0.borrow_mut().remove(&self.asset.id));
            loop {
                let (url, no_cache) = range_address(&self.asset, &hop)?;
                let req = Request {
                    origin: hop.origin,
                    url: &url,
                    cursor: self.progress.cursor,
                    size: self.asset.size,
                    no_cache,
                };
                let mut body = None;
                let mut transport = Transport {
                    deadline: self.deadline,
                    fetch: |req: &Request<'_>| match (self.fetch)(req, self.progress.end, self.deadline)? {
                        Some((reply, stream)) => {
                            body = stream;
                            Ok(Some(reply))
                        }
                        None => Ok(None),
                    },
                    sleep: &mut self.sleep,
                };
                let reply = request(&req, &mut transport)?;
                match range_hop(hop, reply.as_ref(), req.cursor, self.progress.end, self.asset.size) {
                    RangeHop::Body(signed) => {
                        self.redirects.0.borrow_mut().extend(signed.map(|url| (self.asset.id, url)));
                        self.body = Some(body.ok_or(INTERRUPTED)?);
                        return Ok(());
                    }
                    RangeHop::Again(next) => hop = next,
                    RangeHop::Refresh(status) => {
                        hop = refresh_range_hop(transport.refresh(self.asset.id, status));
                    }
                    RangeHop::Retry(signed, status) => {
                        let failure = match status {
                            None => INTERRUPTED.into(),
                            Some(status) => range_http_error(status, reply.as_ref().expect("HTTP reply")),
                        };
                        self.retry(failure)?;
                        hop = first_hop(signed);
                    }
                    RangeHop::BadHeader(reason) => {
                        let response = reply.as_ref().expect("HTTP reply");
                        return Err(range_header_error(reason, response));
                    }
                    RangeHop::BadLocation => return Err(NO_LOCATION.into()),
                    RangeHop::Reject(status) => return Err(range_http_error(status, reply.as_ref().expect("HTTP reply"))),
                }
            }
        }

        // verus-boundary 8345449ac2e8bb96bd9c3543da75b4408568c8088372def08bff7bf494b5b659 Read an owned response block and, when selected by the verified block probe, observe its extra byte and process exit before committing the range state.
        fn fill_block(&mut self) -> Result<()> {
            if self.progress.take_short() {
                self.retry(SHORT_BODY.into())?;
            }
            loop {
                match range_source(Instant::now() >= self.deadline, self.body.is_some()) {
                    RangeSource::Deadline => return Err(DEADLINE.into()),
                    RangeSource::Open => self.open_body()?,
                    RangeSource::Read => {}
                }
                let maximum = self.progress.block_length();
                self.block.resize(maximum, 0);
                let stream = self.body.as_mut().expect("opened range body");
                let mut n = 0;
                while n < maximum {
                    let count = stream.read(&mut self.block[n..])?;
                    if count == 0 {
                        break;
                    }
                    n = record_range_bytes(n, maximum, count).ok_or(OVERSIZE)?;
                }
                let observed = match self.progress.probe(n) {
                    BlockProbe::Prefix => RangeBlock::Prefix,
                    BlockProbe::Tail => {
                        if tail_exceeds_range(stream.read(&mut [0])?) {
                            RangeBlock::TailExtra
                        } else {
                            let exit = stream.finish()?;
                            self.body = None;
                            RangeBlock::Tail(exit)
                        }
                    }
                    BlockProbe::Short => {
                        let exit = stream.finish()?;
                        self.body = None;
                        RangeBlock::Short(exit)
                    }
                    BlockProbe::Reject => return Err(OVERSIZE.into()),
                };
                match self.progress.observe_block(n, observed) {
                    BlockResult::Ready => {
                        self.block.truncate(n);
                        return Ok(());
                    }
                    BlockResult::RetryShort => self.retry(SHORT_BODY.into())?,
                    BlockResult::RetryInterrupted => self.retry(INTERRUPTED.into())?,
                    BlockResult::Reject => return Err(OVERSIZE.into()),
                }
            }
        }

        // verus-boundary ff5fc3a55488847333f427cd5bf5e53c29eab3661f3ba4619214dfb3c03bf8a8 Translate the verified read transition into a native fill or copy from the accepted block.
        fn read_range(&mut self, buffer: &mut [u8]) -> Result<usize> {
            loop {
                match self.progress.read(buffer.len()) {
                    RangeRead::Failed => return Err("Release asset range reader already failed".into()),
                    RangeRead::Eof => return Ok(0),
                    RangeRead::Fill => self.fill_block()?,
                    RangeRead::Copy(start, end) => {
                        buffer[..end - start].copy_from_slice(&self.block[start..end]);
                        return Ok(end - start);
                    }
                }
            }
        }
    }

    impl<B, F, S> Read for RangeReader<B, F, S>
    where
        B: RangeBody,
        F: FnMut(&Request<'_>, u64, Instant) -> Result<Option<(Response, Option<B>)>>,
        S: FnMut(Duration),
    {
        // verus-boundary 6feb9f1c289ce3a7529140df0fd2c85d1b892138d02333bf697c680a199ef621 On a terminal read error drop the native pipe and record the verified error state.
        fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
            self.read_range(buffer).map_err(|error| {
                self.body = None;
                self.progress.fail();
                io::Error::other(error.to_string())
            })
        }
    }

    // verus-boundary 37c44d42af25e58d0fd0eff4d1de8dec0bf536fc8dfd1af37a3e81ee1db359e4 Retrieve the official GitHub credential under the range operation's deadline, keeping stdout private.
    fn range_token(root: &Path, deadline: Instant) -> Result<String> {
        let mut gh = crate::module_promotion::runtime::gh();
        gh.current_dir(root).args(["auth", "token", "--hostname", "github.com"]);
        let out = crate::operation_budget::output_until(&mut gh, deadline)?;
        if !out.status.success() {
            return Err("GitHub authentication failed".into());
        }
        Ok(std::str::from_utf8(&out.stdout)?.trim().to_owned())
    }

    // verus-boundary 39c1ab264bf5ba76217f7cfdc44ee54235beb3ce8cc52b0e85fece116efa83fd Observe the checkout and credentials and bind the bounded range reader to its caller's release deadline.
    pub(crate) fn open_range(
        tag: &str,
        id: u64,
        digest: &str,
        volume_size: u64,
        offset: u64,
        length: u64,
        deadline: Instant,
        redirects: Redirects,
    ) -> Result<Box<dyn Read>> {
        if id == 0 || volume_size == 0 || !segment(digest) {
            return Err(INVALID_ID.into());
        }
        let end = legacy_end(volume_size, offset, length).ok_or("invalid Release asset range")?;
        let repo = crate::publication_policy::REPO;
        if !segment(tag) || !Value::repository(repo).is_some_and(|(owner, name)| segment(owner) && segment(name)) {
            return Err(INVALID_ADDRESS.into());
        }
        let root = std::env::current_dir()?;
        let mut token = std::env::var("GH_TOKEN").ok().filter(|v| !v.is_empty())
            .or_else(|| std::env::var("GITHUB_TOKEN").ok().filter(|v| !v.is_empty()));
        let reader = RangeReader::open(
            redirects,
            Asset { id, size: volume_size, public: Value::public(repo, tag, digest), api: Value::api(repo, id) },
            offset,
            end,
            deadline,
            move |req: &Request<'_>, end, deadline| {
                if req.origin == Origin::Api && token.is_none() {
                    token = Some(range_token(&root, deadline)?);
                }
                fetch_range(&root, token.as_deref().unwrap_or_default(), req, end, deadline)
            },
            thread::sleep,
        )?;
        Ok(Box::new(reader))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        const VOLUME_BYTES: u64 = 61_611_872;
        const PARENT_START: u64 = 9_917_180;
        const PARENT_BYTES: u64 = 9_114;
        const PARENT_END: u64 = PARENT_START + PARENT_BYTES;

        struct RangeMock {
            bytes: io::Cursor<Vec<u8>>,
            exit: i32,
            drops: std::rc::Rc<std::cell::Cell<usize>>,
        }

        impl Read for RangeMock {
            fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
                self.bytes.read(buffer)
            }
        }

        impl RangeBody for RangeMock {
            fn finish(&mut self) -> io::Result<Option<i32>> {
                Ok(Some(self.exit))
            }
        }

        impl Drop for RangeMock {
            fn drop(&mut self) {
                self.drops.set(self.drops.get() + 1);
            }
        }

        fn range_fixture() -> Asset {
            let digest = "1e31b714e487316838a6f4c6e8b52f1731f34f61e3062456bc2ffa70df0e0bd1";
            let id = 788_533_097;
            Asset {
                id,
                size: VOLUME_BYTES,
                public: Value::public("owner/repo", "lean-cache-objects-v1-1", digest),
                api: Value::api("owner/repo", id),
            }
        }

        #[test]
        fn legacy_range_reuses_only_checked_redirects_for_the_same_asset() -> Result<()> {
            let session = Redirects::default();
            let drops = std::rc::Rc::new(std::cell::Cell::new(0));
            let mut observed = Vec::new();
            for (offset, other, fresh) in [(0, false, false), (4, false, false),
                                           (6, true, false), (8, false, true)] {
                let mut asset = range_fixture();
                if other { asset.id += 1; }
                let redirects = if fresh { Redirects::default() } else { session.clone() };
                let mut stream = RangeReader::open(
                    redirects, asset, offset, offset+1, Instant::now() + Duration::from_secs(15),
                    |req: &Request<'_>, end, _| {
                        observed.push((offset, req.origin));
                        let url = if other { "https://a.githubusercontent.com/two" }
                                  else { "https://a.githubusercontent.com/one" };
                        if req.origin == Origin::Public {
                            return Ok(Some((reply(302, &[("location", url)], &[]), None)));
                        }
                        assert_eq!(req.origin, Origin::Signed);
                        assert_eq!(req.url, url);
                        Ok(Some((range_reply(offset, end, req.size, true),
                            Some(RangeMock { bytes: io::Cursor::new(vec![7]), exit: 0, drops: drops.clone() }))))
                    },
                    |_| panic!("unexpected wait"),
                )?;
                let mut bytes = Vec::new();
                stream.read_to_end(&mut bytes)?;
                assert_eq!(bytes, [7]);
            }
            assert_eq!(observed, [
                (0, Origin::Public), (0, Origin::Signed), (4, Origin::Signed),
                (6, Origin::Public), (6, Origin::Signed), (8, Origin::Public), (8, Origin::Signed),
            ]);
            assert_eq!(drops.get(), 4);
            Ok(())
        }

        fn range_reply(start: u64, end: u64, total: u64, declared: bool) -> Response {
            let range = format!("bytes {start}-{}/{total}", end - 1);
            let length = (end - start).to_string();
            let mut headers = vec![("content-range", range.as_str())];
            if declared {
                headers.push(("content-length", length.as_str()));
            }
            reply(206, &headers, &[])
        }

        #[test]
        fn legacy_range_first_206_and_short_read_resume_at_delivered_offset() -> Result<()> {
            let drops = std::rc::Rc::new(std::cell::Cell::new(0));
            let split = 4096;
            let mut calls = Vec::new();
            let mut waits = Vec::new();
            let mut reader = RangeReader::open(
                    Redirects::default(),
                range_fixture(), PARENT_START, PARENT_END, Instant::now() + Duration::from_secs(15),
                |req: &Request<'_>, end, _| {
                    calls.push((req.origin, req.cursor, end));
                    let (bytes, exit) = if req.cursor == PARENT_START {
                        (vec![b'p'; split], 18)
                    } else {
                        (vec![b's'; PARENT_BYTES as usize - split], 0)
                    };
                    Ok(Some((
                        range_reply(req.cursor, end, req.size, true),
                        Some(RangeMock { bytes: io::Cursor::new(bytes), exit, drops: drops.clone() }),
                    )))
                },
                |duration| waits.push(duration.as_secs()),
            )?;
            let mut payload = Vec::new();
            reader.read_to_end(&mut payload)?;
            assert_eq!(reader.read(&mut [0])?, 0);
            drop(reader);
            assert_eq!(payload[..split], vec![b'p'; split]);
            assert_eq!(payload[split..], vec![b's'; PARENT_BYTES as usize - split]);
            assert_eq!(waits, [1]);
            assert_eq!(calls, [
                (Origin::Public, PARENT_START, PARENT_END),
                (Origin::Public, PARENT_START + split as u64, PARENT_END),
            ]);
            assert_eq!(drops.get(), 2);
            Ok(())
        }

        #[test]
        fn legacy_range_zero_offset_rejects_200_and_checks_range_before_length() {
            for (status, range, expected) in [
                (200, "bytes 0-1/61611872", "Release asset range mismatch (HTTP 200, Content-Range 'bytes 0-1/61611872')"),
                (206, "bytes 1-1/61611872", "Release asset range mismatch (HTTP 206, Content-Range 'bytes 1-1/61611872')"),
                (206, "bytes 0-1/61611871", "Release asset range mismatch (HTTP 206, Content-Range 'bytes 0-1/61611871')"),
                (206, "bytes 0-1/61611872", BAD_LENGTH),
            ] {
                let drops = std::rc::Rc::new(std::cell::Cell::new(0));
                let mut calls = 0;
                let error = RangeReader::open(
                    Redirects::default(),
                    range_fixture(), 0, 2, Instant::now() + Duration::from_secs(15),
                    |_: &Request<'_>, _, _| {
                        calls += 1;
                        Ok(Some((
                            reply(status, &[("content-range", range), ("content-length", "9")], &[]),
                            Some(RangeMock { bytes: io::Cursor::new(vec![0; 9]), exit: 0, drops: drops.clone() }),
                        )))
                    },
                    |_| panic!("malformed range must not retry"),
                ).err().expect("invalid range must fail before returning a reader");
                assert_eq!(error.to_string(), expected);
                assert_eq!(calls, 1);
                assert_eq!(drops.get(), 1);
            }
            assert_eq!(legacy_end(u64::MAX, u64::MAX - 1, 2), None);
        }

        #[test]
        fn legacy_range_rejects_extra_bytes_before_delivering_the_terminal_block() -> Result<()> {
            let drops = std::rc::Rc::new(std::cell::Cell::new(0));
            let mut reader = RangeReader::open(
                    Redirects::default(),
                range_fixture(), 0, 2, Instant::now() + Duration::from_secs(15),
                |req: &Request<'_>, end, _| Ok(Some((
                    range_reply(req.cursor, end, req.size, false),
                    Some(RangeMock { bytes: io::Cursor::new(b"abc".to_vec()), exit: 0, drops: drops.clone() }),
                ))),
                |_| panic!("overlong range must not retry"),
            )?;
            let mut result = [0; 1];
            assert_eq!(reader.read(&mut result).unwrap_err().to_string(), OVERSIZE);
            assert_eq!(result, [0]);
            assert_eq!(drops.get(), 1);
            Ok(())
        }

        #[test]
        fn legacy_range_refreshes_once_and_keeps_api_credentials_off_the_cdn() -> Result<()> {
            let drops = std::rc::Rc::new(std::cell::Cell::new(0));
            let mut calls = Vec::new();
            let mut reader = RangeReader::open(
                    Redirects::default(),
                range_fixture(), 0, 2, Instant::now() + Duration::from_secs(15),
                |req: &Request<'_>, end, _| {
                    let curl = request_command(Path::new("."), "mock-credential", req,
                        Duration::from_secs(15), Some((req.cursor, end - 1)))?;
                    let args: Vec<_> = curl.get_args().map(|v| v.to_string_lossy().into_owned()).collect();
                    assert_eq!(args.iter().filter(|v| v.starts_with("Range:")).count(), 1);
                    assert!(args.iter().any(|arg| arg == "Range: bytes=0-1"));
                    assert!(!args.iter().any(|arg| arg.contains("mock-credential")));
                    assert_eq!(args.iter().any(|arg| arg == "@-"), req.origin == Origin::Api);
                    assert_eq!(args.iter().any(|arg| arg == "Cache-Control: no-cache"), req.no_cache);
                    calls.push((req.origin, req.no_cache));
                    let (reply, body) = match calls.len() {
                        1 => (reply(404, &[], &[]), None),
                        2 => (reply(302, &[("location", "https://a.githubusercontent.com/old")], &[]), None),
                        3 => (reply(618, &[], &[]), None),
                        4 => (reply(302, &[("location", "https://a.githubusercontent.com/new")], &[]), None),
                        5 => (range_reply(0, end, req.size, false),
                            Some(RangeMock { bytes: io::Cursor::new(b"ab".to_vec()), exit: 0, drops: drops.clone() })),
                        _ => panic!("unexpected second refresh or retry"),
                    };
                    Ok(Some((reply, body)))
                },
                |_| panic!("redirect refresh must not use body retry"),
            )?;
            let mut bytes = Vec::new();
            reader.read_to_end(&mut bytes)?;
            drop(reader);
            assert_eq!(bytes, b"ab");
            assert_eq!(calls, [
                (Origin::Public, false), (Origin::Api, false), (Origin::Signed, false),
                (Origin::Public, true), (Origin::Signed, false),
            ]);
            assert_eq!(drops.get(), 1);
            Ok(())
        }

        #[test]
        fn legacy_range_keeps_streaming_past_one_wait() -> Result<()> {
            let asset = range_fixture();
            let request = Request {
                origin: Origin::Public,
                url: &asset.public,
                cursor: PARENT_START,
                size: asset.size,
                no_cache: false,
            };
            // 9,114 bytes at 64 B/s take 143 s, with at most 1 s between writes.
            // A single wait may time out, but this transfer is making progress.
            for (budget, maximum) in [(180_000, "180.000"), (120_000, "120.000"), (875, "0.875")] {
                let command = request_command(
                    Path::new("."), "", &request, Duration::from_millis(budget),
                    Some((PARENT_START, PARENT_END - 1)),
                )?;
                let args: Vec<_> = command.get_args().map(|s| s.to_str().unwrap()).collect();
                assert!(args.windows(2).any(|p| p == ["--max-time", maximum]), "{args:?}");
                assert!(args.contains(&"--no-buffer"));
                assert!(args.contains(&"Range: bytes=9917180-9926293"));
            }
            Ok(())
        }

        #[test]
        fn legacy_range_reads_only_headers_before_exposing_stream() -> Result<()> {
            let wire = b"HTTP/2 103\r\nLink: early\r\n\r\nHTTP/2 206\r\nContent-Range: bytes 0-1/4\r\n\r\nab";
            let mut input = BufReader::new(&wire[..]);
            let reply = response_head(&mut input, Origin::Signed)?.expect("final head");
            assert_eq!(reply.status, 206);
            assert_eq!(reply.header("content-range"), Some("bytes 0-1/4"));
            let mut body = Vec::new();
            input.read_to_end(&mut body)?;
            assert_eq!(body, b"ab");
            Ok(())
        }

        #[test]
        fn legacy_range_exhausts_one_retry_budget_and_retains_the_last_cause() -> Result<()> {
            for interrupted_body in [false, true] {
                let drops = std::rc::Rc::new(std::cell::Cell::new(0));
                let mut waits = Vec::new();
                let mut requests = 0;
                let opened = RangeReader::open(
                    Redirects::default(),
                    range_fixture(), PARENT_START, PARENT_END, Instant::now() + Duration::from_secs(60),
                    |req: &Request<'_>, end, _| {
                        requests += 1;
                        assert_eq!(req.cursor, PARENT_START);
                        if interrupted_body {
                            Ok(Some((
                                range_reply(req.cursor, end, req.size, true),
                                Some(RangeMock { bytes: io::Cursor::new(Vec::new()), exit: 18, drops: drops.clone() }),
                            )))
                        } else {
                            Ok(Some((reply(502, &[], &[]), None)))
                        }
                    },
                    |duration| waits.push(duration.as_secs()),
                );
                let error = match opened {
                    Err(error) => error.to_string(),
                    Ok(mut reader) => {
                        assert!(interrupted_body);
                        let error = reader.read(&mut [0]).unwrap_err();
                        assert_eq!(reader.read(&mut [0]).unwrap_err().to_string(), "Release asset range reader already failed");
                        error.to_string()
                    }
                };
                assert_eq!(error, if interrupted_body { SHORT_BODY } else { "HTTP 502: " });
                assert_eq!(requests, 5);
                assert_eq!(waits, [1, 2, 4, 8]);
                assert_eq!(drops.get(), if interrupted_body { 5 } else { 0 });
            }
            Ok(())
        }

        #[derive(Debug, PartialEq)]
        enum RangeChildCall {
            Wait,
            CancelAndReap,
        }

        struct RangeChildMock<'a> {
            calls: &'a std::cell::RefCell<Vec<RangeChildCall>>,
            broken_wait: bool,
        }

        impl RangeChild for RangeChildMock<'_> {
            fn wait_for_exit(&mut self) -> io::Result<Option<i32>> {
                self.calls.borrow_mut().push(RangeChildCall::Wait);
                if self.broken_wait {
                    Err(io::Error::other("wait failed"))
                } else {
                    Ok(Some(0))
                }
            }

            fn cancel_and_reap(&mut self) -> io::Result<()> {
                self.calls.borrow_mut().push(RangeChildCall::CancelAndReap);
                Ok(())
            }
        }

        #[test]
        fn legacy_range_receive_timeout_retries_from_last_complete_block() -> Result<()> {
            assert_eq!(wait_millis(875), 875);
            assert_eq!(wait_millis(180_000), 120_000);
            let calls = std::cell::RefCell::new(Vec::new());
            let mut waits = Vec::new();
            let mut cursors = Vec::new();
            let mut open_writer = None;
            let mut reader = RangeReader::open(
                Redirects::default(), range_fixture(), 0, 2,
                Instant::now() + Duration::from_secs(180),
                |req: &Request<'_>, end, _| {
                    cursors.push(req.cursor);
                    let (stream, mut writer) = UnixStream::pair()?;
                    stream.set_read_timeout(Some(Duration::from_millis(25)))?;
                    match cursors.len() {
                        1 => {
                            writer.write_all(b"a")?;
                            open_writer = Some(writer);
                        }
                        2 => writer.write_all(b"ab")?,
                        _ => panic!("unexpected additional retry"),
                    }
                    let body = RangeProcess {
                        child: RangeGuard(Some(RangeChildMock { calls: &calls, broken_wait: false })),
                        output: BufReader::new(RangeOutput { stream, expired: false }),
                    };
                    Ok(Some((range_reply(req.cursor, end, req.size, true), Some(body))))
                },
                |delay| waits.push(delay.as_secs()),
            )?;
            let mut bytes = Vec::new();
            reader.read_to_end(&mut bytes)?;
            drop(reader);
            assert_eq!(bytes, b"ab");
            assert_eq!(cursors, [0, 0]);
            assert_eq!(waits, [1]);
            assert_eq!(*calls.borrow(), [RangeChildCall::CancelAndReap, RangeChildCall::Wait]);
            struct FaultingRead(io::ErrorKind);
            impl Read for FaultingRead {
                fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                    Err(self.0.into())
                }
            }
            for kind in [io::ErrorKind::TimedOut, io::ErrorKind::WouldBlock] {
                let mut stalled = RangeOutput { stream: FaultingRead(kind), expired: false };
                assert_eq!(stalled.read(&mut [0])?, 0);
                assert!(stalled.expired);
            }
            let mut failed = RangeOutput { stream: FaultingRead(io::ErrorKind::Other), expired: false };
            assert_eq!(failed.read(&mut [0]).unwrap_err().kind(), io::ErrorKind::Other);
            assert!(!failed.expired);
            Ok(())
        }

        #[test]
        fn legacy_range_guard_reaps_an_unfinished_child_once() -> Result<()> {
            let calls = std::cell::RefCell::new(Vec::new());
            drop(RangeGuard(Some(RangeChildMock { calls: &calls, broken_wait: false })));
            assert_eq!(*calls.borrow(), [RangeChildCall::CancelAndReap]);
            calls.borrow_mut().clear();

            let mut finished = RangeGuard(Some(RangeChildMock { calls: &calls, broken_wait: false }));
            assert_eq!(finished.finish()?, Some(0));
            drop(finished);
            assert_eq!(*calls.borrow(), [RangeChildCall::Wait]);
            calls.borrow_mut().clear();

            let mut broken = RangeGuard(Some(RangeChildMock { calls: &calls, broken_wait: true }));
            assert_eq!(broken.finish().unwrap_err().to_string(), "wait failed");
            drop(broken);
            assert_eq!(*calls.borrow(), [RangeChildCall::Wait, RangeChildCall::CancelAndReap]);
            Ok(())
        }

        fn fixture() -> Asset {
            Asset::new(
                "owner/repo",
                "tag",
                &json!({"id":7,"size":4,"name":"index.json"}),
            )
            .unwrap()
        }

        fn reply(status: u16, fields: &[(&str, &str)], body: &[u8]) -> Response {
            Response {
                status,
                headers: fields
                    .iter()
                    .map(|&(k, v)| (k.to_owned(), v.to_owned()))
                    .collect(),
                body: body.to_vec(),
            }
        }

        #[derive(Clone, Copy, Debug, PartialEq)]
        enum Event {
            Setup,
            Deadline,
            Poll,
            Local,
            Auth,
            Wait,
            Wire,
            Success,
            Delayed,
        }
        struct Script<'a> {
            case: Event,
            log: &'a mut Vec<&'static str>,
            ticks: u8,
        }
        impl Running for Script<'_> {
            type Status = std::process::ExitStatus;
            type Fault = Box<dyn Error>;
            fn past_limit(&mut self) -> bool {
                self.log.push("time");
                matches!(self.case, Event::Deadline | Event::Local | Event::Wait)
            }
            fn reader_ready(&mut self) -> bool {
                self.log.push("reader");
                self.case != Event::Delayed || self.ticks >= 1
            }
            fn try_wait(&mut self) -> Result<Option<Self::Status>> {
                use std::os::unix::process::ExitStatusExt;
                self.log.push("poll");
                if self.case == Event::Poll {
                    return Err("mock wait error".into());
                }
                if self.case == Event::Delayed && self.ticks < 2 {
                    return Ok(None);
                }
                Ok(Some(std::process::ExitStatus::from_raw(0)))
            }
            fn stop(&mut self) -> Result<()> {
                self.log.push("stop and wait");
                if matches!(self.case, Event::Wait | Event::Deadline | Event::Poll) {
                    return Err("wait failed".into());
                }
                Ok(())
            }
            fn exhausted(&mut self) -> bool {
                self.log.push("budget");
                self.case == Event::Deadline
            }
            fn pause(&mut self) {
                self.log.push("sleep");
                self.ticks += 1;
                assert!(self.ticks <= 2);
            }
            fn join(&mut self) -> Result<Vec<u8>> {
                self.log.push("join");
                let mut wire = b"HTTP/2 206\r\nContent-Range: bytes 2-3/4\r\n\r\nc".to_vec();
                match self.case {
                    Event::Deadline | Event::Poll | Event::Wait | Event::Wire => {
                        return Err("reader failed".into());
                    }
                    Event::Success | Event::Delayed => wire.push(b'd'),
                    _ => {}
                }
                Ok(wire)
            }
            fn deadline_error() -> Self::Fault {
                DEADLINE.into()
            }
        }

        impl Exchange for Script<'_> {
            type Job = Self;
            type Response = Response;
            fn open(self, req: &Request<'_>, window: u64, cap: u64) -> Result<(Self, bool)> {
                self.log.push("open");
                assert_eq!(req.origin, Origin::Api);
                assert_eq!(
                    (req.url, req.cursor, req.size, req.no_cache),
                    ("mock", 2, 4, false)
                );
                assert_eq!((window, cap), (120, 131075));
                if self.case == Event::Setup {
                    return Err("cannot start GitHub asset transport".into());
                }
                let bad = self.case == Event::Auth;
                Ok((self, bad))
            }
            fn finish(
                req: &Request<'_>,
                wire: Vec<u8>,
                status: Option<std::process::ExitStatus>,
            ) -> Result<Option<Response>> {
                finish_curl(req, wire, status)
            }
        }

        #[test]
        fn transport_joins_before_delivering_the_first_error() {
            let req = Request {
                origin: Origin::Api,
                url: "mock",
                cursor: 2,
                size: 4,
                no_cache: false,
            };
            for (case, error, steps) in [
                (
                    Event::Deadline,
                    DEADLINE,
                    "open/time/stop and wait/budget/join",
                ),
                (
                    Event::Poll,
                    "mock wait error",
                    "open/time/reader/poll/stop and wait/join",
                ),
                (
                    Event::Wait,
                    "wait failed",
                    "open/time/stop and wait/budget/join",
                ),
                (Event::Wire, "reader failed", "open/time/reader/poll/join"),
                (Event::Setup, "cannot start GitHub asset transport", "open"),
            ] {
                let mut log = Vec::new();
                let err = exchange(
                    Script {
                        case,
                        log: &mut log,
                        ticks: 0,
                    },
                    &req,
                )
                .err()
                .unwrap();
                assert_eq!(err.to_string(), error);
                assert_eq!(log.join("/"), steps, "{case:?}");
            }
        }

        #[test]
        fn transport_waits_for_both_handles_and_preserves_resumable_bytes() -> Result<()> {
            let req = Request {
                origin: Origin::Api,
                url: "mock",
                cursor: 2,
                size: 4,
                no_cache: false,
            };
            for (case, complete, steps) in [
                (Event::Success, true, "open/time/reader/poll/join"),
                (
                    Event::Delayed,
                    true,
                    "open/time/reader/sleep/time/reader/poll/sleep/time/reader/poll/join",
                ),
                (Event::Local, false, "open/time/stop and wait/budget/join"),
                (Event::Auth, false, "open/time/stop and wait/budget/join"),
            ] {
                let mut log = Vec::new();
                let response = exchange(
                    Script {
                        case,
                        log: &mut log,
                        ticks: 0,
                    },
                    &req,
                )?
                .unwrap();
                assert_eq!(log.join("/"), steps, "{case:?}");
                let mut data = b"ab".to_vec();
                assert_eq!(append(&mut data, 4, response)?, complete);
                assert_eq!(
                    data,
                    if complete {
                        b"abcd".to_vec()
                    } else {
                        b"abc".to_vec()
                    }
                );
            }
            Ok(())
        }

        #[test]
        fn resumes_only_with_matching_headers_and_preserves_first_error() -> Result<()> {
            let mut data = Vec::new();
            assert!(!append(
                &mut data,
                4,
                reply(200, &[("content-length", "000000000000000004")], b"ab")
            )?);
            let range = ("content-range", "bytes 2-3/4");
            for invalid in ["", "+2", " 2", "2 ", "2a", "２", "0000000000000000002", "3"] {
                let err = append(
                    &mut data,
                    4,
                    reply(206, &[range, ("content-length", invalid)], b"cde"),
                )
                .unwrap_err();
                assert_eq!(
                    err.to_string(),
                    "Release asset Content-Length mismatch",
                    "{invalid}"
                );
                assert_eq!(data, b"ab");
            }
            let err = append(
                &mut data,
                4,
                reply(200, &[range, ("content-length", "3")], b"cde"),
            )
            .unwrap_err();
            assert_eq!(err.to_string(), "Release asset range mismatch (HTTP 200)");
            assert_eq!(data, b"ab");
            assert!(!append(
                &mut data,
                4,
                reply(206, &[range, ("content-length", "2")], b"")
            )?);
            assert_eq!(data, b"ab");
            assert!(append(&mut data, 4, reply(206, &[range], b"cd"))?);
            assert_eq!(data, b"abcd");
            Ok(())
        }

        #[test]
        fn wire_cap_and_failed_transfer_never_accept_a_complete_body() -> Result<()> {
            use std::os::unix::process::ExitStatusExt;
            let exit = |code| Some(std::process::ExitStatus::from_raw(code << 8));
            let mut req = Request {
                origin: Origin::Public,
                url: "https://github.com/o/r/releases/download/tag/index.json",
                cursor: 2,
                size: 4,
                no_cache: false,
            };
            let mut malformed = vec![b'x'; 131074];
            assert!(finish_curl(&req, malformed.clone(), exit(0))?.is_none());
            malformed.push(b'x');
            assert_eq!(
                finish_curl(&req, malformed, exit(0))
                    .err()
                    .unwrap()
                    .to_string(),
                "Release asset exceeded requested length"
            );
            let wire = b"HTTP/2 206\r\nContent-Range: bytes 2-3/4\r\n\r\ncd";
            for failure in [None, exit(18), exit(23)] {
                assert!(finish_curl(&req, wire.to_vec(), failure)?.is_none());
                let partial = finish_curl(&req, wire[..wire.len() - 1].to_vec(), failure)?.unwrap();
                let mut data = b"ab".to_vec();
                assert!(!append(&mut data, 4, partial)?);
                assert_eq!(data, b"abc");
            }
            assert_eq!(
                finish_curl(&req, wire.to_vec(), exit(0))?.unwrap().body,
                b"cd"
            );
            let mut denied = b"HTTP/2 403\r\nX: limit\r\n\r\n".to_vec();
            denied.resize(131074, b'x');
            assert!(finish_curl(&req, denied.clone(), exit(18))?.is_none());
            denied.push(b'x');
            for code in [0, 18, 23] {
                let head = finish_curl(&req, denied.clone(), exit(code))?.unwrap();
                assert_eq!(head.status, 403);
                assert_eq!(head.headers["x"], "limit");
                assert!(head.body.is_empty());
            }
            req.origin = Origin::Api;
            assert_eq!(
                finish_curl(&req, denied, exit(23))
                    .err()
                    .unwrap()
                    .to_string(),
                "Release asset exceeded requested length"
            );
            Ok(())
        }

        #[test]
        fn only_the_final_signed_status_can_be_normalized() -> Result<()> {
            use super::super::expired_code;
            let prefix = b"HTTP/1.1 100 Continue\r\nX: 618\r\n\r\nHTTP/2 103\nLink: early\n\nHTTP/3 ";
            let mut wire = prefix.to_vec();
            wire.extend_from_slice(b"618 expired\r\nX: final\r\n\r\npayload");
            assert_eq!(expired_code::<Response>(&wire), Some(prefix.len()));
            for origin in [Origin::Public, Origin::Api] {
                assert_eq!(
                    parse_asset(wire.clone(), origin).err().unwrap().to_string(),
                    "GitHub connection interrupted"
                );
            }
            let cdn = parse_asset(wire, Origin::Signed)?;
            assert_eq!(cdn.status, 618);
            assert_eq!(cdn.headers["x"], "final");
            assert!(cdn.body.is_empty());
            for code in ["101", "19", "1x3", "1000", "200", "206", "302", "500"] {
                let bytes = format!("HTTP/2 {code}\r\nX: 618\r\n\r\nHTTP/2 618\r\n\r\n").into_bytes();
                assert_eq!(expired_code::<Response>(&bytes), None, "{code}");
            }
            for raw in [
                "HTTP/2 103\nbad\n\nHTTP/2 618\n\n",
                "HTTP/2  618\n\n",
                "HTTP/2 103\n\nHTTP/2 618\nX: a\n",
                "HTTP/2 103\nX: 618\n\n",
                "HTTP/2 6180\n\n",
                "x 618\n\n",
            ] {
                assert!(
                    parse_asset(raw.as_bytes().to_vec(), Origin::Signed).is_err(),
                    "{raw:?}"
                );
            }
            let real = b"HTTP/2 418\r\n\r\nHTTP/2 618\r\n\r\n";
            let r = parse_asset(real.to_vec(), Origin::Signed)?;
            assert_eq!(r.status, 418);
            assert_eq!(r.body, b"HTTP/2 618\r\n\r\n");
            Ok(())
        }

        #[test]
        fn expired_signature_is_a_cdn_status_only() -> Result<()> {
            let wire = b"HTTP/2 103\r\n\r\nHTTP/2 618 jwt:expired\r\n\r\n";
            assert_eq!(parse_asset(wire.to_vec(), Origin::Signed)?.status, 618);
            assert!(parse_asset(wire.to_vec(), Origin::Api).is_err());
            assert!(parse_asset(b"HTTP/2 618\r\nX: a\r\n".to_vec(), Origin::Signed).is_err());
            assert!(parse_asset(b"HTTP/2 618\r\nbroken\r\n\r\n".to_vec(), Origin::Signed).is_err());
            let body = b"HTTP/2 200\r\n\r\nHTTP/2 618\r\n\r\n";
            assert_eq!(parse_asset(body.to_vec(), Origin::Signed)?.status, 200);
            Ok(())
        }

        // Model curl's partial-transfer and closed-output-pipe exits at the
        // command boundary. Use the same bounded bytes as the production reader.
        fn curl_fixture(req: &Request<'_>, mut wire: Vec<u8>) -> Result<Option<Response>> {
            use std::os::unix::process::ExitStatusExt;
            assert_ne!(req.origin, Origin::Api);
            let limit = req.size - req.cursor + 128 * 1024;
            let exit = if wire.len() as u64 > limit {
                wire.truncate((limit + 1) as usize);
                23
            } else {
                18
            };
            finish_curl(req, wire, Some(std::process::ExitStatus::from_raw(exit << 8)))
        }

        #[test]
        fn curl_short_618_refreshes_the_signed_url() -> Result<()> {
            let mut calls = 0;
            let data = transfer(
                &fixture(),
                Instant::now() + Duration::from_secs(10),
                |req| {
                    calls += 1;
                    match (calls, req.origin) {
                    (1, Origin::Public) => Ok(Some(reply(302, &[("location", "https://objects.githubusercontent.com/old")], b""))),
                    (2, Origin::Signed) => curl_fixture(req, b"HTTP/1.1 618 jwt:expired\r\nContent-Length: 100\r\nConnection: close\r\n\r\nshort".to_vec()),
                    (3, Origin::Public) => {
                        assert!(req.no_cache && req.url.contains("?retry="));
                        assert_eq!(req.cursor, 0);
                        Ok(Some(reply(200, &[], b"data")))
                    }
                    _ => panic!("unexpected request after short 618"),
                }
                },
                |_| panic!("expired signature should refresh immediately"),
            )?;
            assert_eq!(data, b"data");
            assert_eq!(calls, 3);
            Ok(())
        }

        #[test]
        fn curl_large_public_error_falls_back_to_api() -> Result<()> {
            for status in [403, 404] {
                let mut calls = 0;
                let data = transfer(
                    &fixture(),
                    Instant::now() + Duration::from_secs(10),
                    |req| {
                        calls += 1;
                        match (calls, req.origin) {
                            (1, Origin::Public) => {
                                let mut wire = format!("HTTP/1.1 {status} denied\r\nContent-Length: 524288\r\nConnection: close\r\n\r\n").into_bytes();
                                wire.resize(wire.len() + 524288, b'x');
                                curl_fixture(req, wire)
                            }
                            (2, Origin::Api) => {
                                assert_eq!(req.cursor, 0);
                                assert!(!req.no_cache);
                                Ok(Some(reply(200, &[], b"data")))
                            }
                            _ => panic!("unexpected request after large public error"),
                        }
                    },
                    |_| panic!("public error should fall back immediately"),
                )?;
                assert_eq!(data, b"data");
                assert_eq!(calls, 2);
            }
            Ok(())
        }

        #[test]
        fn large_success_and_unrelated_failures_are_not_header_only() {
            let req = Request {
                origin: Origin::Public,
                url: "https://github.com/owner/repo/releases/download/tag/index.json",
                cursor: 0,
                size: 4,
                no_cache: false,
            };
            let mut wire =
                b"HTTP/1.1 200 OK\r\nContent-Length: 524288\r\nConnection: close\r\n\r\n".to_vec();
            wire.resize(wire.len() + 524288, b'x');
            let error = curl_fixture(&req, wire).err().expect("oversized asset");
            assert!(error.to_string().contains("exceeded requested length"));
            assert!(!headers_only(true, false, 403, 28, true));
            assert!(!headers_only(false, true, 618, 28, false));
            assert!(!headers_only(false, false, 403, 23, true));
            assert!(!headers_only(false, true, 206, 18, false));
        }

        #[test]
        fn command_checks_deadline_then_api_and_preserves_exact_headers() -> Result<()> {
            let asset = fixture();
            let mut req = Request {
                origin: Origin::Api,
                url: &asset.api,
                cursor: 0,
                size: 4,
                no_cache: true,
            };
            let root = Path::new(".");
            let ms = Duration::from_millis(7);
            let error = |req: &Request<'_>, token: &str, timeout| {
                command(root, token, req, timeout)
                    .err()
                    .unwrap()
                    .to_string()
            };
            for token in ["", "x y", "ok\n", "é"] {
                assert_eq!(error(&req, token, Duration::from_micros(999)), DEADLINE);
                assert_eq!(
                    error(&req, token, ms),
                    "invalid authenticated GitHub API request"
                );
            }
            let token = "fake-fixture";
            let cmd = command(root, token, &req, ms)?;
            let args: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
            assert_eq!(
                args,
                [
                    "-q",
                    "--silent",
                    "--globoff",
                    "--proto",
                    "=https",
                    "--max-redirs",
                    "0",
                    "--suppress-connect-headers",
                    "--include",
                    "--max-time",
                    "0.007",
                    "--request",
                    "GET",
                    "--header",
                    "User-Agent: trureturing-generation",
                    "--header",
                    "Accept: application/octet-stream",
                    "--header",
                    "@-",
                    "--header",
                    "Cache-Control: no-cache",
                    "--url",
                    &asset.api
                ]
            );
            for key in ["GH_TOKEN", "GITHUB_TOKEN"] {
                assert!(cmd.get_envs().any(|(k, v)| k == key && v.is_none()));
            }
            req.url = "https://objects.githubusercontent.com/fake-fixture";
            assert_eq!(
                error(&req, token, ms),
                "invalid authenticated GitHub API request"
            );
            for origin in [Origin::Public, Origin::Signed] {
                req.origin = origin;
                assert_eq!(
                    error(&req, token, ms),
                    "credential in GitHub request arguments"
                );
                let c = command(root, "", &req, ms)?;
                let args: Vec<_> = c.get_args().map(|s| s.to_str().unwrap()).collect();
                assert!(!args.contains(&"@-"));
                assert_eq!(
                    args.contains(&"Accept: application/vnd.github+json"),
                    origin == Origin::Public
                );
                assert!(args.contains(&"Cache-Control: no-cache"));
            }
            Ok(())
        }

        #[test]
        fn authorization_is_confined_to_the_api_pipe() -> Result<()> {
            let asset = fixture();
            let token = "fixture-secret";
            for (origin, url) in [
                (Origin::Public, asset.public.as_str()),
                (Origin::Api, asset.api.as_str()),
                (Origin::Signed, "https://objects.githubusercontent.com/file"),
            ] {
                let req = Request {
                    origin,
                    url,
                    cursor: 2,
                    size: 4,
                    no_cache: false,
                };
                let cmd = command(Path::new("."), token, &req, Duration::from_secs(250))?;
                let args: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
                assert_eq!(args[0], "-q");
                assert!(args.contains(&"--include") && !args.contains(&"--location"));
                assert!(args.windows(2).any(|pair| pair == ["--url", url]));
                assert!(
                    args.windows(2)
                        .any(|pair| pair == ["--max-time", "120.000"])
                );
                assert!(args.contains(&"Range: bytes=2-3"));
                assert_eq!(args.contains(&"@-"), origin == Origin::Api);
                assert!(
                    args.iter()
                        .all(|arg| !arg.contains(token) && !arg.contains("Authorization"))
                );
                assert!(command(Path::new("."), token, &req, Duration::ZERO).is_err());
            }
            Ok(())
        }

        #[test]
        fn retries_keep_validated_prefix_and_stop_at_the_original_failure() -> Result<()> {
            let row = json!({"id":7,"size":4,"name":"index.json"});
            let url = "https://objects.githubusercontent.com/index";
            let mut calls = Vec::new();
            let mut waits = Vec::new();
            let mut io = Transport {
                deadline: Instant::now() + Duration::from_secs(30),
                fetch: |req: &Request<'_>| -> Result<Option<Response>> {
                    calls.push((req.origin, req.cursor));
                    if req.origin == Origin::Signed {
                        assert_eq!(req.url, url);
                    }
                    Ok(match calls.len() {
                        1 => Some(reply(302, &[("location", url)], b"")),
                        2 => Some(reply(200, &[], b"a")),
                        3 => None,
                        4 => Some(reply(503, &[], b"not a body")),
                        5 => Some(reply(206, &[("content-range", "bytes 1-3/4")], b"bc")),
                        6 => Some(reply(206, &[("content-range", "bytes 3-3/4")], b"d")),
                        _ => panic!("unexpected fetch"),
                    })
                },
                sleep: |d: Duration| waits.push(d.as_secs()),
            };
            assert_eq!(
                download_asset::<Response, _, _>("a/b", "..", &row, &mut io)
                    .unwrap_err()
                    .to_string(),
                "invalid GitHub Release address"
            );
            let data = download_asset::<Response, _, _>("a/b", "v1", &row, &mut io)?;
            assert_eq!(data, b"abcd");
            use Origin::{Public, Signed};
            assert_eq!(
                calls,
                [
                    (Public, 0),
                    (Signed, 0),
                    (Signed, 1),
                    (Signed, 1),
                    (Signed, 1),
                    (Signed, 3)
                ]
            );
            assert_eq!(waits, [1, 2, 4, 8]);
            for (kind, expected) in [
                (0, "GitHub connection interrupted"),
                (1, "truncated Release asset"),
                (2, "HTTP 504: Release asset request failed"),
            ] {
                let mut calls = 0;
                let mut waits = Vec::new();
                let err = transfer(
                    &fixture(),
                    Instant::now() + Duration::from_secs(30),
                    |req| {
                        calls += 1;
                        assert_eq!(req.cursor, 0);
                        Ok(match kind {
                            0 => None,
                            1 => Some(reply(200, &[], b"")),
                            _ => Some(reply(504, &[], b"")),
                        })
                    },
                    |d| waits.push(d.as_secs()),
                )
                .unwrap_err();
                assert_eq!(err.to_string(), expected);
                assert_eq!(calls, 5);
                assert_eq!(waits, [1, 2, 4, 8]);
            }
            Ok(())
        }

        #[test]
        fn one_refresh_per_attempt_then_fail_without_sleeping() {
            let url = "https://objects.githubusercontent.com/index";
            for (status, expected) in [
                (618, "HTTP 618: Release asset request failed"),
                (302, "HTTP 302: Release asset request failed"),
            ] {
                let mut calls = 0;
                let err = transfer(
                    &fixture(),
                    Instant::now() + Duration::from_secs(30),
                    |req| {
                        calls += 1;
                        assert_eq!(req.no_cache, matches!(calls, 4 | 5));
                        Ok(Some(match calls {
                            1 | 4 => reply(404, &[], b""),
                            2 | 5 => reply(302, &[("location", url)], b""),
                            3 => reply(618, &[], b""),
                            6 => reply(status, &[("location", url)], b""),
                            _ => panic!("unexpected redirect"),
                        }))
                    },
                    |_| panic!("unexpected sleep"),
                )
                .unwrap_err();
                assert_eq!(calls, 6);
                assert_eq!(err.to_string(), expected);
            }
        }

        #[test]
        fn refresh_and_resume_keep_the_range_without_forwarding_credentials() -> Result<()> {
            let first = "https://objects.githubusercontent.com/expired";
            let next = "https://release-assets.githubusercontent.com/new";
            let mut requests = Vec::new();
            let mut waits = Vec::new();
            let data = transfer(
                &fixture(),
                Instant::now() + Duration::from_secs(20),
                |req| {
                    requests.push((req.origin, req.url.to_owned(), req.cursor, req.no_cache));
                    Ok(Some(match requests.len() {
                        1 => reply(404, &[], b""),
                        2 => reply(302, &[("location", first)], b""),
                        3 => reply(200, &[("content-length", "4")], b"ab"),
                        4 => reply(618, &[], b""),
                        5 => reply(403, &[], b"rate limit"),
                        6 => reply(302, &[("location", next)], b""),
                        7 => reply(
                            206,
                            &[("content-range", "bytes 2-3/4"), ("content-length", "2")],
                            b"cd",
                        ),
                        _ => panic!("unexpected asset request"),
                    }))
                },
                |d| waits.push(d.as_secs()),
            )?;
            assert_eq!(data, b"abcd");
            assert_eq!(waits, [1]);
            use Origin::{Api, Public, Signed};
            assert_eq!(
                requests.iter().map(|r| r.0).collect::<Vec<_>>(),
                [Public, Api, Signed, Signed, Public, Api, Signed]
            );
            assert_eq!(requests[3].1, first);
            assert_eq!(requests[6].1, next);
            assert!(requests[..3].iter().all(|r| r.2 == 0));
            assert!(requests[3..].iter().all(|r| r.2 == 2));
            assert!(requests[4].3 && requests[5].3 && !requests[6].3);
            let nonce = requests[4].1.split_once("?retry=").unwrap().1;
            assert_eq!(nonce.len(), 32);
            assert!(requests[5].1.ends_with(nonce));
            Ok(())
        }

        #[test]
        fn bad_ranges_and_lengths_do_not_advance() {
            for response in [
                reply(200, &[], b"abcd"),
                reply(206, &[], b"cd"),
                reply(206, &[("content-range", "bytes 1-3/4")], b"cd"),
                reply(
                    206,
                    &[("content-range", "bytes 2-3/4"), ("content-length", "3")],
                    b"cd",
                ),
                reply(206, &[("content-range", "bytes 2-3/4")], b"cde"),
            ] {
                let mut data = b"ab".to_vec();
                assert!(append(&mut data, 4, response).is_err());
                assert_eq!(data, b"ab");
            }
            assert!(
                append(
                    &mut Vec::new(),
                    4,
                    reply(200, &[("content-range", "bytes 0-3/4")], b"abcd")
                )
                .is_err()
            );
        }

        #[test]
        fn rate_wait_preserves_attempt_limit_budget_and_body_scope() {
            struct Fake {
                origin: Origin,
                clock: Vec<u128>,
                calls: u8,
                sleeps: Vec<u64>,
                body_len: usize,
                fail_last: bool,
            }
            impl Client<Response> for Fake {
                fn remaining(&mut self) -> u128 {
                    self.clock.pop().expect("unexpected clock read")
                }
                fn get(&mut self, req: &Request<'_>) -> Result<Option<Response>> {
                    assert_eq!(
                        (req.origin, req.url, req.cursor, req.size, req.no_cache),
                        (self.origin, "same", 2, 4, true)
                    );
                    self.calls += 1;
                    Ok(Some(reply(429, &[], &vec![b'x'; self.body_len])))
                }
                fn delay(&mut self, r: &Response, len: usize, attempt: u8) -> Result<Option<u64>> {
                    assert_eq!(attempt + 1, self.calls);
                    assert_eq!(r.status, 429);
                    assert_eq!(
                        len,
                        if self.origin == Origin::Api {
                            self.body_len.min(8192)
                        } else {
                            0
                        }
                    );
                    if attempt == 7 && self.fail_last {
                        return Err("bad rate header".into());
                    }
                    Ok(Some(1))
                }
                fn wait_rate(&mut self, seconds: u64) {
                    self.sleeps.push(seconds)
                }
                fn rate_error(seconds: u64) -> Box<dyn Error> {
                    assert_eq!(seconds, 1);
                    "budget".into()
                }
            }
            let call = |f: &mut Fake| {
                let req = Request {
                    origin: f.origin,
                    url: "same",
                    cursor: 2,
                    size: 4,
                    no_cache: true,
                };
                request::<Response, _>(&req, f)
            };
            for (origin, body_len) in [
                (Origin::Public, 10),
                (Origin::Api, 5),
                (Origin::Api, 8193),
                (Origin::Signed, 8192),
            ] {
                for fail_last in [false, true] {
                    let mut f = Fake {
                        origin,
                        clock: vec![1_000_000_001; 15],
                        calls: 0,
                        sleeps: vec![],
                        body_len,
                        fail_last,
                    };
                    let result = call(&mut f);
                    if fail_last {
                        assert_eq!(result.err().unwrap().to_string(), "bad rate header");
                    } else {
                        assert_eq!(result.unwrap().unwrap().status, 429);
                    }
                    assert_eq!(f.calls, 8);
                    assert_eq!(f.sleeps, vec![1; 7]);
                    assert!(f.clock.is_empty());
                }
            }
            for (clock, calls, sleeps, message) in [
                (vec![0], 0, vec![], "Release operation deadline exhausted"),
                (vec![1_000_000_000, 2_000_000_000], 1, vec![], "budget"),
                (
                    vec![0, 1_000_000_001, 2_000_000_000],
                    1,
                    vec![1],
                    "Release operation deadline exhausted",
                ),
            ] {
                let mut f = Fake {
                    origin: Origin::Api,
                    clock,
                    calls: 0,
                    sleeps: vec![],
                    body_len: 0,
                    fail_last: false,
                };
                assert_eq!(call(&mut f).err().unwrap().to_string(), message);
                assert_eq!(f.calls, calls);
                assert_eq!(f.sleeps, sleeps);
                assert!(f.clock.is_empty());
            }
        }

        #[test]
        fn separates_rate_limits_from_transport_retries() {
            for (status, expected) in [(429, vec![1; 7]), (503, vec![1, 2, 4, 8]), (400, vec![])] {
                let mut calls = 0;
                let mut waits = Vec::new();
                let result = transfer(
                    &fixture(),
                    Instant::now() + Duration::from_secs(20),
                    |_| {
                        calls += 1;
                        Ok(Some(reply(status, &[("retry-after", "1")], b"")))
                    },
                    |d| waits.push(d.as_secs()),
                );
                assert!(result.is_err());
                assert_eq!(waits, expected);
                assert_eq!(calls, waits.len() + 1);
            }
            let error = transfer(
                &fixture(),
                Instant::now() + Duration::from_secs(10),
                |_| Ok(Some(reply(429, &[], b""))),
                |_| panic!("rate delay exceeds budget"),
            )
            .unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("beyond the remaining Release budget")
            );
        }

        #[test]
        fn redirect_authority_ends_before_query_fragment_and_path() {
            for url in [
                "HTTPS://A-4.obj.GITHUBUSERCONTENT.COM:443?sig=x/y",
                "https://x.githubusercontent.com#read",
                "HtTpS://a--b.githubusercontent.com",
                "https://X.githubusercontent.com:443/api?q=a%20b",
            ] {
                assert!(signed_address(url), "{url}");
            }
            for url in [
                "",
                "https://",
                "https://:443",
                "https://.githubusercontent.com",
                "https://.x.githubusercontent.com/",
                "https://x..githubusercontent.com",
                "https://-x.githubusercontent.com/",
                "https://x-.githubusercontent.com/",
                "https://x.-y.githubusercontent.com/",
                "https://x.y-.githubusercontent.com/",
                "https://x_y.githubusercontent.com",
                "https://x.githubusercontent.com:443:443",
                "https://x.org?host=.githubusercontent.com",
                "https://x.org#.githubusercontent.com",
                "https://x.githubusercontent.com/a b",
                "https://x.githubusercontent.com/\x7f",
                "https://x.githubusercontent.com/\\",
                "https://x.githubusercontent.com/é",
            ] {
                assert!(!signed_address(url), "{url}");
            }
        }

        #[test]
        fn asset_identity_preserves_original_urls_size_and_first_error() -> Result<()> {
            let row = json!({"id":u64::MAX,"size":134217728,"name":"p_.0-a"});
            let asset = Asset::new("owner-01/r_2", "v1.2", &row)?;
            assert_eq!(asset.id, u64::MAX);
            assert_eq!(asset.size, 134217728);
            assert_eq!(
                asset.public,
                "https://github.com/owner-01/r_2/releases/download/v1.2/p_.0-a"
            );
            assert_eq!(
                asset.api,
                "https://api.github.com/repos/owner-01/r_2/releases/assets/18446744073709551615"
            );
            for value in [json!(0), json!(-1), json!(true), json!("1"), Value::Null] {
                let mut invalid = row.clone();
                invalid["id"] = value;
                assert_eq!(
                    Asset::new("bad", "..", &invalid).err().unwrap().to_string(),
                    "invalid Release asset identity"
                );
            }
            for part in ["", ".", "..", "a/b", "a#b", "a b", "a%2fb", "中"] {
                let mut invalid = row.clone();
                invalid["name"] = json!(part);
                assert_eq!(
                    Asset::new("bad", "..", &invalid).err().unwrap().to_string(),
                    "invalid Release asset identity"
                );
                for (repo, tag) in [
                    ("a/b".into(), part),
                    (format!("{part}/r"), "v"),
                    (format!("a/{part}"), "v"),
                ] {
                    assert_eq!(
                        Asset::new(&repo, tag, &row).err().unwrap().to_string(),
                        "invalid GitHub Release address"
                    );
                }
            }
            Ok(())
        }

        #[test]
        fn only_https_cdn_hosts() {
            assert!(signed_address(
                "https://release-assets.githubusercontent.com/a?sig=abc%3D"
            ));
            assert!(signed_address(
                "https://objects.githubusercontent.com:443/file"
            ));
            for url in [
                "http://x.githubusercontent.com/a",
                "https://githubusercontent.com/a",
                "https://x.githubusercontent.com.example.org/a",
                "https://bad@x.githubusercontent.com/a",
                "https://x.githubusercontent.com:444/a",
                "https://evil.invalid\\x.githubusercontent.com/a",
                "https://evil.invalid/.githubusercontent.com/a",
                "https://x.githubusercontent.com/\r\nheader",
            ] {
                assert!(!signed_address(url), "{url}");
            }
        }

        #[test]
        fn rejects_invalid_identity_before_transport() {
            for size in [
                json!(null),
                json!(0),
                json!(-1),
                json!(true),
                json!("2"),
                json!(LIMIT + 1),
            ] {
                assert!(
                    Asset::new(
                        "a/b",
                        "tag",
                        &json!({"id":1,"size":size,"name":"index.json"})
                    )
                    .is_err()
                );
            }
            let row = json!({"id":1,"size":1,"name":"index.json"});
            assert!(Asset::new("a/b", "tag", &json!({"id":1, "name":"index.json"})).is_err());
            assert!(Asset::new("a/../b", "tag", &row).is_err());
            assert!(Asset::new("a/b", "../tag", &row).is_err());
        }
    }
}
