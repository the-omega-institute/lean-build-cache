//! Single authenticated GitHub API exchange for the Release catalog.
//! HTTP failure statuses belong to the caller's retry and publication policy.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    limit == if remaining_ms > 120000 { 120000u128 } else { remaining_ms },
    (limit == 0) == (remaining_ms == 0),
))]
fn timeout_ms(remaining_ms: u128) -> u128 {
    if remaining_ms > 120_000 {
        120_000
    } else {
        remaining_ms
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (token@.len() > 0 && forall|j: int| 0 <= j < token@.len() ==>
        33 <= (#[trigger] token@[j]) <= 126)
))]
fn bearer(token: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= token.len(),
            forall|j: int| 0 <= j < i ==> 33 <= (#[trigger] token@[j]) <= 126,
        decreases token.len() - i,
    ))]
    while i < token.len() {
        if token[i] < 33 || token[i] > 126 {
            return false;
        }
        i += 1;
    }
    !token.is_empty()
}

enum Head {
    Interim,
    Final,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(head => ensures
    (head is Interim) == (100 <= status < 200 && status != 101),
    (head is Final) == (200 <= status < 600),
    (head is Reject) == (status < 100 || status == 101 || status >= 600),
))]
fn classify(status: u16) -> Head {
    if status < 100 || status == 101 || status >= 600 {
        Head::Reject
    } else if status < 200 {
        Head::Interim
    } else {
        Head::Final
    }
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

const INTERRUPTED: &str = "GitHub connection interrupted";

#[cfg(verus_keep_ghost)]
verus! {
spec fn boundary(s:Seq<u8>,b:u8,i:int)->bool{
    0<=i<=s.len() && (i==s.len() || s[i]==b)
        && forall|k:int|0<=k<i ==> (#[trigger] s[k])!=b
}
spec fn first(s:Seq<u8>,b:u8)->int{choose|i:int|boundary(s,b,i)}
spec fn read_line(s:Seq<u8>)->Option<(Seq<u8>,Seq<u8>)>{
    let i=first(s,10);
    if i==s.len(){None}else{
        let n=if i>0 && s[i-1]==13{i-1}else{i};
        Some((s.take(n),s.skip(i+1)))
    }
}
spec fn http_version(v:Seq<u8>)->bool{
    v=="HTTP/1.0".spec_bytes() || v=="HTTP/1.1".spec_bytes() ||
    v=="HTTP/2".spec_bytes() || v=="HTTP/3".spec_bytes()
}
spec fn decimal_status(s:Seq<u8>)->Option<u16>{
    if s.len()==3 && 48<=s[0]<=57 && 48<=s[1]<=57 && 48<=s[2]<=57{
        Some(((s[0]-48)*100+(s[1]-48)*10+s[2]-48) as u16)
    }else{None}
}
spec fn status_line(s:Seq<u8>)->Option<u16>{
    let i=first(s,32);
    if i==s.len() || !http_version(s.take(i)){None}
    else{
        let suffix=s.skip(i+1);
        decimal_status(suffix.take(first(suffix,32)))
    }
}
}

// Return the first delimiter or the length, preserving empty fields.
#[cfg_attr(verus_keep_ghost,verus_spec(i=>ensures
    boundary(s@,b,i as int),i==first(s@,b),
))]
fn delimiter(s: &[u8], b: u8) -> usize {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),forall|j:int|0<=j<i ==> (#[trigger] s@[j])!=b,
        decreases s.len()-i,
    ))]
    while i < s.len() && s[i] != b {
        i += 1
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(boundary(s@,b,i as int));
        assert(exists|k:int|boundary(s@,b,k));
        let n=first(s@,b);
        assert(boundary(s@,b,n));
        if n<i {assert(s@[n]!=b);}
        if i<n {assert(s@[i as int]!=b);}
    }
    i
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out{
        None=>read_line(rest@) is None,
        Some((text,tail))=>read_line(rest@)==Some((text@,tail@)) && tail.len()<rest.len() && tail@==rest@.skip(rest.len()-tail.len()),
    },
))]
fn line(rest: &[u8]) -> Option<(&[u8], &[u8])> {
    let end = delimiter(rest, b'\n');
    if end == rest.len() {
        return None;
    }
    let n = if end > 0 && rest[end - 1] == b'\r' {
        end - 1
    } else {
        end
    };
    Some((&rest[..n], &rest[end + 1..]))
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(s@==version.spec_bytes())))]
fn same_bytes(s: &[u8], version: &str) -> bool {
    let other = version.as_bytes();
    if other.len() != s.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),s.len()==other.len(),other@==version.spec_bytes(),
            forall|j:int|0<=j<i ==> (#[trigger] s@[j])==other@[j],
        decreases s.len()-i,
    ))]
    while i < s.len() {
        if s[i] != other[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(s@,other@);}
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==status_line(s@)))]
fn status(s: &[u8]) -> Option<u16> {
    let end = delimiter(s, b' ');
    if end == s.len() {
        return None;
    }
    let version = &s[..end];
    if !same_bytes(version, "HTTP/1.0")
        && !same_bytes(version, "HTTP/1.1")
        && !same_bytes(version, "HTTP/2")
        && !same_bytes(version, "HTTP/3")
    {
        return None;
    }
    let rest = &s[end + 1..];
    let code = &rest[..delimiter(rest, b' ')];
    if code.len() != 3
        || code[0] < 48
        || code[0] > 57
        || code[1] < 48
        || code[1] > 57
        || code[2] < 48
        || code[2] > 57
    {
        return None;
    }
    Some(((code[0] - 48) as u16) * 100 + ((code[1] - 48) as u16) * 10 + ((code[2] - 48) as u16))
}

#[cfg(verus_keep_ghost)]
verus! {
type Fields=Map<Seq<char>,Seq<char>>;
trait Headers:Sized{
    spec fn entries(&self)->Fields;
    spec fn folded(bytes:Seq<u8>)->Seq<char>;
    spec fn latin1(bytes:Seq<u8>)->Seq<char>;
    fn empty()->(h:Self) ensures h.entries()==Map::empty();
    fn lower(bytes:&[u8])->(name:String)
        requires valid_name(bytes@),ensures name@==Self::folded(bytes@);
    fn contains(&self,name:&String)->(b:bool) ensures b==self.entries().contains_key(name@);
    fn store(&mut self,name:String,value:&[u8])
        requires !old(self).entries().contains_key(name@),
        ensures final(self).entries()==old(self).entries().insert(name@,Self::latin1(value@));
    fn drain(wire:Vec<u8>,prefix:usize)->(body:Vec<u8>)
        requires prefix<=wire.len(),ensures body@==wire@.skip(prefix as int);
}

spec fn valid_name(name:Seq<u8>)->bool{
    name.len()>0 && forall|j:int|0<=j<name.len() ==> 33<=(#[trigger] name[j])<=126
}
spec fn field<H:Headers>(headers:Fields,s:Seq<u8>)->Option<Fields>{
    let pos=first(s,58);
    let raw=s.take(pos);
    let key=H::folded(raw);
    if pos==s.len() || !valid_name(raw){None}
    else if headers.contains_key(key){Some(headers)}
    else{Some(headers.insert(key,H::latin1(s.skip(pos+1))))}
}

type Reply=Option<(u16,Fields,Seq<u8>)>;
spec fn scanned<H:Headers>(s:Seq<u8>,code:Option<u16>,headers:Fields)->Reply
    decreases s.len()
{
    match read_line(s){
        None=>None,
        Some((row,tail))=>{
            if tail.len()>=s.len(){None}
            else{match code{
                None=>match status_line(row){
                    None=>None,
                    Some(n)=>scanned::<H>(tail,Some(n),Map::empty()),
                },
                Some(n)=>if row.len()>0{
                    match field::<H>(headers,row){
                        None=>None,
                        Some(updated)=>scanned::<H>(tail,code,updated),
                    }
                }else if 100<=n<200 && n!=101{
                    scanned::<H>(tail,None,Map::empty())
                }else if 200<=n<600{Some((n,headers,tail))}
                else{None}
            }}
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Headers: Sized {
    fn empty() -> Self;
    fn lower(bytes: &[u8]) -> String;
    fn contains(&self, name: &String) -> bool;
    fn store(&mut self, name: String, value: &[u8]);
    fn drain(wire: Vec<u8>, prefix: usize) -> Vec<u8>;
}

// The first value wins, including when subsequent names differ in case.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    field::<H>(old(headers).entries(),s@)==if ok{Some(final(headers).entries())}else{None},
    !ok ==> final(headers).entries()==old(headers).entries(),
))]
fn add_header<H: Headers>(headers: &mut H, s: &[u8]) -> bool {
    let colon = delimiter(s, b':');
    if colon == s.len() || !bearer(&s[..colon]) {
        return false;
    }
    let name = H::lower(&s[..colon]);
    if !headers.contains(&name) {
        headers.store(name, &s[colon + 1..]);
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out{
        Err(e)=>e@==INTERRUPTED@ && scanned::<H>(wire@,None,Map::empty()) is None,
        Ok((n,h,bytes))=>200<=n<600 && scanned::<H>(wire@,None,Map::empty())==Some((n,h.entries(),bytes@)),
    },
))]
fn parse_wire<H: Headers>(wire: Vec<u8>) -> Result<(u16, H, Vec<u8>), &'static str> {
    let mut rest = wire.as_slice();
    let mut code = None;
    let mut headers = H::empty();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant rest.len()<=wire.len(),rest@==wire@.skip(wire.len()-rest.len()),
            scanned::<H>(wire@,None,Map::empty())==scanned::<H>(rest@,code,headers.entries()),
            code is None ==> headers.entries()==Map::<Seq<char>,Seq<char>>::empty(),
        decreases rest.len(),
    ))]
    loop {
        let Some((row, tail)) = line(rest) else {
            return Err(INTERRUPTED);
        };
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(tail@,wire@.skip(wire.len()-tail.len()));}
        let Some(n) = code else {
            code = status(row);
            if code.is_none() {
                return Err(INTERRUPTED);
            }
            rest = tail;
            continue;
        };
        if !row.is_empty() {
            if !add_header(&mut headers, row) {
                return Err(INTERRUPTED);
            }
            rest = tail;
            continue;
        }
        match classify(n) {
            Head::Interim => {
                rest = tail;
                code = None;
                headers = H::empty();
            }
            Head::Reject => return Err(INTERRUPTED),
            Head::Final => {
                let prefix = wire.len() - tail.len();
                return Ok((n, headers, H::drain(wire, prefix)));
            }
        }
    }
}

const TIMEOUT: &str = "Release operation deadline exhausted";
const BAD_TOKEN: &str = "invalid GitHub bearer token";
const BAD_URL: &str = "invalid authenticated GitHub API address";
const TOKEN_IN_ARGS: &str = "credential in GitHub request arguments";
const BAD_BODY: &str = "expected ASCII JSON for GitHub POST";

#[cfg(verus_keep_ghost)]
verus! {
spec fn part_byte(c:u8)->bool{
    48<=c<=57 || 65<=c<=90 || 97<=c<=122 || c==46 || c==95 || c==45
}
spec fn dot_part(s:Seq<u8>,i:int)->bool{
    (i==0 || s[i-1]==47) && s[i]==46 &&
    (i+1==s.len() || s[i+1]==47 ||
       (s[i+1]==46 && (i+2==s.len() || s[i+2]==47)))
}
spec fn valid_slug(s:Seq<u8>)->bool{
    s.len()>0 && !dot_part(s,0) && forall|i:int|0<=i<s.len() ==> part_byte(#[trigger] s[i])
}
spec fn valid_repo(s:Seq<u8>)->bool{
    let n=first(s,47);
    n<s.len() && valid_slug(s.take(n)) && valid_slug(s.skip(n+1))
}
spec fn path_byte(s:Seq<u8>,i:int)->bool{
    33<=s[i]<=126 && s[i]!=92 && s[i]!=35 && !dot_part(s,i) &&
    !(s[i]==58 && i+2<s.len() && s[i+1]==47 && s[i+2]==47)
}
spec fn valid_path(s:Seq<u8>)->bool{
    s.len()>0 && s[0]!=47 && forall|i:int|0<=i<s.len() ==> #[trigger] path_byte(s,i)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires i<s.len(),ensures ok==dot_part(s@,i as int)))]
fn dots(s: &[u8], i: usize) -> bool {
    if s[i] != b'.' || (i > 0 && s[i - 1] != b'/') {
        return false;
    }
    if i + 1 == s.len() || s[i + 1] == b'/' {
        return true;
    }
    s[i + 1] == b'.' && (i + 2 == s.len() || s[i + 2] == b'/')
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid_slug(s@)))]
fn slug(s: &[u8]) -> bool {
    if s.is_empty() || dots(s, 0) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),forall|k:int|0<=k<i ==> part_byte(#[trigger] s@[k]),
        decreases s.len()-i,
    ))]
    while i < s.len() {
        let c = s[i];
        if !((b'0' <= c && c <= b'9')
            || (b'A' <= c && c <= b'Z')
            || (b'a' <= c && c <= b'z')
            || matches!(c, b'.' | b'_' | b'-'))
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid_repo(s@)))]
fn repository(s: &[u8]) -> bool {
    let n = delimiter(s, b'/');
    n < s.len() && slug(&s[..n]) && slug(&s[n + 1..])
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid_path(s@)))]
fn path_allowed(s: &[u8]) -> bool {
    if s.is_empty() || s[0] == b'/' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),forall|k:int|0<=k<i ==> #[trigger] path_byte(s@,k),
        decreases s.len()-i,
    ))]
    while i < s.len() {
        let c = s[i];
        if c < 33
            || c > 126
            || c == b'\\'
            || c == b'#'
            || dots(s, i)
            || (c == b':' && s.len() - i >= 3 && s[i + 1] == b'/' && s[i + 2] == b'/')
        {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!path_byte(s@,i as int));}
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(path_byte(s@,i as int));}
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
trait Api:Sized{
    spec fn formatted(repo:Seq<char>,path:Seq<char>)->String;
    spec fn has(text:Seq<char>,token:Seq<char>)->bool;
    spec fn json(text:Seq<char>)->bool;
    spec fn compatible(text:Seq<char>)->bool;
    spec fn args(self,ms:u128,url:Seq<char>,method:&str,post:Option<[&str;4]>)->Self;
    fn url(repo:&str,path:&str)->(s:String) ensures s==Self::formatted(repo@,path@);
    fn includes(text:&str,token:&str)->(b:bool) ensures b==Self::has(text@,token@);
    fn json_text(s:&str)->(b:bool) ensures b==Self::json(s@);
    fn ascii(s:&str)->(b:bool) ensures b==Self::compatible(s@);
    fn setup(self,ms:u128,url:&str,method:&str,post:Option<[&str;4]>)->(c:Self)
        ensures c==self.args(ms,url@,method,post);
}
spec fn configured<A:Api>(api:A,repo:&str,path:&str,token:&str,payload:Option<&str>,timeout:u128)
    ->Result<A,&'static str>{
    let url=A::formatted(repo@,path@);
    let ms=if timeout>120000{120000u128}else{timeout};
    if ms==0{Err(TIMEOUT)}
    else if !valid_name(token.spec_bytes()){Err(BAD_TOKEN)}
    else if !valid_repo(repo.spec_bytes()) || !valid_path(path.spec_bytes()){Err(BAD_URL)}
    else if A::has(url@,token@){Err(TOKEN_IN_ARGS)}
    else{match payload{
        None=>Ok(api.args(ms,url@,"GET",None)),
        Some(body)=>if A::has(body@,token@){Err(TOKEN_IN_ARGS)}
            else if !A::compatible(body@) || !A::json(body@){Err(BAD_BODY)}
            else{Ok(api.args(ms,url@,"POST",Some(["--header","Content-Type: application/json","--data-binary",body])))},
    }}
}
}

#[cfg(not(verus_keep_ghost))]
trait Api: Sized {
    fn url(repo: &str, path: &str) -> String;
    fn includes(text: &str, token: &str) -> bool;
    fn json_text(s: &str) -> bool;
    fn ascii(s: &str) -> bool;
    fn setup(self, ms: u128, url: &str, method: &str, post: Option<[&str; 4]>) -> Self;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==configured(api,repo,path,token,payload,timeout)))]
fn configure<A: Api>(
    api: A,
    repo: &str,
    path: &str,
    token: &str,
    payload: Option<&str>,
    timeout: u128,
) -> Result<A, &'static str> {
    let ms = timeout_ms(timeout);
    if ms == 0 {
        return Err(TIMEOUT);
    }
    if !bearer(token.as_bytes()) {
        return Err(BAD_TOKEN);
    }
    if !repository(repo.as_bytes()) || !path_allowed(path.as_bytes()) {
        return Err(BAD_URL);
    }
    let url = A::url(repo, path);
    if A::includes(url.as_str(), token) {
        return Err(TOKEN_IN_ARGS);
    }
    let (method, post) = match payload {
        None => ("GET", None),
        Some(body) => {
            if A::includes(body, token) {
                return Err(TOKEN_IN_ARGS);
            }
            if !A::ascii(body) || !A::json_text(body) {
                return Err(BAD_BODY);
            }
            (
                "POST",
                Some([
                    "--header",
                    "Content-Type: application/json",
                    "--data-binary",
                    body,
                ]),
            )
        }
    };
    Ok(api.setup(ms, url.as_str(), method, post))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Session:Sized{
    type Cmd;
    type Child;
    type Pipe;
    type Reply;
    type Fault;
    spec fn started(self,cmd:Self::Cmd)->(Self,Option<(Self::Child,Option<Self::Pipe>)>);
    spec fn sent(self,input:Self::Pipe,token:Seq<char>)->(Self,bool);
    spec fn stopped(self,child:Self::Child)->Self;
    spec fn output(self,child:Self::Child)->(Self,Option<(bool,Vec<u8>)>);
    spec fn parsed(bytes:Vec<u8>)->Result<Self::Reply,Self::Fault>;
    spec fn interrupted()->Self::Fault;
    fn spawn(&mut self,cmd:Self::Cmd)->(r:Option<(Self::Child,Option<Self::Pipe>)>)
        ensures (*final(self),r)==old(self).started(cmd);
    fn write(&mut self,input:Self::Pipe,token:&str)->(ok:bool)
        ensures (*final(self),ok)==old(self).sent(input,token@);
    fn stop(&mut self,child:Self::Child)
        ensures *final(self)==old(self).stopped(child);
    fn wait(&mut self,child:Self::Child)->(r:Option<(bool,Vec<u8>)>)
        ensures (*final(self),r)==old(self).output(child);
    fn parse(bytes:Vec<u8>)->(r:Result<Self::Reply,Self::Fault>) ensures r==Self::parsed(bytes);
    fn error()->(e:Self::Fault) ensures e==Self::interrupted();
}
spec fn dispatched<S:Session>(io:S,cmd:Result<S::Cmd,S::Fault>,token:Seq<char>)->(S,Result<S::Reply,S::Fault>){
    let interrupted=Err(S::interrupted());
    match cmd{
        Err(e)=>(io,Err(e)),
        Ok(c)=>{
            let (opened,r)=io.started(c);
            match r{
                None=>(opened,interrupted),
                Some((child,input))=>{
                    let (sent,ok)=match input{None=>(opened,false),Some(pipe)=>opened.sent(pipe,token)};
                    if !ok{(sent.stopped(child),interrupted)}
                    else{
                        let (ended,output)=sent.output(child);
                        (ended,match output{
                            Some((true,wire))=>S::parsed(wire),
                            _=>interrupted,
                        })
                    }
                }
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Session: Sized {
    type Cmd;
    type Child;
    type Pipe;
    type Reply;
    type Fault;
    fn spawn(&mut self, cmd: Self::Cmd) -> Option<(Self::Child, Option<Self::Pipe>)>;
    fn write(&mut self, input: Self::Pipe, token: &str) -> bool;
    fn stop(&mut self, child: Self::Child);
    fn wait(&mut self, child: Self::Child) -> Option<(bool, Vec<u8>)>;
    fn parse(bytes: Vec<u8>) -> Result<Self::Reply, Self::Fault>;
    fn error() -> Self::Fault;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==dispatched(*old(io),cmd,token@)))]
fn dispatch<S: Session>(
    io: &mut S,
    cmd: Result<S::Cmd, S::Fault>,
    token: &str,
) -> Result<S::Reply, S::Fault> {
    let Some((child, pipe)) = io.spawn(cmd?) else {
        return Err(S::error());
    };
    let authorized = match pipe {
        Some(input) => io.write(input, token),
        None => false,
    };
    if !authorized {
        io.stop(child);
        return Err(S::error());
    }
    let Some((true, bytes)) = io.wait(child) else {
        return Err(S::error());
    };
    S::parse(bytes)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use std::{
        collections::BTreeMap,
        error::Error,
        io::Write,
        path::Path,
        process::{Command, Stdio},
        time::Duration,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    pub struct Response {
        pub status: u16,
        pub headers: BTreeMap<String, String>,
        pub body: Vec<u8>,
    }

    impl Api for Command {
        // verus-boundary 1ae59c4cab281a319b839502831a8c3eaddd9ed68b57a25f8b4fcc636efee47e Use the original GitHub API URL template for the screened owner, repository and path.
        fn url(repo: &str, path: &str) -> String {
            format!("https://api.github.com/repos/{repo}/{path}")
        }
        // verus-boundary 9d736e21f4ecb1613be013faff792bba3fd3297fb2a6d1e55206d23ecaaa35ed Use native substring search for the supplied credential.
        fn includes(text: &str, token: &str) -> bool {
            text.contains(token)
        }
        // verus-boundary d9382ae0b142caae56bfb4593c087ad9752f6c543e8036856e0a0688deca662f Run the serde_json decoder on the supplied POST body.
        fn json_text(s: &str) -> bool {
            serde_json::from_str::<serde_json::Value>(s).is_ok()
        }
        // verus-boundary 3272897dcd42ff50ec00d31bc51fb6c727e0c9ec026b34a5f04ce63cf1d28f35 Observe native ASCII validity of the supplied text.
        fn ascii(s: &str) -> bool {
            s.is_ascii()
        }
        // verus-boundary 250cb44b9dae30ef6ae412a9ebb2ba9043321a952760f0d3be05935ed690131c Marshal the verified timeout, method, optional POST arguments and URL into curl with fixed pipes and environment.
        fn setup(mut self, ms: u128, url: &str, method: &str, post: Option<[&str; 4]>) -> Self {
            self.env_remove("GH_TOKEN")
                .env_remove("GITHUB_TOKEN")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                // -q must be first to suppress the default curl configuration.
                .args([
                    "-q",
                    "--silent",
                    "--globoff",
                    "--proto",
                    "=https",
                    "--max-redirs",
                    "0",
                ])
                .args(["--suppress-connect-headers", "--include", "--max-time"])
                .arg(format!("{}.{:03}", ms / 1000, ms % 1000))
                .args(["--request", method])
                .args(["--header", "@-"])
                .args(["--header", "Accept: application/vnd.github+json"])
                .args(["--header", "User-Agent: trureturing-generation"])
                .args(post.into_iter().flatten())
                .args(["--url", url]);
            self
        }
    }
    // verus-boundary a43045ff2843f7ff7b998a17942ff473e745c675582e55fa1910bd581c390695 Bind the working directory and native timeout to the verified command builder.
    fn command(
        root: &Path,
        repo: &str,
        path: &str,
        token: &str,
        payload: Option<&str>,
        timeout: Duration,
    ) -> Result<Command> {
        let mut curl = Command::new("curl");
        curl.current_dir(root);
        Ok(configure(
            curl,
            repo,
            path,
            token,
            payload,
            timeout.as_millis(),
        )?)
    }

    // verus-boundary a569d5e41e2cd09c5235015ae0006f9224166d12b1e213e7052f8b57ca1878dc Write the authorization line to the supplied pipe without placing it in argv.
    fn authorize(mut input: impl Write, token: &str) -> std::io::Result<()> {
        writeln!(input, "Authorization: Bearer {token}")
    }

    struct Curl;
    impl Session for Curl {
        type Cmd = Command;
        type Child = std::process::Child;
        type Pipe = std::process::ChildStdin;
        type Reply = Response;
        type Fault = Box<dyn Error>;
        // verus-boundary fd1d45c5fccd4c0fe406b797aef2a2c01e7b31028a0e2920b7544b5f19311cc6 Start the native command and take its standard input handle.
        fn spawn(&mut self, mut cmd: Command) -> Option<(Self::Child, Option<Self::Pipe>)> {
            let mut child = cmd.spawn().ok()?;
            let pipe = child.stdin.take();
            Some((child, pipe))
        }
        // verus-boundary fce500c5204f0dbf64fb7fb50bba0b2b9a37af4b76baf0806ea92e51ab279066 Report the authorization pipe write result.
        fn write(&mut self, pipe: Self::Pipe, token: &str) -> bool {
            authorize(pipe, token).is_ok()
        }
        // verus-boundary 9dba0ac790269dac5a3b0271bb0787c88d3d1b39fc16c4e30295da1226e99477 Terminate and wait for the native child when input fails.
        fn stop(&mut self, mut child: Self::Child) {
            let _ = child.kill();
            let _ = child.wait();
        }
        // verus-boundary 2148660f94f95dd24c04a2987cfbf7434d78cd8cfc228b3e56efc0e1f140a919 Read process completion and stdout via Child::wait_with_output.
        fn wait(&mut self, child: Self::Child) -> Option<(bool, Vec<u8>)> {
            let output = child.wait_with_output().ok()?;
            Some((output.status.success(), output.stdout))
        }
        // verus-boundary b99c3b660e15225328fc3f024e5037413c60add62dce756c3045f66e90e7ec4c Pass the successful process output to the verified framing adapter.
        fn parse(bytes: Vec<u8>) -> Result<Response> {
            parse(bytes)
        }
        // verus-boundary f3e70e09e395704089b01de451d832171bb460967be0f96317e13fe5bdf49a1b Convert the original interruption diagnostic to the transport error.
        fn error() -> Self::Fault {
            INTERRUPTED.into()
        }
    }

    /// Perform one exchange. Only transport and framing errors fail here.
    // verus-boundary 9af1f289046c79169e21ad14b5402a18f79cfb290eddf5f1c5e826e7918dbcaf Supply native command construction and the process adapter to the verified exchange.
    pub(crate) fn request(
        root: &Path,
        repo: &str,
        path: &str,
        token: &str,
        payload: Option<&str>,
        timeout: Duration,
    ) -> Result<Response> {
        dispatch(
            &mut Curl,
            command(root, repo, path, token, payload, timeout),
            token,
        )
    }

    impl Headers for BTreeMap<String, String> {
        // verus-boundary fc343dd110b87da5e8fd1658311150a9ee4db2f8e37151763cc4b11569b4b95b Construct an empty native header map.
        fn empty() -> Self {
            BTreeMap::new()
        }
        // verus-boundary c3aaed72ad9976c0420c05f04e1e2095e0ec924d0d1ac7c8d568ba361639f524 Convert the screened graphic ASCII bytes to a lower-case native key.
        fn lower(bytes: &[u8]) -> String {
            std::str::from_utf8(bytes)
                .expect("graphic ASCII header name")
                .to_ascii_lowercase()
        }
        // verus-boundary f34ed7ca9c5424266b284714a952db24dda134e0357abfd1dc1a53f433355924 Observe whether the native map already has a value.
        fn contains(&self, name: &String) -> bool {
            self.contains_key(name)
        }
        // verus-boundary 5675f7880de40729315034fd4b2dca41c96821807d4cec17031529df124fec52 Store the first value after native ASCII trim and Latin-1 byte conversion.
        fn store(&mut self, name: String, value: &[u8]) {
            self.insert(
                name,
                value.trim_ascii().iter().copied().map(char::from).collect(),
            );
        }
        // verus-boundary 2b2c09338a1f86c051d78f857d2d3842b8cae904d32c512ecc753c33314a9ddf Drain the verified prefix from the original byte vector in place.
        fn drain(mut wire: Vec<u8>, prefix: usize) -> Vec<u8> {
            wire.drain(..prefix);
            wire
        }
    }
    // verus-boundary 7ab06fc57abd238941efe72d41ea554442ba36183f010aa0a7aa9d9ac8030463 Convert the verified response tuple and diagnostic into the native catalog result.
    pub(crate) fn parse(wire: Vec<u8>) -> Result<Response> {
        let (status, headers, body) = parse_wire(wire)?;
        Ok(Response {
            status,
            headers,
            body,
        })
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        const TOKEN: &str = "fixture-secret";
        const REPO: &str = "owner/repo";
        const PATH: &str = "releases/tags/lean-modules-abc";

        #[test]
        fn curl_receives_one_url_and_authorization_only_on_stdin() {
            let json = r#"{"name":"Lean \u00b7 cache"}"#;
            for (path, payload, method) in [(PATH, None, "GET"), ("releases", Some(json), "POST")] {
                let cmd = command(
                    Path::new("."),
                    REPO,
                    path,
                    TOKEN,
                    payload,
                    Duration::from_secs(180),
                )
                .unwrap();
                let args: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
                let pair = |key: &str, value: &str| args.windows(2).any(|w| w == [key, value]);
                assert_eq!(args[0], "-q");
                assert!(args.contains(&"--include"));
                assert!(args.contains(&"--globoff"));
                assert!(pair("--proto", "=https"));
                assert!(pair("--max-redirs", "0"));
                assert!(pair("--max-time", "120.000"));
                assert!(pair("--request", method));
                assert!(pair(
                    "--url",
                    &format!("https://api.github.com/repos/{REPO}/{path}")
                ));
                assert!(pair("--header", "@-"));
                assert!(pair("--header", "Accept: application/vnd.github+json"));
                assert!(pair("--header", "User-Agent: trureturing-generation"));
                assert_eq!(
                    pair("--header", "Content-Type: application/json"),
                    payload.is_some()
                );
                assert_eq!(pair("--data-binary", json), payload.is_some());
                assert!(args.iter().all(|arg| !arg.contains(TOKEN)));
                assert!(
                    !args
                        .iter()
                        .any(|arg| matches!(*arg, "--retry" | "-L" | "--location"))
                );
                let mut input = Vec::new();
                authorize(&mut input, TOKEN).unwrap();
                assert_eq!(input, b"Authorization: Bearer fixture-secret\n");
            }
        }

        #[test]
        fn first_invalid_input_prevents_authenticated_transport() {
            let blocked = |repo, path, token, payload, ms| {
                command(
                    Path::new("."),
                    repo,
                    path,
                    token,
                    payload,
                    Duration::from_millis(ms),
                )
                .err()
                .unwrap()
                .to_string()
            };
            assert_eq!(
                blocked("..", "/", "", Some(""), 0),
                "Release operation deadline exhausted"
            );
            assert_eq!(
                blocked("..", "/", "", None, 1),
                "invalid GitHub bearer token"
            );
            for repo in ["", "a", "a/", "/a", "./b", "a/..", "a/b/c", "a/!", "abc/é"] {
                assert_eq!(
                    blocked(repo, "x", TOKEN, Some(TOKEN), 1),
                    "invalid authenticated GitHub API address"
                );
            }
            for path in [
                "", "/", "/tag", "a\\b", "a#b", "..", "a/..", "b/./d", "a/../", "a/.", "b://x", "a b",
                "a\u{7f}",
            ] {
                assert_eq!(
                    blocked(REPO, path, TOKEN, Some(TOKEN), 1),
                    "invalid authenticated GitHub API address",
                    "{path}"
                );
            }
            for s in [
                "v1.0",
                ".hidden",
                "x/.../y",
                "a//z",
                "a/..x",
                "releases?tag=a%20b",
                "a:/",
                "a:",
            ] {
                assert!(
                    command(
                        Path::new("."),
                        "z_-x/..a",
                        s,
                        TOKEN,
                        None,
                        Duration::from_millis(1)
                    )
                    .is_ok(),
                    "{s}"
                );
            }
            assert_eq!(
                blocked(REPO, "x", TOKEN, Some(TOKEN), 2),
                "credential in GitHub request arguments"
            );
            assert_eq!(
                blocked(REPO, "x", TOKEN, Some("@f"), 2),
                "expected ASCII JSON for GitHub POST"
            );
        }

        #[test]
        fn authenticated_exchange_observes_one_child_and_stops_on_pipe_failure() {
            struct Fake {
                case: &'static str,
                log: Vec<&'static str>,
            }
            impl Session for Fake {
                type Cmd = Command;
                type Child = u64;
                type Pipe = u8;
                type Reply = Response;
                type Fault = Box<dyn Error>;
                fn spawn(&mut self, cmd: Command) -> Option<(u64, Option<u8>)> {
                    self.log.push("start");
                    assert_eq!(cmd.get_program(), "curl");
                    assert_eq!(cmd.get_current_dir(), Some(Path::new("root")));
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
                            "0.001",
                            "--request",
                            "POST",
                            "--header",
                            "@-",
                            "--header",
                            "Accept: application/vnd.github+json",
                            "--header",
                            "User-Agent: trureturing-generation",
                            "--header",
                            "Content-Type: application/json",
                            "--data-binary",
                            "{}",
                            "--url",
                            "https://api.github.com/repos/owner/repo/releases"
                        ]
                    );
                    for key in ["GH_TOKEN", "GITHUB_TOKEN"] {
                        assert!(cmd.get_envs().any(|(k, v)| k == key && v.is_none()));
                    }
                    (self.case != "spawn").then_some((19, (self.case != "pipe").then_some(7)))
                }
                fn write(&mut self, input: u8, token: &str) -> bool {
                    self.log.push("input");
                    assert_eq!(input, 7);
                    let mut bytes = Vec::new();
                    authorize(&mut bytes, token).unwrap();
                    assert_eq!(bytes, b"Authorization: Bearer fixture-secret\n");
                    self.case != "write"
                }
                fn stop(&mut self, child: u64) {
                    assert_eq!(child, 19);
                    self.log.push("kill-wait");
                }
                fn wait(&mut self, child: u64) -> Option<(bool, Vec<u8>)> {
                    assert_eq!(child, 19);
                    self.log.push("wait");
                    match self.case {
                        "wait" => None,
                        "bad-frame" => Some((true, b"malformed".to_vec())),
                        _ => Some((
                            self.case != "exit",
                            b"HTTP/2 503\nretry-after: 2\n\nbusy".to_vec(),
                        )),
                    }
                }
                fn parse(bytes: Vec<u8>) -> Result<Response> {
                    parse(bytes)
                }
                fn error() -> Self::Fault {
                    INTERRUPTED.into()
                }
            }
            for (case, expect) in [
                ("invalid", ""),
                ("spawn", "start"),
                ("pipe", "start kill-wait"),
                ("write", "start input kill-wait"),
                ("wait", "start input wait"),
                ("exit", "start input wait"),
                ("bad-frame", "start input wait"),
                ("ok", "start input wait"),
            ] {
                let mut io = Fake {
                    case,
                    log: Vec::new(),
                };
                let path = if case == "invalid" {
                    "../x"
                } else {
                    "releases"
                };
                let cmd = command(
                    Path::new("root"),
                    REPO,
                    path,
                    TOKEN,
                    Some("{}"),
                    Duration::from_millis(1),
                );
                let result = dispatch(&mut io, cmd, TOKEN);
                assert_eq!(io.log.join(" "), expect, "{case}");
                if case == "ok" {
                    let r = result.unwrap();
                    assert_eq!(r.status, 503);
                    assert_eq!(r.headers["retry-after"], "2");
                    assert_eq!(r.body, b"busy");
                } else {
                    assert_eq!(
                        result.err().unwrap().to_string(),
                        if case == "invalid" {
                            "invalid authenticated GitHub API address"
                        } else {
                            "GitHub connection interrupted"
                        }
                    );
                }
            }
        }

        #[test]
        fn invalid_requests_fail_before_spawn() {
            for (path, token, payload) in [
                (PATH, "", None),
                (PATH, "bad\r\nOther: value", None),
                ("https://example.invalid", TOKEN, None),
                ("releases/fixture-secret", TOKEN, None),
                ("releases", TOKEN, Some("@file")),
                ("releases", TOKEN, Some(r#"{"name":"\q"}"#)),
                ("releases", TOKEN, Some(r#"{"name":"fixture-secret"}"#)),
                ("releases", TOKEN, Some("\"non-ascii \u{b7}\"")),
            ] {
                let err = command(
                    Path::new("."),
                    REPO,
                    path,
                    token,
                    payload,
                    Duration::from_secs(1),
                )
                .unwrap_err();
                assert!(!err.to_string().contains(TOKEN));
            }
            assert!(command(Path::new("."), REPO, PATH, TOKEN, None, Duration::ZERO).is_err());
            let cmd = command(
                Path::new("."),
                REPO,
                PATH,
                TOKEN,
                None,
                Duration::from_millis(75),
            )
            .unwrap();
            assert!(cmd.get_args().any(|a| a == "0.075"));
        }

        #[test]
        fn only_final_headers_are_returned_and_body_is_opaque() {
            let bytes = b"HTTP/1.1 100 Continue\r\nX-Tmp: ignored\r\n\r\nHTTP/2 429 \r\nRetry-After: 7\r\nX-RateLimit-Remaining: 0\r\nDate: Thu, 01 Jan 1970 00:00:00 GMT\r\n\r\n\xff\0\r\n\r\nHTTP/1.1 200 OK";
            let reply = parse(bytes.to_vec()).unwrap();
            assert_eq!(reply.status, 429);
            assert_eq!(reply.headers.len(), 3);
            assert_eq!(reply.headers["retry-after"], "7");
            assert_eq!(reply.headers["x-ratelimit-remaining"], "0");
            assert_eq!(reply.headers["date"], "Thu, 01 Jan 1970 00:00:00 GMT");
            assert_eq!(reply.body, b"\xff\0\r\n\r\nHTTP/1.1 200 OK");
        }

        #[test]
        fn catalog_status_blocks_preserve_the_final_headers_and_opaque_suffix() {
            for (version, status) in [
                ("HTTP/1.0", 200),
                ("HTTP/1.1", 301),
                ("HTTP/2", 401),
                ("HTTP/3", 599),
            ] {
                let mut wire = format!(
                    "HTTP/3 100\nX-Test: old\n\nHTTP/1.1 199\r\n\r\n{version} {status} message\r\nX-TeSt:\t"
                )
                .into_bytes();
                wire.extend_from_slice(
                    b"\xff:1  \r\nx-test: second\r\nEmpty:\r\nEMPTY: second\n\n\r\n\0\xff",
                );
                let response = parse(wire).unwrap();
                assert_eq!(response.status, status);
                assert_eq!(response.headers.len(), 2);
                assert_eq!(response.headers["x-test"], "\u{ff}:1");
                assert_eq!(response.headers["empty"], "");
                assert_eq!(response.body, b"\r\n\0\xff");
            }
        }

        #[test]
        fn any_invalid_block_stops_before_later_valid_data() {
            for broken in [
                "HTTP/2 099",
                "HTTP/1.1 101",
                "HTTP/3 600",
                "HTTP/2 618",
                "HTTP/4 200",
                "HTTP/2  200",
                "HTTP/2 2000",
                "HTTP/2 2a0",
                "HTTP/2 20.",
                "HTTP/2 200\r\r",
                "HTTP/2 103\nBad Field: x",
                "HTTP/2 103\n: x",
                "HTTP/2 103\né: x",
                "HTTP/2 103\nbroken",
                "HTTP/2 200\nX\x7f: x",
            ] {
                let err = parse(format!("{broken}\n\nHTTP/2 200\n\nbody").into_bytes())
                    .err()
                    .expect(broken);
                assert_eq!(err.to_string(), "GitHub connection interrupted");
            }
            for broken in [
                b"HTTP/2 103\n\nHTTP/2 200\r".as_slice(),
                b"HTTP/2 200\nY: No LF",
                b"HTTP/2 200\n\xff: empty\n\n",
            ] {
                assert!(parse(broken.to_vec()).is_err());
            }
        }

        #[test]
        fn http_errors_keep_the_first_rate_limit_header() {
            let reply = parse(
                b"HTTP/1.1 403 Forbidden\r\nRetry-After: 5\r\nretry-after: 9\r\n\r\nlimited"
                    .to_vec(),
            )
            .unwrap();
            assert_eq!(reply.status, 403);
            assert_eq!(reply.headers["retry-after"], "5");
            assert_eq!(reply.body, b"limited");
        }

        #[test]
        fn redirect_is_a_response_and_broken_framing_is_an_error() {
            let reply =
                parse(b"HTTP/1.1 302 Found\nLocation: https://example.invalid/\n\n".to_vec())
                    .unwrap();
            assert_eq!(reply.status, 302);
            assert!(reply.body.is_empty());
            for bad in [
                "",
                "HTTP/1.1 100 Continue\r\n\r\n",
                "HTTP/2 20\n\n",
                "HTTP/2 200\nbroken\n\n",
                "HTTP/2 200\r\n",
            ] {
                assert!(parse(bad.as_bytes().to_vec()).is_err());
            }
        }
    }
}
