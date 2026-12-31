#[cfg(not(verus_keep_ghost))]
use crate::{Index, read};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, Stdio};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(expecting = "struct Member"))]
struct Row<V> {
    build: String,
    paths: Vec<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    extra_builds: Vec<String>,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    plugin_input: bool,
    #[cfg_attr(not(verus_keep_ghost), serde(default))]
    report: bool,
    compiler_assembly: Option<V>,
}

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
#[cfg(not(verus_keep_ghost))]
struct Native;

const MISSING_INPUT: &str = "missing Chrono stdin";
type Answer<S, T> = std::result::Result<T, <S as Cache>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
trait Cache:Sized {
    type Path;
    type Arg;
    type Fault;
    type Json;
    type Child;
    type Pipe;
    type Status;
    spec fn error(reason:Seq<char>)->Self::Fault;
    spec fn started(self,program:Self::Path,args:Seq<&Self::Arg>)->(Self,Answer<Self,(Self::Child,Option<Self::Pipe>)>);
    spec fn encoded(request:Self::Json)->Answer<Self,Vec<u8>>;
    spec fn written(self,pipe:Self::Pipe,bytes:Seq<u8>)->(Self,Answer<Self,()>);
    spec fn waited(self,child:Self::Child)->(Self,Answer<Self,(Self::Status,Vec<u8>)>);
    spec fn succeeded(status:Self::Status)->bool;
    spec fn failed(status:Self::Status)->Self::Fault;
    spec fn decoded(bytes:Seq<u8>)->Answer<Self,Self::Json>;
    fn fail(reason:&'static str)->(e:Self::Fault) ensures e==Self::error(reason@);
    fn start(&mut self,program:&Self::Path,args:&[&Self::Arg])->(r:Answer<Self,(Self::Child,Option<Self::Pipe>)>)
        ensures (*final(self),r)==old(self).started(*program,args@);
    fn encode(request:&Self::Json)->(r:Answer<Self,Vec<u8>>) ensures r==Self::encoded(*request);
    fn write(&mut self,pipe:Self::Pipe,bytes:&[u8])->(r:Answer<Self,()>) ensures (*final(self),r)==old(self).written(pipe,bytes@);
    fn wait(&mut self,child:Self::Child)->(r:Answer<Self,(Self::Status,Vec<u8>)>) ensures (*final(self),r)==old(self).waited(child);
    fn success(status:&Self::Status)->(ok:bool) ensures ok==Self::succeeded(*status);
    fn status_error(status:Self::Status)->(e:Self::Fault) ensures e==Self::failed(status);
    fn decode(bytes:&[u8])->(r:Answer<Self,Self::Json>) ensures r==Self::decoded(bytes@);
}
spec fn exchange<S:Cache>(s:S,p:S::Path,args:Seq<&S::Arg>,req:S::Json)->(S,Answer<S,S::Json>){
    let (started,launch)=s.started(p,args);
    match launch{
        Err(e)=>(started,Err(e)),
        Ok((child,None))=>(started,Err(S::error(MISSING_INPUT@))),
        Ok((child,Some(pipe)))=>match S::encoded(req){
            Err(e)=>(started,Err(e)),
            Ok(data)=>{
                let (sent,write)=started.written(pipe,data@);
                let (end,reply)=sent.waited(child);
                (end,match reply {
                    Err(e)=>Err(e),
                    Ok((status,bytes))=>match write{
                        Err(e)=>Err(e),
                        Ok(())=>if S::succeeded(status){S::decoded(bytes@)}else{Err(S::failed(status))},
                    },
                })
            },
        },
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Cache: Sized {
    type Path: ?Sized;
    type Arg: ?Sized;
    type Fault;
    type Json;
    type Child;
    type Pipe;
    type Status;
    fn fail(reason: &'static str) -> Self::Fault;
    fn start(
        &mut self,
        program: &Self::Path,
        args: &[&Self::Arg],
    ) -> Answer<Self, (Self::Child, Option<Self::Pipe>)>;
    fn encode(request: &Self::Json) -> Answer<Self, Vec<u8>>;
    fn write(&mut self, pipe: Self::Pipe, bytes: &[u8]) -> Answer<Self, ()>;
    fn wait(&mut self, child: Self::Child) -> Answer<Self, (Self::Status, Vec<u8>)>;
    fn success(status: &Self::Status) -> bool;
    fn status_error(status: Self::Status) -> Self::Fault;
    fn decode(bytes: &[u8]) -> Answer<Self, Self::Json>;
}
#[cfg(not(verus_keep_ghost))]
impl Cache for Native {
    type Path = Path;
    type Arg = std::ffi::OsStr;
    type Fault = Box<dyn Error>;
    type Json = Value;
    type Child = std::process::Child;
    type Pipe = std::process::ChildStdin;
    type Status = std::process::ExitStatus;
    // verus-boundary 9fd886fee9feb27908a4fdef04dbc8f849a3354ee70ba0dd59fb661f350d12d6 Convert a static diagnostic into the CLI error type.
    fn fail(reason: &'static str) -> Self::Fault {
        reason.into()
    }
    // verus-boundary d9aea5016bf24815bd885d00396bd3199d87277f80807a971c703c77a4a4fb7a Start the supplied executable with native arguments, inherit stderr and transfer ownership of its pipe.
    fn start(
        &mut self,
        program: &Path,
        args: &[&Self::Arg],
    ) -> Result<(Self::Child, Option<Self::Pipe>)> {
        let mut child = Command::new(program)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let pipe = child.stdin.take();
        Ok((child, pipe))
    }
    // verus-boundary c87c6a97b735dfa7c38506bc1cfece668391d92b0ceed4b978c0c17310f0b207 Serialize the request as compact JSON bytes with no newline.
    fn encode(request: &Value) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec(request)?)
    }
    // verus-boundary c4e5f6e72e1ada9c4e963cfbdf65464052e172b786a004f2a93a45f2072f8e5d Transfer the complete request and release the owned stdin on either result.
    fn write(&mut self, mut pipe: Self::Pipe, bytes: &[u8]) -> Result<()> {
        Ok(pipe.write_all(bytes)?)
    }
    // verus-boundary 556858e4e590e94e9d015ef9b14fb28fd508907826c48e14c54d51fe014df11b Collect the child exit status and raw stdout from the operating system.
    fn wait(&mut self, child: Self::Child) -> Result<(Self::Status, Vec<u8>)> {
        let out = child.wait_with_output()?;
        Ok((out.status, out.stdout))
    }
    // verus-boundary 64fef21b7be616e7bd2e4d5325966c6d5d903b2029a80b22a5951348191a41f3 Observe the native process exit status.
    fn success(status: &Self::Status) -> bool {
        status.success()
    }
    // verus-boundary 97e7d0a006c816378db177cf48b2abd31a816180bb0ab185c5a849ce0747bbcb Render the platform status using its original diagnostic format.
    fn status_error(status: Self::Status) -> Self::Fault {
        format!("Chrono cache exited with {status}").into()
    }
    // verus-boundary 07a39e68e1a0ceb73fb031b977ffbe6e75c6fc15590f8a5a0b7a4985b9d5432a Deserialize one complete JSON response from stdout.
    fn decode(bytes: &[u8]) -> Result<Value> {
        Ok(serde_json::from_slice(bytes)?)
    }
}

// Release stdin before waiting, even on a partial write. A failed wait has
// precedence over that write, which in turn precedes status and reply errors.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==exchange(*old(io),*program,args@,request),))]
fn chrono<S: Cache>(
    io: &mut S,
    program: &S::Path,
    args: &[&S::Arg],
    request: S::Json,
) -> Answer<S, S::Json> {
    let (child, input) = io.start(program, args)?;
    let Some(pipe) = input else {
        return Err(S::fail(MISSING_INPUT));
    };
    let data = S::encode(&request)?;
    let write = io.write(pipe, data.as_slice());
    let (status, bytes) = io.wait(child)?;
    write?;
    if !S::success(&status) {
        return Err(S::status_error(status));
    }
    S::decode(bytes.as_slice())
}

#[cfg(test)]
type Member = Row<Value>;
const LAYOUT: &str = "unsupported compiler module layout";
const OLEANS: &str = "missing Lake olean outputs";
const COUNT: &str = "invalid Lake olean outputs";
const DESCRIPTION: &str = "invalid compiler output in Lake trace";
const PRODUCT: &str = "compiler product differs from its Lake trace";
const PATHS: &str = "archive owner paths differ from the Lake module outputs";

#[cfg(verus_keep_ghost)]
verus! {
spec fn module_byte(s:Seq<u8>,i:int)->bool{
    let c=s[i];
    65<=c<=90 || 97<=c<=122 || c==95 || 48<=c<=57 ||
        c==46 && i>0 && s[i-1]!=46 && i+1<s.len()
}
spec fn ordinary(s:Seq<u8>)->bool{
    s.len()>0 && forall |i:int|0<=i<s.len() ==> #[trigger]module_byte(s,i)
}
spec fn layout<V>(name:&str,row:&Row<V>)->bool{
    ordinary(name.spec_bytes()) && row.build@=="."@ && row.extra_builds@.len()==0 && !row.plugin_input && !row.report
}
spec fn hash_digit(c:u8)->bool{48<=c<=57 || 97<=c<=102}
spec fn hash_text(b:Seq<u8>)->bool{
    b.len()==16 && forall|i:int|0<=i<16 ==> hash_digit(#[trigger] b[i])
}
}
// Archive names, unlike the fast leaf reader, allow digits at the start of a component.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ordinary(s@)))]
fn module_name(s: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),forall|j:int|0<=j<i ==> #[trigger]module_byte(s@,j),
        decreases s.len()-i,
    ))]
    while i < s.len() {
        let c = s[i];
        if !((b'A' <= c && c <= b'Z')
            || (b'a' <= c && c <= b'z')
            || c == b'_'
            || (b'0' <= c && c <= b'9')
            || (c == b'.' && i > 0 && s[i - 1] != b'.' && i + 1 < s.len()))
        {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!ordinary(s@)) by{if ordinary(s@){assert(module_byte(s@,i as int));}}}
            return false;
        }
        i += 1;
    }
    !s.is_empty()
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==layout(name,row)))]
fn supported<V>(name: &str, row: &Row<V>) -> bool {
    module_name(name.as_bytes())
        && row.build.as_str() == "."
        && row.extra_builds.is_empty()
        && !row.plugin_input
        && !row.report
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==hash_text(b@)))]
fn lake_hash(b: &[u8]) -> bool {
    if b.len() != 16 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=16,b.len()==16,forall|j:int|0<=j<i ==> hash_digit(#[trigger] b@[j]),
        decreases 16-i,
    ))]
    while i < 16 {
        let c = b[i];
        if !((b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f')) {
            return false;
        }
        i += 1;
    }
    true
}

type Checked<S, T> = std::result::Result<T, <S as Lake>::Error>;
type Product<'a, V> = (&'static str, &'static str, &'a V);
#[cfg(verus_keep_ghost)]
verus! {
trait Lake:Sized{
    type Error;
    type Json;
    type Paths;
    spec fn problem(msg:Seq<char>)->Self::Error;
    spec fn value(obj:&Self::Json,k:Seq<char>)->&Self::Json;
    spec fn member(obj:&Self::Json,k:Seq<char>)->Option<&Self::Json>;
    spec fn elements(v:&Self::Json)->Option<&[Self::Json]>;
    spec fn flag(v:&Self::Json)->Option<bool>;
    spec fn string(v:&Self::Json)->Option<&str>;
    spec fn stripped(text:&str,suffix:Seq<char>)->Option<&str>;
    spec fn base(name:Seq<char>)->Seq<char>;
    spec fn document(&self,path:Seq<char>)->Checked<Self,Self::Json>;
    spec fn content(&self,path:Seq<char>)->Checked<Self,Vec<u8>>;
    spec fn regular(&self,path:Seq<char>)->bool;
    spec fn keys(set:&Self::Paths)->Set<Seq<char>>;
    fn err(msg:&'static str)->(e:Self::Error) ensures e==Self::problem(msg@);
    fn at<'a>(obj:&'a Self::Json,k:&str)->(v:&'a Self::Json) ensures v==Self::value(obj,k@);
    fn get<'a>(obj:&'a Self::Json,k:&str)->(v:Option<&'a Self::Json>) ensures v==Self::member(obj,k@);
    fn array(v:&Self::Json)->(r:Option<&[Self::Json]>) ensures r==Self::elements(v);
    fn boolean(v:&Self::Json)->(r:Option<bool>) ensures r==Self::flag(v);
    fn text(v:&Self::Json)->(r:Option<&str>) ensures r==Self::string(v);
    fn strip<'a>(s:&'a str,suffix:&str)->(r:Option<&'a str>) ensures r==Self::stripped(s,suffix@);
    fn relative(name:&str)->(s:String) ensures s@==Self::base(name@);
    fn path(dir:&str,rel:&str,suffix:&str)->(p:String) ensures p@==file_path(dir@,rel@,suffix@);
    fn sidecar(p:&str)->(s:String) ensures s@==p@+".hash"@;
    fn trace(&self,p:&str)->(v:Checked<Self,Self::Json>) ensures v==self.document(p@);
    fn read_hash(&self,p:&str)->(v:Checked<Self,Vec<u8>>) ensures v==self.content(p@);
    fn product_exists(&self,p:&str)->(b:bool) ensures b==self.regular(p@);
    fn empty()->(s:Self::Paths) ensures Self::keys(&s)==Set::empty();
    fn add(s:&mut Self::Paths,p:String) ensures Self::keys(final(s))==Self::keys(old(s)).insert(p@);
    fn len(s:&Self::Paths)->(n:usize) ensures n==Self::keys(s).len();
    fn remove(s:&mut Self::Paths,p:&str)->(b:bool)
        ensures b==Self::keys(old(s)).contains(p@),Self::keys(final(s))==Self::keys(old(s)).remove(p@);
}
spec fn file_path(d:Seq<char>,name:Seq<char>,s:Seq<char>)->Seq<char>{
    d+"/"@+name+"."@+s
}
}
#[cfg(not(verus_keep_ghost))]
trait Lake: Sized {
    type Error;
    type Json;
    type Paths;
    fn err(msg: &'static str) -> Self::Error;
    fn at<'a>(obj: &'a Self::Json, k: &str) -> &'a Self::Json;
    fn get<'a>(obj: &'a Self::Json, k: &str) -> Option<&'a Self::Json>;
    fn array(v: &Self::Json) -> Option<&[Self::Json]>;
    fn boolean(v: &Self::Json) -> Option<bool>;
    fn text(v: &Self::Json) -> Option<&str>;
    fn strip<'a>(s: &'a str, suffix: &str) -> Option<&'a str>;
    fn relative(name: &str) -> String;
    fn path(dir: &str, rel: &str, suffix: &str) -> String;
    fn sidecar(p: &str) -> String;
    fn trace(&self, p: &str) -> Checked<Self, Self::Json>;
    fn read_hash(&self, p: &str) -> Checked<Self, Vec<u8>>;
    fn product_exists(&self, p: &str) -> bool;
    fn empty() -> Self::Paths;
    fn add(s: &mut Self::Paths, p: String);
    fn len(s: &Self::Paths) -> usize;
    fn remove(s: &mut Self::Paths, p: &str) -> bool;
}
#[cfg(not(verus_keep_ghost))]
impl<P: AsRef<Path>> Lake for P {
    type Json = Value;
    type Error = Box<dyn Error>;
    type Paths = BTreeSet<String>;
    // verus-boundary 39ff3a2d14c120fe3ddc9dd7cf65860549fb98d185166aa738a7c988fa56a9d5 Box a static Lake diagnostic.
    fn err(msg: &'static str) -> Self::Error {
        msg.into()
    }
    // verus-boundary db1ca58751cc0034eba62b75123d2dfcd2ee58f9ee23ca8c8e5532e8afd20ccf Read a required JSON entry with serde_json's null fallback.
    fn at<'a>(obj: &'a Value, k: &str) -> &'a Value {
        &obj[k]
    }
    // verus-boundary 7ef21fbe8e1f607de219d3946fef0c4f2d2f6514865dd1ed5c573a9024efddb3 Read an optional JSON key preserving explicit null.
    fn get<'a>(obj: &'a Value, k: &str) -> Option<&'a Value> {
        obj.get(k)
    }
    // verus-boundary d55770fe9f7e2ae52e631e559bead569c757febc91bfbaee79a0c7eeecf0f6f5 Expose a borrowed JSON array as a slice.
    fn array(v: &Value) -> Option<&[Value]> {
        v.as_array().map(Vec::as_slice)
    }
    // verus-boundary e2796f930098d9316c9ef061cb715db3100fdd88e0896b098107ee345a3053ac Extract only a native JSON boolean.
    fn boolean(v: &Value) -> Option<bool> {
        v.as_bool()
    }
    // verus-boundary e9c221055537710e37ec9344a9513d098b91411125ae6c6e6f9205449af5f41f Borrow a decoded JSON string.
    fn text(v: &Value) -> Option<&str> {
        v.as_str()
    }
    // verus-boundary 0ea6ce94e3cff12f06535ef6bfa92adf956d36e067f3bdea3b63c53b061f15c8 Borrow the exact prefix before the supplied suffix with str::strip_suffix.
    fn strip<'a>(s: &'a str, suffix: &str) -> Option<&'a str> {
        s.strip_suffix(suffix)
    }
    // verus-boundary 60cae952115bcac454387051624f2fff189a08145e068494c8a960eb8b4a063e Use Rust string replacement to turn module separators into path separators.
    fn relative(name: &str) -> String {
        name.replace('.', "/")
    }
    // verus-boundary bffc50f727d63143c55b669c00fb1e1cf9bd80abb8be4a8a74414d0fdca1a1c8 Format the relative artifact path from its directory, module and suffix.
    fn path(dir: &str, rel: &str, suffix: &str) -> String {
        format!("{dir}/{rel}.{suffix}")
    }
    // verus-boundary 1d271b0667775fe4d4d4cfb26468f4195a34388f6169502bc61f1ed70f2169bd Append the Lake sidecar extension to a relative product name.
    fn sidecar(p: &str) -> String {
        format!("{p}.hash")
    }
    // verus-boundary 3e00e803f37b17cc9173cdcaec6d2248e297b5b5d9214363c5f00703655e1ed0 Read the staged trace through the shared JSON reader.
    fn trace(&self, p: &str) -> Result<Value> {
        read(&self.as_ref().join(p))
    }
    // verus-boundary c81c33d5f4b0b61ea141a8c746eba82fdc4f34607eec095339f266ef704d0424 Read the complete sidecar with no trimming.
    fn read_hash(&self, p: &str) -> Result<Vec<u8>> {
        Ok(std::fs::read(self.as_ref().join(p))?)
    }
    // verus-boundary dcc3cb003bde93cb57b51d82c83c00041ce58e9d2b1588e58c37f9b4f4a7779f Observe a product with the original native is_file operation.
    fn product_exists(&self, p: &str) -> bool {
        self.as_ref().join(p).is_file()
    }
    // verus-boundary 1e4861d8fc46083c4ff0e862d85878f625358f982b7cf702c3404a14f926e753 Allocate an empty native set of product paths.
    fn empty() -> Self::Paths {
        BTreeSet::new()
    }
    // verus-boundary d343335ed3f0ded34bd10f1c706b97d644a629520729fa58ecde342eff0660d2 Insert an owned path into the native set.
    fn add(s: &mut Self::Paths, p: String) {
        s.insert(p);
    }
    // verus-boundary 94b696a49ecbca293dbdfcb2afc862c2c8e1f27de93be903db75532727809ff2 Observe the native set cardinality.
    fn len(s: &Self::Paths) -> usize {
        s.len()
    }
    // verus-boundary 62f77a2e0db99003a68e2248b13c67a3f17402a7f2c38f22b0a039c5d00b0efc Consume at most one exact member of the native path set.
    fn remove(s: &mut Self::Paths, p: &str) -> bool {
        s.remove(p)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn required<'a,S:Lake>(out:&'a S::Json,arr:&'a [S::Json],modern:bool)->Seq<Product<'a,S::Json>>{
    let a=Seq::empty().push(("lib/lean","olean",&arr[0]));
    let b=if modern{a.push(("lib/lean","olean.server",&arr[1])).push(("lib/lean","olean.private",&arr[2]))}else{a};
    b.push(("lib/lean","ilean",S::value(out,"i"@))).push(("ir","c",S::value(out,"c"@)))
}
spec fn additional<'a,V>(list:Seq<Product<'a,V>>,dir:&'static str,suffix:&'static str,v:Option<&'a V>)->Seq<Product<'a,V>>{
    match v{Some(item)=>list.push((dir,suffix,item)),None=>list}
}
spec fn schedule<S:Lake>(out:&S::Json)->Checked<S,Seq<Product<'_,S::Json>>>{
    let modern=S::flag(S::value(out,"m"@))==Some(true);
    match S::elements(S::value(out,"o"@)){
        None=>Err(S::problem(OLEANS@)),
        Some(a)=>if a@.len()!=(if modern{3int}else{1int}){
            Err(S::problem(COUNT@))
        }else{
            let l=required::<S>(out,a,modern);
            let l=additional(l,"lib/lean","ir.sig",S::member(out,"rs"@));
            let l=additional(l,"lib/lean","ir",S::member(out,"r"@));
            Ok(additional(l,"ir","bc",S::member(out,"b"@)))
        },
    }
}
spec fn fingerprint<'a,S:Lake>(desc:&'a S::Json,suffix:&str)->Option<&'a str>{
    match S::string(desc){
        Some(text)=>match S::stripped(text,suffix@){
            Some(prefix)=>match S::stripped(prefix,"."@){
                Some(h) if hash_text(h.spec_bytes())=>Some(h),
                _=>None,
            },
            None=>None,
        },
        None=>None,
    }
}
spec fn product<S:Lake>(stage:&S,rel:Seq<char>,item:Product<'_,S::Json>)->Checked<S,(Seq<char>,Seq<char>)>{
    let path=file_path(item.0@,rel,item.1@);
    let side=path+".hash"@;
    match fingerprint::<S>(item.2,item.1){
        None=>Err(S::problem(DESCRIPTION@)),
        Some(h)=>match stage.content(side){
            Err(e)=>Err(e),
            Ok(bytes)=>if bytes@==h.spec_bytes() && stage.regular(path){Ok((path,side))}else{Err(S::problem(PRODUCT@))},
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    schedule::<S>(out)==match r{Ok(xs)=>Ok(xs@),Err(e)=>Err(e)}))]
fn products<S: Lake>(out: &S::Json) -> Checked<S, Vec<Product<'_, S::Json>>> {
    let Some(arr) = S::array(S::at(out, "o")) else {
        return Err(S::err(OLEANS));
    };
    let modern = matches!(S::boolean(S::at(out, "m")), Some(true));
    if arr.len() != if modern { 3 } else { 1 } {
        return Err(S::err(COUNT));
    }
    let mut rows = Vec::new();
    rows.push(("lib/lean", "olean", &arr[0]));
    if modern {
        rows.push(("lib/lean", "olean.server", &arr[1]));
        rows.push(("lib/lean", "olean.private", &arr[2]));
    }
    rows.push(("lib/lean", "ilean", S::at(out, "i")));
    rows.push(("ir", "c", S::at(out, "c")));
    if let Some(v) = S::get(out, "rs") {
        rows.push(("lib/lean", "ir.sig", v));
    }
    if let Some(v) = S::get(out, "r") {
        rows.push(("lib/lean", "ir", v));
    }
    if let Some(v) = S::get(out, "b") {
        rows.push(("ir", "bc", v));
    }
    Ok(rows)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==fingerprint::<S>(desc,suffix)))]
fn hash_of<'a, S: Lake>(desc: &'a S::Json, suffix: &str) -> Option<&'a str> {
    let hash = S::strip(S::strip(S::text(desc)?, suffix)?, ".")?;
    if lake_hash(hash.as_bytes()) {
        Some(hash)
    } else {
        None
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    product(stage,rel@,item)==match r{Ok((path,side))=>Ok((path@,side@)),Err(e)=>Err(e)}))]
fn verify_product<S: Lake>(
    stage: &S,
    rel: &str,
    item: Product<'_, S::Json>,
) -> Checked<S, (String, String)> {
    let (dir, suffix, description) = item;
    let Some(hash) = hash_of::<S>(description, suffix) else {
        return Err(S::err(DESCRIPTION));
    };
    let path = S::path(dir, rel, suffix);
    let side = S::sidecar(path.as_str());
    let bytes = stage.read_hash(side.as_str())?;
    if !matches_sidecar(bytes.as_slice(), hash.as_bytes()) || !stage.product_exists(path.as_str()) {
        return Err(S::err(PRODUCT));
    }
    Ok((path, side))
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(bytes@==expected@)))]
fn matches_sidecar(bytes: &[u8], expected: &[u8]) -> bool {
    if bytes.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant bytes.len()==expected.len(),i<=bytes.len(),
        forall |j:int|0<=j<i==>#[trigger]bytes@[j]==expected@[j],
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        if bytes[i] != expected[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(bytes@,expected@);}
    true
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn expected<S:Lake>(stage:&S,rel:Seq<char>,xs:Seq<Product<'_,S::Json>>,paths:Set<Seq<char>>)->Checked<S,Set<Seq<char>>>
    decreases xs.len()
{
    if xs.len()==0{Ok(paths)}
    else{match product(stage,rel,xs[0]){
        Err(e)=>Err(e),
        Ok((path,side))=>expected(stage,rel,xs.drop_first(),paths.insert(path).insert(side)),
    }}
}
spec fn consumed(paths:Set<Seq<char>>,xs:Seq<String>)->bool decreases xs.len(){
    xs.len()==0 || (paths.contains(xs[0]@) && consumed(paths.remove(xs[0]@),xs.drop_first()))
}
spec fn exact(paths:Set<Seq<char>>,xs:Seq<String>)->bool{
    paths.len()==xs.len() && consumed(paths,xs)
}
spec fn validated<S:Lake>(stage:&S,path:Seq<char>,rel:Seq<char>,paths:Seq<String>)->Checked<S,()>{
    match stage.document(path){
        Err(e)=>Err(e),
        Ok(doc)=>match schedule::<S>(S::value(&doc,"outputs"@)){
            Err(e)=>Err(e),
            Ok(items)=>match expected(stage,rel,items,Set::empty().insert(path)){
                Err(e)=>Err(e),
                Ok(set)=>if exact(set,paths){Ok(())}else{Err(S::problem(PATHS@))},
            },
        },
    }
}
spec fn ordinary_result<S:Lake>(name:&str,row:&Row<S::Json>,stage:&S)->Checked<S,()>{
    let rel=S::base(name@);
    if !layout(name,row){Err(S::problem(LAYOUT@))}
    else{validated(stage,file_path("lib/lean"@,rel,"trace"@),rel,row.paths@)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures expected(stage,rel@,xs@,Set::empty().insert(trace@))==match r{
    Ok(s)=>Ok(S::keys(&s)),Err(e)=>Err(e)}))]
fn verified_paths<S: Lake>(
    stage: &S,
    rel: &str,
    trace: String,
    xs: &[Product<'_, S::Json>],
) -> Checked<S, S::Paths> {
    let mut paths = S::empty();
    S::add(&mut paths, trace);
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),
        expected(stage,rel@,xs@,Set::empty().insert(trace@))==expected(stage,rel@,xs@.skip(i as int),S::keys(&paths)),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=xs@.skip(i as int);
            assert(remaining[0]==xs@[i as int]);
            assert(remaining.drop_first()==xs@.skip(i as int+1));
        }
        let (p, s) = verify_product(stage, rel, xs[i])?;
        S::add(&mut paths, p);
        S::add(&mut paths, s);
        i += 1;
    }
    Ok(paths)
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==exact(S::keys(&claimed),xs@)))]
fn owner_matches<S: Lake>(claimed: S::Paths, xs: &[String]) -> bool {
    let mut paths = claimed;
    if S::len(&paths) != xs.len() {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),
            exact(S::keys(&claimed),xs@)==consumed(S::keys(&paths),xs@.skip(i as int)),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=xs@.skip(i as int);
            assert(remaining[0]==xs@[i as int]);
            assert(remaining.drop_first()==xs@.skip(i as int+1));
        }
        if !S::remove(&mut paths, xs[i].as_str()) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!exact(S::keys(&claimed),xs@));}
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==ordinary_result(name,row,stage)))]
fn ordinary_paths<S: Lake>(name: &str, row: &Row<S::Json>, stage: &S) -> Checked<S, ()> {
    if !supported(name, row) {
        return Err(S::err(LAYOUT));
    }
    let rel = S::relative(name);
    let trace = S::path("lib/lean", rel.as_str(), "trace");
    let doc = stage.trace(trace.as_str())?;
    let items = products::<S>(S::at(&doc, "outputs"))?;
    let paths = verified_paths(stage, rel.as_str(), trace, items.as_slice())?;
    if !owner_matches::<S>(paths, row.paths.as_slice()) {
        return Err(S::err(PATHS));
    }
    Ok(())
}
use crate::{Catalog, Shard};
type Table<V> = std::collections::BTreeMap<String, Row<V>>;
type Names<'a> = std::collections::BTreeSet<&'a str>;

const MANIFEST: &str = "shard-members.json";
const NO_TARGET: &str = "module missing from compiler index";
const NO_SHARD: &str = "shard missing from compiler index";
const IDENTITY: &str = "invalid compiler shard identity";
const MEMBERS: &str = "physical shard members differ from compiler index";
const NO_GROUP: &str = "missing compiler assembly group";
const ASSEMBLY: &str = "physical compiler assembly differs from index";
const ABSENT: &str = "module absent from shard";
const UNSAFE: &str = "duplicate, missing or unsafe compiler archive member";
const CONTENTS: &str = "archive contents differ from indexed compiler paths";
const CONFLICT: &str = "local compiler products conflict with the publication";

#[cfg(verus_keep_ghost)]
verus! {
trait Directory:Lake {
    spec fn manifest(&self,path:Seq<char>)->Checked<Self,Table<Self::Json>>;
    spec fn entry<T>(m:&std::collections::BTreeMap<String,T>,key:Seq<char>)->Option<&T>;
    spec fn ordered(m:&Table<Self::Json>)->Seq<&Row<Self::Json>>;
    spec fn owners(m:&Table<Self::Json>)->Set<Seq<char>>;
    spec fn assembly(group:Seq<char>,origins:&Self::Json)->Self::Json;
    spec fn paths(set:&Names)->Set<Seq<char>>;
    spec fn number(v:&Self::Json)->Option<u64>;
    spec fn physical(&self,key:Seq<char>)->bool;
    fn read_manifest(&self,path:&str)->(r:Checked<Self,Table<Self::Json>>) ensures r==self.manifest(path@);
    fn lookup<'a,T>(m:&'a std::collections::BTreeMap<String,T>,key:&str)->(r:Option<&'a T>) ensures r==Self::entry(m,key@);
    fn rows(m:&Table<Self::Json>)->(r:Vec<&Row<Self::Json>>) ensures r@==Self::ordered(m);
    fn names(m:&Table<Self::Json>)->(r:Names<'_>) ensures Self::paths(&r)==Self::owners(m);
    fn empty_names<'a>()->(r:Names<'a>) ensures Self::paths(&r)==Set::empty();
    fn take(names:&mut Names,key:&str)->(ok:bool) ensures
        ok==Self::paths(old(names)).contains(key@), Self::paths(final(names))==Self::paths(old(names)).remove(key@);
    fn insert<'a>(names:&mut Names<'a>,key:&'a str)->(ok:bool) ensures
        ok== !Self::paths(old(names)).contains(key@),Self::paths(final(names))==Self::paths(old(names)).insert(key@);
    fn count(names:&Names)->(n:usize) ensures n==Self::paths(names).len();
    fn assembled(group:&str,origins:&Self::Json)->(r:Self::Json) ensures r==Self::assembly(group@,origins);
    fn equal(a:&Self::Json,b:&Self::Json)->(r:bool) ensures r==(*a==*b);
    fn unsigned(v:&Self::Json)->(r:Option<u64>) ensures r==Self::number(v);
    fn staged(&self,p:&str)->(r:bool) ensures r==self.physical(p@);
}
}
#[cfg(not(verus_keep_ghost))]
trait Directory: Lake {
    fn read_manifest(&self, path: &str) -> Checked<Self, Table<Self::Json>>;
    fn lookup<'a, T>(m: &'a BTreeMap<String, T>, key: &str) -> Option<&'a T>;
    fn rows(m: &Table<Self::Json>) -> Vec<&Row<Self::Json>>;
    fn names(m: &Table<Self::Json>) -> Names<'_>;
    fn empty_names<'a>() -> Names<'a>;
    fn take(names: &mut Names, key: &str) -> bool;
    fn insert<'a>(names: &mut Names<'a>, key: &'a str) -> bool;
    fn count(names: &Names) -> usize;
    fn assembled(group: &str, origins: &Self::Json) -> Self::Json;
    fn equal(a: &Self::Json, b: &Self::Json) -> bool;
    fn unsigned(v: &Self::Json) -> Option<u64>;
    fn staged(&self, p: &str) -> bool;
}
#[cfg(not(verus_keep_ghost))]
impl Directory for std::path::PathBuf {
    // verus-boundary 0f519478d3aa747c319e4dd0f2e18f4524d0e18ff845d50a2649c7610a7b3e7e Open the staged member manifest through the original typed reader.
    fn read_manifest(&self, path: &str) -> Result<Table<Value>> {
        read(&self.join(path))
    }
    // verus-boundary e79f5d49c7bb2ff3baebb4cd7e5edd353735234e0fa8a4f37f72b5521a26a105 Borrow a case-sensitive native tree entry.
    fn lookup<'a, T>(m: &'a BTreeMap<String, T>, key: &str) -> Option<&'a T> {
        m.get(key)
    }
    // verus-boundary eec5d7538222f1ff2a4b153a9ee923b5b6a28c44a69a45c92991b9e61fc0eb9b Enumerate borrowed rows in the map's native key order.
    fn rows(m: &Table<Value>) -> Vec<&Row<Value>> {
        m.values().collect()
    }
    // verus-boundary 18c8601b87ab1cae00877c9c0ee9e846d51dec3958a85a39f57f3148b1c4b960 Collect borrowed manifest keys without cloning their text.
    fn names(m: &Table<Value>) -> Names<'_> {
        m.keys().map(String::as_str).collect()
    }
    // verus-boundary 5cbba2db69a37bdcb906b3ba0ca59bf9b2fa96bc60ac7d168875a9fc92d57386 Allocate an empty set of borrowed path names.
    fn empty_names<'a>() -> Names<'a> {
        BTreeSet::new()
    }
    // verus-boundary 25ee39487d5b6eeb5a4b601cc43256aac91b50826b90676c68bb5ab35066a2c8 Remove an exact name and return the native membership result.
    fn take(names: &mut Names, key: &str) -> bool {
        names.remove(key)
    }
    // verus-boundary eed5cb15cd027bba4da9b049e7bf06622c1bdbf13f374f03a87de66b406ebffa Return the native insertion result for a borrowed name.
    fn insert<'a>(names: &mut Names<'a>, key: &'a str) -> bool {
        names.insert(key)
    }
    // verus-boundary 5dfaa2f94a686f1442b1bce05779ceb200ddc8423b26e5b3784e923da333d681 Read the number of unique names from the native set.
    fn count(names: &Names) -> usize {
        names.len()
    }
    // verus-boundary ebf78d78f096753137be53627af40b469506107cd11647b5149710d1231ddf19 Encode the assembly object from its group and original JSON origins.
    fn assembled(group: &str, origins: &Value) -> Value {
        json!({"group":group,"origins":origins})
    }
    // verus-boundary 4a32288551577d255f74e647357c39ab6a0e4a32df5b44c2846da4e8d9d84178 Compare decoded JSON values with their original structural equality.
    fn equal(a: &Value, b: &Value) -> bool {
        a == b
    }
    // verus-boundary 15946c6ea858017382cfd675c89f5569219582120eadf74a36d01e33a69f9c82 Extract an unsigned JSON integer without numeric coercion.
    fn unsigned(v: &Value) -> Option<u64> {
        v.as_u64()
    }
    // verus-boundary ce87e9969fba448ee00ec9e65949f5cc6baa9bfd826e58c13fb5e1bf20a7f0b8 Independently observe the physical archive path during the full inventory pass.
    fn staged(&self, p: &str) -> bool {
        self.join(p).is_file()
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn descriptor<S:Directory>(index:&Catalog<S::Json>,name:Seq<char>)->Checked<S,&Shard<S::Json>>{
    match S::entry(&index.targets,name){
        None=>Err(S::problem(NO_TARGET@)),
        Some(t)=>match S::entry(&index.shards,t.shard@){
            None=>Err(S::problem(NO_SHARD@)),
            Some(s)=>if index.publication.kind@=="compiler"@ && s.artifact_kind@=="compiler"@
                    && crate::digest_bytes(vstd::utf8::encode_utf8(s.sha256@)){Ok(s)}
                else{Err(S::problem(IDENTITY@))},
        },
    }
}
spec fn provenance<S:Directory>(shard:&Shard<S::Json>,rows:Seq<&Row<S::Json>>)->Checked<S,()>{
    match shard.origins{
        None=>Ok(()),
        Some(origins)=>match shard.group{
            None=>Err(S::problem(NO_GROUP@)),
            Some(g)=>if rows.len()>0 && rows[0].compiler_assembly==Some(S::assembly(g@,&origins)){Ok(())}
                else{Err(S::problem(ASSEMBLY@))},
        },
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==descriptor::<S>(index,name@)))]
fn select<'a, S: Directory>(
    index: &'a Catalog<S::Json>,
    name: &str,
) -> Checked<S, &'a Shard<S::Json>> {
    let Some(t) = S::lookup(&index.targets, name) else {
        return Err(S::err(NO_TARGET));
    };
    let Some(shard) = S::lookup(&index.shards, t.shard.as_str()) else {
        return Err(S::err(NO_SHARD));
    };
    if index.publication.kind.as_str() != "compiler"
        || shard.artifact_kind.as_str() != "compiler"
        || !crate::digest(shard.sha256.as_str())
    {
        return Err(S::err(IDENTITY));
    }
    Ok(shard)
}
// Consume one physical key per entry. Duplicate index names cannot satisfy a second lookup.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==exact(S::owners(table),xs@)))]
fn members_match<S: Directory>(table: &Table<S::Json>, xs: &[String]) -> bool {
    let mut names = S::names(table);
    if S::count(&names) != xs.len() {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),exact(S::owners(table),xs@)==consumed(S::paths(&names),xs@.skip(i as int)),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=xs@.skip(i as int);
            assert(remaining[0]==xs@[i as int]);
            assert(remaining.drop_first()==xs@.skip(i as int+1));
        }
        if !S::take(&mut names, xs[i].as_str()) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==provenance::<S>(shard,rows@)))]
fn assembly<S: Directory>(shard: &Shard<S::Json>, rows: &[&Row<S::Json>]) -> Checked<S, ()> {
    if let Some(origins) = &shard.origins {
        let Some(group) = &shard.group else {
            return Err(S::err(NO_GROUP));
        };
        let expected = S::assembled(group.as_str(), origins);
        if rows.is_empty() {
            return Err(S::err(ASSEMBLY));
        }
        let Some(actual) = &rows[0].compiler_assembly else {
            return Err(S::err(ASSEMBLY));
        };
        if !S::equal(actual, &expected) {
            return Err(S::err(ASSEMBLY));
        }
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn segment(s:Seq<u8>,i:int,j:int)->bool{
    i<j && !(j==i+1 && s[i]==46) && !(j==i+2 && s[i]==46 && s[i+1]==46)
}
spec fn safe(s:Seq<u8>,i:int,j:int)->bool decreases s.len()-j{
    if j>=s.len(){segment(s,i,j)}
    else if s[j]==47{segment(s,i,j) && safe(s,j+1,j+1)}
    else{safe(s,i,j+1)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires i<=j<=s.len(),ensures ok==segment(s@,i as int,j as int)))]
fn component(s: &[u8], i: usize, j: usize) -> bool {
    i < j && !(j - i == 1 && s[i] == b'.') && !(j - i == 2 && s[i] == b'.' && s[i + 1] == b'.')
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==safe(s@,0,0)))]
fn relative_path(s: &[u8]) -> bool {
    let mut start = 0;
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant start<=j<=s.len(),safe(s@,0,0)==safe(s@,start as int,j as int),
        decreases s.len()-j,
    ))]
    while j < s.len() {
        if s[j] == b'/' {
            if !component(s, start, j) {
                return false;
            }
            start = j + 1;
        }
        j += 1;
    }
    component(s, start, j)
}

#[cfg(verus_keep_ghost)]
verus! {
type Paths=Set<Seq<char>>;
spec fn checked_files<S:Directory>(s:&S,seen:Paths,files:Seq<String>)->Option<Paths>
    decreases files.len(){
    if files.len()==0{Some(seen)}else{
        let p=files[0]@;
        if safe(vstd::utf8::encode_utf8(p),0,0) && !seen.contains(p) && s.physical(p){
            checked_files(s,seen.insert(p),files.drop_first())
        }else{None}
    }
}
spec fn checked_rows<S:Directory>(s:&S,seen:Paths,rows:Seq<&Row<S::Json>>)->Option<Paths>
    decreases rows.len(){
    if rows.len()==0{Some(seen)}
    else{match checked_files(s,seen,rows[0].paths@){
        Some(paths)=>checked_rows(s,paths,rows.drop_first()),
        None=>None,
    }}
}
spec fn complete<S:Directory>(s:&S,rows:Seq<&Row<S::Json>>,reply:&S::Json)->Checked<S,()>{
    match checked_rows(s,Set::empty().insert(MANIFEST@),rows){
        None=>Err(S::problem(UNSAFE@)),
        Some(names)=>match S::number(S::value(reply,"members"@)){
            Some(n) if n==names.len()=>Ok(()),
            _=>Err(S::problem(CONTENTS@)),
        }
    }
}
spec fn selected<'a,S:Directory>(stage:&S,table:&'a Table<S::Json>,shard:&Shard<S::Json>,reply:&S::Json,name:&str)->Checked<S,&'a Row<S::Json>>{
    let rows=S::ordered(table);
    if !exact(S::owners(table),shard.members@){Err(S::problem(MEMBERS@))}
    else{match provenance::<S>(shard,rows){
        Err(e)=>Err(e),
        Ok(())=>match S::entry(table,name@){
            None=>Err(S::problem(ABSENT@)),
            Some(m)=>match ordinary_result(name,m,stage){
                Err(e)=>Err(e),
                Ok(())=>match complete(stage,rows,reply){
                    Err(e)=>Err(e), Ok(())=>Ok(m),
                }
            }
        },
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    (if ok{Some(S::paths(final(names)))}else{None})==checked_files(stage,S::paths(old(names)),xs@)))]
fn check_files<'a, S: Directory>(stage: &S, names: &mut Names<'a>, xs: &'a [String]) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),
            checked_files(stage,S::paths(old(names)),xs@)==checked_files(stage,S::paths(names),xs@.skip(i as int)),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=xs@.skip(i as int);
            assert(remaining[0]==xs@[i as int]);
            assert(remaining.drop_first()==xs@.skip(i as int+1));
        }
        let p = xs[i].as_str();
        if !relative_path(p.as_bytes()) || !S::insert(names, p) || !stage.staged(p) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==complete(stage,rows@,reply)))]
fn inventory<S: Directory>(stage: &S, rows: &[&Row<S::Json>], reply: &S::Json) -> Checked<S, ()> {
    let mut names = S::empty_names();
    S::insert(&mut names, MANIFEST);
    #[cfg(verus_keep_ghost)]
    proof! {assert(rows@.skip(0)==rows@);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),
            checked_rows(stage,Set::empty().insert(MANIFEST@),rows@)==checked_rows(stage,S::paths(&names),rows@.skip(i as int)),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=rows@.skip(i as int);
            assert(remaining[0]==rows@[i as int]);
            assert(remaining.drop_first()==rows@.skip(i as int+1));
        }
        if !check_files(stage, &mut names, rows[i].paths.as_slice()) {
            return Err(S::err(UNSAFE));
        }
        i += 1;
    }
    let Some(n) = S::unsigned(S::at(reply, "members")) else {
        return Err(S::err(CONTENTS));
    };
    if n != S::count(&names) as u64 {
        return Err(S::err(CONTENTS));
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==selected(stage,table,shard,reply,name)))]
fn validate<'a, S: Directory>(
    stage: &S,
    table: &'a Table<S::Json>,
    shard: &Shard<S::Json>,
    reply: &S::Json,
    name: &str,
) -> Checked<S, &'a Row<S::Json>> {
    if !members_match::<S>(table, shard.members.as_slice()) {
        return Err(S::err(MEMBERS));
    }
    let rows = S::rows(table);
    assembly::<S>(shard, rows.as_slice())?;
    let Some(member) = S::lookup(table, name) else {
        return Err(S::err(ABSENT));
    };
    ordinary_paths(name, member, stage)?;
    inventory(stage, rows.as_slice(), reply)?;
    Ok(member)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Installer:Cache{
    type Stage:Directory<Json=Self::Json,Error=Self::Fault>;
    spec fn stage(path:&Self::Path)->Self::Stage;
    spec fn literal(word:&str)->&Self::Arg;
    spec fn os(p:&Self::Path)->&Self::Arg;
    spec fn archive(n:u64,hash:Seq<char>,file:Seq<char>,limit:u64)->Self::Json;
    spec fn group(name:Seq<char>,paths:Seq<String>)->Self::Json;
    spec fn restored(name:Seq<char>)->Self::Json;
    fn directory(p:&Self::Path)->(d:Self::Stage) ensures d==Self::stage(p);
    fn word(s:&str)->(r:&Self::Arg) ensures r==Self::literal(s);
    fn arg(p:&Self::Path)->(r:&Self::Arg) ensures r==Self::os(p);
    fn unpack_request(n:u64,hash:&str,file:&str,limit:u64)->(r:Self::Json) ensures r==Self::archive(n,hash@,file@,limit);
    fn install_request(name:&str,paths:&[String])->(r:Self::Json) ensures r==Self::group(name@,paths@);
    fn singleton(name:&str)->(r:Self::Json) ensures r==Self::restored(name@);
}
spec fn unpacked<S:Installer>(io:S,exe:&S::Path,archive:&S::Path,stage:&S::Path,shard:&Shard<S::Json>)->(S,Answer<S,S::Json>){
    let args=seq![S::literal("unpack-files"),S::literal("--archive"),S::os(archive),S::literal("--output"),S::os(stage)];
    exchange(io,*exe,args,S::archive(shard.bytes,shard.sha256@,MANIFEST@,134217728))
}
spec fn installed<S:Installer>(io:S,exe:&S::Path,stage:&S::Path,dest:&S::Path,name:&str,paths:Seq<String>)->(S,Answer<S,()>){
    let args=seq![S::literal("install-groups"),S::literal("--stage"),S::os(stage),S::literal("--host-root"),S::os(dest)];
    let (end,reply)=exchange(io,*exe,args,S::group(name@,paths));
    (end,match reply{
        Err(e)=>Err(e),
        Ok(v)=>if *S::Stage::value(&v,"restored"@)==S::restored(name@){Ok(())}else{Err(S::error(CONFLICT@))},
    })
}
spec fn installation<S:Installer>(io:S,index:&Catalog<S::Json>,name:&str,archive:&S::Path,stage:&S::Path,dest:&S::Path,exe:&S::Path)->(S,Answer<S,()>){
    match descriptor::<S::Stage>(index,name@){
        Err(e)=>(io,Err(e)),
        Ok(shard)=>{
            let (next,reply)=unpacked(io,exe,archive,stage,shard);
            let dir=S::stage(stage);
            match reply{
                Err(e)=>(next,Err(e)),
                Ok(v)=>match dir.manifest(MANIFEST@){
                    Err(e)=>(next,Err(e)),
                    Ok(table)=>match selected(&dir,&table,shard,&v,name){
                        Err(e)=>(next,Err(e)),
                        Ok(member)=>installed(next,exe,stage,dest,name,member.paths@),
                    },
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Installer: Cache {
    type Stage: Directory<Json = Self::Json, Error = Self::Fault>;
    fn directory(p: &Self::Path) -> Self::Stage;
    fn word(s: &str) -> &Self::Arg;
    fn arg(p: &Self::Path) -> &Self::Arg;
    fn unpack_request(n: u64, hash: &str, file: &str, limit: u64) -> Self::Json;
    fn install_request(name: &str, paths: &[String]) -> Self::Json;
    fn singleton(name: &str) -> Self::Json;
}
#[cfg(not(verus_keep_ghost))]
impl Installer for Native {
    type Stage = std::path::PathBuf;
    // verus-boundary 3ff92e652bac78284a3f5c304a1170d4b74b98845bb3335228477ac4b53f5f26 Retain the original native directory bytes for staged filesystem reads.
    fn directory(p: &Path) -> Self::Stage {
        p.to_owned()
    }
    // verus-boundary 7071c297a858e614d0d689fa13fb7e29acedf0b1facf8edfd800630f57d06cda Expose a literal flag or command in native argument encoding.
    fn word(s: &str) -> &Self::Arg {
        s.as_ref()
    }
    // verus-boundary 0fc6d6b8178f9749e872d63a69b3e8553e20007287b077e60f9fd98398c9df98 Borrow native path bytes without Unicode conversion.
    fn arg(p: &Path) -> &Self::Arg {
        p.as_os_str()
    }
    // verus-boundary 02ad8d30347e38f20cb0ea92019a05c8f4164332064a5011aaf58240a8fb207a Serialize unpack fields using the original Chrono JSON schema.
    fn unpack_request(n: u64, hash: &str, file: &str, limit: u64) -> Value {
        json!({"bytes":n,"sha256":hash,"manifest_path":file,"manifest_max_bytes":limit})
    }
    // verus-boundary 32e0b7dbdd98b2455b6d3da8ed61433f91f84594825258a8e705073a68655ee2 Encode the single selected group with its original ordered path array.
    fn install_request(name: &str, paths: &[String]) -> Value {
        json!({"groups":[{"id":name,"paths":paths}]})
    }
    // verus-boundary 71ed0df32a6438a14cb870466fe744f9171c01340f8f1b2022f3b4ab1cd1f1a0 Encode a one-name JSON array for comparison to a restoration reply.
    fn singleton(name: &str) -> Value {
        json!([name])
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==unpacked(*old(io),exe,archive,stage,shard)))]
fn unpack<S: Installer>(
    io: &mut S,
    exe: &S::Path,
    archive: &S::Path,
    stage: &S::Path,
    shard: &Shard<S::Json>,
) -> Answer<S, S::Json> {
    chrono(
        io,
        exe,
        &[
            S::word("unpack-files"),
            S::word("--archive"),
            S::arg(archive),
            S::word("--output"),
            S::arg(stage),
        ],
        S::unpack_request(
            shard.bytes,
            shard.sha256.as_str(),
            MANIFEST,
            128 * 1024 * 1024,
        ),
    )
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==installed(*old(io),exe,stage,dest,name,paths@)))]
fn install_group<S: Installer>(
    io: &mut S,
    exe: &S::Path,
    stage: &S::Path,
    dest: &S::Path,
    name: &str,
    paths: &[String],
) -> Answer<S, ()> {
    let result = chrono(
        io,
        exe,
        &[
            S::word("install-groups"),
            S::word("--stage"),
            S::arg(stage),
            S::word("--host-root"),
            S::arg(dest),
        ],
        S::install_request(name, paths),
    )?;
    if !S::Stage::equal(S::Stage::at(&result, "restored"), &S::singleton(name)) {
        return Err(S::fail(CONFLICT));
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(io),r)==installation(*old(io),index,name,archive,stage,dest,exe)))]
fn install_with<S: Installer>(
    io: &mut S,
    index: &Catalog<S::Json>,
    name: &str,
    archive: &S::Path,
    stage: &S::Path,
    dest: &S::Path,
    exe: &S::Path,
) -> Answer<S, ()> {
    let shard = select::<S::Stage>(index, name)?;
    let reply = unpack(io, exe, archive, stage, shard)?;
    let dir = S::directory(stage);
    let table = dir.read_manifest(MANIFEST)?;
    let member = validate(&dir, &table, shard, &reply, name)?;
    install_group(io, exe, stage, dest, name, member.paths.as_slice())
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 68f0401b7896850b8a6e6ac0930f0f4036f25184f890aeb5d42db49ca8bf806a Connect the native path API and admitted index to the verified installation sequence.
pub(crate) fn install(
    index: &Index,
    name: &str,
    archive: &Path,
    stage: &Path,
    destination: &Path,
    executable: &Path,
) -> Result<()> {
    install_with(
        &mut Native,
        index,
        name,
        archive,
        stage,
        destination,
        executable,
    )
}
#[cfg(any(test, verus_keep_ghost))]
const INSTALL_FIXTURES: &str = include_str!("../tests/install.py");

#[cfg(test)]
#[test]
fn binds_products_to_the_lake_trace_from_the_command_suite() {
    use std::fs;

    let outputs: Value = crate::fixture_json(INSTALL_FIXTURES, "INSTALL_OUTPUTS = ");
    let stage = std::env::temp_dir().join(format!("lean-cache-shard-{}", std::process::id()));
    fs::create_dir(&stage).unwrap();
    let result = (|| {
        fs::create_dir_all(stage.join("lib/lean/D5")).unwrap();
        fs::create_dir_all(stage.join("ir/D5")).unwrap();
        let trace = "lib/lean/D5/Example.trace";
        fs::write(stage.join(trace), json!({"outputs": outputs}).to_string()).unwrap();
        let mut paths = vec![trace.to_owned()];
        for (suffix, output) in [
            ("olean", &outputs["o"][0]),
            ("ilean", &outputs["i"]),
            ("c", &outputs["c"]),
        ] {
            let directory = if suffix == "c" { "ir" } else { "lib/lean" };
            let product = format!("{directory}/D5/Example.{suffix}");
            let sidecar = format!("{product}.hash");
            let (hash, _) = output.as_str().unwrap().split_once('.').unwrap();
            fs::write(stage.join(&product), b"Lean product").unwrap();
            fs::write(stage.join(&sidecar), hash).unwrap();
            paths.extend([product, sidecar]);
        }
        let member: Member = serde_json::from_value(json!({"build": ".", "paths": paths})).unwrap();
        let admitted = ordinary_paths("D5.Example", &member, &stage);
        fs::write(stage.join("ir/D5/Example.c.hash"), b"0000000000000000").unwrap();
        (admitted, ordinary_paths("D5.Example", &member, &stage))
    })();
    fs::remove_dir_all(stage).unwrap();
    assert!(result.0.is_ok(), "{:?}", result.0);
    assert_eq!(
        result.1.unwrap_err().to_string(),
        "compiler product differs from its Lake trace"
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    use std::collections::VecDeque;
    use std::ffi::{OsStr, OsString};
    use std::path::PathBuf;

    #[derive(Default)]
    struct Calls {
        fail: Option<&'static str>,
        argv: Vec<(PathBuf, Vec<OsString>)>,
        requests: Vec<Vec<u8>>,
        waits: usize,
        replies: VecDeque<(bool, Vec<u8>)>,
    }
    struct Input(std::rc::Rc<()>);
    impl Cache for Calls {
        type Path = Path;
        type Arg = OsStr;
        type Json = Value;
        type Fault = Box<dyn Error>;
        type Pipe = Input;
        type Child = std::rc::Weak<()>;
        type Status = bool;
        fn fail(reason: &'static str) -> Self::Fault {
            reason.into()
        }
        fn start(
            &mut self,
            program: &Path,
            args: &[&OsStr],
        ) -> Result<(Self::Child, Option<Input>)> {
            self.argv.push((
                program.to_owned(),
                args.iter().map(|a| a.to_os_string()).collect(),
            ));
            if self.fail == Some("spawn") {
                return Err("spawn".into());
            }
            let pipe = Input(std::rc::Rc::new(()));
            Ok((
                std::rc::Rc::downgrade(&pipe.0),
                (self.fail != Some("pipe")).then_some(pipe),
            ))
        }
        fn encode(v: &Value) -> Result<Vec<u8>> {
            if v == "fail encoding" {
                return Err("encode".into());
            }
            Native::encode(v)
        }
        fn write(&mut self, _pipe: Input, bytes: &[u8]) -> Result<()> {
            self.requests.push(bytes.to_owned());
            if matches!(self.fail, Some("write" | "both")) {
                return Err("write".into());
            }
            Ok(())
        }
        fn wait(&mut self, child: Self::Child) -> Result<(bool, Vec<u8>)> {
            assert!(child.upgrade().is_none(), "stdin must close before wait");
            self.waits += 1;
            if matches!(self.fail, Some("wait" | "both")) {
                return Err("wait".into());
            }
            Ok(self.replies.pop_front().expect("unexpected wait"))
        }
        fn success(status: &bool) -> bool {
            *status
        }
        fn status_error(_: bool) -> Self::Fault {
            "status".into()
        }
        fn decode(bytes: &[u8]) -> Result<Value> {
            Native::decode(bytes)
        }
    }
    #[test]
    fn chrono_forwards_native_arguments_exact_json_and_closes_stdin_before_wait() {
        use std::os::unix::ffi::OsStrExt;
        let mut io = Calls::default();
        let p = Path::new(OsStr::from_bytes(b"chrono \xff"));
        let path = OsStr::from_bytes(b"dest\xfd");
        io.replies.push_back((true, br#"{"done":true}"#.to_vec()));
        let v = chrono(
            &mut io,
            p,
            &["install-groups".as_ref(), path],
            json!({"id":"x\n"}),
        )
        .unwrap();
        assert_eq!(
            io.argv,
            [(
                p.to_owned(),
                vec![OsString::from("install-groups"), path.to_owned()]
            )]
        );
        assert_eq!(io.requests, [br#"{"id":"x\n"}"#.to_vec()]);
        assert_eq!(io.waits, 1);
        assert_eq!(v, json!({"done":true}));
    }
    #[test]
    fn chrono_stops_before_wait_on_spawn_pipe_or_encoding_failure() {
        for (fail, want) in [
            ("spawn", "spawn"),
            ("pipe", "missing Chrono stdin"),
            ("encode", "encode"),
        ] {
            let mut io = Calls {
                fail: Some(fail),
                ..Default::default()
            };
            let err =
                chrono(&mut io, Path::new("chrono"), &[], json!("fail encoding")).unwrap_err();
            assert_eq!(err.to_string(), want);
            assert_eq!(io.argv.len(), 1);
            assert!(io.requests.is_empty());
            assert_eq!(io.waits, 0);
        }
    }
    #[test]
    fn chrono_prefers_wait_then_write_then_status_over_invalid_json() {
        for (fail, want) in [
            ("both", "wait"),
            ("wait", "wait"),
            ("write", "write"),
            ("nonzero", "status"),
        ] {
            let mut io = Calls {
                fail: Some(fail),
                ..Default::default()
            };
            io.replies.push_back((false, vec![0xff]));
            let err = chrono(&mut io, Path::new("c"), &[], Value::Null).unwrap_err();
            assert_eq!(err.to_string(), want);
            assert_eq!(io.requests, [b"null".to_vec()]);
            assert_eq!(io.waits, 1);
        }
    }
    #[test]
    fn chrono_decodes_the_whole_response_only_after_success() {
        use std::os::unix::process::ExitStatusExt;
        let exit = std::process::ExitStatus::from_raw(7 << 8);
        assert!(!Native::success(&exit));
        assert_eq!(
            Native::status_error(exit).to_string(),
            format!("Chrono cache exited with {exit}")
        );
        for bytes in [b"true false".to_vec(), vec![0xff], vec![]] {
            let mut io = Calls::default();
            io.replies.push_back((true, bytes));
            assert!(
                chrono(&mut io, Path::new("c"), &[], Value::Null)
                    .unwrap_err()
                    .is::<serde_json::Error>()
            );
            assert_eq!(io.waits, 1);
        }
    }

    use std::fs;
    const HASH: &str = "0123456789abcdef";
    const MOD: &str = "9.M_2";
    const TRACE: &str = "lib/lean/9/M_2.trace";

    struct Stage(PathBuf);
    impl Drop for Stage {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
    impl Stage {
        fn new() -> Self {
            static ID: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
            let path = std::env::temp_dir().join(format!(
                "lean-shard-test-{}-{}",
                std::process::id(),
                ID.fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            ));
            fs::create_dir(&path).unwrap();
            Self(path)
        }
        fn put(&self, path: &str, data: impl AsRef<[u8]>) {
            let p = self.0.join(path);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, data).unwrap();
        }
        fn outputs(&self, out: &Value) {
            self.put(TRACE, json!({"outputs":out}).to_string());
        }
        fn check(&self, row: &Value) -> Result<()> {
            let typed: Member = serde_json::from_value(row.clone())?;
            ordinary_paths(MOD, &typed, &self.0)
        }
        fn rejected(&self, row: &Value, msg: &str) {
            assert_eq!(self.check(row).unwrap_err().to_string(), msg);
        }
        fn fixture(modern: bool, optional: u8) -> (Self, Value, Value) {
            let stage = Self::new();
            let mut files = vec![TRACE.to_owned()];
            let mut out = json!({"o":["0123456789abcdef.olean"],"i":"0123456789abcdef.ilean","c":"0123456789abcdef.c"});
            let mut paths = vec!["lib/lean/9/M_2.olean", "lib/lean/9/M_2.ilean", "ir/9/M_2.c"];
            if modern {
                out["m"] = json!(true);
                out["o"] = json!([
                    "0123456789abcdef.olean",
                    "0123456789abcdef.olean.server",
                    "0123456789abcdef.olean.private"
                ]);
                paths.extend([
                    "lib/lean/9/M_2.olean.server",
                    "lib/lean/9/M_2.olean.private",
                ]);
            }
            for (mask, key, suffix, p) in [
                (1, "rs", "ir.sig", "lib/lean/9/M_2.ir.sig"),
                (2, "r", "ir", "lib/lean/9/M_2.ir"),
                (4, "b", "bc", "ir/9/M_2.bc"),
            ] {
                if optional & mask != 0 {
                    out[key] = json!(format!("{HASH}.{suffix}"));
                    paths.push(p);
                }
            }
            stage.outputs(&out);
            for path in paths {
                let hash = format!("{path}.hash");
                stage.put(path, b"");
                stage.put(&hash, HASH);
                files.push(path.to_owned());
                files.push(hash);
            }
            files.reverse();
            (stage, json!({"build":".","paths":files}), out)
        }
    }
    #[test]
    fn ordinary_names_accept_digits_and_underscores_but_not_empty_or_unsafe_components() {
        for n in ["0", "8.A.1", "A.0", "_._", "D5.Example", MOD] {
            assert!(module_name(n.as_bytes()), "{n}");
        }
        for n in [
            "", ".", "..A", "A.", "A..B", "a b", "a/b", "A@", "中", "M\n", "x-y",
        ] {
            assert!(!module_name(n.as_bytes()), "{n}");
        }
    }
    #[test]
    fn ordinary_layout_rejects_special_builds_plugins_and_reports_before_opening_the_trace() {
        let stage = Stage::new();
        let row = json!({"build":".","paths":[]});
        for (k, v) in [
            ("build", json!("")),
            ("extra_builds", json!(["."])),
            ("plugin_input", json!(true)),
            ("report", json!(true)),
        ] {
            let mut changed = row.clone();
            changed[k] = v;
            stage.rejected(&changed, "unsupported compiler module layout");
        }
        assert_eq!(
            stage
                .check(&row)
                .unwrap_err()
                .downcast::<std::io::Error>()
                .unwrap()
                .kind(),
            std::io::ErrorKind::NotFound
        );
        stage.put(TRACE, b"!");
        assert!(stage.check(&row).unwrap_err().is::<serde_json::Error>());
    }
    #[test]
    fn ordinary_products_require_exact_olean_counts_and_only_boolean_true_means_module() {
        let (stage, row, mut out) = Stage::fixture(false, 0);
        for v in [json!("true"), json!(false), json!(1), Value::Null] {
            out["m"] = v;
            stage.outputs(&out);
            stage.check(&row).unwrap();
        }
        for v in [json!({}), json!({"o":null}), json!({"o":"bad"})] {
            stage.outputs(&v);
            stage.rejected(&row, "missing Lake olean outputs");
        }
        for v in [
            json!({"o":[]}),
            json!({"o":[1,2]}),
            json!({"m":true,"o":[1]}),
            json!({"m":true,"o":[1,2,3,4]}),
        ] {
            stage.outputs(&v);
            stage.rejected(&row, "invalid Lake olean outputs");
        }
    }
    #[test]
    fn ordinary_products_bind_both_layouts_and_each_combination_of_optional_outputs() {
        for modern in [false, true] {
            for mask in 0..8 {
                let (stage, row, _) = Stage::fixture(modern, mask);
                stage.check(&row).unwrap();
            }
        }
    }
    #[test]
    fn ordinary_descriptions_distinguish_absence_from_null_and_preserve_product_order() {
        let (stage, row, out) = Stage::fixture(true, 0);
        for k in ["i", "c", "rs", "r", "b"] {
            let mut o = out.clone();
            o[k] = Value::Null;
            stage.outputs(&o);
            stage.rejected(&row, "invalid compiler output in Lake trace");
        }
        let mut o = out;
        o["o"].as_array_mut().unwrap().swap(1, 2);
        stage.outputs(&o);
        stage.rejected(&row, "invalid compiler output in Lake trace");
        stage.put("lib/lean/9/M_2.olean.hash", "!");
        stage.rejected(&row, "compiler product differs from its Lake trace");
    }
    #[test]
    fn ordinary_hash_is_sixteen_lower_hex_bytes_followed_by_the_exact_dot_and_suffix() {
        for s in [
            "0123456789abcde.olean",
            "00123456789abcdef.olean",
            "0123456789abcdeF.olean",
            "0123456789abcdeg.olean",
            "0123456789abcdefolean",
            "0123456789abcdef.olean.",
            "0123456789abcdef.ilean",
            "0123456789abcdef..olean",
            "123456789abcdeé.olean",
        ] {
            assert!(hash_of::<PathBuf>(&json!(s), "olean").is_none(), "{s}");
        }
        assert_eq!(
            hash_of::<PathBuf>(&json!("0123456789abcdef.olean"), "olean"),
            Some(HASH)
        );
        assert!(hash_of::<PathBuf>(&json!(1), "olean").is_none());
    }
    #[test]
    fn ordinary_sidecars_match_exact_bytes_and_precede_the_product_file_check() {
        let (stage, row, _) = Stage::fixture(false, 0);
        let f = stage.0.join("ir/9/M_2.c");
        let side = "ir/9/M_2.c.hash";
        for bad in ["0123456789abcdef\n", "0123456789abcde0", ""] {
            stage.put(side, bad);
            stage.rejected(&row, "compiler product differs from its Lake trace");
        }
        fs::remove_file(&f).unwrap();
        fs::remove_file(stage.0.join(side)).unwrap();
        assert_eq!(
            stage
                .check(&row)
                .unwrap_err()
                .downcast::<std::io::Error>()
                .unwrap()
                .kind(),
            std::io::ErrorKind::NotFound
        );
        stage.put(side, HASH);
        stage.rejected(&row, "compiler product differs from its Lake trace");
        fs::create_dir(&f).unwrap();
        stage.rejected(&row, "compiler product differs from its Lake trace");
    }
    #[test]
    fn ordinary_ownership_allows_reordering_but_rejects_duplicates_extra_and_missing_products() {
        let (stage, row, _) = Stage::fixture(false, 0);
        stage.check(&row).unwrap();
        let mut copy = row.clone();
        copy["paths"][0] = copy["paths"][1].clone();
        stage.rejected(
            &copy,
            "archive owner paths differ from the Lake module outputs",
        );
        let mut extra = row.clone();
        extra["paths"].as_array_mut().unwrap().push(json!("unused"));
        stage.rejected(
            &extra,
            "archive owner paths differ from the Lake module outputs",
        );
        let mut missing = row.clone();
        assert_eq!(
            missing["paths"].as_array_mut().unwrap().pop(),
            Some(json!(TRACE))
        );
        stage.rejected(
            &missing,
            "archive owner paths differ from the Lake module outputs",
        );
    }
    #[test]
    fn ordinary_json_preserves_member_type_diagnostics_and_original_defaults() {
        let err = serde_json::from_slice::<Member>(b"null").err().unwrap();
        assert_eq!(
            err.to_string(),
            "invalid type: null, expected struct Member at line 1 column 4"
        );
        let member: Member = serde_json::from_value(json!({"build":".","paths":[]})).unwrap();
        assert!(
            member.extra_builds.is_empty()
                && !member.plugin_input
                && !member.report
                && member.compiler_assembly.is_none()
        );
    }

    impl Installer for Calls {
        type Stage = PathBuf;
        fn directory(p: &Path) -> Self::Stage {
            Native::directory(p)
        }
        fn word(s: &str) -> &OsStr {
            Native::word(s)
        }
        fn arg(p: &Path) -> &OsStr {
            Native::arg(p)
        }
        fn unpack_request(n: u64, hash: &str, file: &str, limit: u64) -> Value {
            Native::unpack_request(n, hash, file, limit)
        }
        fn install_request(name: &str, paths: &[String]) -> Value {
            Native::install_request(name, paths)
        }
        fn singleton(name: &str) -> Value {
            Native::singleton(name)
        }
    }
    struct Archive {
        stage: Stage,
        table: Value,
        index: Value,
        unpacked: Value,
        installed: Value,
    }
    impl Archive {
        fn new() -> Self {
            let (stage, member, _) = Stage::fixture(false, 0);
            stage.put("other/file", b"rest");
            Self {
                stage,
                table: json!({
                    "0":{"build":"other","paths":["other/file"],"compiler_assembly":{"group":"g","origins":["p","q"]}},
                    "Z":{"build":".","paths":[]},
                    "9.M_2":member
                }),
                index: json!({"schema":"lean-module-shards-v1","kind":"compiler","version":"v1","source":"S","mathlib":"M",
                    "targets":{"9.M_2":{"key":"k","shard":"part"}},
                    "shards":{"part":{"members":["Z","9.M_2","0"],"artifact_kind":"compiler","sha256":"ab".repeat(32),"bytes":17,"origins":["p","q"],"group":"g"}}
                }),
                unpacked: json!({"members":9}),
                installed: json!({"restored":["9.M_2"]}),
            }
        }
        fn calls(&self) -> Calls {
            let mut calls = Calls::default();
            calls
                .replies
                .push_back((true, serde_json::to_vec(&self.unpacked).unwrap()));
            calls
                .replies
                .push_back((true, serde_json::to_vec(&self.installed).unwrap()));
            calls
        }
        fn run(&self, io: &mut Calls) -> Result<()> {
            use std::os::unix::ffi::OsStrExt;
            install_with(
                io,
                &serde_json::from_value(self.index.clone())?,
                MOD,
                Path::new(OsStr::from_bytes(b"archive\xff")),
                &self.stage.0,
                Path::new(OsStr::from_bytes(b"dest\xfe")),
                Path::new("chrono"),
            )
        }
        fn check(&self, error: Option<&str>, n: usize) -> Calls {
            self.stage.put("shard-members.json", self.table.to_string());
            let mut io = self.calls();
            let got = self.run(&mut io).err().map(|e| e.to_string());
            assert_eq!(got.as_deref(), error);
            assert_eq!(io.argv.len(), n);
            assert_eq!(io.requests.len(), n);
            assert_eq!(io.waits, n);
            io
        }
    }
    #[test]
    fn install_checks_target_then_descriptor_then_compiler_identity_before_spawn() {
        let mut a = Archive::new();
        a.index["kind"] = json!("report");
        a.index["targets"][MOD]["shard"] = json!("no");
        a.check(Some("shard missing from compiler index"), 0);
        a.index["targets"] = json!({});
        a.check(Some("module missing from compiler index"), 0);
        for (k, v) in [
            ("kind", json!("report")),
            ("artifact_kind", json!("report")),
            ("sha256", json!("AB".repeat(32))),
            ("sha256", json!("abc")),
        ] {
            let mut b = Archive::new();
            if k == "kind" {
                b.index[k] = v;
            } else {
                b.index["shards"]["part"][k] = v;
            }
            b.check(Some("invalid compiler shard identity"), 0);
        }
    }
    #[test]
    fn install_unpacks_before_reading_the_staged_manifest_and_preserves_each_error() {
        let a = Archive::new();
        let mut io = a.calls();
        io.fail = Some("spawn");
        assert_eq!(a.run(&mut io).unwrap_err().to_string(), "spawn");
        let mut io = a.calls();
        io.replies[0] = (false, b"wrong".to_vec());
        assert_eq!(a.run(&mut io).unwrap_err().to_string(), "status");
        assert_eq!(io.waits, 1);
        let mut io = a.calls();
        assert_eq!(
            a.run(&mut io)
                .unwrap_err()
                .downcast::<std::io::Error>()
                .unwrap()
                .kind(),
            std::io::ErrorKind::NotFound
        );
        assert_eq!(io.waits, 1);
        a.stage.put("shard-members.json", b"!");
        let mut io = a.calls();
        assert!(a.run(&mut io).unwrap_err().is::<serde_json::Error>());
        assert_eq!(io.waits, 1);
    }
    #[test]
    fn install_binds_native_unpack_parameters_and_submits_only_the_ordered_target_group() {
        use std::os::unix::ffi::OsStringExt;
        let a = Archive::new();
        let calls = a.check(None, 2);
        assert_eq!(
            calls.argv,
            [
                (
                    PathBuf::from("chrono"),
                    vec![
                        "unpack-files".into(),
                        "--archive".into(),
                        OsString::from_vec(b"archive\xff".to_vec()),
                        "--output".into(),
                        a.stage.0.clone().into_os_string()
                    ]
                ),
                (
                    PathBuf::from("chrono"),
                    vec![
                        "install-groups".into(),
                        "--stage".into(),
                        a.stage.0.clone().into_os_string(),
                        "--host-root".into(),
                        OsString::from_vec(b"dest\xfe".to_vec())
                    ]
                )
            ]
        );
        assert_eq!(calls.requests,[
        serde_json::to_vec(&json!({"bytes":17,"sha256":"ab".repeat(32),"manifest_path":"shard-members.json","manifest_max_bytes":134217728})).unwrap(),
        serde_json::to_vec(&json!({"groups":[{"id":MOD,"paths":a.table[MOD]["paths"]}]})).unwrap()
    ]);
    }
    #[test]
    fn install_compares_distinct_members_before_group_and_target_checks() {
        let mut a = Archive::new();
        a.index["shards"]["part"]["group"] = Value::Null;
        for names in [
            json!(["Z", "9.M_2", "Z"]),
            json!(["Z", "9.M_2"]),
            json!(["Z", "9.M_2", "0", "Z"]),
            json!(["Z", "9.M_2", "x"]),
        ] {
            a.index["shards"]["part"]["members"] = names;
            a.check(Some("physical shard members differ from compiler index"), 1);
        }
        a.table.as_object_mut().unwrap().remove(MOD);
        a.index["shards"]["part"]["members"] = json!(["Z", "0"]);
        a.check(Some("missing compiler assembly group"), 1);
        a.index["shards"]["part"]["group"] = json!("g");
        a.check(Some("module absent from shard"), 1);
    }
    #[test]
    fn install_checks_assembly_on_the_first_sorted_manifest_key_only_when_origins_exist() {
        let mut a = Archive::new();
        a.table["Z"]["compiler_assembly"] = json!({"group":"bad"});
        a.table[MOD]["compiler_assembly"] = json!({"other":true});
        a.check(None, 2);
        let valid = a.table["0"]["compiler_assembly"].clone();
        a.table["Z"]["compiler_assembly"] = valid.clone();
        a.table[MOD]["compiler_assembly"] = valid;
        for wrong in [
            Value::Null,
            json!({"group":"g","origins":["q","p"]}),
            json!({"group":"h","origins":["p","q"]}),
            json!({"group":"g","origins":["p","q"],"extra":true}),
        ] {
            a.table["0"]["compiler_assembly"] = wrong;
            a.check(Some("physical compiler assembly differs from index"), 1);
        }
        a.index["shards"]["part"]["group"] = Value::Null;
        a.index["shards"]["part"]["origins"] = Value::Null;
        a.check(None, 2);
    }
    #[test]
    fn install_rejects_empty_assembly_before_target_and_accepts_no_empty_group_substitution() {
        let mut a = Archive::new();
        a.index["shards"]["part"]["members"] = json!([]);
        a.table = json!({});
        a.check(Some("physical compiler assembly differs from index"), 1);
        a.index["shards"]["part"]["origins"] = Value::Null;
        a.check(Some("module absent from shard"), 1);
    }
    #[test]
    fn install_requires_the_target_lake_trace_before_the_full_inventory_and_member_count() {
        let mut a = Archive::new();
        a.unpacked = Value::Null;
        a.table["Z"]["paths"] = json!(["../bad"]);
        a.table[MOD]["report"] = json!(true);
        a.check(Some("unsupported compiler module layout"), 1);
        a.table[MOD]["report"] = json!(false);
        a.stage.put("ir/9/M_2.c.hash", "bad");
        a.check(Some("compiler product differs from its Lake trace"), 1);
        a.stage.put("ir/9/M_2.c.hash", HASH);
        a.check(
            Some("duplicate, missing or unsafe compiler archive member"),
            1,
        );
    }
    #[test]
    fn install_path_segments_reject_only_empty_dot_and_parent_components() {
        for name in [
            "", "/", "/a", "a/", "a//b", ".", "..", "./b", "a/..", "a/./b", "a/../b",
        ] {
            assert!(!relative_path(name.as_bytes()), "{name}");
        }
        for name in [
            ".lean",
            "...",
            "a/..lean",
            "a/.hidden",
            "a/b/0",
            "a/λ",
            "a\\b",
            " x ",
        ] {
            assert!(relative_path(name.as_bytes()), "{name}");
        }
    }
    #[test]
    fn install_rejects_duplicates_unsafe_and_missing_paths_for_other_members_too() {
        let mut a = Archive::new();
        for paths in [
            json!(["shard-members.json"]),
            json!(["other/file"]),
            json!([TRACE]),
            json!(["other/./file"]),
            json!(["other//file"]),
            json!(["other/../other/file"]),
            json!(["missing"]),
            json!(["other"]),
        ] {
            a.table["Z"]["paths"] = paths;
            a.check(
                Some("duplicate, missing or unsafe compiler archive member"),
                1,
            );
        }
        a.stage.put("Z/file", b"");
        a.table["Z"]["paths"] = json!(["Z/file", "Z/file"]);
        a.check(
            Some("duplicate, missing or unsafe compiler archive member"),
            1,
        );
    }
    #[test]
    fn install_counts_every_staged_path_and_the_manifest_once_as_an_unsigned_integer() {
        let mut a = Archive::new();
        for n in [
            json!(8),
            json!(10),
            json!("9"),
            json!(9.0),
            json!(-1),
            Value::Null,
        ] {
            a.unpacked = json!({"members":n});
            a.check(
                Some("archive contents differ from indexed compiler paths"),
                1,
            );
        }
        a.unpacked = json!({"members":9,"other":[]});
        a.check(None, 2);
    }
    #[test]
    fn install_accepts_only_one_exact_restored_name_and_keeps_transport_failures() {
        let mut a = Archive::new();
        for restored in [
            json!([]),
            json!(["9.M_2", "Z"]),
            json!(["9.M_2", "9.M_2"]),
            json!("9.M_2"),
            json!(["9.m_2"]),
            Value::Null,
        ] {
            a.installed = json!({"restored":restored});
            a.check(
                Some("local compiler products conflict with the publication"),
                2,
            );
        }
        let mut io = a.calls();
        io.replies[1] = (false, b"malformed".to_vec());
        assert_eq!(a.run(&mut io).unwrap_err().to_string(), "status");
        assert_eq!(io.waits, 2);
    }
}
