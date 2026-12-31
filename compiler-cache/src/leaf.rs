#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(test)]
fn header_fixtures() -> &'static str {
    include_str!("../tests/leaf.py")
}

#[cfg(test)]
#[test]
fn accepts_only_the_ordinary_header_from_the_command_suite() {
    let mut imports: Vec<Import> = crate::fixture_json(header_fixtures(), "IMPLICIT_IMPORTS = ");
    assert!(ordinary_header(0, false, &imports));
    assert!(!ordinary_header(0, true, &imports));
    assert!(!ordinary_header(1, false, &imports));
    imports.reverse();
    assert!(!ordinary_header(0, false, &imports));
    imports.pop();
    assert!(!ordinary_header(0, false, &imports));
}

#[cfg(not(verus_keep_ghost))]
use {
    crate::module_settings::{project_for, rows, workspace_format},
    serde::Deserialize,
    serde_json::{Value, json},
    sha2::{Digest, Sha256},
    std::{
        error::Error,
        fs,
        io::Write,
        path::Path,
        process::{Command, Stdio},
    },
};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct HeaderReadings {
    imports: [HeaderReading; 1],
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct HeaderReading {
    errors: Vec<String>,
    result: Option<Header>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "camelCase"))]
struct Header {
    is_module: bool,
    imports: Vec<Import>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
enum ImportName {
    Init,
    #[cfg_attr(not(verus_keep_ghost), serde(other))]
    Other,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "camelCase"))]
struct Import {
    module: ImportName,
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn implicit_init_spec(import: &Import, is_meta: bool) -> bool {
        import.module == ImportName::Init && import.is_meta == is_meta
            && import.is_exported && !import.import_all
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == implicit_init_spec(import, is_meta)))]
fn implicit_init(import: &Import, is_meta: bool) -> bool {
    matches!(import.module, ImportName::Init)
        && import.is_meta == is_meta
        && import.is_exported
        && !import.import_all
}

// Lean's ordinary header inserts a runtime and a meta Init before any explicit
// imports. A plain prelude removes both and cannot use a meta import.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    error_count == 0 && !is_module && imports@.len() == 2
        && implicit_init_spec(&imports@[0], false) && implicit_init_spec(&imports@[1], true)
)))]
fn ordinary_header(error_count: usize, is_module: bool, imports: &[Import]) -> bool {
    error_count == 0
        && !is_module
        && imports.len() == 2
        && implicit_init(&imports[0], false)
        && implicit_init(&imports[1], true)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub(crate) struct HeaderObservationError(Box<dyn Error>);

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for HeaderObservationError {
    // verus-boundary 783b705d97b1d83a31a189ad3b0bf49f792c456fee19f2ecc338556c7fe563ca Render the native Lean header error with the existing diagnostic prefix.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "could not observe the source header: {}", self.0)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Error for HeaderObservationError {}

type Fallible<T, E> = std::result::Result<T, E>;

#[cfg(verus_keep_ghost)]
verus! {
trait HeaderReader: Sized {
    type Fault;
    type Child;
    type Output;
    spec fn started(&self, program:Seq<char>, flags:[&str;2])->Fallible<Self::Child,Self::Fault>;
    spec fn closed(child:Self::Child, bytes:Seq<u8>)->(Self::Child,Fallible<(),Self::Fault>);
    spec fn waited(child:Self::Child)->Fallible<Self::Output,Self::Fault>;
    spec fn ok(output:&Self::Output)->bool;
    spec fn diagnostic(output:&Self::Output)->Self::Fault;
    spec fn decoded(output:&Self::Output)->Fallible<HeaderReading,Self::Fault>;
    fn spawn(&self, program:&str, flags:[&str;2])->(r:Fallible<Self::Child,Self::Fault>)
        ensures r==self.started(program@, flags);
    fn write_and_close(child:&mut Self::Child,body:&[u8])->(r:Fallible<(),Self::Fault>)
        ensures (*final(child),r)==Self::closed(*old(child),body@);
    fn wait(child:Self::Child)->(r:Fallible<Self::Output,Self::Fault>) ensures r==Self::waited(child);
    fn success(output:&Self::Output)->(r:bool) ensures r==Self::ok(output);
    fn status_error(output:&Self::Output)->(e:Self::Fault) ensures e==Self::diagnostic(output);
    fn decode(output:&Self::Output)->(r:Fallible<HeaderReading,Self::Fault>) ensures r==Self::decoded(output);
}
spec fn header_outcome<H:HeaderReader>(host:&H,body:Seq<u8>)->Fallible<HeaderReading,H::Fault>{
    match host.started("lean"@,["--deps-json","/dev/stdin"]){
        Err(e)=>Err(e),
        Ok(child)=>{
            let (closed,write)=H::closed(child,body);
            match H::waited(closed){
                Err(e)=>Err(e),
                Ok(output)=>if !H::ok(&output){Err(H::diagnostic(&output))}
                    else{match write {Err(e)=>Err(e),Ok(())=>H::decoded(&output)}},
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait HeaderReader: Sized {
    type Fault;
    type Child;
    type Output;
    fn spawn(&self, program: &str, flags: [&str; 2]) -> Fallible<Self::Child, Self::Fault>;
    fn write_and_close(child: &mut Self::Child, body: &[u8]) -> Fallible<(), Self::Fault>;
    fn wait(child: Self::Child) -> Fallible<Self::Output, Self::Fault>;
    fn success(output: &Self::Output) -> bool;
    fn status_error(output: &Self::Output) -> Self::Fault;
    fn decode(output: &Self::Output) -> Fallible<HeaderReading, Self::Fault>;
}

#[cfg(not(verus_keep_ghost))]
struct Checkout<'a>(&'a Path);
#[cfg(not(verus_keep_ghost))]
impl HeaderReader for Checkout<'_> {
    type Fault = Box<dyn Error>;
    type Child = std::process::Child;
    type Output = std::process::Output;
    // verus-boundary ec4aca08c9cb9534f708eaa23031b7db2c158de1f5fa2e26b1d36c352dc65f81 Start the supplied command in the checkout with three piped streams.
    fn spawn(&self, program: &str, flags: [&str; 2]) -> Result<Self::Child> {
        Ok(Command::new(program)
            .args(flags)
            .current_dir(self.0)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?)
    }
    // verus-boundary bd118f08814effacab39cea4e2651c4553018fba49e69a556b28078d66e9e1c8 Take the piped stdin, write the source bytes and drop it even on failure.
    fn write_and_close(child: &mut Self::Child, body: &[u8]) -> Result<()> {
        Ok(child.stdin.take().unwrap().write_all(body)?)
    }
    // verus-boundary d0996c6e1b7667b6eab521fae39077726d3140850e83f5cada2089d93080058b Collect the child status and both output streams with wait_with_output.
    fn wait(child: Self::Child) -> Result<Self::Output> {
        Ok(child.wait_with_output()?)
    }
    // verus-boundary e7c7629659b0210baa2967a166b631308f481370056b9aa407cb136a93263a30 Read the platform success flag from the collected exit status.
    fn success(output: &Self::Output) -> bool {
        output.status.success()
    }
    // verus-boundary 0c90fdbd7ad3c7a6d997724b7e2edb45f9d319e923f47da7feb79f76961b0414 Format the native exit status and trimmed lossy stderr diagnostic.
    fn status_error(output: &Self::Output) -> Self::Fault {
        format!(
            "Lean header reader exited {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into()
    }
    // verus-boundary 6a79b2001d1b9f1bedb44926720527a72e7d14154dfcf47bb08f9e8cac09559b Decode the single reading from stdout using the original serde schema.
    fn decode(output: &Self::Output) -> Result<HeaderReading> {
        let HeaderReadings { imports: [reading] } = serde_json::from_slice(&output.stdout)?;
        Ok(reading)
    }
}

// The parser sees the same source bytes as the key. Always close stdin and
// wait before propagating a write error, so a failed parser keeps its diagnosis.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==header_outcome(host,body@),))]
fn read_header<H: HeaderReader>(host: &H, body: &[u8]) -> Fallible<HeaderReading, H::Fault> {
    let mut child = host.spawn("lean", ["--deps-json", "/dev/stdin"])?;
    let written = H::write_and_close(&mut child, body);
    let output = H::wait(child)?;
    if !H::success(&output) {
        return Err(H::status_error(&output));
    }
    written?;
    H::decode(&output)
}

const NON_ASCII: &str = "non-ASCII package input requires the general compiler reader";

#[cfg(verus_keep_ghost)]
verus! {
trait Record:Sized {
    type Fault;
    spec fn encoded(&self)->Fallible<Vec<u8>,Self::Fault>;
    spec fn hash(data:Seq<u8>)->String;
    spec fn rejected(reason:Seq<char>)->Self::Fault;
    fn encode(&self)->(out:Fallible<Vec<u8>,Self::Fault>) ensures out==self.encoded();
    fn digest(data:&[u8])->(out:String) ensures out==Self::hash(data@);
    fn failure(reason:&'static str)->(e:Self::Fault) ensures e==Self::rejected(reason@);
}
spec fn ascii(data:Seq<u8>)->bool{
    forall|i:int|0<=i<data.len() ==> (#[trigger]data[i])<128
}
spec fn hashed<V:Record>(record:&V)->Fallible<String,V::Fault>{
    match record.encoded(){
        Err(e)=>Err(e),
        Ok(bytes)=>if ascii(bytes@){Ok(V::hash(bytes@))}else{Err(V::rejected(NON_ASCII@))},
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Record: Sized {
    type Fault;
    fn encode(&self) -> Fallible<Vec<u8>, Self::Fault>;
    fn digest(data: &[u8]) -> String;
    fn failure(reason: &'static str) -> Self::Fault;
}
#[cfg(not(verus_keep_ghost))]
impl Record for Value {
    type Fault = Box<dyn Error>;
    // verus-boundary 8fbcbacbee89177db3e86b694de695332eb7f04d028ff098e3ce726fae354ae1 Serialize the original compact JSON representation with serde_json.
    fn encode(&self) -> Result<Vec<u8>> {
        Ok(serde_json::to_vec(self)?)
    }
    // verus-boundary a156c1aebf2879f1567e9d829cbf17aae8d0d474135030f1ab90968975f1069b Call the existing SHA-256 library and format the lowercase digest.
    fn digest(data: &[u8]) -> String {
        format!("{:x}", Sha256::digest(data))
    }
    // verus-boundary 4780bc1055f100b1d1ec62ef467874c066ee325c5391eea9cc38db1c263c4d96 Convert the supplied static message into the native error type.
    fn failure(reason: &'static str) -> Self::Fault {
        reason.into()
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ascii(data@),))]
fn is_ascii(data: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=data.len(),forall|k:int|0<=k<i ==> (#[trigger]data@[k])<128,
        decreases data.len()-i,
    ))]
    while i < data.len() {
        if data[i] >= 128 {
            #[cfg(verus_keep_ghost)]
            proof! {assert(data@[i as int]>=128);}
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==hashed(record),))]
fn key<V: Record>(record: &V) -> Fallible<String, V::Fault> {
    let bytes = record.encode()?;
    if !is_ascii(&bytes) {
        return Err(V::failure(NON_ASCII));
    }
    Ok(V::digest(&bytes))
}

const MISSING: &str = "missing Lake packages";
const MALFORMED: &str = "invalid Lake packages";
const UNNAMED: &str = "invalid package name";
const REPEATED: &str = "duplicate resolved package";

#[cfg(verus_keep_ghost)]
verus! {
trait Package:Record{
    spec fn string(&self,k:Seq<char>)->Option<&str>;
    spec fn removal(self,k:Seq<char>)->(Self,Option<Self>);
    spec fn array(&self)->Option<Seq<Self>>;
    spec fn ordered(items:Seq<Self>,field:Seq<char>)->Seq<Self>;
    spec fn deps(&self,k:Seq<char>)->Fallible<Seq<Self>,Self::Fault>;
    spec fn bundled(&self,packages:Seq<&Self>,requirements:Seq<&Self>)->Self;
    fn text(&self,k:&str)->(out:Option<&str>) ensures out==self.string(k@);
    fn remove(&mut self,k:&str)->(out:Option<Self>) ensures (*final(self),out)==old(self).removal(k@);
    fn items(&self)->(out:Option<&[Self]>) ensures self.array()==match out{None=>None,Some(v)=>Some(v@)};
    fn sorted(items:&[Self],field:&str)->(out:Vec<Self>) ensures out@==Self::ordered(items@,field@);
    fn required(&self,k:&str)->(out:Fallible<&[Self],Self::Fault>)
        ensures self.deps(k@)==match out{Ok(v)=>Ok(v@),Err(e)=>Err(e)};
    fn bundle(&self,packages:&[&Self],requirements:&[&Self])->(out:Self)
        ensures out==self.bundled(packages@,requirements@);
}
spec fn named<V:Package>(items:Seq<V>)->bool{
    forall|i:int|0<=i<items.len() ==> (#[trigger]items[i]).string("name"@) is Some
}
spec fn same_name<V:Package>(a:&V,b:&V)->bool{
    match (a.string("name"@),b.string("name"@)){
        (Some(x),Some(y))=> x@==y@,
        _=>false,
    }
}
spec fn repeated<V:Package>(items:Seq<V>)->bool{
    exists|i:int|1<=i<items.len() && #[trigger]same_name(&items[i],&items[i-1])
}
spec fn keep<V:Package>(item:&V,requirement:bool)->bool{
    if requirement {match item.string("path"@){Some(s)=>s@.len()>0,None=>false}}
    else{match item.string("type"@){Some(s)=>s@=="path"@,None=>false}}
}
spec fn paths<V:Package>(xs:Seq<V>,requirements:bool,acc:Seq<&V>)->Seq<&V>
    decreases xs.len()
{
    if xs.len()==0{acc}else{
        paths(xs.drop_first(),requirements,if keep(&xs[0],requirements){acc.push(&xs[0])}else{acc})
    }
}
spec fn pin_result<V:Package>(config:&V,lock:V)->Fallible<String,V::Fault>{
    let (left,packages)=lock.removal("packages"@);
    match packages {
        None=>Err(V::rejected(MISSING@)),
        Some(p)=>match p.array(){
            None=>Err(V::rejected(MALFORMED@)),
            Some(a)=>if !named(a){Err(V::rejected(UNNAMED@))}else{
                let ordered=V::ordered(a,"name"@);
                if repeated(ordered){Err(V::rejected(REPEATED@))}
                else{match config.deps("require"@){
                    Err(e)=>Err(e),
                    Ok(xs)=>hashed(&left.bundled(paths(ordered,false,Seq::empty()),paths(xs,true,Seq::empty()))),
                }}
            },
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Package: Record {
    fn text(&self, k: &str) -> Option<&str>;
    fn remove(&mut self, k: &str) -> Option<Self>;
    fn items(&self) -> Option<&[Self]>;
    fn sorted(items: &[Self], field: &str) -> Vec<Self>;
    fn required(&self, k: &str) -> Fallible<&[Self], Self::Fault>;
    fn bundle(&self, packages: &[&Self], requirements: &[&Self]) -> Self;
}
#[cfg(not(verus_keep_ghost))]
impl Package for Value {
    // verus-boundary 2528d07c624ee4fc04ec6734f89114123af6beb1b75e47b102c5e99d54d0eda7 Borrow the JSON member as a string, preserving the absence of non-string values.
    fn text(&self, k: &str) -> Option<&str> {
        self[k].as_str()
    }
    // verus-boundary d43fa9f2482e0b1b177e19b4f2390d5df2b53cf48b1d7ae60801d7634b36d6b5 Remove the named JSON member from the native object if present.
    fn remove(&mut self, k: &str) -> Option<Self> {
        self.as_object_mut().and_then(|o| o.remove(k))
    }
    // verus-boundary 510f1641b2d6a3bdf5a97f3984bcae1fbccbc08cf08801004bef5dcec2aafd3c Borrow the native JSON array as a slice.
    fn items(&self) -> Option<&[Self]> {
        self.as_array().map(Vec::as_slice)
    }
    // verus-boundary 2d708072116581f9a04b4a94cfa551131e6769a67bac92d6c3337db0b983ea8e Clone the package array and use the stable standard sort on the supplied string field.
    fn sorted(items: &[Self], field: &str) -> Vec<Self> {
        let mut sorted = items.to_vec();
        sorted.sort_by(|a, b| a[field].as_str().cmp(&b[field].as_str()));
        sorted
    }
    // verus-boundary ce8eb23ef569e61ea4fae7e0e3b2df4e8e3a2dac8906aea58cb49c65194a4f2c Delegate configuration row decoding to the existing module settings reader.
    fn required(&self, k: &str) -> Result<&[Self]> {
        rows(self, k)
    }
    // verus-boundary 9b9feb8bbcc6325b6060f7046854d81648bc1de95d59d6f6149c793ed72cadf3 Serialize the lock remainder and both selected slices as a JSON triple.
    fn bundle(&self, packages: &[&Self], requirements: &[&Self]) -> Self {
        json!([self, packages, requirements])
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==named(items@),))]
fn all_named<V: Package>(items: &[V]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=items.len(),forall|k:int|0<=k<i ==> (#[trigger]items@[k]).string("name"@) is Some,
        decreases items.len()-i,
    ))]
    while i < items.len() {
        if items[i].text("name").is_none() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(items@[i as int].string("name"@) is None);}
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes=>ensures yes==repeated(items@),))]
fn duplicate<V: Package>(items: &[V]) -> bool {
    let mut i = 1usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant 1<=i, forall|k:int|1<=k<i && k<items.len() ==> !(#[trigger]same_name(&items@[k],&items@[k-1])),
        decreases items.len()-i,
    ))]
    while i < items.len() {
        if let (Some(a), Some(b)) = (items[i].text("name"), items[i - 1].text("name")) {
            if a == b {
                #[cfg(verus_keep_ghost)]
                proof! {assert(same_name(&items@[i as int],&items@[i-1]));}
                return true;
            }
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==keep(item,requirement),))]
fn path_entry<V: Package>(item: &V, requirement: bool) -> bool {
    if requirement {
        match item.text("path") {
            Some(s) => !s.is_empty(),
            None => false,
        }
    } else {
        match item.text("type") {
            Some(s) => s == "path",
            None => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==paths(xs@,requirements,Seq::empty()),))]
fn path_rows<V: Package>(xs: &[V], requirements: bool) -> Vec<&V> {
    let mut kept = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(xs@.skip(0)==xs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=xs.len(),kept.len()<=i,
            paths(xs@,requirements,Seq::empty())==paths(xs@.skip(i as int),requirements,kept@),
        decreases xs.len()-i,
    ))]
    while i < xs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs@.skip(i as int).drop_first()==xs@.skip(i+1));}
        if path_entry(&xs[i], requirements) {
            kept.push(&xs[i]);
        }
        i += 1;
    }
    kept
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==pin_result(config,lock),))]
fn package_pin<V: Package>(config: &V, mut lock: V) -> Fallible<String, V::Fault> {
    let Some(packages) = lock.remove("packages") else {
        return Err(V::failure(MISSING));
    };
    let Some(items) = packages.items() else {
        return Err(V::failure(MALFORMED));
    };
    if !all_named(items) {
        return Err(V::failure(UNNAMED));
    }
    let sorted = V::sorted(items, "name");
    if duplicate(&sorted) {
        return Err(V::failure(REPEATED));
    }
    let packages = path_rows(&sorted, false);
    let requirements = path_rows(config.required("require")?, true);
    key(&lock.bundle(&packages, &requirements))
}

const NAME: &str = "invalid Lean module name";
const LAKE: &str = "module needs general input resolution";
const HEADER: &str = "Lean header needs general input resolution";
const OWNER: &str = "module needs another package owner";
const CUSTOM: &str = "custom Lake options require the general compiler reader";
const PACKAGE: &str = "trureturing";

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
verus! {
spec fn valid_at(s:Seq<u8>,i:int)->bool{
    let b=s[i];
    let first=i==0 || s[i-1]==46;
    ||| 65<=b<=90 || 97<=b<=122 || b==95
    ||| !first && (48<=b<=57 || b==46 && i+1<s.len())
}
spec fn legal(s:Seq<u8>)->bool{
    s.len()>0 && forall|i:int|0<=i<s.len() ==> #[trigger]valid_at(s,i)
}
spec fn ordinary(r:HeaderReading)->bool{
    r.errors@.len()==0 && match r.result{
        None=>false,
        Some(h)=>!h.is_module && h.imports.len()==2 &&
            implicit_init_spec(&h.imports@[0],false) && implicit_init_spec(&h.imports@[1],true),
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==legal(s@),))]
fn module_name(s: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=s.len(),forall|j:int|0<=j<i ==> #[trigger]valid_at(s@,j),
        decreases s.len()-i,
    ))]
    while i < s.len() {
        let b = s[i];
        let first = i == 0 || s[i - 1] == b'.';
        if !((b'A' <= b && b <= b'Z')
            || (b'a' <= b && b <= b'z')
            || b == b'_'
            || !first && ((b'0' <= b && b <= b'9') || (b == b'.' && i + 1 < s.len())))
        {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!valid_at(s@,i as int));assert(!legal(s@)) by{if legal(s@){assert(valid_at(s@,i as int));}}}
            return false;
        }
        i += 1;
    }
    !s.is_empty()
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==ordinary(r),))]
fn accepted(r: HeaderReading) -> bool {
    match r.result {
        None => false,
        Some(h) => ordinary_header(r.errors.len(), h.is_module, &h.imports),
    }
}

type Answer<H, V> = Fallible<V, <H as HeaderReader>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
trait Source<V:Package>:HeaderReader<Fault=V::Fault>{
    spec fn file(name:Seq<char>)->String;
    spec fn contents(&self,file:Seq<char>)->Fallible<Vec<u8>,V::Fault>;
    spec fn exists(&self,path:Seq<char>)->bool;
    spec fn observed(e:V::Fault)->V::Fault;
    spec fn config(&self,file:Seq<char>)->Answer<Self,V>;
    spec fn lock(&self,file:Seq<char>)->Answer<Self,V>;
    spec fn format(&self)->Answer<Self,bool>;
    spec fn selected(config:&V,name:Seq<char>,published:bool)->Fallible<(V,bool),V::Fault>;
    spec fn record(env:&V,owner:Seq<char>,pin:String,source:Seq<char>,dir:Seq<char>,settings:String,digest:String)->V;
    spec fn output(source:String,input:String)->V;
    fn path(name:&str)->(s:String) ensures s==Self::file(name@);
    fn read(&self,path:&str)->(r:Fallible<Vec<u8>,V::Fault>) ensures r==self.contents(path@);
    fn present(&self,path:&str)->(r:bool) ensures r==self.exists(path@);
    fn observation(e:V::Fault)->(r:V::Fault) ensures r==Self::observed(e);
    fn settings(&self,file:&str)->(r:Answer<Self,V>) ensures r==self.config(file@);
    fn manifest(&self,file:&str)->(r:Answer<Self,V>) ensures r==self.lock(file@);
    fn published(&self)->(r:Answer<Self,bool>) ensures r==self.format();
    fn projection(config:&V,name:&str,published:bool)->(r:Fallible<(V,bool),V::Fault>) ensures r==Self::selected(config,name@,published);
    fn input_row(env:&V,owner:&str,pin:String,source:&str,dir:&str,settings:String,digest:String)->(r:V)
        ensures r==Self::record(env,owner@,pin,source@,dir@,settings,digest);
    fn reply(source:String,input:String)->(r:V) ensures r==Self::output(source,input);
}

spec fn leaf_key<V:Package,H:Source<V>>(config:&V,name:Seq<char>,env:&V,file:String,body:Seq<u8>,pin:String,published:bool)->Answer<H,V>{
    match H::selected(config,name,published){
        Err(e)=>Err(e),
        Ok((selected,custom))=>if custom{Err(V::rejected(CUSTOM@))}else{
            match hashed(&selected){
                Err(e)=>Err(e),
                Ok(settings)=>match hashed(&H::record(env,PACKAGE@,pin,file@,"."@,settings,V::hash(body))){
                    Err(e)=>Err(e),
                    Ok(input)=>Ok(H::output(file,input)),
                },
            }
        }
    }
}
spec fn package_result<V:Package,H:Source<V>>(io:&H,name:Seq<char>,env:&V,file:String,body:Seq<u8>)->Answer<H,V>{
    match io.config("lakefile.toml"@){
        Err(e)=>Err(e),
        Ok(config)=>if !(match config.string("name"@){Some(s)=>s@==PACKAGE@,None=>false}){Err(V::rejected(OWNER@))}else{
            match io.lock("lake-manifest.json"@){
                Err(e)=>Err(e),
                Ok(lock)=>match pin_result(&config,lock){
                    Err(e)=>Err(e),
                    Ok(pin)=>match io.format(){
                        Err(e)=>Err(e),
                        Ok(published)=>leaf_key::<V,H>(&config,name,env,file,body,pin,published),
                    },
                }
            }
        }
    }
}
spec fn resolve<V:Package,H:Source<V>>(io:&H,name:&str,env:&V)->Answer<H,V>{
    let file=H::file(name@);
    if !legal(name.spec_bytes()){Err(V::rejected(NAME@))}else{
        match io.contents(file@){
            Err(e)=>Err(e),
            Ok(body)=>if io.exists("lakefile.lean"@){Err(V::rejected(LAKE@))}
            else{match header_outcome(io,body@){
                Err(e)=>Err(H::observed(e)),
                Ok(r)=>if !ordinary(r){Err(V::rejected(HEADER@))}
                       else{package_result::<V,H>(io,name@,env,file,body@)},
            }},
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Source<V: Package>: HeaderReader<Fault = V::Fault> {
    fn path(name: &str) -> String;
    fn read(&self, path: &str) -> Fallible<Vec<u8>, V::Fault>;
    fn present(&self, path: &str) -> bool;
    fn observation(e: V::Fault) -> V::Fault;
    fn settings(&self, file: &str) -> Answer<Self, V>;
    fn manifest(&self, file: &str) -> Answer<Self, V>;
    fn published(&self) -> Answer<Self, bool>;
    fn projection(config: &V, name: &str, published: bool) -> Fallible<(V, bool), V::Fault>;
    fn input_row(
        env: &V,
        owner: &str,
        pin: String,
        source: &str,
        dir: &str,
        settings: String,
        digest: String,
    ) -> V;
    fn reply(source: String, input: String) -> V;
}
#[cfg(not(verus_keep_ghost))]
impl Source<Value> for Checkout<'_> {
    // verus-boundary 9be0fb8cfd6adfa12033e40be2d55d24646b6964447706cb2efc2e31c215f2e7 Format the validated dotted name as a relative Lean source path.
    fn path(name: &str) -> String {
        format!("{}.lean", name.replace('.', "/"))
    }
    // verus-boundary 1f9fdd98b2efa4215982abead41bdebe88db78fc4ef6cd5bba7fdeb892007a86 Read the source file as unmodified bytes relative to the checkout.
    fn read(&self, path: &str) -> Result<Vec<u8>> {
        Ok(fs::read(self.0.join(path))?)
    }
    // verus-boundary a674ee41b1764a08d962d2818fa6bedcc0a04f027a17071198f862d2b60c4464 Query native path existence with the original Path::exists semantics.
    fn present(&self, path: &str) -> bool {
        self.0.join(path).exists()
    }
    // verus-boundary 90b47d3a04b38cafb8008c06b121f9f0d78c2ad8179c85cf7a5e72e09bb44477 Box the native observation error using the type recognized by the CLI.
    fn observation(e: Box<dyn Error>) -> Box<dyn Error> {
        Box::new(HeaderObservationError(e))
    }
    // verus-boundary 7a18cdecf0f901ddad817174eea941b5567b50431fcb98729491fd04a7a4bce9 Read UTF-8 TOML and convert to JSON using the two original decoders.
    fn settings(&self, file: &str) -> Result<Value> {
        let config: toml::Value = toml::from_str(&fs::read_to_string(self.0.join(file))?)?;
        Ok(serde_json::to_value(config)?)
    }
    // verus-boundary f7de05e96ac98e2cd5e9263ea8935ae4fd6035a180902f2a7ed1c5bca5d565cb Delegate JSON file reading to the CLI reader.
    fn manifest(&self, file: &str) -> Result<Value> {
        crate::read(&self.0.join(file))
    }
    // verus-boundary 1a77c02069823f2c48da70444bfcf0ea6ebfb83ee4470ae6060ed5482e04720a Observe the workspace registration under the leaf checkout root with the planner's reader.
    fn published(&self) -> Result<bool> {
        workspace_format(self.0)
    }
    // verus-boundary 25af5a2c4499133a3180256a2a84a9d38e245fd611c043844440c286cf02c0be Pass the workspace format and Lake inputs to the same projection as the planner.
    fn projection(config: &Value, name: &str, published: bool) -> Result<(Value, bool)> {
        project_for(config, name, published)
    }
    // verus-boundary ae3079841e6f3632991b18c8dd4612ba00cf84a8249887f4da80973f65b6f3f3 Materialize the compact input tuple including the empty imports array.
    fn input_row(
        env: &Value,
        owner: &str,
        pin: String,
        source: &str,
        dir: &str,
        settings: String,
        digest: String,
    ) -> Value {
        json!([env, owner, pin, source, dir, settings, digest, []])
    }
    // verus-boundary 65baa7671b772061d1836d2a702a3d8b884ed8f0e714751b0734e08ac1d8a88e Construct the two original JSON reply fields.
    fn reply(source: String, input: String) -> Value {
        json!({"source":source,"compiler_input":input})
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==leaf_key::<V,H>(config,name@,env,file,body@,pin,published),))]
fn finish<V: Package, H: Source<V>>(
    config: &V,
    name: &str,
    env: &V,
    file: String,
    body: &[u8],
    pin: String,
    published: bool,
) -> Answer<H, V> {
    let (selected, custom) = H::projection(config, name, published)?;
    if custom {
        return Err(V::failure(CUSTOM));
    }
    let settings = key(&selected)?;
    let input = key(&H::input_row(
        env,
        PACKAGE,
        pin,
        &file,
        ".",
        settings,
        V::digest(body),
    ))?;
    Ok(H::reply(file, input))
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==package_result::<V,H>(io,name@,env,file,body@),))]
fn package_input<V: Package, H: Source<V>>(
    io: &H,
    name: &str,
    env: &V,
    file: String,
    body: &[u8],
) -> Answer<H, V> {
    let config = io.settings("lakefile.toml")?;
    let owned = match config.text("name") {
        Some(s) => s == PACKAGE,
        None => false,
    };
    if !owned {
        return Err(V::failure(OWNER));
    }
    let lock = io.manifest("lake-manifest.json")?;
    let pin = package_pin(&config, lock)?;
    finish::<V, H>(&config, name, env, file, body, pin, io.published()?)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==resolve(io,name,env),))]
fn resolve_input<V: Package, H: Source<V>>(io: &H, name: &str, env: &V) -> Answer<H, V> {
    if !module_name(name.as_bytes()) {
        return Err(V::failure(NAME));
    }
    let file = H::path(name);
    let body = io.read(&file)?;
    if io.present("lakefile.lean") {
        return Err(V::failure(LAKE));
    }
    let reading = match read_header(io, &body) {
        Err(e) => return Err(H::observation(e)),
        Ok(r) => r,
    };
    if !accepted(reading) {
        return Err(V::failure(HEADER));
    }
    package_input(io, name, env, file, &body)
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 2960cf41c3cd7941098261ea5ec1895472df0bd90fcfc5ed70fa030f111368a0 Forward native checkout and JSON arguments to the verified leaf resolver.
pub(crate) fn input(root: &Path, name: &str, environment: &Value) -> Result<Value> {
    resolve_input(&Checkout(root), name, environment)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::process::ExitStatusExt;

    struct Reader {
        fail: u8,
    }
    struct Child {
        fail: u8,
        closed: bool,
    }
    impl HeaderReader for Reader {
        type Fault = &'static str;
        type Child = Child;
        type Output = u8;
        fn spawn(&self, program: &str, flags: [&str; 2]) -> Fallible<Child, Self::Fault> {
            assert_eq!(program, "lean");
            assert_eq!(flags, ["--deps-json", "/dev/stdin"]);
            if self.fail & 1 != 0 {
                return Err("spawn");
            }
            Ok(Child {
                fail: self.fail,
                closed: false,
            })
        }
        fn write_and_close(child: &mut Child, body: &[u8]) -> Fallible<(), Self::Fault> {
            assert_eq!(body, b"\xff--a\r\n");
            assert!(!child.closed);
            child.closed = true;
            if child.fail & 2 != 0 {
                Err("write")
            } else {
                Ok(())
            }
        }
        fn wait(child: Child) -> Fallible<u8, Self::Fault> {
            assert!(child.closed);
            if child.fail & 4 != 0 {
                Err("wait")
            } else {
                Ok(child.fail)
            }
        }
        fn success(out: &u8) -> bool {
            out & 8 == 0
        }
        fn status_error(out: &u8) -> Self::Fault {
            assert_ne!(out & 8, 0);
            "status"
        }
        fn decode(out: &u8) -> Fallible<HeaderReading, Self::Fault> {
            assert_eq!(out & 15, 0);
            if out & 16 != 0 {
                Err("decode")
            } else {
                Ok(HeaderReading {
                    errors: vec![],
                    result: None,
                })
            }
        }
    }
    #[test]
    fn header_uses_the_exact_source_and_waits_after_closing_even_on_write_failure() {
        for (fail, expected) in [
            (0, None),
            (31, Some("spawn")),
            (2, Some("write")),
            (4, Some("wait")),
            (16, Some("decode")),
        ] {
            assert_eq!(
                read_header(&Reader { fail }, b"\xff--a\r\n").err(),
                expected
            );
        }
    }
    #[test]
    fn header_wait_status_write_and_decode_failures_have_distinct_priority() {
        for (fail, expected) in [(30, "wait"), (26, "status"), (18, "write"), (24, "status")] {
            assert_eq!(
                read_header(&Reader { fail }, b"\xff--a\r\n").err(),
                Some(expected)
            );
        }
    }
    fn output(status: i32, stdout: &[u8]) -> std::process::Output {
        std::process::Output {
            status: std::process::ExitStatus::from_raw(status << 8),
            stdout: stdout.to_vec(),
            stderr: b"  nope\xff \n".to_vec(),
        }
    }
    #[test]
    fn header_observation_keeps_the_typed_error_status_and_trimmed_stderr() {
        let out = output(7, b"invalid");
        assert!(!Checkout::success(&out));
        let e: Box<dyn Error> = Box::new(HeaderObservationError(Checkout::status_error(&out)));
        assert!(e.is::<HeaderObservationError>());
        assert_eq!(
            e.to_string(),
            "could not observe the source header: Lean header reader exited exit status: 7: nope�"
        );
    }
    #[test]
    fn header_decoding_requires_one_record_but_accepts_parser_errors_without_a_result() {
        let raw = br#"{"imports":[{"errors":["unclosed"]}]}"#;
        let out = output(0, raw);
        assert!(Checkout::success(&out));
        let r = Checkout::decode(&out).unwrap();
        assert_eq!(r.errors, ["unclosed"]);
        assert!(r.result.is_none());
        for invalid in [
            b"invalid".as_slice(),
            br#"{"imports":[]}"#,
            br#"{"imports":[{"errors":[]},{"errors":[]}]}"#,
            br#"{"imports":[{}]}"#,
        ] {
            assert!(Checkout::decode(&output(0, invalid)).is_err());
        }
    }

    #[test]
    fn key_checks_every_byte_including_the_boundary_and_escaped_control_characters() {
        assert!(is_ascii(b""));
        for b in 0..=255u8 {
            assert_eq!(is_ascii(&[b'x', b, 0]), b <= 127);
        }
        let bytes = br#"{"a":[true,3],"b":"\n"}"#;
        let value = json!({"b":"\n","a":[true,3]});
        assert_eq!(key(&value).unwrap(), format!("{:x}", Sha256::digest(bytes)));
        assert_eq!(
            key(&json!({"k":"é"})).unwrap_err().to_string(),
            "non-ASCII package input requires the general compiler reader"
        );
    }
    #[test]
    fn key_keeps_the_encoder_error_and_skips_hashing_invalid_input() {
        struct Sample(bool);
        impl Record for Sample {
            type Fault = &'static str;
            fn encode(&self) -> Fallible<Vec<u8>, Self::Fault> {
                if self.0 {
                    Ok(vec![128])
                } else {
                    Err("encoding failed")
                }
            }
            fn digest(_: &[u8]) -> String {
                panic!("unexpected digest")
            }
            fn failure(reason: &'static str) -> Self::Fault {
                reason
            }
        }
        assert_eq!(key(&Sample(false)), Err("encoding failed"));
        assert_eq!(key(&Sample(true)), Err(NON_ASCII));
    }

    #[test]
    fn package_pin_keeps_the_lock_remainder_sorts_only_packages_and_filters_paths() {
        let lock = json!({"version":"1.1.0","packages":[{"name":"b","type":"path"},{"name":"a","type":"git"},{"name":"B","type":"path"},{"name":"","type":null}]});
        let config = json!({"require":[{"path":"z"},{"path":""},{"path":3},{"name":"no path"},{"path":"a"}]});
        let expected = json!([{"version":"1.1.0"},[{"name":"B","type":"path"},{"name":"b","type":"path"}],[{"path":"z"},{"path":"a"}]]);
        assert_eq!(package_pin(&config, lock).unwrap(), key(&expected).unwrap());
        assert_eq!(
            package_pin(&json!({}), json!({"packages":[]})).unwrap(),
            key(&json!([{}, [], []])).unwrap()
        );
    }
    #[test]
    fn package_pin_rejects_missing_or_invalid_names_before_duplicates_and_config_errors() {
        let bad = json!({"require":null});
        for (lock, reason) in [
            (json!(null), MISSING),
            (json!({}), MISSING),
            (json!({"packages":true}), MALFORMED),
            (
                json!({"packages":[{"name":"a"},{"name":"a"},{"name":false}]}),
                UNNAMED,
            ),
            (
                json!({"packages":[{"name":"a"},{"name":"b"},{"name":"a"}]}),
                REPEATED,
            ),
            (json!({"packages":[]}), "expected Lake configuration array"),
        ] {
            assert_eq!(package_pin(&bad, lock).unwrap_err().to_string(), reason);
        }
    }

    #[test]
    fn module_names_need_nonempty_ascii_segments_without_leading_digits() {
        for name in [
            "", ".", "..", ".A", "A.", "1", "A.0", "A..B", "A.é", "A-B", "A/leaf", "A. b", "A'+",
        ] {
            assert!(!module_name(name.as_bytes()), "{name}");
        }
        for name in ["A", "Z9", "_", "_.X", "_a2.B_3", "D5.Example"] {
            assert!(module_name(name.as_bytes()));
        }
        for b in 0..=255u8 {
            let init = b.is_ascii_alphabetic() || b == b'_';
            assert_eq!(module_name(&[b]), init);
            assert_eq!(module_name(&[b'A', b'.', b]), init);
            assert_eq!(module_name(&[b'A', b]), init || b.is_ascii_digit());
        }
    }
    struct Workspace {
        body: Vec<u8>,
        config: Value,
        published: bool,
        lock: Value,
        header: Vec<u8>,
        fail: &'static str,
        calls: std::cell::RefCell<Vec<&'static str>>,
    }
    fn example() -> Workspace {
        let imports: Value = crate::fixture_json(header_fixtures(), "IMPLICIT_IMPORTS = ");
        Workspace {
            body: b"def sample := 1\n".to_vec(),
            published: false,
            config: json!({"name":"trureturing","lean_lib":[{"name":"Project","roots":["D5"]}]}),
            lock: json!({"version":"1.1.0","packages":[]}),
            header: serde_json::to_vec(
                &json!({"imports":[{"errors":[],"result":{"isModule":false,"imports":imports}}]}),
            )
            .unwrap(),
            fail: "",
            calls: Default::default(),
        }
    }
    impl HeaderReader for Workspace {
        type Fault = Box<dyn Error>;
        type Child = (Vec<u8>, Vec<u8>, bool);
        type Output = std::process::Output;
        fn spawn(&self, program: &str, flags: [&str; 2]) -> Result<Self::Child> {
            self.calls.borrow_mut().push("spawn");
            assert_eq!((program, flags), ("lean", ["--deps-json", "/dev/stdin"]));
            if self.fail == "tool" {
                return Err("reader unavailable".into());
            }
            Ok((self.body.clone(), self.header.clone(), false))
        }
        fn write_and_close(child: &mut Self::Child, body: &[u8]) -> Result<()> {
            assert_eq!(child.0, body);
            child.2 = true;
            Ok(())
        }
        fn wait(child: Self::Child) -> Result<Self::Output> {
            assert!(child.2);
            Ok(output(0, &child.1))
        }
        fn success(out: &Self::Output) -> bool {
            Checkout::success(out)
        }
        fn status_error(out: &Self::Output) -> Self::Fault {
            Checkout::status_error(out)
        }
        fn decode(out: &Self::Output) -> Result<HeaderReading> {
            Checkout::decode(out)
        }
    }
    impl Source<Value> for Workspace {
        fn path(name: &str) -> String {
            Checkout::path(name)
        }
        fn read(&self, path: &str) -> Result<Vec<u8>> {
            self.calls.borrow_mut().push("source");
            assert_eq!(path, "D5/Example.lean");
            if self.fail == "source" {
                return Err("cannot read".into());
            }
            Ok(self.body.clone())
        }
        fn present(&self, path: &str) -> bool {
            self.calls.borrow_mut().push("exists");
            assert_eq!(path, "lakefile.lean");
            self.fail == "lean"
        }
        fn observation(e: Box<dyn Error>) -> Box<dyn Error> {
            Checkout::observation(e)
        }
        fn settings(&self, path: &str) -> Result<Value> {
            self.calls.borrow_mut().push("toml");
            assert_eq!(path, "lakefile.toml");
            if self.fail == "toml" {
                return Err("invalid TOML".into());
            }
            Ok(self.config.clone())
        }
        fn manifest(&self, path: &str) -> Result<Value> {
            self.calls.borrow_mut().push("lock");
            assert_eq!(path, "lake-manifest.json");
            if self.fail == "lock" {
                return Err("missing lock".into());
            }
            Ok(self.lock.clone())
        }
        fn published(&self) -> Result<bool> {
            self.calls.borrow_mut().push("format");
            if self.fail == "format" {
                return Err("invalid registration".into());
            }
            Ok(self.published)
        }
        fn projection(config: &Value, name: &str, published: bool) -> Result<(Value, bool)> {
            Checkout::projection(config, name, published)
        }
        fn input_row(
            env: &Value,
            owner: &str,
            pin: String,
            source: &str,
            dir: &str,
            settings: String,
            digest: String,
        ) -> Value {
            Checkout::input_row(env, owner, pin, source, dir, settings, digest)
        }
        fn reply(source: String, input: String) -> Value {
            Checkout::reply(source, input)
        }
    }
    const CALLS: [&str; 6] = ["source", "exists", "spawn", "toml", "lock", "format"];
    fn rejected(ws: &Workspace, expected: &str, n: usize, observation: bool) {
        let err = resolve_input(ws, "D5.Example", &Value::Null).unwrap_err();
        assert_eq!(err.to_string(), expected);
        assert_eq!(err.is::<HeaderObservationError>(), observation);
        assert_eq!(*ws.calls.borrow(), &CALLS[..n]);
    }
    #[test]
    fn leaf_validates_the_name_before_the_source_and_reads_before_the_lakefile_check() {
        let mut ws = example();
        assert_eq!(
            resolve_input(&ws, "D5..Example", &Value::Null)
                .unwrap_err()
                .to_string(),
            NAME
        );
        assert!(ws.calls.borrow().is_empty());
        ws.fail = "source";
        rejected(&ws, "cannot read", 1, false);
        let mut ws = example();
        ws.fail = "lean";
        rejected(&ws, LAKE, 2, false);
    }
    #[test]
    fn leaf_marks_only_tool_or_wire_failures_as_header_observation_errors() {
        let mut ws = example();
        ws.fail = "tool";
        rejected(
            &ws,
            "could not observe the source header: reader unavailable",
            3,
            true,
        );
        for data in [b"invalid".as_slice(), br#"{"imports":[]}"#] {
            let mut ws = example();
            ws.header = data.to_vec();
            let e = resolve_input(&ws, "D5.Example", &Value::Null).unwrap_err();
            assert!(e.is::<HeaderObservationError>());
            assert_eq!(*ws.calls.borrow(), &CALLS[..3]);
        }
    }
    #[test]
    fn leaf_defers_nonordinary_headers_to_the_general_reader_before_reading_toml() {
        let imports: Vec<Value> = crate::fixture_json(header_fixtures(), "IMPLICIT_IMPORTS = ");
        for row in [
            json!({"errors":["unclosed"]}),
            json!({"errors":["warning"],"result":{"isModule":false,"imports":imports}}),
            json!({"errors":[],"result":{"isModule":true,"imports":imports}}),
            json!({"errors":[],"result":{"isModule":false,"imports":[]}}),
            json!({"errors":[],"result":{"isModule":false,"imports":[imports[0],imports[1],imports[0]]}}),
        ] {
            let mut ws = example();
            ws.header = serde_json::to_vec(&json!({"imports":[row]})).unwrap();
            rejected(&ws, HEADER, 3, false);
        }
    }
    #[test]
    fn leaf_rejects_another_owner_before_the_manifest_and_keeps_file_errors() {
        let mut ws = example();
        ws.fail = "toml";
        rejected(&ws, "invalid TOML", 4, false);
        for owner in [Value::Null, json!("TRURETURING"), json!("elsewhere")] {
            let mut ws = example();
            ws.config["name"] = owner;
            ws.fail = "lock";
            rejected(&ws, OWNER, 4, false);
        }
        let mut ws = example();
        ws.fail = "lock";
        rejected(&ws, "missing lock", 5, false);
    }
    #[test]
    fn leaf_requires_a_valid_pin_before_project_settings_and_rejects_custom_options() {
        let mut ws = example();
        ws.config["lean_lib"] = Value::Null;
        ws.lock["packages"] = Value::Null;
        rejected(&ws, MALFORMED, 5, false);
        let mut ws = example();
        ws.config["lean_lib"] = Value::Null;
        rejected(&ws, "expected Lake configuration array", 6, false);
        let mut ws = example();
        ws.fail = "format";
        ws.config["lean_lib"] = Value::Null;
        rejected(&ws, "invalid registration", 6, false);
        let mut ws = example();
        ws.config["weakLeanArgs"] = json!(["-j2"]);
        rejected(&ws, CUSTOM, 6, false);
        let mut ws = example();
        ws.config["srcDir"] = json!("é");
        rejected(&ws, NON_ASCII, 6, false);
    }
    #[test]
    fn leaf_key_binds_the_unmodified_source_settings_environment_and_lock_bytes() {
        let env = json!(["lean", ["rev/linux-arm64"], ""]);
        let hash =
            |value: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&value).unwrap()));
        let pin = hash(json!([{"version":"1.1.0"},[],[]]));
        let settings =
            hash(json!({"name":"trureturing","lean_lib":[{"name":"Project"}],"lean_exe":[]}));
        for body in [
            b"def sample := 1\n".as_slice(),
            b"def sample := 2\n",
            b"-- import A\r\n/- /- nested -/ -/\r\n",
            b"def sample := \"import A\"\n",
            b"\xff\0\n",
        ] {
            let mut ws = example();
            ws.body = body.to_vec();
            let expected = hash(json!([
                env,
                "trureturing",
                pin,
                "D5/Example.lean",
                ".",
                settings,
                format!("{:x}", Sha256::digest(body)),
                []
            ]));
            assert_eq!(
                resolve_input(&ws, "D5.Example", &env).unwrap(),
                json!({"source":"D5/Example.lean","compiler_input":expected})
            );
            assert_eq!(*ws.calls.borrow(), CALLS);
        }
        let mut ws = example();
        let plain = resolve_input(&ws, "D5.Example", &env).unwrap();
        ws.config["version"] = json!("0.1.0");
        assert_eq!(resolve_input(&ws, "D5.Example", &env).unwrap(), plain);
        ws.published = true;
        let prior = resolve_input(&ws, "D5.Example", &env).unwrap();
        assert_ne!(prior, plain);
        ws.config["version"] = json!("0.1.1");
        assert_ne!(resolve_input(&ws, "D5.Example", &env).unwrap(), prior);

        let ws = example();
        assert_eq!(
            resolve_input(&ws, "D5.Example", &json!("环境"))
                .unwrap_err()
                .to_string(),
            NON_ASCII
        );
    }
}
