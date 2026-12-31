#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod leaf;
mod legacy_seed;
mod module_settings;
mod observer_io;
mod policy;
mod shard;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg(test)]
fn admission_fixtures() -> &'static str {
    include_str!("../tests/admission.py")
}

#[cfg(test)]
fn fixture_json<T: serde::de::DeserializeOwned>(suite: &str, name: &str) -> T {
    let value = suite
        .lines()
        .find_map(|line| line.strip_prefix(name))
        .expect("missing command fixture");
    serde_json::from_str(value.trim_matches('\'')).expect("invalid command fixture")
}

#[cfg(test)]
#[test]
fn rejects_changed_archive_readings_from_command_suite() {
    use sha2::{Digest, Sha256};

    let [original, modified, empty]: [String; 3] =
        fixture_json(admission_fixtures(), "ADMISSION_ARCHIVES = ");
    let identity = policy::Identity {
        module: b"D5.Example".to_vec(),
        environment: b"lean".to_vec(),
        input: b"compiler input".to_vec(),
    };
    let members = [identity.module.clone()];
    let required_sha = format!("{:x}", Sha256::digest(&original));
    for (archive, accepted) in [(original.clone(), true), (modified, false), (empty, false)] {
        let sha = format!("{:x}", Sha256::digest(&archive));
        assert_eq!(
            policy::allow_restore(
                &identity,
                &identity,
                &members,
                required_sha.as_bytes(),
                sha.as_bytes(),
                original.len() as u64,
                archive.len() as u64,
            ),
            accepted
        );
    }
}

#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::fs::File;
#[cfg(not(verus_keep_ghost))]
use std::io::BufReader;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

type Environment = (String, Vec<String>, String);

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Request {
    module: String,
    environment: Environment,
    compiler_input: String,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Codec {
    type Fault;
    spec fn encoded(env:Environment)->Result<Vec<u8>, Self::Fault>;
    fn encode(env:&Environment)->(out:Result<Vec<u8>,Self::Fault>)
        ensures out==Self::encoded(*env);
    fn bytes(text:String)->(out:Vec<u8>)
        ensures out@==vstd::utf8::encode_utf8(text@);
}
spec fn identity_result<C:Codec>(q:Request,r:Result<policy::Identity,C::Fault>)->bool{
    match C::encoded(q.environment) {
        Err(e)=>r==Err(e),
        Ok(env)=>r matches Ok(id) && id.module@==vstd::utf8::encode_utf8(q.module@)
            && id.environment==env && id.input@==vstd::utf8::encode_utf8(q.compiler_input@),
    }
}
spec fn digest_bytes(b:Seq<u8>)->bool{
    b.len()==64 && forall|i:int|0<=i<b.len()==>(48<=#[trigger] b[i]<=57 || 97<=b[i]<=102)
}
}
#[cfg(not(verus_keep_ghost))]
trait Codec {
    type Fault;
    fn encode(env: &Environment) -> Result<Vec<u8>, Self::Fault>;
    fn bytes(text: String) -> Vec<u8>;
}

#[cfg(not(verus_keep_ghost))]
struct Native;
#[cfg(not(verus_keep_ghost))]
impl Codec for Native {
    type Fault = Box<dyn Error>;
    // verus-boundary 352251e12bd8e6aa4bf6bca2bbf6732031e360b933b437a6d41be9e0953fb62d Serialize the original three-part environment using compact serde JSON.
    fn encode(env: &Environment) -> Result<Vec<u8>, Self::Fault> {
        Ok(serde_json::to_vec(env)?)
    }
    // verus-boundary 0280137bd931355d4d1a6966ee5cb617b66431cf03704e2e3824161d3201669a Transfer the original UTF-8 buffer without re-encoding the string.
    fn bytes(text: String) -> Vec<u8> {
        text.into_bytes()
    }
}
impl Request {
    #[cfg_attr(verus_keep_ghost, verus_spec(r=>ensures identity_result::<C>(self,r)))]
    fn identity<C: Codec>(self) -> Result<policy::Identity, C::Fault> {
        Ok(policy::Identity {
            module: C::bytes(self.module),
            environment: C::encode(&self.environment)?,
            input: C::bytes(self.compiler_input),
        })
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Publication {
    schema: String,
    kind: String,
    version: String,
    source: String,
    mathlib: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Target {
    key: String,
    compiler_input: Option<String>,
    shard: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Shard<V> {
    artifact_kind: String,
    members: Vec<String>,
    origins: Option<V>,
    group: Option<String>,
    bytes: u64,
    sha256: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
// The CLI historically names this document Index in JSON errors.
#[cfg_attr(not(verus_keep_ghost), serde(expecting = "struct Index"))]
struct Catalog<V> {
    #[cfg_attr(not(verus_keep_ghost), serde(flatten))]
    publication: Publication,
    targets: BTreeMap<String, Target>,
    shards: BTreeMap<String, Shard<V>>,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct CompilerDag {
    environment: (String, Vec<String>, String),
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct CompilerPlan {
    #[cfg_attr(not(verus_keep_ghost), serde(flatten))]
    publication: Publication,
    compiler_dag: CompilerDag,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct FileInput {
    kind: String,
    path: String,
    presence: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct Observation {
    presence: String,
    sha256: String,
    length: u64,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct MeasuredFile {
    declaration: FileInput,
    observation: Observation,
}

#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
struct CachePlan<V> {
    schema: String,
    consumer: String,
    inputs: BTreeMap<String, V>,
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 8cd4f4b03ebefc62793f73d8a82ca70c2bf41a0504986900cac84475cfac7797 Open the native path and deserialize a single JSON document through a buffered reader.
fn read<T: serde::de::DeserializeOwned>(path: &Path) -> Result<T, Box<dyn Error>> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==digest_bytes(text.spec_bytes())))]
fn digest(text: &str) -> bool {
    let b = text.as_bytes();
    if b.len() != 64 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant b@==text.spec_bytes(),i<=b.len(),b.len()==64,
            forall |j:int|0<=j<i==>(48<=#[trigger] b@[j]<=57 || 97<=b@[j]<=102),
        decreases b.len()-i,
    ))]
    while i < b.len() {
        let c = b[i];
        if !((b'0' <= c && c <= b'9') || (b'a' <= c && c <= b'f')) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!digest_bytes(b@));}
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
type Index = Catalog<serde_json::Value>;
const BAD_PUBLICATION: &str = "invalid compiler publication or current module inputs";
const BAD_PLAN: &str = "wrong Chrono cache plan";
const NO_READING: &str = "missing shard reading";
const BAD_READING: &str = "shard reading does not identify the staged archive";
const NO_MODULE: &str = "module missing from index";
const NO_SHARD: &str = "shard missing from index";
const BAD_SHARD: &str = "invalid compiler shard descriptor";
const MISMATCH: &str = "compiler inputs, member or physical shard differ";

type Fields<T> = BTreeMap<String, T>;
#[cfg(verus_keep_ghost)]
verus! {
trait Admission:Codec+Sized {
    type Path;
    type Value;
    spec fn loaded<T>(self, path:Self::Path)->(Self,Result<T,Self::Fault>);
    spec fn entry<T>(map:&Fields<T>, key:Seq<char>)->Option<(&String,&T)>;
    spec fn reading(value:&Self::Value)->Result<MeasuredFile,Self::Fault>;
    spec fn error(reason:Seq<char>)->Self::Fault;
    fn load<T>(&mut self,path:&Self::Path)->(r:Result<T,Self::Fault>) ensures (*final(self),r)==old(self).loaded::<T>(*path);
    fn lookup<'a,T>(map:&'a Fields<T>,key:&str)->(out:Option<(&'a String,&'a T)>)
        ensures out==Self::entry(map,key@);
    fn measured(value:&Self::Value)->(r:Result<MeasuredFile,Self::Fault>) ensures r==Self::reading(value);
    fn fail(reason:&'static str)->(e:Self::Fault) ensures e==Self::error(reason@);
}
spec fn valid_publication(q:&Request,p:&Publication,c:&Publication)->bool{
    &&& p.schema@==c.schema@ && p.kind@==c.kind@ && p.version@==c.version@
    &&& p.source@==c.source@ && p.mathlib@==c.mathlib@
    &&& p.schema@=="lean-module-shards-v1"@ && p.kind@=="compiler"@
    &&& p.version@.len()!=0 && q.module@.len()!=0 && q.environment.0@.len()!=0
    &&& digest_bytes(vstd::utf8::encode_utf8(q.compiler_input@))
}
spec fn observed<A:Admission>(cache:&CachePlan<A::Value>)->Result<Observation,A::Fault>{
    if cache.schema@!="chrono-cache-plan/v2"@ || cache.consumer@!="lean.restore"@ {Err(A::error(BAD_PLAN@))}
    else {match A::entry(&cache.inputs,"shard"@){
        None=>Err(A::error(NO_READING@)),
        Some((_,v))=>match A::reading(v){
            Err(e)=>Err(e),
            Ok(m)=>if m.declaration.kind@=="file"@ && m.declaration.path@=="shard.tar.gz"@
                    && m.declaration.presence@=="present"@ && m.observation.presence@=="present"@ {
                Ok(m.observation)
            }else{Err(A::error(BAD_READING@))},
        },
    }}
}
spec fn input_key(t:&Target)->Seq<char>{
    match t.compiler_input {Some(x)=>x@,None=>t.key@}
}
spec fn target_record<A:Admission>(index:&Catalog<A::Value>,name:Seq<char>)->Result<(&String,&Target,&Shard<A::Value>),A::Fault>{
    match A::entry(&index.targets,name){
        None=>Err(A::error(NO_MODULE@)),
        Some((m,t))=>match A::entry(&index.shards,t.shard@){
            None=>Err(A::error(NO_SHARD@)),
            Some((_,s))=>if s.artifact_kind@=="compiler"@ && digest_bytes(vstd::utf8::encode_utf8(s.sha256@)){
                Ok((m,t,s))
            }else{Err(A::error(BAD_SHARD@))},
        },
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Admission: Codec + Sized {
    type Path;
    type Value: serde::de::DeserializeOwned;
    fn load<T: serde::de::DeserializeOwned>(&mut self, path: &Self::Path)
    -> Result<T, Self::Fault>;
    fn lookup<'a, T>(map: &'a Fields<T>, key: &str) -> Option<(&'a String, &'a T)>;
    fn measured(value: &Self::Value) -> Result<MeasuredFile, Self::Fault>;
    fn fail(reason: &'static str) -> Self::Fault;
}
#[cfg(not(verus_keep_ghost))]
impl Admission for Native {
    type Path = std::path::PathBuf;
    type Value = serde_json::Value;
    // verus-boundary 773e7c9396bca854f494640ae7a5fb5ce9859161e87887990ba78227e25a1bfb Use the same file reader and typed JSON decode for each supplied path.
    fn load<T: serde::de::DeserializeOwned>(
        &mut self,
        path: &Self::Path,
    ) -> Result<T, Self::Fault> {
        read(path)
    }
    // verus-boundary 4e18dc70bd38a4f12d082cd26b47edb037921772200b6d4beb64548bd96db9c6 Borrow the exact case-sensitive key and its value from the native map.
    fn lookup<'a, T>(map: &'a Fields<T>, key: &str) -> Option<(&'a String, &'a T)> {
        map.get_key_value(key)
    }
    // verus-boundary 20f354ac14a9b0f93417b2b65588c2a6c516d463c1a87e02b3175fddbda3e2d4 Decode the selected JSON value with the staged file schema.
    fn measured(value: &Self::Value) -> Result<MeasuredFile, Self::Fault> {
        Ok(serde_json::from_value(value.clone())?)
    }
    // verus-boundary 0e5f2de8c947e9f2379d7c8965aa3800aad09e1f0c26b95a3b1d415b5a45bb7c Convert a static diagnostic to the platform error type.
    fn fail(reason: &'static str) -> Self::Fault {
        reason.into()
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid_publication(q,p,c)))]
fn publication_matches(q: &Request, p: &Publication, c: &Publication) -> bool {
    p.schema.as_str() == c.schema.as_str()
        && p.kind.as_str() == c.kind.as_str()
        && p.version.as_str() == c.version.as_str()
        && p.source.as_str() == c.source.as_str()
        && p.mathlib.as_str() == c.mathlib.as_str()
        && p.schema.as_str() == "lean-module-shards-v1"
        && p.kind.as_str() == "compiler"
        && !p.version.as_str().is_empty()
        && !q.module.as_str().is_empty()
        && !q.environment.0.as_str().is_empty()
        && digest(q.compiler_input.as_str())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==observed::<A>(cache)))]
fn observation<A: Admission>(cache: &CachePlan<A::Value>) -> Result<Observation, A::Fault> {
    if cache.schema.as_str() != "chrono-cache-plan/v2" || cache.consumer.as_str() != "lean.restore"
    {
        return Err(A::fail(BAD_PLAN));
    }
    let Some((_, value)) = A::lookup(&cache.inputs, "shard") else {
        return Err(A::fail(NO_READING));
    };
    let m = A::measured(value)?;
    if m.declaration.kind.as_str() != "file"
        || m.declaration.path.as_str() != "shard.tar.gz"
        || m.declaration.presence.as_str() != "present"
        || m.observation.presence.as_str() != "present"
    {
        return Err(A::fail(BAD_READING));
    }
    Ok(m.observation)
}
#[cfg_attr(verus_keep_ghost,verus_spec(key=>ensures key@==input_key(target)))]
fn published_input(target: &Target) -> &str {
    match &target.compiler_input {
        Some(input) => input.as_str(),
        None => target.key.as_str(),
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==target_record::<A>(index,name@)))]
fn target_record_for<'a, A: Admission>(
    index: &'a Catalog<A::Value>,
    name: &str,
) -> Result<(&'a String, &'a Target, &'a Shard<A::Value>), A::Fault> {
    let Some((module, target)) = A::lookup(&index.targets, name) else {
        return Err(A::fail(NO_MODULE));
    };
    let Some((_, shard)) = A::lookup(&index.shards, target.shard.as_str()) else {
        return Err(A::fail(NO_SHARD));
    };
    if shard.artifact_kind.as_str() != "compiler" || !digest(shard.sha256.as_str()) {
        return Err(A::fail(BAD_SHARD));
    }
    Ok((module, target, shard))
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.len()==names.len(),
    forall|j:int| 0<=j<names.len()==>(#[trigger]out@[j])@==vstd::utf8::encode_utf8(names@[j]@),
))]
fn member_bytes<C: Codec>(names: &[String]) -> Vec<Vec<u8>> {
    let mut out = Vec::with_capacity(names.len());
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant out.len()<=names.len(),
            forall|j:int| 0<=j<out.len()==>(#[trigger]out@[j])@==vstd::utf8::encode_utf8(names@[j]@),
        decreases names.len()-out.len(),
    ))]
    while out.len() < names.len() {
        out.push(C::bytes(names[out.len()].clone()));
    }
    out
}
// The shared policy gives necessary conditions for admission. Keep its
// rejection path, including a policy refusal after successful decoding.
#[cfg(verus_keep_ghost)]
verus! {
spec fn same_archive<V>(s:&Shard<V>,o:&Observation,name:Seq<char>)->bool{
    &&& s.bytes>0 && s.bytes==o.length
    &&& vstd::utf8::encode_utf8(s.sha256@)==vstd::utf8::encode_utf8(o.sha256@)
    &&& vstd::utf8::encode_utf8(s.sha256@).len()==64
    &&& exists|i:int|0<=i<s.members.len() &&
        vstd::utf8::encode_utf8((#[trigger]s.members@[i])@)==vstd::utf8::encode_utf8(name)
        && (forall|j:int|0<=j<s.members.len() && j!=i==>
        vstd::utf8::encode_utf8((#[trigger]s.members@[j])@)!=vstd::utf8::encode_utf8(name))
}
spec fn checked<A:Admission>(q:Request,m:Seq<char>,env:Environment,input:Seq<char>,
    s:&Shard<A::Value>,o:&Observation,out:Result<(),A::Fault>)->bool{
    match A::encoded(q.environment){
        Err(e)=>out==Err(e),
        Ok(asked)=>match A::encoded(env){
            Err(e)=>out==Err(e),
            Ok(actual)=>out==Err(A::error(MISMATCH@)) || (out==Ok(()) &&
                vstd::utf8::encode_utf8(q.module@)==vstd::utf8::encode_utf8(m)
                && asked@==actual@ && vstd::utf8::encode_utf8(q.compiler_input@)==vstd::utf8::encode_utf8(input)
                && same_archive(s,o,q.module@)),
        },
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures checked::<A>(q,module@,env,input@,s,o,r)))]
fn check_archive<A: Admission>(
    q: Request,
    module: &String,
    env: Environment,
    input: &str,
    s: &Shard<A::Value>,
    o: &Observation,
) -> Result<(), A::Fault> {
    #[cfg(verus_keep_ghost)]
    let name: Ghost<Seq<u8>> = verus_exec_expr!(Ghost(vstd::utf8::encode_utf8(q.module@)));
    let published = Request {
        module: module.clone(),
        environment: env,
        compiler_input: input.to_string(),
    };
    let members = member_bytes::<A>(&s.members);
    let requested = q.identity::<A>()?;
    let found = published.identity::<A>()?;
    if !policy::allow_restore(
        &requested,
        &found,
        &members,
        s.sha256.as_str().as_bytes(),
        o.sha256.as_str().as_bytes(),
        s.bytes,
        o.length,
    ) {
        return Err(A::fail(MISMATCH));
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let i=choose|i:int|0<=i<members.len() && (#[trigger]members@[i])@==requested.module@
            && (forall|j:int|0<=j<members.len() && j!=i==>(#[trigger]members@[j])@!=requested.module@);
        assert(requested.module@==name@);
        assert(vstd::utf8::encode_utf8(s.members@[i]@)==name@);
        assert forall|j:int|0<=j<s.members.len() && j!=i implies
            vstd::utf8::encode_utf8((#[trigger]s.members@[j])@)!=name@ by {
            assert(members@[j]@!=requested.module@);
        }
        assert(vstd::utf8::encode_utf8(s.sha256@)==vstd::utf8::encode_utf8(o.sha256@));
        assert(same_archive(s,o,q.module@));
    }
    Ok(())
}
type Accepted<A> = Result<(String, Catalog<<A as Admission>::Value>), <A as Codec>::Fault>;
#[cfg(verus_keep_ghost)]
verus! {
spec fn decided<A:Admission>(q:Request,index:Catalog<A::Value>,plan:CompilerPlan,cache:CachePlan<A::Value>,r:Accepted<A>)->bool{
    if !valid_publication(&q,&index.publication,&plan.publication){r==Err(A::error(BAD_PUBLICATION@))}
    else {match observed::<A>(&cache){
        Err(e)=>r==Err(e),
        Ok(o)=>match target_record::<A>(&index,q.module@){
            Err(e)=>r==Err(e),
            Ok((m,t,s))=>{
                &&& checked::<A>(q,m@,plan.compiler_dag.environment,input_key(t),s,&o,match r {Ok(_)=>Ok(()),Err(e)=>Err(e)})
                &&& r matches Ok((name,table)) ==> name@==q.module@ && table==index
            },
        },
    }}
}
spec fn admitted<A:Admission>(io:A,req:A::Path,ix:A::Path,plan:A::Path,obs:A::Path,out:(A,Accepted<A>))->bool{
    let (a,qr)=io.loaded::<Request>(req);
    match qr {
        Err(e)=>out==(a,Err(e)),
        Ok(q)=>{
            let (b,ir)=a.loaded::<Catalog<A::Value>>(ix);
            match ir {
                Err(e)=>out==(b,Err(e)),
                Ok(i)=>{
                    let (c,pr)=b.loaded::<CompilerPlan>(plan);
                    match pr{
                        Err(e)=>out==(c,Err(e)),
                        Ok(p)=>{
                            let (d,cr)=c.loaded::<CachePlan<A::Value>>(obs);
                            out.0==d && match cr{
                                Err(e)=>out.1==Err(e),
                                Ok(cache)=>decided::<A>(q,i,p,cache,out.1),
                            }
                        },
                    }
                },
            }
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures decided::<A>(q,index,plan,cache,r)))]
fn decide<A: Admission>(
    q: Request,
    index: Catalog<A::Value>,
    plan: CompilerPlan,
    cache: CachePlan<A::Value>,
) -> Accepted<A> {
    if !publication_matches(&q, &index.publication, &plan.publication) {
        return Err(A::fail(BAD_PUBLICATION));
    }
    let observed = observation::<A>(&cache)?;
    let (module, target, shard) = target_record_for::<A>(&index, q.module.as_str())?;
    let name = q.module.clone();
    check_archive::<A>(
        q,
        module,
        plan.compiler_dag.environment,
        published_input(target),
        shard,
        &observed,
    )?;
    Ok((name, index))
}

// Decode all four documents in order before deciding which publication or
// physical reading error to report. Retain the admitted index for installation.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures admitted::<A>(*old(io),*req,*index,*plan,*observation,(*final(io),r))))]
fn admit<A: Admission>(
    io: &mut A,
    req: &A::Path,
    index: &A::Path,
    plan: &A::Path,
    observation: &A::Path,
) -> Accepted<A> {
    let q = io.load(req)?;
    let table = io.load(index)?;
    let compiler = io.load(plan)?;
    let cache = io.load(observation)?;
    decide::<A>(q, table, compiler, cache)
}
#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let paths: Vec<_> = std::env::args_os()
        .skip(1)
        .map(std::path::PathBuf::from)
        .collect();
    let result = match paths.as_slice() {
        [command, root, state, args @ ..]
            if matches!(
                command.to_str(),
                Some("actions-shard-restore-plan" | "actions-shard-install")
            ) =>
        {
            if !matches!(state.to_str(), Some("complete" | "resume")) {
                eprintln!("expected complete or resume shard state");
                return std::process::ExitCode::from(2);
            }
            let result = if command.as_os_str() == "actions-shard-install" {
                legacy_seed::runtime::checkout_install(root, state, args)
            } else {
                legacy_seed::runtime::checkout_plan(root, state, args)
            };
            match result {
                Ok(status) => return status,
                Err(error) => {
                    eprintln!("Actions shard {}: {error}", command.display());
                    return std::process::ExitCode::FAILURE;
                }
            }
        }
        [command, root, state] if command.as_os_str() == "actions-shard-identity" => {
            if !matches!(state.to_str(), Some("complete" | "resume")) {
                eprintln!("expected complete or resume shard state");
                return std::process::ExitCode::from(2);
            }
            match legacy_seed::runtime::checkout_identity(root, state) {
                Ok(identity) => println!("{identity}"),
                Err(error) => {
                    eprintln!("Actions shard identity: {error}");
                    return std::process::ExitCode::FAILURE;
                }
            }
            Ok(())
        }
        [command, index] if command.as_os_str() == "legacy-seed-key" => {
            match legacy_seed::runtime::validate(index) {
                Ok(key) => println!("{key}"),
                Err(error) => {
                    eprintln!("legacy seed: {error}");
                    return std::process::ExitCode::FAILURE;
                }
            }
            Ok(())
        }
        [command, root, name] if command.as_os_str() == "leaf-input" => {
            let resolved = serde_json::from_reader(std::io::stdin().lock())
                .map_err(Box::<dyn Error>::from)
                .and_then(|environment| {
                    leaf::input(root, name.to_str().ok_or("non-UTF8 module")?, &environment)
                });
            return match resolved {
                Ok(value) => {
                    println!("{value}");
                    std::process::ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!("compiler input: {error}");
                    if error.is::<leaf::HeaderObservationError>() {
                        std::process::ExitCode::FAILURE
                    } else {
                        std::process::ExitCode::from(2)
                    }
                }
            };
        }
        [req, index, plan, observation] => {
            admit(&mut Native, req, index, plan, observation).map(|_| ())
        }
        [
            command,
            req,
            index,
            plan,
            observation,
            archive,
            stage,
            destination,
            chrono,
        ] if command.as_os_str() == "install" => admit(&mut Native, req, index, plan, observation)
            .and_then(|(name, index)| {
                shard::install(&index, &name, archive, stage, destination, chrono)
            }),
        _ => {
            Err("usage: trureturing-compiler-cache REQUEST INDEX COMPILER_PLAN CHRONO_PLAN".into())
        }
    };
    match result {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("compiler restore: {error}");
            std::process::ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod admission_tests {
    use super::*;

    #[test]
    fn identity_binds_module_compact_environment_and_input_without_normalization() {
        let q = Request {
            module: "A.δ ".into(),
            environment: ("λ".into(), vec!["a\n".into(), "b".into()], "\"".into()),
            compiler_input: "x\0".into(),
        };
        let id = q.identity::<Native>().unwrap();
        assert_eq!(id.module, "A.δ ".as_bytes());
        assert_eq!(id.environment, r#"["λ",["a\n","b"],"\""]"#.as_bytes());
        assert_eq!(id.input, b"x\0");
    }

    #[test]
    fn identity_keeps_the_first_environment_encoding_error() {
        struct Broken;
        impl Codec for Broken {
            type Fault = &'static str;
            fn encode(env: &Environment) -> Result<Vec<u8>, Self::Fault> {
                assert_eq!(env.0, "lean");
                Err("encode")
            }
            fn bytes(s: String) -> Vec<u8> {
                assert_eq!(s, "A");
                s.into_bytes()
            }
        }
        let q = Request {
            module: "A".into(),
            environment: ("lean".into(), vec![], String::new()),
            compiler_input: "input".into(),
        };
        assert_eq!(q.identity::<Broken>().err(), Some("encode"));
    }
    #[test]
    fn digest_requires_exactly_sixty_four_lower_hex_bytes() {
        for n in [0, 1, 63, 64, 65, 128] {
            assert_eq!(digest(&"f".repeat(n)), n == 64);
        }
        assert!(!digest(&"é".repeat(32)));
        for i in 0..64 {
            let mut b = [b'0'; 64];
            for c in 0..=127 {
                b[i] = c;
                assert_eq!(
                    digest(std::str::from_utf8(&b).unwrap()),
                    b"0123456789abcdef".contains(&c),
                    "{i} {c}"
                );
            }
        }
    }
    #[test]
    fn read_preserves_open_and_json_errors_and_requires_the_original_environment_shape() {
        let dir = std::env::temp_dir().join(format!("lean-cache-admission-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let path = dir.join("request");
        assert_eq!(
            read::<Request>(&path)
                .err()
                .unwrap()
                .downcast_ref::<std::io::Error>()
                .unwrap()
                .kind(),
            std::io::ErrorKind::NotFound
        );
        for body in [
            r#"{"module":"D","environment":["x",[]],"compiler_input":"y"}"#,
            r#"{"module":"D","environment":["x",[],""],"compiler_input":"y"} {}"#,
        ] {
            std::fs::write(&path, body).unwrap();
            assert!(
                read::<Request>(&path)
                    .err()
                    .unwrap()
                    .is::<serde_json::Error>()
            );
        }
        std::fs::write(
            &path,
            br#"{"module":"D","environment":["x",[],""],"compiler_input":"y"}"#,
        )
        .unwrap();
        let q: Request = read(&path).unwrap();
        assert_eq!((q.module, q.compiler_input), ("D".into(), "y".into()));
        std::fs::remove_file(&path).unwrap();
        std::fs::remove_dir(&dir).unwrap();
    }

    use serde_json::{Value, json};
    use std::path::PathBuf;
    fn inputs() -> [Value; 4] {
        let env = json!(["lean", ["one", "two"], "-j1"]);
        let key = "12".repeat(32);
        let publication = json!({"schema":"lean-module-shards-v1","kind":"compiler","version":"v1","source":"S","mathlib":"M"});
        let mut index = publication.clone();
        index["targets"] = json!({"D":{"key":key,"shard":"part"}});
        index["shards"] = json!({"part":{"artifact_kind":"compiler","members":["C","D"],"bytes":17,
       "sha256":"ab".repeat(32),"origins":["C"],"group":"group"}});
        let mut plan = publication;
        plan["compiler_dag"] = json!({"environment":env});
        [
            json!({"module":"D","environment":env,"compiler_input":key}),
            index,
            plan,
            json!({"schema":"chrono-cache-plan/v2","consumer":"lean.restore","inputs":{"shard":{
                "declaration":{"kind":"file","path":"shard.tar.gz","presence":"present"},
                "observation":{"presence":"present","sha256":"ab".repeat(32),"length":17}
            }}}),
        ]
    }

    #[derive(Default)]
    struct Reader {
        records: Vec<Value>,
        reads: Vec<PathBuf>,
    }
    impl Codec for Reader {
        type Fault = Box<dyn Error>;
        fn encode(env: &Environment) -> Result<Vec<u8>, Self::Fault> {
            Native::encode(env)
        }
        fn bytes(s: String) -> Vec<u8> {
            Native::bytes(s)
        }
    }
    impl Admission for Reader {
        type Path = PathBuf;
        type Value = Value;
        fn load<T: serde::de::DeserializeOwned>(&mut self, p: &PathBuf) -> Result<T, Self::Fault> {
            let n = self.reads.len();
            self.reads.push(p.clone());
            Ok(serde_json::from_value(
                self.records.get(n).ok_or("missing")?.clone(),
            )?)
        }
        fn lookup<'a, T>(m: &'a Fields<T>, k: &str) -> Option<(&'a String, &'a T)> {
            Native::lookup(m, k)
        }
        fn measured(v: &Value) -> Result<MeasuredFile, Self::Fault> {
            Native::measured(v)
        }
        fn fail(reason: &'static str) -> Self::Fault {
            Native::fail(reason)
        }
    }

    fn reading(records: Vec<Value>) -> (Vec<PathBuf>, Accepted<Reader>) {
        let mut reader = Reader {
            records,
            ..Reader::default()
        };
        let result = admit(
            &mut reader,
            &"req".into(),
            &"index".into(),
            &"plan".into(),
            &"cache".into(),
        );
        (reader.reads, result)
    }
    fn result(records: [Value; 4]) -> Result<(String, Index), String> {
        let (seen, r) = reading(Vec::from(records));
        assert_eq!(seen, ["req", "index", "plan", "cache"].map(PathBuf::from));
        r.map_err(|e| e.to_string())
    }
    fn rejects(rows: [Value; 4], why: &str) {
        assert_eq!(result(rows).err().as_deref(), Some(why));
    }

    #[test]
    fn admission_decodes_in_order_and_stops_on_the_first_missing_or_malformed_document() {
        let paths = ["req", "index", "plan", "cache"].map(PathBuf::from);
        for n in 0..4 {
            let (seen, r) = reading(inputs()[..n].to_vec());
            assert_eq!(seen, paths[..=n]);
            assert_eq!(r.err().unwrap().to_string(), "missing");
            let mut rows = Vec::from(inputs());
            rows[0]["module"] = json!("");
            rows[n] = Value::Null;
            let (seen, r) = reading(rows);
            assert_eq!(seen, paths[..=n]);
            let e = r.err().unwrap().downcast::<serde_json::Error>().unwrap();
            if n == 1 {
                assert_eq!(e.to_string(), "invalid type: null, expected struct Index");
                assert_eq!((e.line(), e.column()), (0, 0));
                let e = serde_json::from_reader::<_, Index>(BufReader::new(&b"null"[..]))
                    .err()
                    .unwrap();
                assert_eq!(
                    e.to_string(),
                    "invalid type: null, expected struct Index at line 1 column 4"
                );
                assert_eq!((e.line(), e.column()), (1, 4));
            }
        }
    }
    #[test]
    fn publication_binds_all_five_fields_before_the_cache_and_rejects_invalid_current_inputs() {
        for field in ["schema", "kind", "version", "source", "mathlib"] {
            let mut rows = inputs();
            rows[2][field] = json!("other");
            rows[3]["consumer"] = json!("wrong");
            rejects(rows, BAD_PUBLICATION);
        }
        for (field, text) in [("schema", ""), ("kind", "report"), ("version", "")] {
            let mut rows = inputs();
            for n in [1, 2] {
                rows[n][field] = json!(text);
            }
            rejects(rows, BAD_PUBLICATION);
        }
        for field in ["module", "compiler_input", "environment"] {
            let mut rows = inputs();
            if field == "environment" {
                rows[0][field][0] = json!("");
            } else {
                rows[0][field] = json!("");
            }
            rejects(rows, BAD_PUBLICATION);
        }
        let mut rows = inputs();
        for n in [1, 2] {
            rows[n]["source"] = json!("");
            rows[n]["mathlib"] = json!("");
        }
        assert!(result(rows).is_ok());
    }
    #[test]
    fn observation_checks_schema_and_consumer_before_decoding_the_shard() {
        for field in ["schema", "consumer"] {
            let mut rows = inputs();
            rows[3][field] = json!("");
            rows[3]["inputs"] = json!({});
            rejects(rows, BAD_PLAN);
        }
        let mut rows = inputs();
        rows[3]["inputs"] = json!({});
        rejects(rows, NO_READING);
        let mut rows = inputs();
        rows[3]["inputs"]["shard"] = Value::Null;
        assert!(
            reading(rows.into())
                .1
                .err()
                .unwrap()
                .is::<serde_json::Error>()
        );
    }
    #[test]
    fn observation_requires_the_staged_archive_and_both_presence_fields_before_lookup() {
        for (record, field, bad) in [
            ("declaration", "path", "./shard.tar.gz"),
            ("declaration", "kind", "File"),
            ("declaration", "presence", "absent"),
            ("observation", "presence", "missing"),
        ] {
            let mut rows = inputs();
            rows[3]["inputs"]["shard"][record][field] = json!(bad);
            rows[1]["targets"] = json!({});
            rejects(rows, BAD_READING);
        }
    }
    #[test]
    fn lookup_distinguishes_missing_module_missing_shard_and_invalid_descriptor() {
        let mut rows = inputs();
        rows[0]["module"] = json!("d");
        rows[1]["shards"] = json!({});
        rejects(rows, NO_MODULE);
        let mut rows = inputs();
        rows[1]["targets"]["D"]["shard"] = json!("Part");
        rejects(rows, NO_SHARD);
        for (field, bad) in [
            ("artifact_kind", "report".to_string()),
            ("sha256", "A".repeat(64)),
        ] {
            let mut rows = inputs();
            rows[1]["shards"]["part"][field] = json!(bad);
            rejects(rows, BAD_SHARD);
        }
    }
    #[test]
    fn compiler_input_falls_back_only_for_absent_or_null_values_and_returns_the_original_index() {
        let mut rows = inputs();
        assert!(result(rows.clone()).is_ok());
        rows[1]["targets"]["D"]["compiler_input"] = Value::Null;
        assert!(result(rows.clone()).is_ok());
        rows[1]["targets"]["D"]["compiler_input"] = json!("");
        rejects(rows.clone(), MISMATCH);
        rows[1]["targets"]["D"]["compiler_input"] = json!("12".repeat(32));
        rows[1]["targets"]["D"]["key"] = json!("old");
        let (name, index) = result(rows).unwrap();
        assert_eq!(name, "D");
        assert_eq!(index.targets["D"].key, "old");
        assert_eq!(index.shards["part"].group.as_deref(), Some("group"));
        assert_eq!(index.shards["part"].origins, Some(json!(["C"])));
    }
    #[test]
    fn policy_receives_both_environments_and_exactly_the_published_member_list() {
        for n in 0..3 {
            let mut rows = inputs();
            rows[2]["compiler_dag"]["environment"][n] = if n == 1 {
                json!(["two", "one"])
            } else {
                json!("other")
            };
            rejects(rows, MISMATCH);
        }
        for members in [json!([]), json!(["d"]), json!(["D", "C", "D"])] {
            let mut rows = inputs();
            rows[1]["shards"]["part"]["members"] = members;
            rejects(rows, MISMATCH);
        }
        let mut rows = inputs();
        rows[1]["shards"]["part"]["members"] = json!(["C", "D", "C"]);
        assert!(result(rows).is_ok());
    }
    #[test]
    fn archive_length_must_be_positive_and_both_digest_and_length_readings_must_match() {
        for length in [0, 16, 18, u64::MAX] {
            let mut rows = inputs();
            rows[3]["inputs"]["shard"]["observation"]["length"] = json!(length);
            if length == 0 {
                rows[1]["shards"]["part"]["bytes"] = json!(0);
            }
            rejects(rows, MISMATCH);
        }
        let mut rows = inputs();
        rows[3]["inputs"]["shard"]["observation"]["sha256"] = json!("ac".repeat(32));
        rejects(rows, MISMATCH);
    }
}
