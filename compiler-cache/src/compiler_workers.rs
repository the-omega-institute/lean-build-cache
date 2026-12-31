//! Freeze worker module metadata and check its inputs before materializing it.
use crate::publication_policy::{equal_bytes, lowercase_hex};
use crate::source_graph::LakePath;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost,verus_spec(bind => ensures
    bind == (pinned && (producer || interface))
))]
fn bind_source(pinned: bool, producer: bool, interface: bool) -> bool {
    pinned && (producer || interface)
}

#[cfg_attr(verus_keep_ghost,verus_spec(accept => ensures
    accept == valid_digest(expected@, actual@)
))]
fn file_matches(expected: &[u8], actual: &[u8]) -> bool {
    lowercase_hex(expected, 64) && equal_bytes(expected, actual)
}

#[cfg_attr(verus_keep_ghost,verus_spec(accept => ensures
    accept == (toolchain@ == local@ && elan@==active@ && same_partitions)
))]
fn environment_matches(
    toolchain: &[u8],
    local: &[u8],
    elan: &[u8],
    active: &[u8],
    same_partitions: bool,
) -> bool {
    same_partitions && equal_bytes(toolchain, local) && equal_bytes(elan, active)
}

// Field order is the seven-element tuple in deployed compiler plans.
#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize, serde::Deserialize))]
struct Module<P> {
    package: String,
    source: P,
    build: P,
    extra_builds: Vec<P>,
    conditional_backends: bool,
    shared_builds: Vec<P>,
    plugin_input: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn build_path<P: LakePath>(p: &P) -> Result<(), P::Fault> {
    if p.here() && !p.empty() { Ok(()) } else { p.clean_result() }
}

spec fn build_paths<P: LakePath>(paths: Seq<P>) -> Result<(), P::Fault>
    decreases paths.len()
{
    if paths.len() == 0 { Ok(()) } else {
        match build_path(&paths[0]) {
            Err(e) => Err(e),
            Ok(()) => build_paths(paths.drop_first()),
        }
    }
}

spec fn checked<P: LakePath>(m: &Module<P>, source: Result<(), P::Fault>) -> Result<(), P::Fault> {
    match source {
        Err(e) => Err(e),
        Ok(()) => match build_path(&m.build) {
            Err(e) => Err(e),
            Ok(()) => match build_paths(m.extra_builds@) {
                Err(e) => Err(e),
                Ok(()) => match build_paths(m.shared_builds@) {
                    Err(e) => Err(e),
                    Ok(()) => if m.package@.len() == 0 {
                        Err(P::diagnostic("missing compiler package"@))
                    } else { Ok(()) },
                },
            },
        },
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == build_path(path)))]
fn check_build<P: LakePath>(path: &P) -> Result<(), P::Fault> {
    // Lake accepts both empty and dot as source defaults. Only dot is a build root.
    if path.local_default() && !path.empty_path() {
        return Ok(());
    }
    path.clean()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == build_paths(paths@)))]
fn check_builds<P: LakePath>(paths: &[P]) -> Result<(), P::Fault> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(paths@.skip(0) == paths@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= paths.len(), build_paths(paths@.skip(i as int)) == build_paths(paths@),
        decreases paths.len() - i,
    ))]
    while i < paths.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(paths@.skip(i as int)[0] == paths@[i as int]);
            assert(paths@.skip(i as int).drop_first() == paths@.skip(i+1));
        }
        check_build(&paths[i])?;
        i += 1;
    }
    Ok(())
}

impl<P: LakePath> Module<P> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        *final(io)==old(io).validated(name@,&self.source).0,
        out==checked(self,old(io).validated(name@,&self.source).1),
    ))]
    fn check<W: Worker<P>>(&self, name: &str, io: &mut W) -> Result<(), P::Fault> {
        self.after_source(io.source(name, &self.source))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == checked(self, source)))]
    fn after_source(&self, source: Result<(), P::Fault>) -> Result<(), P::Fault> {
        source?;
        check_build(&self.build)?;
        check_builds(&self.extra_builds)?;
        check_builds(&self.shared_builds)?;
        if self.package.is_empty() {
            return Err(P::problem("missing compiler package"));
        }
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
type WorkerEnv = (String, Vec<String>, String);
#[cfg(not(verus_keep_ghost))]
use crate::Environment as WorkerEnv;

const WRONG_ENV: &str = "compiler environment differs from plan";
const NEED_TUPLE: &str = "expected compiler module tuple";

#[cfg(verus_keep_ghost)]
verus! {
spec fn bytes(value:String)->Seq<u8>{
    vstd::utf8::encode_utf8(value@)
}
spec fn valid_digest(expected:Seq<u8>,actual:Seq<u8>)->bool{
    &&& expected==actual
    &&& expected.len()==64
    &&& forall|i:int|0<=i<expected.len()==>
        (('0' as u8)<=(#[trigger] expected[i])<=('9' as u8) || ('a' as u8)<=expected[i]<=('f' as u8))
}
spec fn partitions(a:Seq<String>,b:Seq<String>)->bool{
    &&& a.len()==b.len()
    &&& forall|i:int|0<=i<a.len()==>bytes(#[trigger] a[i])==bytes(b[i])
}
spec fn consistent(a:WorkerEnv,b:WorkerEnv)->bool{
    bytes(a.0)==bytes(b.0) && bytes(a.2)==bytes(b.2) && partitions(a.1@,b.1@)
}

trait Entries<K,V>:Sized{
    spec fn left(&self)->Seq<(K,V)>;
    fn take_next(&mut self)->(r:Option<(K,V)>)
        ensures match r{
            None=>old(self).left().len()==0,
            Some(pair)=>old(self).left()==seq![pair]+final(self).left() &&
                old(self).left().len()>0 && pair==old(self).left()[0] &&
                final(self).left()==old(self).left().drop_first(),
        };
}

trait Files<P:LakePath>:Sized{
    spec fn environment(self)->(Self,Result<WorkerEnv,P::Fault>);
    spec fn directory(self)->(Self,Result<P,P::Fault>);
    spec fn checked_path(self,root:&P,path:&P)->(Self,Result<(),P::Fault>);
    spec fn hashed(self,root:&P,path:&P)->(Self,Result<String,P::Fault>);
    spec fn mismatch(path:&P)->P::Fault;
    fn current(&mut self)->(r:Result<WorkerEnv,P::Fault>) ensures (*final(self),r)==old(self).environment();
    fn root(&mut self)->(r:Result<P,P::Fault>) ensures (*final(self),r)==old(self).directory();
    fn check_path(&mut self,root:&P,path:&P)->(r:Result<(),P::Fault>)
        ensures (*final(self),r)==old(self).checked_path(root,path);
    fn hash(&mut self,root:&P,path:&P)->(r:Result<String,P::Fault>)
        ensures (*final(self),r)==old(self).hashed(root,path);
    fn differs(path:&P)->(e:P::Fault) ensures e==Self::mismatch(path);
}
spec fn input<P:LakePath,F:Files<P>>(io:F,root:&P,path:&P)->(F,Result<String,P::Fault>){
    let (next,ok)=io.checked_path(root,path);
    match ok{Err(e)=>(next,Err(e)),Ok(())=>next.hashed(root,path)}
}
spec fn check_files<P:LakePath,F:Files<P>>(io:F,root:&P,entries:Seq<(P,String)>)
    ->(F,Result<(),P::Fault>) decreases entries.len()
{
    if entries.len()==0{(io,Ok(()))}else{
        let (path,expected)=entries[0];
        let (next,found)=input(io,root,&path);
        match found{
            Err(e)=>(next,Err(e)),
            Ok(actual)=>if valid_digest(bytes(expected),bytes(actual)){
                check_files(next,root,entries.drop_first())
            }else{(next,Err(F::mismatch(&path)))}
        }
    }
}
spec fn checked_files<P:LakePath,F:Files<P>>(io:F,expected:WorkerEnv,entries:Seq<(P,String)>)
    ->(F,Result<(),P::Fault>){
    let (next,local)=io.environment();
    match local{
        Err(e)=>(next,Err(e)),
        Ok(env)=>if consistent(expected,env){
            let (read,path)=next.directory();
            match path{Err(e)=>(read,Err(e)),Ok(root)=>check_files(read,&root,entries)}
        }else{(next,Err(P::diagnostic(WRONG_ENV@)))}
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Entries<K, V>: Sized {
    fn take_next(&mut self) -> Option<(K, V)>;
}

#[cfg(not(verus_keep_ghost))]
trait Files<P: LakePath>: Sized {
    fn current(&mut self) -> Result<WorkerEnv, P::Fault>;
    fn root(&mut self) -> Result<P, P::Fault>;
    fn check_path(&mut self, root: &P, path: &P) -> Result<(), P::Fault>;
    fn hash(&mut self, root: &P, path: &P) -> Result<String, P::Fault>;
    fn differs(path: &P) -> P::Fault;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==partitions(a@,b@)))]
fn same_partitions(a: &[String], b: &[String]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=a.len(),a.len()==b.len(),
            forall|k:int|0<=k<i==>bytes(#[trigger] a@[k])==bytes(b@[k]),
        decreases a.len()-i,
    ))]
    while i < a.len() {
        if !equal_bytes(a[i].as_str().as_bytes(), b[i].as_str().as_bytes()) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(bytes(a@[i as int])!=bytes(b@[i as int]));}
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==input(*old(io),root,path)))]
fn file<P: LakePath, F: Files<P>>(io: &mut F, root: &P, path: &P) -> Result<String, P::Fault> {
    io.check_path(root, path)?;
    io.hash(root, path)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==checked_files(*old(io),expected,original.left()),
))]
fn verify_inputs<P: LakePath, F: Files<P>, E: Entries<P, String>>(
    io: &mut F,
    expected: WorkerEnv,
    original: E,
) -> Result<(), P::Fault> {
    let mut entries = original;
    let local = io.current()?;
    if !environment_matches(
        expected.0.as_str().as_bytes(),
        local.0.as_str().as_bytes(),
        expected.2.as_str().as_bytes(),
        local.2.as_str().as_bytes(),
        same_partitions(&expected.1, &local.1),
    ) {
        return Err(P::problem(WRONG_ENV));
    }
    let root = io.root()?;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant check_files(*io,&root,entries.left())==checked_files(*old(io),expected,original.left()),
        decreases entries.left().len(),
    ))]
    loop {
        let Some((path, expected)) = entries.take_next() else {
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=seq![(path,expected)]+entries.left();
            assert(remaining[0]==(path,expected));
            vstd::assert_seqs_equal!(remaining.drop_first(),entries.left());
            let (next,result)=input(*io,&root,&path);
            assert(check_files(*io,&root,remaining)==match result{
                Err(e)=>(next,Err(e)),Ok(actual)=>if valid_digest(bytes(expected),bytes(actual)){
                    check_files(next,&root,entries.left())
                }else{(next,Err(F::mismatch(&path)))}
            });
        }
        let actual = file(io, &root, &path)?;
        if !file_matches(expected.as_str().as_bytes(), actual.as_str().as_bytes()) {
            return Err(F::differs(&path));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Worker<P:LakePath>:Files<P>{
    type Json;
    type Inputs:Entries<P,String>;
    type Modules:Entries<String,Self::Json>;
    type Output;
    spec fn env_of(dag:&Self::Json)->Result<WorkerEnv,P::Fault>;
    spec fn files_of(dag:&Self::Json)->Result<Self::Inputs,P::Fault>;
    spec fn modules_of(dag:&Self::Json)->Result<Self::Modules,P::Fault>;
    spec fn tuple(row:&Self::Json)->bool;
    spec fn decoded(row:Self::Json)->Result<Module<P>,P::Fault>;
    spec fn validated(self,name:Seq<char>,path:&P)->(Self,Result<(),P::Fault>);
    spec fn empty()->Self::Output;
    spec fn inserted(map:Self::Output,key:String,module:Module<P>)->Self::Output;
    spec fn encoded(all:Self::Output)->Self::Json;

    fn decode_env(dag:&Self::Json)->(r:Result<WorkerEnv,P::Fault>) ensures r==Self::env_of(dag);
    fn decode_files(dag:&Self::Json)->(r:Result<Self::Inputs,P::Fault>) ensures r==Self::files_of(dag);
    fn decode_modules(dag:&Self::Json)->(r:Result<Self::Modules,P::Fault>) ensures r==Self::modules_of(dag);
    fn is_tuple(row:&Self::Json)->(r:bool) ensures r==Self::tuple(row);
    fn decode(row:Self::Json)->(r:Result<Module<P>,P::Fault>) ensures r==Self::decoded(row);
    fn source(&mut self,name:&str,path:&P)->(r:Result<(),P::Fault>)
        ensures (*final(self),r)==old(self).validated(name@,path);
    fn create()->(m:Self::Output) ensures m==Self::empty();
    fn put(map:&mut Self::Output,key:String,module:Module<P>)
        ensures *final(map)==Self::inserted(*old(map),key,module);
    fn encode(all:Self::Output)->(json:Self::Json) ensures json==Self::encoded(all);
}

spec fn materialize<P:LakePath,W:Worker<P>>(io:W,modules:Seq<(String,W::Json)>,all:W::Output)
    ->(W,Result<W::Json,P::Fault>) decreases modules.len(){
    if modules.len()==0{(io,Ok(W::encoded(all)))}else{
        let (name,row)=modules[0];
        if !W::tuple(&row){(io,Err(P::diagnostic(NEED_TUPLE@)))}else{
            match W::decoded(row){
                Err(e)=>(io,Err(e)),
                Ok(m)=>{
                    let (next,r)=io.validated(name@,&m.source);
                    match checked(&m,r){
                        Err(e)=>(next,Err(e)),
                        Ok(())=>materialize(next,modules.drop_first(),W::inserted(all,name,m))
                    }
                }
            }
        }
    }
}

spec fn snapshot_result<P:LakePath,W:Worker<P>>(io:W,expected:WorkerEnv,files:W::Inputs,modules:W::Modules)
    ->(W,Result<W::Json,P::Fault>){
    let (next,r)=checked_files(io,expected,files.left());
    match r{Err(e)=>(next,Err(e)),Ok(())=>materialize(next,modules.left(),W::empty())}
}

spec fn from_dag<P:LakePath,W:Worker<P>>(io:W,dag:&W::Json)
    ->(W,Result<W::Json,P::Fault>){
    match W::env_of(dag){
        Err(e)=>(io,Err(e)),
        Ok(env)=>match W::files_of(dag){
            Err(e)=>(io,Err(e)),
            Ok(files)=>match W::modules_of(dag){
                Err(e)=>(io,Err(e)),
                Ok(modules)=>snapshot_result(io,env,files,modules)
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Worker<P: LakePath>: Files<P> {
    type Json;
    type Inputs: Entries<P, String>;
    type Modules: Entries<String, Self::Json>;
    type Output;
    fn decode_env(dag: &Self::Json) -> Result<WorkerEnv, P::Fault>;
    fn decode_files(dag: &Self::Json) -> Result<Self::Inputs, P::Fault>;
    fn decode_modules(dag: &Self::Json) -> Result<Self::Modules, P::Fault>;
    fn is_tuple(row: &Self::Json) -> bool;
    fn decode(row: Self::Json) -> Result<Module<P>, P::Fault>;
    fn source(&mut self, name: &str, path: &P) -> Result<(), P::Fault>;
    fn create() -> Self::Output;
    fn put(map: &mut Self::Output, key: String, module: Module<P>);
    fn encode(all: Self::Output) -> Self::Json;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==materialize::<P,W>(*old(io),entries.left(),W::empty()),
))]
fn read_modules<P: LakePath, W: Worker<P>>(
    io: &mut W,
    entries: W::Modules,
) -> Result<W::Json, P::Fault> {
    let mut modules = W::create();
    let mut rows = entries;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant materialize::<P,W>(*io,rows.left(),modules)==materialize::<P,W>(*old(io),entries.left(),W::empty()),
        decreases rows.left().len(),
    ))]
    loop {
        let Some((name, row)) = rows.take_next() else {
            return Ok(W::encode(modules));
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=seq![(name,row)]+rows.left();
            assert(remaining[0]==(name,row));
            vstd::assert_seqs_equal!(remaining.drop_first(),rows.left());
            assert(materialize::<P,W>(*io,remaining,modules)==
                if !W::tuple(&row){(*io,Err(P::diagnostic(NEED_TUPLE@)))}else{
                    match W::decoded(row){
                        Err(e)=>(*io,Err(e)),
                        Ok(m)=>{
                            let (next,r)=io.validated(name@,&m.source);
                            match checked(&m,r){
                                Err(e)=>(next,Err(e)),
                                Ok(())=>materialize::<P,W>(next,rows.left(),W::inserted(modules,name,m))
                            }
                        }
                    }
                });
        }
        if !W::is_tuple(&row) {
            return Err(P::problem(NEED_TUPLE));
        }
        let module = W::decode(row)?;
        module.check(name.as_str(), io)?;
        W::put(&mut modules, name, module);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==snapshot_result::<P,W>(*old(io),environment,files,modules),
))]
fn read<P: LakePath, W: Worker<P>>(
    io: &mut W,
    environment: WorkerEnv,
    files: W::Inputs,
    modules: W::Modules,
) -> Result<W::Json, P::Fault> {
    verify_inputs(io, environment, files)?;
    read_modules(io, modules)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==from_dag::<P,W>(*old(io),dag),
))]
fn checked_modules<P: LakePath, W: Worker<P>>(
    io: &mut W,
    dag: &W::Json,
) -> Result<W::Json, P::Fault> {
    let environment = W::decode_env(dag)?;
    let files = W::decode_files(dag)?;
    let modules = W::decode_modules(dag)?;
    read(io, environment, files, modules)
}

const MISSING_DIGEST: &str = "missing tools release digest";
const INVALID_DIGEST: &str = "invalid tools release digest";
const WRONG_ARCHIVE: &str = "tools release differs from pin";

#[cfg(verus_keep_ghost)]
verus! {
trait Tools<P:LakePath>:Files<P>{
    type Paths;
    type Digests;
    type Iter;
    spec fn loaded(self,pin:&P)->(Self,Result<Vec<u8>,P::Fault>);
    spec fn decoded_pin(data:Seq<u8>)->Result<Option<String>,P::Fault>;
    spec fn archive_for(sha:Seq<char>)->P;
    spec fn content_digest(data:Seq<u8>)->Result<String,P::Fault>;
    spec fn config(self,root:&P)->(Self,Result<P,P::Fault>);
    spec fn present(self,path:&P)->(Self,bool);
    spec fn listed(paths:Self::Paths,path:P)->Self::Paths;
    spec fn sorted(paths:Self::Paths)->Seq<P>;
    spec fn remaining(iter:&Self::Iter)->Seq<P>;
    spec fn recorded(files:Self::Digests,path:P,sha:String)->Self::Digests;
    fn load_pin(&mut self,pin:&P)->(r:Result<Vec<u8>,P::Fault>) ensures (*final(self),r)==old(self).loaded(pin);
    fn release_sha(data:&[u8])->(r:Result<Option<String>,P::Fault>) ensures r==Self::decoded_pin(data@);
    fn archive_path(sha:&str)->(r:P) ensures r==Self::archive_for(sha@);
    fn digest(data:&[u8])->(r:Result<String,P::Fault>) ensures r==Self::content_digest(data@);
    fn interface(&mut self,root:&P)->(r:Result<P,P::Fault>) ensures (*final(self),r)==old(self).config(root);
    fn is_file(&mut self,path:&P)->(r:bool) ensures (*final(self),r)==old(self).present(path);
    fn include(paths:&mut Self::Paths,path:P) ensures *final(paths)==Self::listed(*old(paths),path);
    fn into_paths(paths:Self::Paths)->(r:Self::Iter) ensures Self::remaining(&r)==Self::sorted(paths);
    fn next_path(iter:&mut Self::Iter)->(r:Option<P>) ensures match r{
        None=>Self::remaining(old(iter)).len()==0,
        Some(path)=>Self::remaining(old(iter))==seq![path]+Self::remaining(final(iter))
            && Self::remaining(old(iter)).len()>0 && Self::remaining(old(iter))[0]==path &&
            Self::remaining(final(iter))==Self::remaining(old(iter)).drop_first()
    };
    fn insert(files:&mut Self::Digests,path:P,sha:String)
        ensures *final(files)==Self::recorded(*old(files),path,sha);
}

spec fn tool_archive<P:LakePath,T:Tools<P>>(io:T,root:&P,pin:&P,files:T::Digests)
    ->(T,T::Digests,Result<(),P::Fault>){
    let (checked,r)=io.checked_path(root,pin);
    if r is Err{(checked,files,r)}else{
        let (loaded,r)=checked.loaded(pin);
        if r is Err{(loaded,files,Err(r->Err_0))}else{
            let data=(r->Ok_0)@;
            match T::decoded_pin(data){
                Err(e)=>(loaded,files,Err(e)),
                Ok(None)=>(loaded,files,Err(P::diagnostic(MISSING_DIGEST@))),
                Ok(Some(sha))=>if !valid_digest(bytes(sha),bytes(sha)){
                    (loaded,files,Err(P::diagnostic(INVALID_DIGEST@)))
                }else{
                    let archive=T::archive_for(sha@);
                    let (read,r)=input(loaded,root,&archive);
                    match r{
                        Err(e)=>(read,files,Err(e)),
                        Ok(actual)=>if !valid_digest(bytes(sha),bytes(actual)){
                            (read,files,Err(P::diagnostic(WRONG_ARCHIVE@)))
                        }else{
                            let added=T::recorded(files,archive,actual);
                            match T::content_digest(data){
                                Err(e)=>(read,added,Err(e)),
                                Ok(hash)=>(read,T::recorded(added,*pin,hash),Ok(()))
                            }
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Tools<P: LakePath>: Files<P> {
    type Paths;
    type Digests;
    type Iter;
    fn load_pin(&mut self, pin: &P) -> Result<Vec<u8>, P::Fault>;
    fn release_sha(data: &[u8]) -> Result<Option<String>, P::Fault>;
    fn archive_path(sha: &str) -> P;
    fn digest(data: &[u8]) -> Result<String, P::Fault>;
    fn interface(&mut self, root: &P) -> Result<P, P::Fault>;
    fn is_file(&mut self, path: &P) -> bool;
    fn include(paths: &mut Self::Paths, path: P);
    fn into_paths(paths: Self::Paths) -> Self::Iter;
    fn next_path(iter: &mut Self::Iter) -> Option<P>;
    fn insert(files: &mut Self::Digests, path: P, sha: String);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
   (*final(io),*final(files),out)==tool_archive(*old(io),root,pin,*old(files)),
))]
fn bind_tools<P: LakePath, T: Tools<P>>(
    io: &mut T,
    root: &P,
    pin: &P,
    files: &mut T::Digests,
) -> Result<(), P::Fault> {
    io.check_path(root, pin)?;
    let data = io.load_pin(pin)?;
    let Some(sha) = T::release_sha(&data)? else {
        return Err(P::problem(MISSING_DIGEST));
    };
    if !lowercase_hex(sha.as_str().as_bytes(), 64) {
        return Err(P::problem(INVALID_DIGEST));
    }
    let archive = T::archive_path(sha.as_str());
    let actual = file(io, root, &archive)?;
    if !file_matches(sha.as_str().as_bytes(), actual.as_str().as_bytes()) {
        return Err(P::problem(WRONG_ARCHIVE));
    }
    T::insert(files, archive, actual);
    T::insert(files, pin.copy_path(), T::digest(&data)?);
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn add_candidate<P:LakePath,T:Tools<P>>(io:T,paths:T::Paths,dir:&P,name:Seq<char>)->(T,T::Paths){
    let path=dir.pushed(name);
    let (next,ok)=io.present(&path);
    (next,if ok{T::listed(paths,path)}else{paths})
}
spec fn add_lake_inputs<P:LakePath,T:Tools<P>>(io:T,paths:T::Paths,dir:&P)->(T,T::Paths){
    let (a,p)=add_candidate(io,paths,dir,"lakefile.toml"@);
    let (b,p)=add_candidate(a,p,dir,"lakefile.lean"@);
    add_candidate(b,p,dir,"lake-manifest.json"@)
}
spec fn named_inputs<P:LakePath,T:Tools<P>>(io:T,paths:T::Paths,config:&P)->(T,T::Paths){
    let (a,p)=add_lake_inputs(io,paths,&P::from_text(crate::source_graph::INSPECTOR@));
    let (b,p)=add_lake_inputs(a,p,config);
    add_lake_inputs(b,p,&P::from_text(crate::source_graph::REG@))
}
spec fn collected<P:LakePath,T:Tools<P>>(io:T,root:&P,left:Seq<P>,files:T::Digests)
    ->(T,T::Digests,Result<(),P::Fault>)
    decreases left.len(){
    if left.len()==0{(io,files,Ok(()))}else{
        let (next,r)=input(io,root,&left[0]);
        match r{Err(e)=>(next,files,Err(e)),Ok(sha)=>collected(next,root,left.drop_first(),T::recorded(files,left[0],sha))}
    }
}
spec fn pinned_inputs<P:LakePath,T:Tools<P>>(io:T,root:&P,pin:&P,paths:T::Paths,files:T::Digests)
    ->(T,T::Digests,Result<(),P::Fault>){
    let (next,added,result)=tool_archive(io,root,pin,files);
    if result is Err{(next,added,result)}else{
        let (loaded,r)=next.config(root);
        match r{
            Err(e)=>(loaded,added,Err(e)),
            Ok(dir)=>{
                let (done,full)=named_inputs(loaded,paths,&dir);
                collected(done,root,T::sorted(full),added)
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures
    (*final(io),*final(paths))==add_candidate(*old(io),*old(paths),dir,name@),
))]
fn candidate<P: LakePath, T: Tools<P>>(io: &mut T, paths: &mut T::Paths, dir: &P, name: &str) {
    let mut path = dir.copy_path();
    path.append_component(name);
    if io.is_file(&path) {
        T::include(paths, path);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures
    (*final(io),*final(paths))==add_lake_inputs(*old(io),*old(paths),dir),
))]
fn lake_inputs<P: LakePath, T: Tools<P>>(io: &mut T, paths: &mut T::Paths, dir: &P) {
    candidate(io, paths, dir, "lakefile.toml");
    candidate(io, paths, dir, "lakefile.lean");
    candidate(io, paths, dir, "lake-manifest.json");
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(files),out)==collected(*old(io),root,T::sorted(paths),*old(files)),
))]
fn collect_paths<P: LakePath, T: Tools<P>>(
    io: &mut T,
    root: &P,
    paths: T::Paths,
    files: &mut T::Digests,
) -> Result<(), P::Fault> {
    let mut iter = T::into_paths(paths);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant collected(*io,root,T::remaining(&iter),*files)==collected(*old(io),root,T::sorted(paths),*old(files)),
        decreases T::remaining(&iter).len(),
    ))]
    loop {
        let Some(path) = T::next_path(&mut iter) else {
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=seq![path]+T::remaining(&iter);
            assert(remaining[0]==path);
            vstd::assert_seqs_equal!(remaining.drop_first(),T::remaining(&iter));
            let (next,r)=input(*io,root,&path);
            assert(collected(*io,root,remaining,*files)==match r{
                Err(e)=>(next,*files,Err(e)),
                Ok(sha)=>collected(next,root,T::remaining(&iter),T::recorded(*files,path,sha))
            });
        }
        let sha = file(io, root, &path)?;
        T::insert(files, path, sha);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(files),out)==pinned_inputs(*old(io),root,pin,original,*old(files)),
))]
fn pin_inputs<P: LakePath, T: Tools<P>>(
    io: &mut T,
    root: &P,
    pin: &P,
    original: T::Paths,
    files: &mut T::Digests,
) -> Result<(), P::Fault> {
    bind_tools(io, root, pin, files)?;
    let inspector = P::path_text(crate::source_graph::INSPECTOR);
    let interface = io.interface(root)?;
    let reg = P::path_text(crate::source_graph::REG);
    let mut paths = original;
    lake_inputs(io, &mut paths, &inspector);
    lake_inputs(io, &mut paths, &interface);
    lake_inputs(io, &mut paths, &reg);
    collect_paths(io, root, paths, files)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|data:Vec<u8>| capture.requires((data,)) && read.requires((data,)),
    ensures match input{
        Err(e)=>out==Err(e),
        Ok(data)=>if worker{read.ensures((data,),out)}else{capture.ensures((data,),out)},
    },
))]
fn worker_request<T, E, R, C>(
    input: Result<Vec<u8>, E>,
    worker: bool,
    read: R,
    capture: C,
) -> Result<T, E>
where
    R: FnOnce(Vec<u8>) -> Result<T, E>,
    C: FnOnce(Vec<u8>) -> Result<T, E>,
{
    let data = input?;
    if worker { read(data) } else { capture(data) }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|value:T| emit.requires((value,)),
        forall|error:E| report.requires((error,)),
    ensures match result{
        Ok(value)=>out==0 && emit.ensures((value,),()),
        Err(error)=>out==1 && report.ensures((error,),()),
    },
))]
pub(crate) fn finish<T, E, W: FnOnce(T), F: FnOnce(E)>(result: Result<T, E>, emit: W, report: F) -> u8 {
    match result {
        Ok(value) => {
            emit(value);
            0
        }
        Err(error) => {
            report(error);
            1
        }
    }
}

const BAD_SCHEDULE: &str = "invalid compiler worker schedule";
const MISSING_TARGETS: &str = "missing compiler targets";
const PIN_PATH: &str = "Meta/tools-release.json";

#[cfg(verus_keep_ghost)]
verus! {
trait Capture<'a,P:LakePath>:Tools<P>+Worker<P> where Self::Json:'a{
    type Tuples;
    type Names;
    spec fn kind(req:&Self::Json)->Option<&str>;
    spec fn units_object(req:&Self::Json)->bool;
    spec fn targets_of(req:&'a Self::Json)->Option<Seq<String>>;
    spec fn rest(it:&Self::Names)->Seq<String>;
    spec fn module_at(req:&Self::Json,name:Seq<char>)->Self::Json;
    spec fn no_rows()->Self::Tuples;
    spec fn indexed(map:Self::Tuples,name:String,module:&Module<P>)->Self::Tuples;
    spec fn no_files()->Self::Digests;
    spec fn no_paths()->Self::Paths;
    fn plan_kind(req:&Self::Json)->(r:Option<&str>) ensures r==Self::kind(req);
    fn has_units(req:&Self::Json)->(r:bool) ensures r==Self::units_object(req);
    fn names(req:&'a Self::Json)->(r:Option<Self::Names>)
        ensures Self::targets_of(req)==match r{None=>None,Some(it)=>Some(Self::rest(&it))};
    fn next(it:&mut Self::Names)->(r:Option<String>) ensures match r{
        None=>Self::rest(old(it)).len()==0,
        Some(name)=>Self::rest(old(it))==seq![name]+Self::rest(final(it)) &&
            Self::rest(old(it)).len()>0 && Self::rest(old(it))[0]==name &&
            Self::rest(final(it))==Self::rest(old(it)).drop_first()
    };
    fn row(req:&Self::Json,name:&str)->(r:Self::Json)ensures r==Self::module_at(req,name@);
    fn tuples()->(r:Self::Tuples) ensures r==Self::no_rows();
    fn record(map:&mut Self::Tuples,name:String,module:&Module<P>)
        ensures *final(map)==Self::indexed(*old(map),name,module);
    fn files()->(r:Self::Digests)ensures r==Self::no_files();
    fn paths()->(r:Self::Paths)ensures r==Self::no_paths();
}

spec fn selected_sources<'a,P:LakePath,C:Capture<'a,P>>(io:C,req:&C::Json,pinned:bool,names:Seq<String>,
    rows:C::Tuples,paths:C::Paths)->(C,Result<(C::Tuples,C::Paths),P::Fault>) where C::Json:'a
    decreases names.len(){
    if names.len()==0{(io,Ok((rows,paths)))}else{
        let name=names[0];
        match C::decoded(C::module_at(req,name@)){
            Err(e)=>(io,Err(e)),
            Ok(m)=>{
                let (next,r)=io.validated(name@,&m.source);
                match checked(&m,r){
                    Err(e)=>(next,Err(e)),
                    Ok(())=>{
                        let selected=pinned && (m.source.under(&P::from_text(crate::source_graph::INSPECTOR@))
                            || bytes(m.package)=="leanInspectorInterface".spec_bytes());
                        let new_paths=if selected{C::listed(paths,m.source)}else{paths};
                        selected_sources(next,req,pinned,names.drop_first(),C::indexed(rows,name,&m),new_paths)
                    }
                }
            }
        }
    }
}
spec fn valid_schedule<'a,P:LakePath,C:Capture<'a,P>>(req:&C::Json)->bool where C::Json:'a{
    C::kind(req) is Some && C::kind(req).unwrap().spec_bytes()=="compiler".spec_bytes()
        && C::units_object(req)
}
spec fn captured<'a,P:LakePath,C:Capture<'a,P>>(io:C,req:&'a C::Json)->(C,Result<(WorkerEnv,C::Tuples,C::Digests),P::Fault>){
    let (a,r)=io.environment();
    if r is Err{(a,Err(r->Err_0))}else{
        let environment=r->Ok_0;
        let (b,r)=a.directory();
        if r is Err{(b,Err(r->Err_0))}else if !valid_schedule::<P,C>(req){
            (b,Err(P::diagnostic(BAD_SCHEDULE@)))
        }else{
            let root=r->Ok_0;
            let pin=P::from_text(PIN_PATH@);
            let (c,enabled)=b.present(&pin);
            match C::targets_of(req){
                None=>(c,Err(P::diagnostic(MISSING_TARGETS@))),
                Some(names)=>{
                    let (d,found)=selected_sources(c,req,enabled,names,C::no_rows(),C::no_paths());
                    match found{
                        Err(e)=>(d,Err(e)),
                        Ok((rows,paths))=>{
                            let (last,files,result)=if enabled{pinned_inputs(d,&root,&pin,paths,C::no_files())}
                                else{(d,C::no_files(),Ok(()))};
                            match result{
                                Err(e)=>(last,Err(e)),Ok(())=>(last,Ok((environment,rows,files)))
                            }
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Capture<'a, P: LakePath>: Tools<P> + Worker<P>
where
    Self::Json: 'a,
{
    type Tuples;
    type Names;
    fn plan_kind(req: &Self::Json) -> Option<&str>;
    fn has_units(req: &Self::Json) -> bool;
    fn names(req: &'a Self::Json) -> Option<Self::Names>;
    fn next(it: &mut Self::Names) -> Option<String>;
    fn row(req: &Self::Json, name: &str) -> Self::Json;
    fn tuples() -> Self::Tuples;
    fn record(map: &mut Self::Tuples, name: String, module: &Module<P>);
    fn files() -> Self::Digests;
    fn paths() -> Self::Paths;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==selected_sources(*old(io),req,pinned,C::rest(&original),C::no_rows(),C::no_paths()),
))]
fn select_sources<'a, P: LakePath, C: Capture<'a, P>>(
    io: &mut C,
    req: &C::Json,
    pinned: bool,
    original: C::Names,
) -> Result<(C::Tuples, C::Paths), P::Fault>
where
    C::Json: 'a,
{
    let mut it = original;
    let mut rows = C::tuples();
    let mut paths = C::paths();
    let inspector = P::path_text(crate::source_graph::INSPECTOR);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant selected_sources(*io,req,pinned,C::rest(&it),rows,paths)==
           selected_sources(*old(io),req,pinned,C::rest(&original),C::no_rows(),C::no_paths()),
           inspector==P::from_text(crate::source_graph::INSPECTOR@),
        decreases C::rest(&it).len(),
    ))]
    loop {
        let Some(name) = C::next(&mut it) else {
            return Ok((rows, paths));
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let all=seq![name]+C::rest(&it);
            assert(all[0]==name);
            vstd::assert_seqs_equal!(all.drop_first(),C::rest(&it));
            assert(selected_sources(*io,req,pinned,all,rows,paths)==
                match C::decoded(C::module_at(req,name@)){
                    Err(e)=>(*io,Err(e)),
                    Ok(m)=>{
                        let (next,r)=io.validated(name@,&m.source);
                        match checked(&m,r){
                            Err(e)=>(next,Err(e)),
                            Ok(())=>{
                                let selected=pinned && (m.source.under(&inspector)||bytes(m.package)=="leanInspectorInterface".spec_bytes());
                                let new_paths=if selected{C::listed(paths,m.source)}else{paths};
                                selected_sources(next,req,pinned,C::rest(&it),C::indexed(rows,name,&m),new_paths)
                            }
                        }
                    }
                });
        }
        let module = C::decode(C::row(req, name.as_str()))?;
        module.check(name.as_str(), io)?;
        C::record(&mut rows, name, &module);
        if bind_source(
            pinned,
            module.source.descends_from(&inspector),
            equal_bytes(
                module.package.as_str().as_bytes(),
                "leanInspectorInterface".as_bytes(),
            ),
        ) {
            C::include(&mut paths, module.source);
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==captured(*old(io),req)))]
fn capture<'a, P: LakePath, C: Capture<'a, P>>(
    io: &mut C,
    req: &'a C::Json,
) -> Result<(WorkerEnv, C::Tuples, C::Digests), P::Fault> {
    let environment = io.current()?;
    let root = io.root()?;
    let Some(kind) = C::plan_kind(req) else {
        return Err(P::problem(BAD_SCHEDULE));
    };
    if !equal_bytes(kind.as_bytes(), "compiler".as_bytes()) || !C::has_units(req) {
        return Err(P::problem(BAD_SCHEDULE));
    }
    let pin = P::path_text(PIN_PATH);
    let pinned = io.is_file(&pin);
    let Some(names) = C::names(req) else {
        return Err(P::problem(MISSING_TARGETS));
    };
    let (rows, paths) = select_sources(io, req, pinned, names)?;
    let mut files = C::files();
    if pinned {
        pin_inputs(io, &root, &pin, paths, &mut files)?;
    }
    Ok((environment, rows, files))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_keys::runtime::current_environment;
    use crate::source_graph::runtime::{
        ModuleSources, digest, installed, interface_config,
    };
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::OsStr,
        fs,
        path::{Path, PathBuf},
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    impl Module<PathBuf> {
        // verus-boundary e4c0b83437014aae2439c598652ba529d5a511d1cf5f39be82aefcda7aa697cf Serialize the deployed seven fields in their original order with serde_json.
        fn tuple(&self) -> Value {
            json!([
                self.package,
                self.source,
                self.build,
                self.extra_builds,
                self.conditional_backends,
                self.shared_builds,
                self.plugin_input
            ])
        }
    }

    #[derive(Default)]
    struct Checkout(ModuleSources);
    impl<K, V> Entries<K, V> for std::collections::btree_map::IntoIter<K, V> {
        // verus-boundary ab20aff5bb02846835e0f2f10933774948ebcc48f39bb046b0344b4988507fe8 Advance the standard BTreeMap consuming iterator in its original key order.
        fn take_next(&mut self) -> Option<(K, V)> {
            self.next()
        }
    }

    impl Files<PathBuf> for Checkout {
        // verus-boundary 8c85efa0c9258eaf495187e0579723efce953f0de3d5c65e7cd48422d926c08a Read the installed environment with compiler_keys::current_environment.
        fn current(&mut self) -> Result<WorkerEnv> {
            current_environment()
        }
        // verus-boundary 56228544510c9386cbb00e1aff79de5df9baf95c24f9d67e16af9e663882e63d Resolve the current checkout with the original OS canonicalization.
        fn root(&mut self) -> Result<PathBuf> {
            Ok(env::current_dir()?.canonicalize()?)
        }
        // verus-boundary ab57509c33649b76d42c4a01bc40184783cbe146c94a3e222de8920284d27c07 Delegate the regular-file and canonical-path checks to source_graph::installed.
        fn check_path(&mut self, root: &PathBuf, path: &PathBuf) -> Result<()> {
            installed(root, path)
        }
        // verus-boundary f5e72ecb1f0bf2ea56a9bd296519145a6c7634a5dd3a66f283b2b73e3905b92b Open the checked input through std and stream its contents into the shared digest reader.
        fn hash(&mut self, root: &PathBuf, path: &PathBuf) -> Result<String> {
            digest(fs::File::open(root.join(path))?)
        }
        // verus-boundary eecf6c035239e5fe5c5e8592188fad845519191233788faa8678c7f11aa70b4e Format the displayed OS path in the existing plan mismatch diagnostic.
        fn differs(path: &PathBuf) -> Box<dyn std::error::Error> {
            format!("compiler input differs from plan: {}", path.display()).into()
        }
    }

    trait NativeTools: Files<PathBuf> {
        fn bytes_at(&mut self, pin: &Path) -> Result<Vec<u8>>;
        fn config_at(&mut self, root: &Path) -> Result<PathBuf>;
        fn regular_file(&mut self, path: &Path) -> bool;
    }
    impl NativeTools for Checkout {
        // verus-boundary 81a16e429c223f6e9692a6acc3b255e66a8d52a1ca35007b5c46262b6098e57f Read the named pin directly through std filesystem I/O.
        fn bytes_at(&mut self, pin: &Path) -> Result<Vec<u8>> {
            Ok(fs::read(pin)?)
        }
        // verus-boundary 17a654e3f568902cd29fc24141cb8026851c1a44be2d9e2fe9b15f3272e8aa78 Delegate the interface directory lookup to the existing source graph resolver.
        fn config_at(&mut self, root: &Path) -> Result<PathBuf> {
            interface_config(root)
        }
        // verus-boundary 35e8b381e1feff4fb724e67ebd7e48921a248b4d6e5695b265f429505f3afec1 Observe std Path::is_file with its original missing and unreadable path behavior.
        fn regular_file(&mut self, path: &Path) -> bool {
            path.is_file()
        }
    }
    impl<N: NativeTools> Tools<PathBuf> for N {
        type Paths = BTreeSet<PathBuf>;
        type Digests = BTreeMap<PathBuf, String>;
        type Iter = std::collections::btree_set::IntoIter<PathBuf>;
        // verus-boundary 2e51da74af3c11af38a329489d6dea9997d52c2e6bb1c7efba03e4a34d515efd Forward the native pin path to the supplied file reader.
        fn load_pin(&mut self, pin: &PathBuf) -> Result<Vec<u8>> {
            self.bytes_at(pin)
        }
        // verus-boundary 56677bcc8c1b7e5beba41ca7264c821329ee9f5b18e5b41e651d82b9ae20dea9 Decode the JSON pin with serde_json and project its optional string digest.
        fn release_sha(data: &[u8]) -> Result<Option<String>> {
            let release: Value = serde_json::from_slice(data)?;
            Ok(release["sha256"].as_str().map(str::to_owned))
        }
        // verus-boundary f9bdab00c4fd35bc82c466b9a6ed7144f384d83d9ad73da299b5c16b80d3de04 Join the fixed native release directory to the supplied validated digest and archive extension.
        fn archive_path(sha: &str) -> PathBuf {
            Path::new("build/tools-releases").join(format!("{sha}.tar.gz"))
        }
        // verus-boundary ca62b284085796ad39246a8836975050bc3e0455bb857524a014b6e5c88bdc9e Feed the original pin bytes to the shared SHA-256 reader.
        fn digest(data: &[u8]) -> Result<String> {
            digest(data)
        }
        // verus-boundary 7d3c5044eda649c082061e8129bff6a4ce0760849279feb0936a184297c36c2a Forward the verified worker root to the supplied configuration resolver.
        fn interface(&mut self, root: &PathBuf) -> Result<PathBuf> {
            self.config_at(root)
        }
        // verus-boundary 2a0802826ec6b3d1ab69eeeb91f6a0d38ae34704dc1882a7fc51d61738825e21 Pass the exact path to the native file observation.
        fn is_file(&mut self, path: &PathBuf) -> bool {
            self.regular_file(path)
        }
        // verus-boundary 3179f7061f1e4e9422645106ff2a9ad2cac80efe68724a281c6329eb4896f2c7 Add the native path to the existing ordered set.
        fn include(paths: &mut Self::Paths, path: PathBuf) {
            paths.insert(path);
        }
        // verus-boundary ddff7a940739db91032237af25d409187dda70b4673733602ce7020ec0b75e98 Start the BTreeSet consuming iterator without cloning its paths.
        fn into_paths(paths: Self::Paths) -> Self::Iter {
            paths.into_iter()
        }
        // verus-boundary c36c1b4f5338362e9df74ab010fd29c486505f853dc481fa6f822bfe353542d2 Advance the native ordered set by one path.
        fn next_path(iter: &mut Self::Iter) -> Option<PathBuf> {
            iter.next()
        }
        // verus-boundary 29534dc81addb3f0cc42e9c39682811137cbd97036cb869a388af9618d2b7a02 Write the exact digest to the native map under the supplied path.
        fn insert(files: &mut Self::Digests, path: PathBuf, sha: String) {
            files.insert(path, sha);
        }
    }

    impl<'a, S: NativeTools + CheckSource> Capture<'a, PathBuf> for S {
        type Tuples = BTreeMap<String, Value>;
        type Names = serde_json::map::Keys<'a>;
        // verus-boundary 5694c59754d0203fab8d4ec06cb85ba7f7a657ff62c8e96b1613359da898ae3f Project the optional kind string from the native request object.
        fn plan_kind(req: &Value) -> Option<&str> {
            req["plan"]["kind"].as_str()
        }
        // verus-boundary 0f09d3f59c6ac03983f8c4819864a5cfc5ba188b54ef9dfd3eb244ec14b9899e Observe the JSON object kind of schedule.units.
        fn has_units(req: &Value) -> bool {
            req["schedule"]["units"].is_object()
        }
        // verus-boundary e3d626cef07d7468e1d1a12b89b8333b460c96138eb144961469e060a076dfd6 Borrow the existing map key iterator in JSON order without copying the target map.
        fn names(req: &'a Value) -> Option<Self::Names> {
            req["plan"]["targets"]
                .as_object()
                .map(serde_json::Map::keys)
        }
        // verus-boundary f803c05135534995103e4054b410faac1850d4f64cb9ca486b2bc374433a19ee Clone only the next name from the borrowed JSON map iterator.
        fn next(it: &mut Self::Names) -> Option<String> {
            it.next().cloned()
        }
        // verus-boundary 5910892930240de76df09dc2eb00ccf1e49a304f973f7db6a09bbc197d171c71 Clone the single module JSON entry indexed by the selected target name.
        fn row(req: &Value, name: &str) -> Value {
            req["modules"][name].clone()
        }
        // verus-boundary 2503caafc37824881ed5c68f1bcfbf65224d87f97f6dddc07c80b31252839953 Allocate the ordered tuple map with the standard library.
        fn tuples() -> Self::Tuples {
            BTreeMap::new()
        }
        // verus-boundary cc05142551ce2333c2c7ba06d0d111e8f2649ca249bc86a89a5e4ae45fdceb89 Serialize the original seven fields through Module::tuple and store them by target name.
        fn record(map: &mut Self::Tuples, name: String, module: &Module<PathBuf>) {
            map.insert(name, module.tuple());
        }
        // verus-boundary 582d03cac30afc5fb9aaab855b4ef8ef52423296bc4a82bb5fdea7a672bfed39 Allocate an ordered native map for the bound file digests.
        fn files() -> Self::Digests {
            BTreeMap::new()
        }
        // verus-boundary df322d7961e84be945ed308c8f22337edae1c6d85730d748f5319a15a16d9c98 Allocate the native ordered set for deduplicating source and configuration paths.
        fn paths() -> Self::Paths {
            BTreeSet::new()
        }
    }

    // verus-boundary d89e76cb9c84fc7c02426b4dddc5e480d7c77364fc9a7dd64cb22844b7c6f8ce Bind the native cached source validator to the worker snapshot routine.
    pub(crate) fn capture(request: Value) -> Result<Value> {
        capture_with(&mut Checkout::default(), request)
    }
    // verus-boundary 255c44fef8f2201957b6db593b739313ca0f1ff4e6c24b6ac1f4d3c15620a18c Move the original schedule and serialize the three verified snapshot fields with serde_json.
    fn capture_with<S: NativeTools + CheckSource>(io: &mut S, mut request: Value) -> Result<Value> {
        let (environment, modules, files) = super::capture(io, &request)?;
        let mut schedule = request["schedule"].take();
        schedule["modules"] = json!(modules);
        schedule["environment"] = json!(environment);
        schedule["files"] = json!(files);
        Ok(schedule)
    }

    #[derive(Deserialize)]
    struct Snapshot {
        environment: crate::Environment,
        files: BTreeMap<PathBuf, String>,
        modules: BTreeMap<String, Value>,
    }
    trait CheckSource: Files<PathBuf> {
        fn validate(&mut self, name: &str, path: &PathBuf) -> Result<()>;
    }
    impl CheckSource for Checkout {
        // verus-boundary 35912cc45abeeaccef8ff96e1269b0aeb4f7e8edecfed02bc9596651b1e28405 Use the existing ModuleSources cache for the native source path and checkout observations.
        fn validate(&mut self, name: &str, path: &PathBuf) -> Result<()> {
            self.0.check(name, path)
        }
    }
    impl<S: CheckSource> Worker<PathBuf> for S {
        type Json = Value;
        type Inputs = std::collections::btree_map::IntoIter<PathBuf, String>;
        type Modules = std::collections::btree_map::IntoIter<String, Value>;
        type Output = BTreeMap<String, Module<PathBuf>>;
        // verus-boundary 503b3554e1abf993acab38afde643d2a2ef1571634766bfd878feb70f8d1c7c7 Decode the environment field into the deployed toolchain, partitions and elan tuple with serde_json.
        fn decode_env(dag: &Value) -> Result<WorkerEnv> {
            Ok(serde_json::from_value(dag["environment"].clone())?)
        }
        // verus-boundary 5d60f2e08611f9a541c1f2379b5747a73ff710319506699f23a60eee2a4c4387 Decode the original ordered BTreeMap of native paths and digest strings with serde_json.
        fn decode_files(dag: &Value) -> Result<Self::Inputs> {
            Ok(serde_json::from_value::<BTreeMap<PathBuf, String>>(dag["files"].clone())?.into_iter())
        }
        // verus-boundary 1363e2d2fa22139126657aa1cb6b1d0d274982610180f9041158cdae9db7b595 Read module rows from serde_json in the existing BTreeMap order.
        fn decode_modules(dag: &Value) -> Result<Self::Modules> {
            Ok(serde_json::from_value::<BTreeMap<String, Value>>(dag["modules"].clone())?.into_iter())
        }
        // verus-boundary a359098cb3b08c78c4192d9180180713e261d049377303b11259f9fa43e02ea6 Observe the native serde_json array kind before decoding a module.
        fn is_tuple(row: &Value) -> bool {
            row.is_array()
        }
        // verus-boundary d4fab31f2fba8b1a1a7a20d359edfda3758814e668b485b782e917cde7caadf3 Deserialize the deployed seven fields from the supplied JSON tuple.
        fn decode(row: Value) -> Result<Module<PathBuf>> {
            Ok(serde_json::from_value(row)?)
        }
        // verus-boundary f76779914f305a559aa70760c2a0778c36aba2f578a0a9c600e1ab7d01120491 Forward the selected module name and path to the native source checker.
        fn source(&mut self, name: &str, path: &PathBuf) -> Result<()> {
            self.validate(name, path)
        }
        // verus-boundary ee9bb8e3270aefc9fa92ad2263569558a4c28173e1c26bef73ed329b59156c87 Allocate the original ordered map of validated modules.
        fn create() -> Self::Output {
            BTreeMap::new()
        }
        // verus-boundary 12218e464752eedec86e39f2c3339827bf10473b679b456d03a33b9760e9540a Insert the validated module into the native BTreeMap under its original name.
        fn put(map: &mut Self::Output, key: String, module: Module<PathBuf>) {
            map.insert(key, module);
        }
        // verus-boundary 2def4d4d538f7a05d7a3487e0e58eadd03f95a8bab3b700f686c7487988f38f6 Serialize the complete ordered map with the original JSON serializer.
        fn encode(all: Self::Output) -> Value {
            json!(all)
        }
    }

    // verus-boundary 51003ea1d65d6826b3c09df5474057605ddde41418e3d359e352d24967b403e5 Supply the native source cache and received compiler DAG to the verified field reader.
    pub(crate) fn checked_modules(dag: &Value) -> Result<Value> {
        super::checked_modules(&mut Checkout::default(), dag)
    }
    // verus-boundary d067a4e3989bd75ceab2a51321eb94bcf6348d8883c196b4e4f2849c346f2c1c Move the decoded environment and ordered native map iterators into the verified snapshot reader.
    fn read(snapshot: Snapshot) -> Result<Value> {
        super::read(
            &mut Checkout::default(),
            snapshot.environment,
            snapshot.files.into_iter(),
            snapshot.modules.into_iter(),
        )
    }

    // verus-boundary a099cb15f10333e66d15bb1d066cc1ed1595b8fab9a7ea5e0caf0fcb0372699f Bind native input, serde_json readers, standard output streams and ExitCode to worker_request and finish.
    pub fn run(path: &OsStr, worker: bool) -> ExitCode {
        let result = worker_request(
            fs::read(path).map_err(Into::into),
            worker,
            |bytes| read(serde_json::from_slice(&bytes)?),
            |bytes| capture(serde_json::from_slice(&bytes)?),
        );
        ExitCode::from(finish(
            result,
            |value| println!("{value}"),
            |err| eprintln!("compiler workers: {err}"),
        ))
    }

    #[test]
    fn worker_commands_forward_exact_bytes_to_one_reader_and_report_once() {
        use std::cell::RefCell;
        for worker in [true, false] {
            for stop in ["ok", "read", "decode"] {
                let events = RefCell::new(Vec::new());
                let dispatch = |label: &'static str, data: Vec<u8>| {
                    assert_eq!(data, b"{\n}\n");
                    events.borrow_mut().push(label);
                    if stop == "decode" {
                        Err("decode")
                    } else {
                        Ok("result")
                    }
                };
                let result = worker_request(
                    if stop == "read" {
                        Err("read")
                    } else {
                        Ok(b"{\n}\n".to_vec())
                    },
                    worker,
                    |data| dispatch("snapshot", data),
                    |data| dispatch("capture", data),
                );
                let code = finish(
                    result,
                    |v| events.borrow_mut().push(v),
                    |e| events.borrow_mut().push(e),
                );
                let name = if worker { "snapshot" } else { "capture" };
                assert_eq!(code, if stop == "ok" { 0 } else { 1 });
                assert_eq!(
                    events.into_inner(),
                    match stop {
                        "read" => vec!["read"],
                        "decode" => vec![name, "decode"],
                        _ => vec![name, "result"],
                    }
                );
            }
        }
    }

    #[cfg(test)]
    #[derive(Default)]
    struct Observed {
        events: Vec<String>,
        fault: &'static str,
    }
    #[cfg(test)]
    impl Files<PathBuf> for Observed {
        fn current(&mut self) -> Result<WorkerEnv> {
            self.events.push("environment".into());
            if self.fault == "environment" {
                return Err("environment unavailable".into());
            }
            Ok((
                "toolchain".into(),
                vec!["pkg".into(), "Ω".into()],
                "elan".into(),
            ))
        }
        fn root(&mut self) -> Result<PathBuf> {
            self.events.push("root".into());
            if self.fault == "root" {
                return Err("no root".into());
            }
            Ok("here".into())
        }
        fn check_path(&mut self, root: &PathBuf, path: &PathBuf) -> Result<()> {
            assert_eq!(root, Path::new("here"));
            self.events.push(format!("check:{}", path.display()));
            if self.fault == "redirect" {
                return Err("redirected".into());
            }
            Ok(())
        }
        fn hash(&mut self, root: &PathBuf, path: &PathBuf) -> Result<String> {
            assert_eq!(root, Path::new("here"));
            self.events.push(format!("hash:{}", path.display()));
            if self.fault == "hash" {
                return Err("read failure".into());
            }
            Ok(if self.fault == "uppercase" { "A" } else { "a" }.repeat(64))
        }
        fn differs(path: &PathBuf) -> Box<dyn std::error::Error> {
            Checkout::differs(path)
        }
    }
    #[cfg(test)]
    impl CheckSource for Observed {
        fn validate(&mut self, name: &str, path: &PathBuf) -> Result<()> {
            self.events
                .push(format!("source:{name}:{}", path.display()));
            if self.fault == "source" {
                return Err("source rejected".into());
            }
            Ok(())
        }
    }
    #[cfg(test)]
    fn snapshot() -> Value {
        json!({"environment":["toolchain",["pkg","Ω"],"elan"],"files":{"z":"a".repeat(64),"a":"a".repeat(64)},
          "modules":{"Z":["lib","Z.lean",".",[],false,[],false],"A":["app","src/A.lean","out",["."],true,["shared"],true]}})
    }

    #[test]
    fn snapshot_decodes_all_fields_before_checking_the_local_environment() {
        for field in ["environment", "files", "modules"] {
            let mut dag = snapshot();
            let fields = ["environment", "files", "modules"];
            let mut invalid = false;
            for name in fields {
                invalid |= field == name;
                if invalid {
                    dag[name] = json!(format!("invalid-{name}"));
                }
            }
            let mut io = Observed {
                fault: "environment",
                ..Default::default()
            };
            let e = super::checked_modules(&mut io, &dag)
                .unwrap_err()
                .to_string();
            assert!(e.contains(&format!("invalid-{field}")), "{e}");
            assert!(io.events.is_empty());
        }
        for bad in [
            json!(["other", ["pkg", "Ω"], "elan"]),
            json!(["toolchain", ["Ω", "pkg"], "elan"]),
            json!(["toolchain", ["pkg"], "elan"]),
            json!(["toolchain", ["pkg", "Ω"], "other"]),
        ] {
            let mut dag = snapshot();
            dag["environment"] = bad;
            let mut io = Observed {
                fault: "root",
                ..Default::default()
            };
            assert_eq!(
                super::checked_modules(&mut io, &dag)
                    .unwrap_err()
                    .to_string(),
                "compiler environment differs from plan"
            );
            assert_eq!(io.events, ["environment"]);
        }
    }
    #[test]
    fn snapshot_verifies_each_file_before_reading_any_module() {
        for (fault, expected, events) in [
            ("environment", "environment unavailable", "environment"),
            ("root", "no root", "environment root"),
            ("redirect", "redirected", "environment root check:a"),
            ("hash", "read failure", "environment root check:a hash:a"),
            (
                "uppercase",
                "compiler input differs from plan: a",
                "environment root check:a hash:a",
            ),
            (
                "mismatch",
                "compiler input differs from plan: z",
                "environment root check:a hash:a check:z hash:z",
            ),
        ] {
            let mut dag = snapshot();
            dag["modules"]["A"] = json!({});
            if fault == "uppercase" {
                dag["files"]["a"] = json!("A".repeat(64));
            }
            if fault == "mismatch" {
                dag["files"]["z"] = json!("b".repeat(64));
            }
            let mut io = Observed {
                fault,
                ..Default::default()
            };
            let err = super::checked_modules(&mut io, &dag)
                .unwrap_err()
                .to_string();
            assert_eq!(err, expected);
            assert_eq!(io.events.join(" "), events);
        }
    }
    #[test]
    fn snapshot_requires_tuples_and_preserves_the_first_module_error() {
        let dag = snapshot();
        let mut io = Observed::default();
        assert_eq!(
            super::checked_modules(&mut io, &dag).unwrap(),
            json!({
                "A":{"package":"app","source":"src/A.lean","build":"out","extra_builds":["."],"conditional_backends":true,"shared_builds":["shared"],"plugin_input":true},
                "Z":{"package":"lib","source":"Z.lean","build":".","extra_builds":[],"conditional_backends":false,"shared_builds":[],"plugin_input":false}
            })
        );
        let before = "environment root check:a hash:a check:z hash:z";
        assert_eq!(
            io.events.join(" "),
            format!("{before} source:A:src/A.lean source:Z:Z.lean")
        );
        for (bad, fault, expected, source) in [
            (json!({}), "", "expected compiler module tuple", false),
            (json!(["pkg"]), "", "invalid length 1", false),
            (
                json!([
                    "",
                    "A.lean",
                    "../main",
                    ["../extra"],
                    false,
                    ["../shared"],
                    false
                ]),
                "source",
                "source rejected",
                true,
            ),
            (
                json!([
                    "",
                    "A.lean",
                    "../main",
                    ["../extra"],
                    false,
                    ["../shared"],
                    false
                ]),
                "",
                "invalid source path ../main",
                true,
            ),
            (
                json!(["", "A.lean", ".", [], false, [], false]),
                "",
                "missing compiler package",
                true,
            ),
        ] {
            let mut bad_dag = dag.clone();
            bad_dag["modules"]["A"] = bad;
            bad_dag["modules"]["Z"] = Value::Null;
            let mut io = Observed {
                fault,
                ..Default::default()
            };
            let error = super::checked_modules(&mut io, &bad_dag)
                .unwrap_err()
                .to_string();
            assert!(error.starts_with(expected), "{error}");
            assert_eq!(
                io.events.join(" "),
                if source {
                    format!("{before} source:A:A.lean")
                } else {
                    before.to_string()
                }
            );
        }
    }

    #[cfg(test)]
    impl NativeTools for Observed {
        fn bytes_at(&mut self, pin: &Path) -> Result<Vec<u8>> {
            assert_eq!(pin, Path::new("Meta/tools-release.json"));
            self.events.push("pin".into());
            match self.fault {
                "read" => Err("pin unreadable".into()),
                "invalid" => Ok(b"{".to_vec()),
                "missing" => Ok(br#"{"sha256":false}"#.to_vec()),
                "short" => Ok(br#"{"sha256":"a"}"#.to_vec()),
                "wrong" => Ok(json!({"sha256":"b".repeat(64)}).to_string().into_bytes()),
                _ => Ok(json!({"sha256":"a".repeat(64)}).to_string().into_bytes()),
            }
        }
        fn config_at(&mut self, root: &Path) -> Result<PathBuf> {
            assert_eq!(root, Path::new("here"));
            self.events.push("interface".into());
            if self.fault == "config" {
                Err("invalid config".into())
            } else {
                Ok(PathBuf::from("ifc"))
            }
        }
        fn regular_file(&mut self, path: &Path) -> bool {
            self.events.push(format!("stat:{}", path.display()));
            if path == Path::new("Meta/tools-release.json") {
                return self.fault == "pinned";
            }
            matches!(
                path.to_str(),
                Some(
                    "ifc/lakefile.lean"
                        | "tools/lean-inspector/lakefile.toml"
                        | "tools/lean-inspector-reg/lake-manifest.json"
                )
            )
        }
    }
    #[test]
    fn tool_pin_rejects_redirects_and_digest_mismatches_before_project_files() {
        let root = PathBuf::from("here");
        let pin = PathBuf::from("Meta/tools-release.json");
        for (fault, msg, count) in [
            ("redirect", "redirected", 1),
            ("read", "pin unreadable", 2),
            ("invalid", "EOF", 2),
            ("missing", "missing tools release digest", 2),
            ("short", "invalid tools release digest", 2),
            ("hash", "read failure", 4),
            ("wrong", "tools release differs from pin", 4),
            ("config", "invalid config", 5),
        ] {
            let mut io = Observed {
                fault,
                ..Default::default()
            };
            let mut files = BTreeMap::new();
            let result = pin_inputs(&mut io, &root, &pin, BTreeSet::new(), &mut files);
            let err = result.unwrap_err().to_string();
            assert!(err.starts_with(msg), "{fault}: {err}");
            assert_eq!(io.events.len(), count, "{fault}: {:?}", io.events);
            assert_eq!(io.events[0], "check:Meta/tools-release.json");
            assert_eq!(files.len(), if fault == "config" { 2 } else { 0 });
            assert!(!io.events.iter().any(|e| e.starts_with("stat:")));
        }
    }
    #[test]
    fn tool_pin_covers_each_lake_input_and_hashes_the_ordered_union_once() {
        let mut io = Observed::default();
        let root = PathBuf::from("here");
        let pin = PathBuf::from("Meta/tools-release.json");
        let mut files = BTreeMap::new();
        let supplied = BTreeSet::from([
            PathBuf::from("ifc/lakefile.lean"),
            PathBuf::from("src/Tool.lean"),
        ]);
        pin_inputs(&mut io, &root, &pin, supplied, &mut files).unwrap();
        let archive = format!("build/tools-releases/{}.tar.gz", "a".repeat(64));
        let mut expected = vec![
            "check:Meta/tools-release.json".to_string(),
            "pin".into(),
            format!("check:{archive}"),
            format!("hash:{archive}"),
            "interface".into(),
        ];
        for dir in ["tools/lean-inspector", "ifc", "tools/lean-inspector-reg"] {
            for name in ["lakefile.toml", "lakefile.lean", "lake-manifest.json"] {
                expected.push(format!("stat:{dir}/{name}"));
            }
        }
        for path in [
            "ifc/lakefile.lean",
            "src/Tool.lean",
            "tools/lean-inspector/lakefile.toml",
            "tools/lean-inspector-reg/lake-manifest.json",
        ] {
            expected.push(format!("check:{path}"));
            expected.push(format!("hash:{path}"));
            assert_eq!(files[Path::new(path)], "a".repeat(64));
        }
        assert_eq!(io.events, expected);
        assert_eq!(files.len(), 6);
        assert_eq!(files[Path::new(&archive)], "a".repeat(64));
        let pin_bytes = json!({"sha256":"a".repeat(64)}).to_string();
        assert_eq!(files[&pin], digest(pin_bytes.as_bytes()).unwrap());
    }

    #[cfg(test)]
    fn request() -> Value {
        let row = |package: &str, source: &str| {
            json!({
                "package":package,"source":source,"build":".",
                "extra_builds":["e"],"conditional_backends":true,
                "shared_builds":["s"],"plugin_input":false
            })
        };
        json!({"plan":{"kind":"compiler","targets":{"A":{},"B":{},"C":{}}},
            "modules":{
                "A":row("lib","tools/lean-inspector/A.lean"),
                "B":row("leanInspectorInterface","B.lean"),
                "C":row("lib","tools/lean-inspector-extra/C.lean"),
                "Unselected":null},
            "schedule":{"units":{"a":{"rank":1}},"unrelated":42,"modules":"replaced","files":"replaced","environment":"replaced"}})
    }
    #[test]
    fn capture_preserves_the_schedule_and_binds_only_selected_tool_sources() {
        for pinned in [true, false] {
            let mut io = Observed {
                fault: if pinned { "pinned" } else { "" },
                ..Default::default()
            };
            let captured = capture_with(&mut io, request()).unwrap();
            assert_eq!(captured["unrelated"], 42);
            assert_eq!(captured["units"], json!({"a":{"rank":1}}));
            assert_eq!(
                captured["environment"],
                json!(["toolchain", ["pkg", "Ω"], "elan"])
            );
            assert_eq!(
                captured["modules"],
                json!({
                "A":["lib","tools/lean-inspector/A.lean",".",["e"],true,["s"],false],
                "B":["leanInspectorInterface","B.lean",".",["e"],true,["s"],false],
                "C":["lib","tools/lean-inspector-extra/C.lean",".",["e"],true,["s"],false]})
            );
            let files = captured["files"].as_object().unwrap();
            let expected = [
                "environment",
                "root",
                "stat:Meta/tools-release.json",
                "source:A:tools/lean-inspector/A.lean",
                "source:B:B.lean",
                "source:C:tools/lean-inspector-extra/C.lean",
            ];
            if pinned {
                assert_eq!(files.len(), 7);
                for key in ["B.lean", "tools/lean-inspector/A.lean"] {
                    assert_eq!(files[key], "a".repeat(64));
                }
                assert!(!files.contains_key("tools/lean-inspector-extra/C.lean"));
                assert_eq!(io.events[..6], expected);
                assert_eq!(io.events[6], "check:Meta/tools-release.json");
            } else {
                assert!(files.is_empty());
                assert_eq!(io.events, expected);
                let restored = super::checked_modules(&mut Observed::default(), &captured).unwrap();
                for name in ["A", "B", "C"] {
                    assert_eq!(restored[name], request()["modules"][name]);
                }
            }
        }
    }
    #[test]
    fn capture_stops_before_later_targets_and_pin_reads_on_invalid_inputs() {
        for (bad, expected, count) in [
            ("environment", "environment unavailable", 1),
            ("root", "no root", 2),
            ("kind", "invalid compiler worker schedule", 2),
            ("units", "invalid compiler worker schedule", 2),
            ("targets", "missing compiler targets", 3),
            ("source", "source rejected", 4),
            ("extra", "invalid source path ../bad", 4),
        ] {
            let mut io = Observed {
                fault: bad,
                ..Default::default()
            };
            let mut data = request();
            data["modules"]["B"] = Value::Null;
            match bad {
                "kind" => data["plan"]["kind"] = json!("report"),
                "targets" => data["plan"]["targets"] = json!([]),
                "units" => data["schedule"]["units"] = Value::Null,
                "extra" => data["modules"]["A"]["extra_builds"] = json!(["../bad"]),
                "environment" | "root" => data = Value::Null,
                _ => {}
            }
            let err = capture_with(&mut io, data).unwrap_err().to_string();
            assert_eq!(err, expected);
            assert_eq!(io.events.len(), count);
        }
    }
}
