//! Freeze worker module metadata and check its inputs before materializing it.
use crate::publication_policy::{equal_bytes, lowercase_hex};
use crate::source_graph::LakePath;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires source.requires((name, &self.source)),
        ensures exists|r: Result<(), P::Fault>| #[trigger] source.ensures((name, &self.source), r)
            && out == checked(self, r),
    ))]
    fn check(
        &self,
        name: &str,
        source: impl FnOnce(&str, &P) -> Result<(), P::Fault>,
    ) -> Result<(), P::Fault> {
        self.after_source(source(name, &self.source))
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
        let result = io.source(name.as_str(), &module.source);
        module.after_source(result)?;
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

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_keys::runtime::current_environment;
    use crate::source_graph::runtime::{
        INSPECTOR, ModuleSources, REG, digest, installed, interface_config,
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

    pub(crate) fn capture(mut request: Value) -> Result<Value> {
        let environment = current_environment()?;
        let root = env::current_dir()?.canonicalize()?;
        let plan = &request["plan"];
        if plan["kind"] != "compiler" || !request["schedule"]["units"].is_object() {
            return Err("invalid compiler worker schedule".into());
        }
        let pin = Path::new("Meta/tools-release.json");
        let pinned = pin.is_file();
        let mut modules = BTreeMap::new();
        let mut paths = BTreeSet::new();
        let mut sources = ModuleSources::default();
        for name in plan["targets"]
            .as_object()
            .ok_or("missing compiler targets")?
            .keys()
        {
            let module: Module<PathBuf> = serde_json::from_value(request["modules"][name].clone())?;
            module.check(name, |name, path| sources.check(name, path))?;
            modules.insert(name.clone(), module.tuple());
            if bind_source(
                pinned,
                module.source.starts_with(INSPECTOR),
                module.package == "leanInspectorInterface",
            ) {
                paths.insert(module.source);
            }
        }
        let mut files = BTreeMap::new();
        if pinned {
            installed(&root, pin)?;
            let data = fs::read(pin)?;
            let release: Value = serde_json::from_slice(&data)?;
            let sha = release["sha256"]
                .as_str()
                .ok_or("missing tools release digest")?;
            if !lowercase_hex(sha.as_bytes(), 64) {
                return Err("invalid tools release digest".into());
            }
            let archive = Path::new("build/tools-releases").join(format!("{sha}.tar.gz"));
            let actual = file(&mut Checkout::default(), &root, &archive)?;
            if !file_matches(sha.as_bytes(), actual.as_bytes()) {
                return Err("tools release differs from pin".into());
            }
            files.insert(archive, actual);
            files.insert(pin.to_owned(), digest(data.as_slice())?);
            for dir in [
                PathBuf::from(INSPECTOR),
                interface_config(&root)?,
                PathBuf::from(REG),
            ] {
                for name in ["lakefile.toml", "lakefile.lean", "lake-manifest.json"] {
                    let path = dir.join(name);
                    if path.is_file() {
                        paths.insert(path);
                    }
                }
            }
            for path in paths {
                let sha = file(&mut Checkout::default(), &root, &path)?;
                files.insert(path, sha);
            }
        }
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

    pub fn run(path: &OsStr, worker: bool) -> ExitCode {
        let execute = || -> Result<Value> {
            let bytes = fs::read(path)?;
            if worker {
                read(serde_json::from_slice(&bytes)?)
            } else {
                capture(serde_json::from_slice(&bytes)?)
            }
        };
        match execute() {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler workers: {e}");
                ExitCode::FAILURE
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
}
