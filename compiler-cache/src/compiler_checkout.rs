//! Select the protected module planner and publish the compiler plan for the checked-out source.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (source@==selected@ && same_environment && !historical)
))]
fn current(source: &[u8], selected: &[u8], same_environment: bool, historical: bool) -> bool {
    same_environment && !historical && equal_bytes(source, selected)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (workers>0 && lanes<=workers && lanes<=shards)
))]
fn valid_lanes(lanes: usize, workers: usize, shards: usize) -> bool {
    workers > 0 && lanes <= workers && lanes <= shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!baseline && count>0)
))]
fn needs_history(baseline: bool, count: usize) -> bool {
    !baseline && count > 0
}

enum Planner {
    Compiler,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Compiler) == (kind@ == "compiler".spec_bytes()),
    (result is Refuse) == (kind@ != "compiler".spec_bytes()),
))]
fn planner(kind: &[u8]) -> Planner {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("compiler");
        vstd::string::is_ascii_spec_bytes("compiler");
    }
    if equal_bytes(kind, "compiler".as_bytes()) {
        Planner::Compiler
    } else {
        Planner::Refuse
    }
}

enum CompilerPlan<S, T, E> {
    Saved(S, T),
    Checkout(S),
    Unsupported,
    Failed(E),
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match observed {
        Err(error) => result == CompilerPlan::<S, T, E>::Failed(error),
        Ok((source, Some(saved))) => result == CompilerPlan::<S, T, E>::Saved(source, saved),
        Ok((source, None)) => if supported {
            result == CompilerPlan::<S, T, E>::Checkout(source)
        } else { result is Unsupported },
    },
))]
fn compiler_plan<S, T, E>(
    observed: Result<(S, Option<T>), E>,
    supported: bool,
) -> CompilerPlan<S, T, E> {
    match observed {
        Err(error) => CompilerPlan::Failed(error),
        Ok((source, Some(saved))) => CompilerPlan::Saved(source, saved),
        Ok((source, None)) if supported => CompilerPlan::Checkout(source),
        Ok((_, None)) => CompilerPlan::Unsupported,
    }
}

// The host appends one LF and preserves every other byte, including spaces.
#[cfg_attr(verus_keep_ghost, verus_spec(end => ensures
    end <= bytes.len(),
    end > 0 ==> bytes@[end - 1] != 10 && bytes@[end - 1] != 13,
    forall|i: int| end <= i < bytes.len() ==> #[trigger] bytes@[i] == 10 || bytes@[i] == 13,
))]
fn saved_end(bytes: &[u8]) -> usize {
    let mut end = bytes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant end <= bytes.len(),
            forall|i: int| end <= i < bytes.len() ==> #[trigger] bytes@[i] == 10 || bytes@[i] == 13,
        decreases end,
    ))]
    while end > 0 {
        if !matches!(bytes[end - 1], 10 | 13) {
            return end;
        }
        end -= 1;
    }
    end
}

// Retain the entire Release payload except for terminal CR/LF. The local
// publisher appends one LF outside the Release byte budget.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.len() <= data.len(),
    out@ == data@.take(out.len() as int),
    out.len() > 0 ==> out@[out.len()-1] != 10 && out@[out.len()-1] != 13,
    forall|i:int| out.len() <= i < data.len() ==> #[trigger] data@[i] == 10 || data@[i] == 13,
    data.len() <= crate::publication_policy::MAX_COMPILER_PLAN_BYTES ==> out.len() + 1 <= 1_073_741_825,
))]
fn replay_payload(mut data: Vec<u8>) -> Vec<u8> {
    let end = saved_end(data.as_slice());
    data.truncate(end);
    #[cfg(verus_keep_ghost)]
    proof! { crate::publication_policy::compiler_plan_limit(); }
    data
}

// Follow the source observed by the reader through either branch. A failed
// observation never authorizes checkout, even if its exit status was three.
#[cfg(verus_keep_ghost)]
verus! {
enum Selection<T, S, E> {
    Read(bool, Result<(String, Option<T>), E>),
    Cold(String, S),
    Replay(String, T, Result<S, E>),
}

trait PlanReader {
    type Saved;
    type Status;
    type Error;
    spec fn log(&self) -> Seq<Selection<Self::Saved, Self::Status, Self::Error>>;
    fn read(&mut self) -> (r: (bool, Result<(String, Option<Self::Saved>), Self::Error>))
        ensures final(self).log() == old(self).log().push(Selection::Read(r.0, r.1));
    fn cold(&mut self, source: String) -> (r: Self::Status)
        ensures final(self).log() == old(self).log().push(Selection::Cold(source, r));
    fn replay(&mut self, source: String, saved: Self::Saved) -> (r: Result<Self::Status, Self::Error>)
        ensures final(self).log() == old(self).log().push(Selection::Replay(source, saved, r));
    fn error(&self, message: &'static str) -> Self::Error;
}

spec fn selected<T, S, E>(kind: &[u8], log: Seq<Selection<T, S, E>>, at: int, out: Result<S, E>) -> bool {
    let n = log.len() - at;
    if kind@ != "compiler".spec_bytes() {
        n == 0 && out.is_err()
    } else {
        n >= 1 && match log[at] {
            Selection::Read(_, Err(error)) => n == 1 && out == Err(error),
            Selection::Read(false, Ok((_, None))) => n == 1 && out.is_err(),
            Selection::Read(true, Ok((source, None))) =>
                n == 2 && out is Ok && log.last() == Selection::Cold(source, out->Ok_0),
            Selection::Read(_, Ok((source, Some(saved)))) =>
                n == 2 && log.last() == Selection::Replay(source, saved, out),
            _ => false,
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanReader {
    type Saved;
    type Status;
    type Error;
    fn read(&mut self) -> (bool, Result<(String, Option<Self::Saved>), Self::Error>);
    fn cold(&mut self, source: String) -> Self::Status;
    fn replay(&mut self, source: String, saved: Self::Saved) -> Result<Self::Status, Self::Error>;
    fn error(&self, message: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    selected(kind, final(io).log(), old(io).log().len() as int, out),
))]
fn select_plan<I: PlanReader>(io: &mut I, kind: &[u8]) -> Result<I::Status, I::Error> {
    match planner(kind) {
        Planner::Refuse => return Err(io.error("expected compiler checkout")),
        Planner::Compiler => {}
    }
    let (supported, observation) = io.read();
    match compiler_plan(observation, supported) {
        CompilerPlan::Failed(error) => Err(error),
        CompilerPlan::Unsupported => {
            Err(io.error("compiler checkout planning unavailable after replay miss"))
        }
        CompilerPlan::Checkout(source) => Ok(io.cold(source)),
        CompilerPlan::Saved(source, plan) => io.replay(source, plan),
    }
}

// #1116 publishes both regenerated and saved plans through the same sequence.
// As in the original action, output errors after rename leave the plan in place.
#[cfg(verus_keep_ghost)]
verus! {
enum Call<F, E> {
    Create(Result<F, E>),
    Produce(Result<Vec<u8>, E>),
    Write(F, Seq<u8>, Result<(), E>),
    Verify(Seq<char>, Result<(), E>),
    Rename(Result<(), E>),
    Discard,
    Outputs(usize, Result<(), E>),
}

trait PlanPublisher<P> {
    type File;
    type Error;
    spec fn calls(&self) -> Seq<Call<Self::File, Self::Error>>;
    fn create(&mut self) -> (r: Result<Self::File, Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Create(r));
    fn produce(&mut self, producer: P) -> (r: Result<Vec<u8>, Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Produce(r));
    fn write(&mut self, file: Self::File, data: &[u8], last: u8) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Write(file, data@.push(last), r));
    fn verify(&mut self, source: &str) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Verify(source@, r));
    fn rename(&mut self) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Rename(r));
    fn discard(&mut self)
        ensures final(self).calls() == old(self).calls().push(Call::Discard);
    fn outputs(&mut self, lanes: usize) -> (r: Result<(), Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Call::Outputs(lanes, r));
}

spec fn stored<F, E>(log: Seq<Call<F, E>>, at: int, file: F, source: &str, out: Result<(), E>) -> bool {
    let n = log.len() - at;
    n >= 1 && match log[at] {
        Call::Produce(Err(e)) => n == 1 && out == Err(e),
        Call::Produce(Ok(bytes)) => n >= 2 && match log[at + 1] {
            Call::Write(f, data, r) => f == file && data == bytes@.push(10u8)
                && (bytes.len() <= crate::publication_policy::MAX_COMPILER_PLAN_BYTES ==>
                    data.len() <= 1_073_741_825 && data.last() == 10)
                && match r {
                Err(e) => n == 2 && out == Err(e),
                Ok(()) => n >= 3 && match log[at + 2] {
                    Call::Verify(s, check) => s == source@ && match check {
                        Err(e) => n == 3 && out == Err(e),
                        Ok(()) => n == 4 && log[at + 3] == Call::Rename(out),
                    },
                    _ => false,
                },
            },
            _ => false,
        },
        _ => false,
    }
}

spec fn published<F, E>(log: Seq<Call<F, E>>, at: int, source: &str, lanes: usize, out: Result<(), E>) -> bool {
    log.len() > at && match log[at] {
        Call::Create(Err(e)) => log.len() == at + 1 && out == Err(e),
        Call::Create(Ok(file)) => log.len() > at + 1 && match log.last() {
            Call::Discard => out.is_err() && stored(log.drop_last(), at + 1, file, source, out),
            Call::Outputs(n, r) => n == lanes && r == out && stored(log.drop_last(), at + 1, file, source, Ok(())),
            _ => false,
        },
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanPublisher<P> {
    type File;
    type Error;
    fn create(&mut self) -> Result<Self::File, Self::Error>;
    fn produce(&mut self, producer: P) -> Result<Vec<u8>, Self::Error>;
    fn write(&mut self, file: Self::File, data: &[u8], last: u8) -> Result<(), Self::Error>;
    fn verify(&mut self, source: &str) -> Result<(), Self::Error>;
    fn rename(&mut self) -> Result<(), Self::Error>;
    fn discard(&mut self);
    fn outputs(&mut self, lanes: usize) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    stored(final(io).calls(), old(io).calls().len() as int, file, source, out),
    final(io).calls().len() > old(io).calls().len(),
    old(io).calls().len() > 0 ==> final(io).calls()[old(io).calls().len() - 1] == old(io).calls().last(),
))]
fn store<P, I: PlanPublisher<P>>(
    io: &mut I,
    file: I::File,
    source: &str,
    produce: P,
) -> Result<(), I::Error> {
    let data = io.produce(produce)?;
    #[cfg(verus_keep_ghost)]
    proof! { crate::publication_policy::compiler_plan_limit(); }
    io.write(file, data.as_slice(), b'\n')?;
    io.verify(source)?;
    io.rename()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    published(final(io).calls(), old(io).calls().len() as int, source, lanes, out),
))]
fn publish<P, I: PlanPublisher<P>>(
    io: &mut I,
    source: &str,
    lanes: usize,
    produce: P,
) -> Result<(), I::Error> {
    let file = io.create()?;
    let result = store(io, file, source, produce);
    #[cfg(verus_keep_ghost)]
    proof! {
        let calls = io.calls();
        assert forall|step: Call<I::File, I::Error>| #[trigger] calls.push(step).drop_last() == calls by {
            vstd::assert_seqs_equal!(calls.push(step).drop_last(), calls);
        }
    }
    if result.is_err() {
        io.discard();
    }
    result?;
    io.outputs(lanes)
}

type Checked<S, T> = Result<T, <S as Setup>::Fault>;
struct Start<D> {
    capacity: u64,
    workers: usize,
    source: String,
    dir: D,
    mathlib: String,
    version: String,
}
const NO_LOCK: &str = "missing mathlib manifest";
#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Setup:Sized {
    type Dir;
    type Fault;
    spec fn diagnostic(msg:Text)->Self::Fault;
    spec fn limits_result(self)->(Self,Checked<Self,(u64,usize)>);
    spec fn verification(self,source:Text)->(Self,Checked<Self,()>);
    spec fn publisher(self,report:bool)->(Self,Checked<Self,String>);
    spec fn directory_result(self)->(Self,Checked<Self,Self::Dir>);
    spec fn lock_result(self)->(Self,Checked<Self,Option<(String,String)>>);
    fn error(msg:&'static str)->(e:Self::Fault) ensures e==Self::diagnostic(msg@);
    fn limits(&mut self)->(r:Checked<Self,(u64,usize)>) ensures (*final(self),r)==old(self).limits_result();
    fn verify(&mut self,source:&str)->(r:Checked<Self,()>) ensures (*final(self),r)==old(self).verification(source@);
    fn publication(&mut self,report:bool)->(r:Checked<Self,String>) ensures (*final(self),r)==old(self).publisher(report);
    fn directory(&mut self)->(r:Checked<Self,Self::Dir>) ensures (*final(self),r)==old(self).directory_result();
    fn read_lock(&mut self)->(r:Checked<Self,Option<(String,String)>>) ensures (*final(self),r)==old(self).lock_result();
}
spec fn pinned<S:Setup>(s:S,missed:Option<String>)->(S,Checked<S,String>){
    match missed{
        None=>s.publisher(false),
        Some(source)=>{
            let (s,r)=s.verification(source@);
            (s,match r{Ok(())=>Ok(source),Err(e)=>Err(e)})
        }
    }
}
spec fn started<S:Setup>(s:S,missed:Option<String>)->(S,Checked<S,Start<S::Dir>>){
    let (s,limits)=s.limits_result();
    match limits{
        Err(e)=>(s,Err(e)),
        Ok((capacity,workers))=>{
            let (s,source)=pinned(s,missed);
            match source{
                Err(e)=>(s,Err(e)),
                Ok(source)=>{
                    let (s,dir)=s.directory_result();
                    match dir{
                        Err(e)=>(s,Err(e)),
                        Ok(dir)=>{
                            let (s,lock)=s.lock_result();
                            (s,match lock{
                                Err(e)=>Err(e),
                                Ok(None)=>Err(S::diagnostic(NO_LOCK@)),
                                Ok(Some((mathlib,version)))=>Ok(Start{capacity,workers,source,dir,mathlib,version}),
                            })
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Setup: Sized {
    type Dir;
    type Fault;
    fn error(msg: &'static str) -> Self::Fault;
    fn limits(&mut self) -> Checked<Self, (u64, usize)>;
    fn verify(&mut self, source: &str) -> Checked<Self, ()>;
    fn publication(&mut self, report: bool) -> Checked<Self, String>;
    fn directory(&mut self) -> Checked<Self, Self::Dir>;
    fn read_lock(&mut self) -> Checked<Self, Option<(String, String)>>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==started(*old(s),missed)))]
fn start<S: Setup>(s: &mut S, missed: Option<String>) -> Checked<S, Start<S::Dir>> {
    let (capacity, workers) = s.limits()?;
    let source = match missed {
        Some(source) => {
            s.verify(source.as_str())?;
            source
        }
        None => s.publication(false)?,
    };
    let dir = s.directory()?;
    let Some((mathlib, version)) = s.read_lock()? else {
        return Err(S::error(NO_LOCK));
    };
    Ok(Start {
        capacity,
        workers,
        source,
        dir,
        mathlib,
        version,
    })
}

#[cfg(verus_keep_ghost)]
verus! {
trait Document:Sized{
    spec fn reported(lanes:usize,shards:usize)->Self;
    fn summary(lanes:usize,shards:usize)->(v:Self) ensures v==Self::reported(lanes,shards);
    spec fn array_size(self)->Option<usize>;
    fn list_len(&self)->(n:Option<usize>) ensures n==self.array_size();
    spec fn number_value(n:usize)->Self;
    fn number(n:usize)->(v:Self) ensures v==Self::number_value(n);
    spec fn content(self)->Option<Seq<u8>>;
    fn string_bytes(&self)->(v:Option<&[u8]>) ensures match v{
        Some(x)=>self.content()==Some(x@),None=>self.content().is_none(),
    };
    fn same(&self,other:&Self)->(v:bool) ensures v==(*self==*other);
    spec fn recovery_value(plan:Self,schedule:Self)->Self;
    spec fn capture_value(plan:Self,recovered:Self,modules:Self)->Self;
    fn recovery_input(plan:&Self,schedule:&Self)->(v:Self)
        ensures v==Self::recovery_value(*plan,*schedule);
    fn capture_input(plan:&Self,recovered:&Self,modules:&Self)->(v:Self)
        ensures v==Self::capture_value(*plan,*recovered,*modules);
    spec fn taken(self,name:Text)->Self;
    spec fn boolean_true(self)->bool;
    fn extract(&mut self,name:&str)->(v:Self)
        ensures *final(self)==old(self).taken(name@),v==old(self).member(name@);
    fn is_true(&self)->(b:bool) ensures b==self.boolean_true();
    spec fn layout_value(source:Text,mathlib:Text,version:Text,capacity:u64,targets:Self,base:Self,legacy:Self)->Self;
    fn layout_input(source:&str,mathlib:&str,version:&str,capacity:u64,targets:&Self,base:&Self,legacy:&Self)->(r:Self)
        ensures r==Self::layout_value(source@,mathlib@,version@,capacity,*targets,*base,*legacy);
    spec fn object_size(self)->Option<usize>;
    fn map_len(&self)->(n:Option<usize>) ensures n==self.object_size();
    fn null_value(&self)->(yes:bool) ensures yes==(*self==Self::absent());
    spec fn member(self,name:Text)->Self;
    spec fn assigned(self,name:Text,value:Self)->Self;
    spec fn string_value(value:Text)->Self;
    fn field(&self,name:&str)->(v:&Self) ensures *v==self.member(name@);
    fn duplicate(&self)->(v:Self) ensures v==*self;
    fn put(&mut self,name:&str,value:Self) ensures *final(self)==old(self).assigned(name@,value);
    fn string(value:&str)->(v:Self) ensures v==Self::string_value(value@);
    spec fn absent()->Self;
    fn null()->(v:Self) ensures v==Self::absent();
}
trait Inputs<V:Document>:Setup{
    type Interface;
    spec fn target_result(self)->(Self,Checked<Self,(V,Self::Interface)>);
    spec fn baseline_result(self,kind:Text)->(Self,Checked<Self,Option<Vec<u8>>>);
    spec fn decoded(data:Seq<u8>)->Checked<Self,V>;
    fn targets(&mut self)->(r:Checked<Self,(V,Self::Interface)>) ensures (*final(self),r)==old(self).target_result();
    fn base(&mut self,kind:&str)->(r:Checked<Self,Option<Vec<u8>>>) ensures (*final(self),r)==old(self).baseline_result(kind@);
    fn decode(data:&[u8])->(r:Checked<Self,V>) ensures r==Self::decoded(data@);
}
spec fn inputs<S:Inputs<V>,V:Document>(s:S)->(S,Checked<S,(V,S::Interface,V)>){
    let (s,targets)=s.target_result();
    match targets{
        Err(e)=>(s,Err(e)),
        Ok((keys,interface))=>{
            let (s,raw)=s.baseline_result("compiler"@);
            (s,match raw{
                Err(e)=>Err(e),
                Ok(None)=>Ok((keys,interface,V::absent())),
                Ok(Some(bytes))=>match S::decoded(bytes@){
                    Err(e)=>Err(e),
                    Ok(base)=>Ok((keys,interface,base))
                }
            })
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Document: Sized {
    fn summary(lanes: usize, shards: usize) -> Self;
    fn list_len(&self) -> Option<usize>;
    fn number(n: usize) -> Self;
    fn string_bytes(&self) -> Option<&[u8]>;
    fn same(&self, other: &Self) -> bool;
    fn recovery_input(plan: &Self, schedule: &Self) -> Self;
    fn capture_input(plan: &Self, recovered: &Self, modules: &Self) -> Self;
    fn extract(&mut self, name: &str) -> Self;
    fn is_true(&self) -> bool;
    fn layout_input(
        source: &str,
        mathlib: &str,
        version: &str,
        capacity: u64,
        targets: &Self,
        base: &Self,
        legacy: &Self,
    ) -> Self;
    fn map_len(&self) -> Option<usize>;
    fn null_value(&self) -> bool;
    fn field(&self, name: &str) -> &Self;
    fn duplicate(&self) -> Self;
    fn put(&mut self, name: &str, value: Self);
    fn string(value: &str) -> Self;
    fn null() -> Self;
}
#[cfg(not(verus_keep_ghost))]
trait Inputs<V: Document>: Setup {
    type Interface;
    fn targets(&mut self) -> Checked<Self, (V, Self::Interface)>;
    fn base(&mut self, kind: &str) -> Checked<Self, Option<Vec<u8>>>;
    fn decode(data: &[u8]) -> Checked<Self, V>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==inputs::<S,V>(*old(s))))]
fn read_inputs<S: Inputs<V>, V: Document>(s: &mut S) -> Checked<S, (V, S::Interface, V)> {
    let (keys, interface) = s.targets()?;
    let base = match s.base("compiler")? {
        Some(bytes) => S::decode(bytes.as_slice())?,
        None => V::null(),
    };
    Ok((keys, interface, base))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Lookup<V:Document>:Inputs<V>{
    spec fn derivation(self,keys:V,interface:Self::Interface)->(Self,Checked<Self,V>);
    spec fn discovery(self,request:V)->(Self,Checked<Self,V>);
    fn derive(&mut self,keys:&V,interface:&Self::Interface)->(r:Checked<Self,V>)
        ensures (*final(self),r)==old(self).derivation(*keys,*interface);
    fn discover(&mut self,request:V)->(r:Checked<Self,V>)
        ensures (*final(self),r)==old(self).discovery(request);
}
spec fn observed<S:Lookup<V>,V:Document>(s:S,keys:V,interface:S::Interface,source:Text)->(S,Checked<S,V>){
    let (s,r)=s.derivation(keys,interface);
    match r{
        Err(e)=>(s,Err(e)),
        Ok(req)=>s.discovery(req.assigned("modules"@,keys.member("modules"@))
            .assigned("source"@,V::string_value(source)))
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Lookup<V: Document>: Inputs<V> {
    fn derive(&mut self, keys: &V, interface: &Self::Interface) -> Checked<Self, V>;
    fn discover(&mut self, request: V) -> Checked<Self, V>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==observed(*old(s),*keys,*interface,source@)
))]
fn lookup<S: Lookup<V>, V: Document>(
    s: &mut S,
    keys: &V,
    interface: &S::Interface,
    source: &str,
) -> Checked<S, V> {
    let mut req = s.derive(keys, interface)?;
    req.put("modules", keys.field("modules").duplicate());
    req.put("source", V::string(source));
    s.discover(req)
}

const NO_TARGETS: &str = "missing targets";
const CHECKPOINT_WARNING: &str = "Compiler checkpoints unavailable; continuing with Lake";
#[cfg(verus_keep_ghost)]
verus! {
trait History<V:Document>:Lookup<V>{
    spec fn warning(self,prefix:Text,e:Self::Fault)->Self;
    fn warn(&mut self,prefix:&str,e:Self::Fault)
        ensures *final(self)==old(self).warning(prefix@,e);
}
spec fn historical<S:History<V>,V:Document>(s:S,base:V,keys:V,interface:S::Interface,source:Text)->(S,Checked<S,V>){
    match keys.member("targets"@).object_size(){
        None=>(s,Err(S::diagnostic(NO_TARGETS@))),
        Some(count)=>if base==V::absent() && count>0{
            let (s,r)=observed(s,keys,interface,source);
            match r{
                Ok(value)=>(s,Ok(value)),
                Err(e)=>(s.warning(CHECKPOINT_WARNING@,e),Ok(V::absent())),
            }
        }else{(s,Ok(V::absent()))},
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait History<V: Document>: Lookup<V> {
    fn warn(&mut self, prefix: &str, e: Self::Fault);
}
// A successful empty lookup is part of the saved plan. A failed
// lookup must leave the plan independent of all historical rows.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==historical(*old(s),*base,*keys,*interface,source@)
))]
fn history<S: History<V>, V: Document>(
    s: &mut S,
    base: &V,
    keys: &V,
    interface: &S::Interface,
    source: &str,
) -> Checked<S, V> {
    let has_base = !base.null_value();
    let Some(count) = keys.field("targets").map_len() else {
        return Err(S::error(NO_TARGETS));
    };
    if !needs_history(has_base, count) {
        return Ok(V::null());
    }
    match lookup(s, keys, interface, source) {
        Ok(value) => Ok(value),
        Err(error) => {
            s.warn(CHECKPOINT_WARNING, error);
            Ok(V::null())
        }
    }
}

const HISTORICAL: &str = "historical compiler index requires its original planner";
#[cfg(verus_keep_ghost)]
verus! {
trait Layout<V:Document>:History<V>{
    spec fn allocation(self,input:V)->(Self,Checked<Self,V>);
    fn layout(&mut self,input:V)->(r:Checked<Self,V>) ensures (*final(self),r)==old(self).allocation(input);
}
spec fn allocated<S:Layout<V>,V:Document>(s:S,info:Start<S::Dir>,keys:V,base:V,legacy:V)
    ->(S,V,Checked<S,(V,V)>){
    let modules=keys.member("modules"@);
    let trimmed=keys.taken("modules"@).taken("graph"@).taken("external"@);
    let input=V::layout_value(info.source@,info.mathlib@,info.version@,info.capacity,
        trimmed.member("targets"@),base,legacy);
    let (s,r)=s.allocation(input);
    (s,trimmed.taken("targets"@),match r{
        Err(e)=>Err(e),
        Ok(request)=>if request.member("plan"@).member("historical_index"@).boolean_true(){
            Err(S::diagnostic(HISTORICAL@))
        }else{Ok((modules,request))}
    })
}
}
#[cfg(not(verus_keep_ghost))]
trait Layout<V: Document>: History<V> {
    fn layout(&mut self, input: V) -> Checked<Self, V>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),*final(keys),r)==allocated(*old(s),*info,*old(keys),*base,*legacy)
))]
fn allocate<S: Layout<V>, V: Document>(
    s: &mut S,
    info: &Start<S::Dir>,
    keys: &mut V,
    base: &V,
    legacy: &V,
) -> Checked<S, (V, V)> {
    let modules = keys.extract("modules");
    // Release the large graph and external rows before materializing the layout request.
    let _ = keys.extract("graph");
    let _ = keys.extract("external");
    let input = V::layout_input(
        info.source.as_str(),
        info.mathlib.as_str(),
        info.version.as_str(),
        info.capacity,
        &keys.extract("targets"),
        base,
        legacy,
    );
    let request = s.layout(input)?;
    if request.field("plan").field("historical_index").is_true() {
        return Err(S::error(HISTORICAL));
    }
    Ok((modules, request))
}

struct Prepared<D, V> {
    info: Start<D>,
    keys: V,
    modules: V,
    request: V,
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn prepared<S:Layout<V>,V:Document>(s:S,missed:Option<String>)->(S,Checked<S,Prepared<S::Dir,V>>){
    let (s,start)=started(s,missed);
    match start{
        Err(e)=>(s,Err(e)),
        Ok(info)=>{
            let (s,input)=inputs::<S,V>(s);
            match input{
                Err(e)=>(s,Err(e)),
                Ok((keys,interface,base))=>{
                    let (s,history)=historical(s,base,keys,interface,info.source@);
                    match history{
                        Err(e)=>(s,Err(e)),
                        Ok(legacy)=>{
                            let (s,keys,result)=allocated(s,info,keys,base,legacy);
                            (s,match result{
                                Err(e)=>Err(e),
                                Ok((modules,request))=>Ok(Prepared{info,keys,modules,request}),
                            })
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==prepared::<S,V>(*old(s),missed)
))]
fn prepare<S: Layout<V>, V: Document>(
    s: &mut S,
    missed: Option<String>,
) -> Checked<S, Prepared<S::Dir, V>> {
    let info = start(s, missed)?;
    let (mut keys, interface, base) = read_inputs::<S, V>(s)?;
    let legacy = history(s, &base, &keys, &interface, info.source.as_str())?;
    let (modules, request) = allocate(s, &info, &mut keys, &base, &legacy)?;
    Ok(Prepared {
        info,
        keys,
        modules,
        request,
    })
}

#[cfg(verus_keep_ghost)]
verus! {
trait Schedule<V:Document>:Layout<V>{
    spec fn selection(self,plan:V,base:V,modules:V)->(Self,Checked<Self,V>);
    spec fn scheduling(self,selection:V,modules:V,workers:usize)->(Self,Checked<Self,V>);
    fn select(&mut self,plan:V,base:V,modules:&V)->(r:Checked<Self,V>)
        ensures (*final(self),r)==old(self).selection(plan,base,*modules);
    fn schedule(&mut self,selection:V,modules:&V,workers:usize)->(r:Checked<Self,V>)
        ensures (*final(self),r)==old(self).scheduling(selection,*modules,workers);
}
spec fn scheduled<S:Schedule<V>,V:Document>(s:S,request:V,modules:V,workers:usize)->(S,V,Checked<S,(V,V)>){
    let rest=request.taken("plan"@);
    let (s,r)=s.selection(request.member("plan"@),rest.member("base"@),modules);
    match r{
        Err(e)=>(s,rest,Err(e)),
        Ok(selection)=>{
            let (s,r)=s.scheduling(selection,modules,workers);
            (s,rest,match r{
                Err(e)=>Err(e),
                Ok(schedule)=>Ok((selection.member("plan"@),schedule)),
            })
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Schedule<V: Document>: Layout<V> {
    fn select(&mut self, plan: V, base: V, modules: &V) -> Checked<Self, V>;
    fn schedule(&mut self, selection: V, modules: &V, workers: usize) -> Checked<Self, V>;
}
// Reading imports can invalidate an inherited shard. Retain the plan returned
// by selection so both scheduling and the writer see those removals.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),*final(request),r)==scheduled(*old(s),*old(request),*modules,workers)
))]
fn schedule<S: Schedule<V>, V: Document>(
    s: &mut S,
    request: &mut V,
    modules: &V,
    workers: usize,
) -> Checked<S, (V, V)> {
    let plan = request.extract("plan");
    let selection = s.select(plan, request.field("base").duplicate(), modules)?;
    let plan = selection.field("plan").duplicate();
    let schedule = s.schedule(selection, modules, workers)?;
    Ok((plan, schedule))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Workers<V:Document>:Schedule<V>{
    spec fn recovery(self,input:V)->(Self,Checked<Self,V>);
    spec fn snapshot(self,input:V)->(Self,Checked<Self,V>);
    fn recover(&mut self,input:V)->(r:Checked<Self,V>) ensures (*final(self),r)==old(self).recovery(input);
    fn capture(&mut self,input:V)->(r:Checked<Self,V>) ensures (*final(self),r)==old(self).snapshot(input);
}
spec fn captured<S:Workers<V>,V:Document>(s:S,plan:V,schedule:V,modules:V)->(S,Checked<S,V>){
    let (s,r)=s.recovery(V::recovery_value(plan,schedule));
    match r{
        Err(e)=>(s,Err(e)),
        Ok(recovered)=>s.snapshot(V::capture_value(plan,recovered,modules)),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Workers<V: Document>: Schedule<V> {
    fn recover(&mut self, input: V) -> Checked<Self, V>;
    fn capture(&mut self, input: V) -> Checked<Self, V>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==captured(*old(s),*plan,*schedule,*modules)
))]
fn capture<S: Workers<V>, V: Document>(
    s: &mut S,
    plan: &V,
    schedule: &V,
    modules: &V,
) -> Checked<S, V> {
    let recovered = s.recover(V::recovery_input(plan, schedule))?;
    s.capture(V::capture_input(plan, &recovered, modules))
}

const NO_SOURCE: &str = "missing planned source";
const CHANGED: &str = "compiler source or environment changed";
#[cfg(verus_keep_ghost)]
verus! {
spec fn checked<S:Setup,V:Document>(source:Seq<u8>,plan:V,snapshot:V,keys:V)->Checked<S,()>{
    match plan.member("source"@).content(){
        None=>Err(S::diagnostic(NO_SOURCE@)),
        Some(bytes)=>if source==bytes && snapshot.member("environment"@)==keys.member("environment"@)
            && !plan.member("historical_index"@).boolean_true(){Ok(())}
            else{Err(S::diagnostic(CHANGED@))},
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    r==checked::<S,V>(source@,*plan,*snapshot,*keys)
))]
fn check_current<S: Setup, V: Document>(
    source: &[u8],
    plan: &V,
    snapshot: &V,
    keys: &V,
) -> Checked<S, ()> {
    let Some(selected) = plan.field("source").string_bytes() else {
        return Err(S::error(NO_SOURCE));
    };
    if !current(
        source,
        selected,
        snapshot
            .field("environment")
            .same(keys.field("environment")),
        plan.field("historical_index").is_true(),
    ) {
        return Err(S::error(CHANGED));
    }
    Ok(())
}

type Composed<V> = (V, Option<Vec<u8>>);
#[cfg(verus_keep_ghost)]
verus! {
trait Writer<V:Document>:Workers<V>{
    spec fn composition(self,input:V)->(Self,Checked<Self,Composed<V>>);
    fn compose(&mut self,input:V)->(r:Checked<Self,Composed<V>>)
        ensures (*final(self),r)==old(self).composition(input);
}
spec fn composed<S:Writer<V>,V:Document>(s:S,p:Prepared<S::Dir,V>)->(S,Checked<S,Composed<V>>){
    let workers=p.info.workers;
    let (s,request,r)=scheduled(s,p.request,p.modules,workers);
    match r{
        Err(e)=>(s,Err(e)),
        Ok((plan,schedule))=>{
            let (s,r)=captured(s,plan,schedule,p.modules);
            match r{
                Err(e)=>(s,Err(e)),
                Ok(snapshot)=>match checked::<S,V>(vstd::utf8::encode_utf8(p.info.source@),plan,snapshot,p.keys){
                    Err(e)=>(s,Err(e)),
                    Ok(())=>s.composition(request.assigned("workers"@,V::number_value(workers))
                        .assigned("plan"@,plan).assigned("schedule"@,snapshot)),
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Writer<V: Document>: Workers<V> {
    fn compose(&mut self, input: V) -> Checked<Self, Composed<V>>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==composed(*old(s),Prepared{info:*info,keys:*keys,modules:*modules,request})
))]
fn compose<S: Writer<V>, V: Document>(
    s: &mut S,
    info: &Start<S::Dir>,
    keys: &V,
    modules: &V,
    mut request: V,
) -> Checked<S, Composed<V>> {
    let (plan, schedule) = schedule(s, &mut request, modules, info.workers)?;
    let snapshot = capture(s, &plan, &schedule, modules)?;
    check_current::<S, V>(info.source.as_str().as_bytes(), &plan, &snapshot, keys)?;
    request.put("workers", V::number(info.workers));
    request.put("plan", plan);
    request.put("schedule", snapshot);
    s.compose(request)
}

const NO_LANES: &str = "missing compiler lanes";
const NO_SHARDS: &str = "missing compiler shards";
const BAD_COUNT: &str = "invalid compiler lane count";
#[cfg(verus_keep_ghost)]
verus! {
spec fn counts<S:Setup,V:Document>(result:V,workers:usize)->Checked<S,(usize,usize)>{
    match result.member("lanes"@).array_size(){
        None=>Err(S::diagnostic(NO_LANES@)),
        Some(lanes)=>match result.member("shards"@).object_size(){
            None=>Err(S::diagnostic(NO_SHARDS@)),
            Some(shards)=>if workers>0 && lanes<=workers && lanes<=shards {Ok((lanes,shards))}
                else{Err(S::diagnostic(BAD_COUNT@))},
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==counts::<S,V>(*result,workers)))]
fn lane_counts<S: Setup, V: Document>(result: &V, workers: usize) -> Checked<S, (usize, usize)> {
    let Some(lanes) = result.field("lanes").list_len() else {
        return Err(S::error(NO_LANES));
    };
    let Some(shards) = result.field("shards").map_len() else {
        return Err(S::error(NO_SHARDS));
    };
    if !valid_lanes(lanes, workers, shards) {
        return Err(S::error(BAD_COUNT));
    }
    Ok((lanes, shards))
}

const NO_PLAN: &str = "missing compiler plan";
#[cfg(verus_keep_ghost)]
verus! {
trait Persist<V:Document>:Writer<V>{
    spec fn persisted(self,result:V,layout:Option<Vec<u8>>,full:bool)->(Self,Checked<Self,Option<Vec<u8>>>);
    fn persist(&mut self,result:&V,layout:&Option<Vec<u8>>,full:bool)->(r:Checked<Self,Option<Vec<u8>>>)
        ensures (*final(self),r)==old(self).persisted(*result,*layout,full);
}
spec fn produced<S:Persist<V>,V:Document>(s:S,result:V,layout:Option<Vec<u8>>)->(S,Checked<S,Vec<u8>>){
    let (s,r)=s.persisted(result,layout,true);
    (s,match r{
        Err(e)=>Err(e),
        Ok(None)=>Err(S::diagnostic(NO_PLAN@)),
        Ok(Some(bytes))=>Ok(bytes),
    })
}
}
#[cfg(not(verus_keep_ghost))]
trait Persist<V: Document>: Writer<V> {
    fn persist(
        &mut self,
        result: &V,
        layout: &Option<Vec<u8>>,
        full: bool,
    ) -> Checked<Self, Option<Vec<u8>>>;
}
// Keep this step inside the producer. Creating the partial file can fail
// before the writer has been asked to persist anything.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==produced(*old(s),*result,*layout)
))]
fn full_plan<S: Persist<V>, V: Document>(
    s: &mut S,
    result: &V,
    layout: &Option<Vec<u8>>,
) -> Checked<S, Vec<u8>> {
    match s.persist(result, layout, true)? {
        Some(bytes) => Ok(bytes),
        None => Err(S::error(NO_PLAN)),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Release<V:Document>:Persist<V>{
    spec fn publication_result(self,dir:Self::Dir,source:Text,lanes:usize,result:V,layout:Option<Vec<u8>>)->(Self,Checked<Self,()>);
    fn release(&mut self,dir:&Self::Dir,source:&str,lanes:usize,result:&V,layout:&Option<Vec<u8>>)->(r:Checked<Self,()>)
        ensures (*final(self),r)==old(self).publication_result(*dir,source@,lanes,*result,*layout);
}
spec fn finished<S:Release<V>,V:Document>(s:S,info:Start<S::Dir>,result:V,layout:Option<Vec<u8>>)->(S,Checked<S,V>){
    match counts::<S,V>(result,info.workers){
        Err(e)=>(s,Err(e)),
        Ok((lanes,shards))=>{
            let (s,r)=s.publication_result(info.dir,info.source@,lanes,result,layout);
            (s,match r{
                Err(e)=>Err(e),
                Ok(())=>Ok(V::reported(lanes,shards)),
            })
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Release<V: Document>: Persist<V> {
    fn release(
        &mut self,
        dir: &Self::Dir,
        source: &str,
        lanes: usize,
        result: &V,
        layout: &Option<Vec<u8>>,
    ) -> Checked<Self, ()>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==finished(*old(s),*info,*result,*layout)
))]
fn finish<S: Release<V>, V: Document>(
    s: &mut S,
    info: &Start<S::Dir>,
    result: &V,
    layout: &Option<Vec<u8>>,
) -> Checked<S, V> {
    let (lanes, shards) = lane_counts::<S, V>(result, info.workers)?;
    s.release(&info.dir, info.source.as_str(), lanes, result, layout)?;
    Ok(V::summary(lanes, shards))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn checked_out<S:Release<V>,V:Document>(s:S,missed:Option<String>)->(S,Checked<S,V>){
    let (s,r)=prepared::<S,V>(s,missed);
    match r{
        Err(e)=>(s,Err(e)),
        Ok(p)=>{
            let (s,r)=composed(s,p);
            match r{
                Err(e)=>(s,Err(e)),
                Ok((result,layout))=>finished(s,p.info,result,layout),
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==checked_out::<S,V>(*old(s),missed)
))]
fn checkout<S: Release<V>, V: Document>(s: &mut S, missed: Option<String>) -> Checked<S, V> {
    let Prepared {
        info,
        keys,
        modules,
        request,
    } = prepare::<S, V>(s, missed)?;
    let (result, layout) = compose(s, &info, &keys, &modules, request)?;
    finish(s, &info, &result, &layout)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{
        baseline, compiler_outputs, publication_source, saved_compiler_plan, verify_checkout,
    };
    use serde_json::{Value, json};
    use std::{env, fs, io::Write, path::PathBuf, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // verus-boundary 624402d62dc3f416a0f0905d60fd1fc5fd147780098b6e8d1fb1a1d3a6c0588a Resolve RUNNER_TEMP and check its OS path and directory metadata before opening files.
    fn plan_directory() -> Result<PathBuf> {
        let dir = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?);
        if !dir.is_absolute() || !dir.is_dir() {
            return Err("expected an absolute runner temp directory".into());
        }
        Ok(dir)
    }

    struct Native;
    impl Setup for Native {
        type Dir = PathBuf;
        type Fault = Box<dyn std::error::Error>;
        // verus-boundary d343ca18d69f9efc3928ccc7d1747c595c4870e81a59475412e0ce2cba16b5e0 Box the supplied static diagnostic without rewriting it.
        fn error(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary 1fecf1b03c4f5e5aba1939948eeaa14cbe21d4b3115902e25671b862028ac7cb Delegate plan admission, byte capacity and worker count to the existing limits reader.
        fn limits(&mut self) -> Result<(u64, usize)> {
            crate::module_publication::runtime::compiler_limits()
        }
        // verus-boundary 67fe4eb51382fd96281ad0379b03f576f0834d0e87d08137739c4231135106f9 Recheck the supplied source through the existing checkout verifier.
        fn verify(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }
        // verus-boundary d29b58f78999a7eacc66fba6af4142a9c5eb10752651dddff7969e8492036d7f Pass the requested publisher kind through to the existing source reader.
        fn publication(&mut self, report: bool) -> Result<String> {
            publication_source(report)
        }
        // verus-boundary c990f9121c0dd9be88712c2aa2a29e69bef9bee5d5724d0e1745edc9c5cd9b7e Use the same runner directory as the replay path, preserving its native validation errors.
        fn directory(&mut self) -> Result<PathBuf> {
            plan_directory()
        }
        // verus-boundary 38becac3b200e3c797640470f745640f280dd66ece07071eb5e867408f926bbf Forward the compiler lock reader, including standalone Lake projects, without changing absence or read errors.
        fn read_lock(&mut self) -> Result<Option<(String, String)>> {
            crate::module_page::runtime::publication_lock(true)
        }
    }

    impl Document for Value {
        // verus-boundary 58d088734f9ad38fd6fb05cbce39fcc586896dc53970a7ee0dad49ba393cf00d Serialize both counts into the original checkout response.
        fn summary(lanes: usize, shards: usize) -> Self {
            json!({"lanes":lanes,"shards":shards})
        }
        // verus-boundary 0fbad3485c83e4d578d3c650fdc4975e4763078baca5ef63010727b7138ee8b1 Read the optional array length using the native JSON array accessor.
        fn list_len(&self) -> Option<usize> {
            self.as_array().map(|a| a.len())
        }
        // verus-boundary 3cf494f10d9d9c8e525184935fdc1ded018dde60ce9a50b4e3d757ad27af2dd6 Encode the native worker count using the same JSON integer representation.
        fn number(n: usize) -> Self {
            json!(n)
        }
        // verus-boundary 6f18a109cb668df52ca292f262d292ec5b334d782d166b2060e52f33e6640a47 Borrow the UTF-8 bytes of a native JSON string, without coercion.
        fn string_bytes(&self) -> Option<&[u8]> {
            self.as_str().map(str::as_bytes)
        }
        // verus-boundary b8b9ef36ef01af937018873cdf15bbe7dfc1789968db8e592b8946fe1834412f Compare the two JSON values with the native Value equality operation.
        fn same(&self, other: &Self) -> bool {
            self == other
        }
        // verus-boundary f534b9b5d17e5edac29fad63282ed4acd3afea1b38dc2316e2d21fd9dffadd2b Encode the original two-field JSON recovery request.
        fn recovery_input(plan: &Self, schedule: &Self) -> Self {
            json!({"plan":plan,"schedule":schedule})
        }
        // verus-boundary bdfef75e6cd8ac15c6f8d2a9ba1903e025d34d681f115a38711b803883986c72 Serialize the supplied worker snapshot inputs with the original JSON field names.
        fn capture_input(plan: &Self, recovered: &Self, modules: &Self) -> Self {
            json!({"plan":plan,"schedule":recovered,"modules":modules})
        }
        // verus-boundary 1742ec0ca8e39a5cf97015f90e3e9029a9aacbd6f17c0b867732ecddd014a840 Move the indexed JSON value out and leave a null in its slot.
        fn extract(&mut self, name: &str) -> Self {
            self[name].take()
        }
        // verus-boundary 62f77848c95d4a44bf2fd70f88fe1ead0dc1478f11b71800f4912d245b344981 Use serde_json's equality against the literal boolean true.
        fn is_true(&self) -> bool {
            *self == true
        }
        // verus-boundary a56a94bdad5b5e5c361c60d2870d855a85fa262f1145ab61faca268d4bc0a837 Encode the seven original layout fields with the native JSON serializer.
        fn layout_input(
            source: &str,
            mathlib: &str,
            version: &str,
            capacity: u64,
            targets: &Self,
            base: &Self,
            legacy: &Self,
        ) -> Self {
            json!({"source":source,"mathlib":mathlib,"mathlib_version":version,"capacity":capacity,
                "targets":targets,"base":base,"legacy":legacy})
        }
        // verus-boundary 613dc09c61ffafa49342969dc26d8f31b110fb72d826b149ceb39ae14bb17801 Read the optional native object size without coercing non-object values.
        fn map_len(&self) -> Option<usize> {
            self.as_object().map(|m| m.len())
        }
        // verus-boundary 1531ccde150c1097f992c28f4f48522c719de9629d30385bdf8c4db1792e958f Query the JSON null tag on the native value.
        fn null_value(&self) -> bool {
            self.is_null()
        }
        // verus-boundary 3807499ad901395041840383a2a50895fe458ee3424b862ddcd5031fcb2ffc93 Use serde_json's borrowed field projection, including its missing-field null.
        fn field(&self, name: &str) -> &Self {
            &self[name]
        }
        // verus-boundary d0167c310d430f32986591b9849e784e4634f359e15b84d27477622326c9cf9d Clone a JSON subtree while leaving the source document intact.
        fn duplicate(&self) -> Self {
            self.clone()
        }
        // verus-boundary 9be9c13879ef2bf4f1b6349ca1b4a4dff4d62bde513028226068b46e7a3921a4 Replace a single field via the original mutable serde_json index.
        fn put(&mut self, name: &str, value: Self) {
            self[name] = value;
        }
        // verus-boundary 6d1c0be56b13bd3a2277854b8c47661aab6ed2e0487b335b864ea38b4bb3cf04 Encode the supplied source as a JSON string.
        fn string(value: &str) -> Self {
            json!(value)
        }
        // verus-boundary 02bab0e33ed90c195a36e32c67c5e23d98ddc9b77b03a601aafd35bf9d2aadfa Construct the native null sentinel used when no baseline is available.
        fn null() -> Self {
            Value::Null
        }
    }
    impl Inputs<Value> for Native {
        type Interface = PathBuf;
        // verus-boundary d704b9e36ef21487dd2d8c1c08ce7fae72c4245f09ca81eec8bcf9bec6f96ae3 Forward the target document and checkout path, attaching only this call's graph diagnostic to a native failure.
        fn targets(&mut self) -> Result<(Value, PathBuf)> {
            let mut diagnostic = None;
            let result = crate::compiler_keys::runtime::checkout_targets_with_diagnostic(&mut diagnostic);
            crate::graph_summary::runtime::attach(result, diagnostic)
        }
        // verus-boundary 8b357dbef0b4335bb6c0c2a70c2b0a4063c6092d1f8f1a65fe2a8deb189828e3 Send the single requested kind to the existing baseline reader as an OS string.
        fn base(&mut self, kind: &str) -> Result<Option<Vec<u8>>> {
            baseline(&[kind.into()])
        }
        // verus-boundary 84ef66c2cbaa453129f5f4ac960c714da3d30187e371ee9705ebc9999c010ca8 Deserialize all supplied baseline bytes with the original serde_json decoder.
        fn decode(data: &[u8]) -> Result<Value> {
            Ok(serde_json::from_slice(data)?)
        }
    }

    impl Lookup<Value> for Native {
        // verus-boundary 0cadd37aadb2aaa119481758f51d1e00a36d9d9490e4a8bc1c53d9395bdce08c Pass the original keys and interface to the legacy key reader.
        fn derive(&mut self, keys: &Value, interface: &PathBuf) -> Result<Value> {
            crate::legacy_keys::runtime::derive(keys, interface)
        }
        // verus-boundary 22b78bf995af7147d33d0d99b301365fda0b0077d264d88d02a4e7cda9a48fea Forward the completed request to the existing checkpoint discovery operation.
        fn discover(&mut self, request: Value) -> Result<Value> {
            crate::legacy_discovery::runtime::discover(request)
        }
    }

    impl History<Value> for Native {
        // verus-boundary 18a7caa97b5e02971b61bd18ec3bb309230afb507cad1943bbd55ee17600499f Emit the supplied prefix and the original error on stderr with a single line ending.
        fn warn(&mut self, prefix: &str, error: Self::Fault) {
            eprintln!("{prefix}: {error}");
        }
    }

    impl Layout<Value> for Native {
        // verus-boundary dc87d156762a6051dcbe38546f27364a2299a70531c61c56fc9187afcd79dde5 Add the observed workspace to the native layout request and forward it to the compiler planner.
        fn layout(&mut self, mut input: Value) -> Result<Value> {
            if let Some(workspace) = crate::publication_policy::compiler_workspace()? {
                input["workspace"] = json!(workspace);
            }
            crate::compiler_layout::runtime::layout(input)
        }
    }

    impl Schedule<Value> for Native {
        // verus-boundary 3b0ce332081da1efb0ab3112f40fb8098c93fd4ab674d8a6cc9fcc7e64d8e034 Forward the original plan, cloned layout base and borrowed module inventory.
        fn select(&mut self, plan: Value, base: Value, modules: &Value) -> Result<Value> {
            crate::compiler_selection::runtime::selection(plan, base, modules)
        }
        // verus-boundary 1c1cc21a74dbb42817844a7f311975bd2ec4503fe4432ace51e45db0c0c23061 Bind the compiler scheduler to the supplied selection and worker count.
        fn schedule(&mut self, selection: Value, modules: &Value, workers: usize) -> Result<Value> {
            crate::compiler_schedule::runtime::scheduled(selection, modules, workers)
        }
    }

    impl Workers<Value> for Native {
        // verus-boundary b1afa377892bceaebfaca8f066eeddf79fc21332e830612cefa5cd0ea5433835 Forward the scheduler input to the existing compiler recovery implementation.
        fn recover(&mut self, input: Value) -> Result<Value> {
            crate::compiler_recovery::runtime::recover(input)
        }
        // verus-boundary 59ffb54ef8e006438c9c4590f1798cf9f6578be54ad7abd7f965e41f3dae4cc4 Invoke the native worker capture operation on its assembled document.
        fn capture(&mut self, input: Value) -> Result<Value> {
            crate::compiler_workers::runtime::capture(input)
        }
    }

    impl Writer<Value> for Native {
        // verus-boundary c6bdeaf393781db047378e3cbb7086d4d7c7f4ba68941c8114006a85b5f4ad07 Call the existing compiler writer and return both the result and optional layout bytes.
        fn compose(&mut self, input: Value) -> Result<Composed<Value>> {
            crate::compiler_writer::runtime::compose(input)
        }
    }

    impl Persist<Value> for Native {
        // verus-boundary f97150b9c3ab88115f00e67c07be5653d2555a39311f04254e1e3b7dbc76b2aa Borrow the exact optional layout slice and forward all inputs to the native writer.
        fn persist(
            &mut self,
            result: &Value,
            layout: &Option<Vec<u8>>,
            full: bool,
        ) -> Result<Option<Vec<u8>>> {
            crate::compiler_writer::runtime::persist(result, layout.as_deref(), full)
        }
    }

    impl Release<Value> for Native {
        // verus-boundary 3792edc03fae51eb792f98b5e6668315491b02718f56da781f0391bc2e1f00b7 Bind the verified one-shot producer to the existing file publisher and forward its status.
        fn release(
            &mut self,
            dir: &PathBuf,
            source: &str,
            lanes: usize,
            result: &Value,
            layout: &Option<Vec<u8>>,
        ) -> Result<()> {
            publish(dir, source, lanes, || full_plan(self, result, layout))
        }
    }

    // verus-boundary 8d7cfe78120aa13f822ae20cac859af55a01c47d979da30654ba49d9331f9d43 Bind the verified checkout sequence to the native publication adapters.
    fn checkout(missed: Option<String>) -> Result<Value> {
        super::checkout::<Native, Value>(&mut Native, missed)
    }

    struct PlanFile<'a> {
        dir: &'a std::path::Path,
        partial: PathBuf,
    }

    impl<P: FnOnce() -> Result<Vec<u8>>> PlanPublisher<P> for PlanFile<'_> {
        type File = fs::File;
        type Error = Box<dyn std::error::Error>;

        // verus-boundary 7630c9fbceb767200c588ca50d61e235db344f93544f95a5c2f1742bd2e9d953 Ask the OS to open a new, exclusive temporary plan file.
        fn create(&mut self) -> Result<fs::File> {
            Ok(fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .open(&self.partial)?)
        }

        // verus-boundary 4e565ad87e9871c9f3cf9dd594a2610a6257231bb2b97b8b62e6a7a603146513 Invoke the original one-shot Release writer or forward the previously read bytes.
        fn produce(&mut self, producer: P) -> Result<Vec<u8>> {
            producer()
        }

        // verus-boundary 2d4e051c2c659477b839c4f05448b38af420111e91e90ec9799a758b0f82b964 Write both slices supplied by store, sync the file and close it on return. The verified caller supplies the LF.
        fn write(&mut self, mut file: fs::File, data: &[u8], last: u8) -> Result<()> {
            file.write_all(data)?;
            file.write_all(&[last])?;
            file.sync_all()?;
            Ok(())
        }

        // verus-boundary 67fe4eb51382fd96281ad0379b03f576f0834d0e87d08137739c4231135106f9 Forward the pinned source to the Git checkout reader and return its result.
        fn verify(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }

        // verus-boundary 052f79847f295aeea232e85f37a08da64a2e4aa1369f97339ac2eba63f486537 Rename the closed temporary file to module-plan.json in the same runner directory.
        fn rename(&mut self) -> Result<()> {
            Ok(fs::rename(
                &self.partial,
                self.dir.join("module-plan.json"),
            )?)
        }

        // verus-boundary 9a6814decdd1f630b89d970edf70a5cb3286ddeebbff5811344a281a2128b214 Attempt removal of the partial file without masking the original I/O error.
        fn discard(&mut self) {
            let _ = fs::remove_file(&self.partial);
        }

        // verus-boundary d7a87106ccf70a70cee5553d13b64e57cc31b775974dfb06a2e676724f15bb48 Forward the lane count to the original Actions output writer.
        fn outputs(&mut self, lanes: usize) -> Result<()> {
            compiler_outputs(lanes)
        }
    }

    // verus-boundary 1ffa96027b998e6564053cdcfbe266f1d410d5675752c988613a3e973f343c90 Supply the runner directory and process-specific temporary path to the verified publish sequence.
    fn publish(
        dir: &std::path::Path,
        source: &str,
        lanes: usize,
        produce: impl FnOnce() -> Result<Vec<u8>>,
    ) -> Result<()> {
        let partial = dir.join(format!("module-plan.{}.partial", std::process::id()));
        super::publish(&mut PlanFile { dir, partial }, source, lanes, produce)
    }

    struct Reader;

    impl PlanReader for Reader {
        type Saved = crate::module_promotion::runtime::SavedPlan;
        type Status = ExitCode;
        type Error = Box<dyn std::error::Error>;

        // verus-boundary fae0e661ef3dfae830ebd328a39f563d8f509a607e33df2d00d4d8d94485cd2f Return checkout support and the original authenticated Release reader's result to select_plan.
        fn read(&mut self) -> (bool, Result<(String, Option<Self::Saved>)>) {
            let supported =
                crate::module_publication::runtime::checkout_supported("compiler", "module-plan");
            (supported, saved_compiler_plan())
        }

        // verus-boundary cd6af29705c6933f34e32b1fa598437e347762574fabb2ef5ebf88c3552d0f0f Forward the source of the confirmed miss to the checkout CLI handler.
        fn cold(&mut self, source: String) -> ExitCode {
            compiler_job(Some(source))
        }

        // verus-boundary 74de1572f613e0f67692abe6226cf79e77885bf26b59cc2b1437dd1c7ab5dbf1 Forward replay_payload to the verified publisher with the runner directory and print the original JSON summary.
        fn replay(&mut self, source: String, plan: Self::Saved) -> Result<ExitCode> {
            let bytes = replay_payload(plan.data);
            publish(&plan_directory()?, &source, plan.lanes, || Ok(bytes))?;
            writeln!(
                std::io::stdout().lock(),
                "{{\"shards\":{},\"lanes\":{}}}",
                plan.shards,
                plan.lanes
            )?;
            Ok(ExitCode::SUCCESS)
        }

        // verus-boundary b024095c53276ff83830ce79771091f3a5f47337d8eb89122dc9436a127f9b3b Box the static CLI diagnostic for std::error::Error.
        fn error(&self, message: &'static str) -> Self::Error {
            message.into()
        }
    }

    // verus-boundary 25526e9e3dc98080d9e2a4e46a9114e2b4902a76c4fef67392fec413160d6d48 Forward the required INPUT_KIND environment variable to select_plan.
    fn select_plan() -> Result<ExitCode> {
        super::select_plan(&mut Reader, env::var("INPUT_KIND")?.as_bytes())
    }

    // verus-boundary 3e70daf0493fe2b66989078d7579f8ceed29bb1474c17b11287c38ba6eca916d Convert the module-plan result to a process status and stderr diagnostic.
    pub fn plan_action() -> ExitCode {
        select_plan().unwrap_or_else(|error| {
            eprintln!("module plan: {error}");
            ExitCode::FAILURE
        })
    }

    // verus-boundary 25dc15ddb971901c621d4f5f8a514e789c042d8af42de390e0046a3f3bea3664 Forward the standalone plan-compiler-checkout command without a replay observation.
    pub fn job() -> ExitCode {
        compiler_job(None)
    }

    // verus-boundary 900afe84d33a22b72e8d0c8d626134229307adf6abcd6742a733ff03d6538eef Bind the original checkout streams to the verified exit decision and append only propagated graph evidence.
    fn compiler_job(missed: Option<String>) -> ExitCode {
        ExitCode::from(crate::compiler_workers::finish(
            checkout(missed),
            |result| println!("{result}"),
            |error| {
                eprintln!("compiler checkout: {error}");
                crate::graph_summary::runtime::record_failure(error.as_ref());
            },
        ))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::compiler_schedule::runtime::GraphDiagnostic;
        use crate::graph_summary::runtime::{diagnostic, with_diagnostic};
        struct Host {
            calls: Vec<&'static str>,
            fail: Option<&'static str>,
            first_diagnostic: Option<GraphDiagnostic>,
            plan_bytes: Option<Vec<u8>>,
            result: Value,
            layout: Option<Vec<u8>>,
            composition: Option<Value>,
            snapshot: Value,
            selection: Value,
            request: Value,
            layout_input: Option<Value>,
            warnings: Vec<String>,
            observed: Value,
            discovery: Option<Value>,
            keys: Value,
            baseline: Option<Vec<u8>>,
            lock: Option<(String, String)>,
        }
        impl Host {
            fn new() -> Self {
                Self {
                    calls: vec![],
                    fail: None,
                    first_diagnostic: None,
                    plan_bytes: Some(b" plan ".to_vec()),
                    result: json!({"lanes":[["A"]],"shards":{"A":{"name":"A"},"B":{}}}),
                    layout: Some(vec![0, 255]),
                    composition: None,
                    snapshot: json!({"environment":"env","captured":[7]}),
                    selection: json!({"plan":{"source":"pinned","shards":{"fresh":{}}},"removed":["stale"]}),
                    request: json!({"plan":{"source":"unfiltered"},"base":{"old":1}}),
                    layout_input: None,
                    warnings: vec![],
                    observed: json!({}),
                    discovery: None,
                    keys: json!({"targets":{"A":{}},"modules":{"A":"m"},"environment":"env"}),
                    baseline: None,
                    lock: Some(("lib".into(), "rev".into())),
                }
            }
            fn step(&mut self, name: &'static str) -> Result<()> {
                self.calls.push(name);
                if self.fail == Some(name) {
                    let error = name.into();
                    return Err(match self.first_diagnostic.take() {
                        Some(detail) => with_diagnostic(error, detail),
                        None => error,
                    });
                }
                Ok(())
            }
        }
        impl Setup for Host {
            type Dir = String;
            type Fault = Box<dyn std::error::Error>;
            fn error(msg: &'static str) -> Self::Fault {
                msg.into()
            }
            fn limits(&mut self) -> Result<(u64, usize)> {
                self.step("limits")?;
                Ok((23, 2))
            }
            fn verify(&mut self, source: &str) -> Result<()> {
                assert_eq!(source, "pinned");
                self.step("verify")
            }
            fn publication(&mut self, report: bool) -> Result<String> {
                assert!(!report);
                self.step("publisher")?;
                Ok("direct".into())
            }
            fn directory(&mut self) -> Result<String> {
                self.step("directory")?;
                Ok("runner".into())
            }
            fn read_lock(&mut self) -> Result<Option<(String, String)>> {
                self.step("lock")?;
                Ok(self.lock.clone())
            }
        }
        #[test]
        fn checkout_verifies_a_confirmed_miss_and_only_reads_the_publisher_for_direct_jobs() {
            for (miss, source, read) in [
                (Some("pinned".into()), "pinned", "verify"),
                (None, "direct", "publisher"),
            ] {
                let mut h = Host::new();
                let input = start(&mut h, miss).unwrap();
                assert_eq!(h.calls, ["limits", read, "directory", "lock"]);
                assert_eq!((input.capacity, input.workers), (23, 2));
                assert_eq!(input.source, source);
                assert_eq!(input.dir, "runner");
                assert_eq!(input.mathlib, "lib");
                assert_eq!(input.version, "rev");
            }
        }
        #[test]
        fn checkout_stops_on_each_setup_failure_and_distinguishes_a_missing_lock() {
            for (miss, read) in [
                (Some(String::from("pinned")), "verify"),
                (None, "publisher"),
            ] {
                let sequence = ["limits", read, "directory", "lock"];
                for (i, &failure) in sequence.iter().enumerate() {
                    let mut h = Host::new();
                    h.lock = None;
                    h.fail = Some(failure);
                    assert_eq!(
                        start(&mut h, miss.clone()).err().unwrap().to_string(),
                        failure
                    );
                    assert_eq!(h.calls, sequence[..=i]);
                }
                let mut h = Host::new();
                h.lock = None;
                assert_eq!(
                    start(&mut h, miss).err().unwrap().to_string(),
                    "missing mathlib manifest"
                );
                assert_eq!(h.calls, sequence);
            }
        }
        impl Inputs<Value> for Host {
            type Interface = String;
            fn targets(&mut self) -> Result<(Value, String)> {
                self.step("targets")?;
                Ok((self.keys.clone(), "interface path".into()))
            }
            fn base(&mut self, kind: &str) -> Result<Option<Vec<u8>>> {
                assert_eq!(kind, "compiler");
                self.step("base")?;
                Ok(self.baseline.clone())
            }
            fn decode(data: &[u8]) -> Result<Value> {
                Native::decode(data)
            }
        }
        #[test]
        fn checkout_reads_targets_before_the_compiler_baseline_and_preserves_the_interface() {
            let mut h = Host::new();
            h.keys = json!({"targets":{"X":1},"environment":"a"});
            for (raw, want) in [
                (None, Value::Null),
                (Some(b"null".to_vec()), Value::Null),
                (
                    Some(br#"{"version":"v1"}"#.to_vec()),
                    json!({"version":"v1"}),
                ),
            ] {
                h.baseline = raw;
                h.calls.clear();
                let (keys, path, base) = read_inputs(&mut h).unwrap();
                assert_eq!(h.calls, ["targets", "base"]);
                assert_eq!(keys, h.keys);
                assert_eq!(path, "interface path");
                assert_eq!(base, want);
            }
        }
        #[test]
        fn checkout_propagates_target_baseline_and_decode_failures_in_order() {
            let mut h = Host::new();
            h.baseline = Some(b"{}".to_vec());
            for (step, n) in [("targets", 1), ("base", 2)] {
                h.calls.clear();
                h.fail = Some(step);
                assert_eq!(read_inputs(&mut h).unwrap_err().to_string(), step);
                assert_eq!(h.calls, ["targets", "base"][..n]);
            }
            h.fail = None;
            for bytes in [vec![], b"{} trailing".to_vec(), vec![255]] {
                h.baseline = Some(bytes);
                let e = read_inputs(&mut h).unwrap_err();
                assert!(e.downcast_ref::<serde_json::Error>().is_some(), "{e}");
            }
        }
        impl Lookup<Value> for Host {
            fn derive(&mut self, keys: &Value, interface: &String) -> Result<Value> {
                assert_eq!(keys, &self.keys);
                assert_eq!(interface, "interface path");
                self.step("derive")?;
                Ok(json!({"modules":"stale","source":"stale","other":[1]}))
            }
            fn discover(&mut self, request: Value) -> Result<Value> {
                self.step("discover")?;
                self.discovery = Some(request);
                Ok(self.observed.clone())
            }
        }
        #[test]
        fn checkout_derives_before_discovery_and_overlays_only_modules_and_source() {
            let mut h = Host::new();
            h.observed = json!({"A":"legacy"});
            for keys in [h.keys.clone(), json!({})] {
                h.keys = keys.clone();
                h.calls.clear();
                let got = lookup(&mut h, &keys, &"interface path".into(), "pinned").unwrap();
                assert_eq!(got, h.observed);
                assert_eq!(h.calls, ["derive", "discover"]);
                assert_eq!(
                    h.discovery.take().unwrap(),
                    json!({"modules":keys["modules"],"source":"pinned","other":[1]})
                );
                assert_eq!(keys, h.keys);
            }
        }
        #[test]
        fn checkout_lookup_returns_the_first_derive_or_discovery_error() {
            for (failure, n) in [("derive", 1), ("discover", 2)] {
                let mut h = Host::new();
                h.fail = Some(failure);
                let keys = h.keys.clone();
                let err = lookup(&mut h, &keys, &"interface path".into(), "direct").unwrap_err();
                assert_eq!(err.to_string(), failure);
                assert_eq!(h.calls, ["derive", "discover"][..n]);
            }
        }
        impl History<Value> for Host {
            fn warn(&mut self, prefix: &str, e: Self::Fault) {
                self.calls.push("warning");
                self.warnings.push(format!("{prefix}: {e}"));
            }
        }
        #[test]
        fn checkout_checks_target_shape_even_with_a_base_and_skips_only_unneeded_history() {
            let mut h = Host::new();
            let path = String::from("interface path");
            for bad in [json!({}), json!({"targets":null}), json!({"targets":[]})] {
                for base in [json!(null), json!({})] {
                    assert_eq!(
                        history(&mut h, &base, &bad, &path, "direct")
                            .unwrap_err()
                            .to_string(),
                        "missing targets"
                    );
                }
            }
            for (base, keys) in [
                (json!({}), h.keys.clone()),
                (json!(false), h.keys.clone()),
                (json!(null), json!({"targets":{}})),
            ] {
                assert_eq!(
                    history(&mut h, &base, &keys, &path, "direct").unwrap(),
                    Value::Null
                );
            }
            assert!(h.calls.is_empty());
        }
        #[test]
        fn checkout_keeps_empty_discovery_but_warns_exactly_once_on_either_lookup_failure() {
            let path = String::from("interface path");
            for value in [json!({}), json!({"found":[1]}), Value::Null] {
                let mut h = Host::new();
                h.observed = value.clone();
                let keys = h.keys.clone();
                assert_eq!(
                    history(&mut h, &Value::Null, &keys, &path, "pinned").unwrap(),
                    value
                );
                assert_eq!(h.calls, ["derive", "discover"]);
                assert!(h.warnings.is_empty());
            }
            for failure in ["derive", "discover"] {
                let mut h = Host::new();
                h.fail = Some(failure);
                let keys = h.keys.clone();
                assert_eq!(
                    history(&mut h, &Value::Null, &keys, &path, "direct").unwrap(),
                    Value::Null
                );
                assert_eq!(
                    h.warnings,
                    [format!(
                        "Compiler checkpoints unavailable; continuing with Lake: {failure}"
                    )]
                );
                assert_eq!(
                    h.calls,
                    if failure == "derive" {
                        vec!["derive", "warning"]
                    } else {
                        vec!["derive", "discover", "warning"]
                    }
                );
            }
        }
        impl Layout<Value> for Host {
            fn layout(&mut self, input: Value) -> Result<Value> {
                self.step("layout")?;
                self.layout_input = Some(input);
                Ok(self.request.clone())
            }
        }
        #[test]
        fn checkout_moves_modules_and_releases_graph_rows_before_layout() {
            let mut h = Host::new();
            let info = start(&mut h, Some("pinned".into())).unwrap();
            let mut keys = json!({"modules":{"A":1},"targets":{"T":2},"environment":"env","graph":[3],"external":[4]});
            let base = json!({"source":"prev"});
            let (modules, request) = allocate(&mut h, &info, &mut keys, &base, &json!({})).unwrap();
            assert_eq!(modules, json!({"A":1}));
            assert_eq!(request, h.request);
            assert_eq!(
                keys,
                json!({"modules":null,"targets":null,"environment":"env","graph":null,"external":null})
            );
            assert_eq!(
                h.layout_input.unwrap(),
                json!({"source":"pinned","mathlib":"lib","mathlib_version":"rev",
                "capacity":23,"targets":{"T":2},"base":{"source":"prev"},"legacy":{}})
            );
        }
        #[test]
        fn checkout_rejects_only_boolean_historical_plans_after_a_successful_layout() {
            let mut h = Host::new();
            let info = start(&mut h, None).unwrap();
            for flag in [
                json!(false),
                json!(1),
                json!("true"),
                Value::Null,
                json!(true),
            ] {
                h.calls.clear();
                h.request = json!({"plan":{"historical_index":flag}});
                let mut keys = h.keys.clone();
                let result = allocate(&mut h, &info, &mut keys, &Value::Null, &Value::Null);
                if flag == true {
                    assert_eq!(
                        result.unwrap_err().to_string(),
                        "historical compiler index requires its original planner"
                    );
                } else {
                    assert_eq!(result.unwrap().1, h.request);
                }
                assert_eq!(h.calls, ["layout"]);
            }
            h.fail = Some("layout");
            let mut keys = h.keys.clone();
            assert_eq!(
                allocate(&mut h, &info, &mut keys, &Value::Null, &Value::Null)
                    .unwrap_err()
                    .to_string(),
                "layout"
            );
        }
        #[test]
        fn checkout_passes_the_complete_empty_hit_distinct_from_an_empty_object_or_null() {
            for legacy in [
                json!({"source":"pinned","targets":{},"volumes":{}}),
                json!({}),
                Value::Null,
            ] {
                let mut h = Host::new();
                h.observed = legacy.clone();
                let prepared = prepare(&mut h, Some("pinned".into())).unwrap();
                assert_eq!(
                    h.calls,
                    [
                        "limits",
                        "verify",
                        "directory",
                        "lock",
                        "targets",
                        "base",
                        "derive",
                        "discover",
                        "layout"
                    ]
                );
                assert!(h.warnings.is_empty());
                assert_eq!(prepared.request, h.request);
                assert_eq!(prepared.info.source, "pinned");
                assert_eq!(prepared.modules, h.keys["modules"]);
                assert_eq!(prepared.keys["environment"], h.keys["environment"]);
                let sent = h.layout_input.unwrap();
                assert_eq!(sent.get("legacy"), Some(&legacy));
                assert_eq!(sent.get("base"), Some(&Value::Null));
            }
        }
        #[test]
        fn checkout_downgrades_only_lookup_errors_before_layout_and_stops_on_bad_inputs() {
            for failure in ["derive", "discover"] {
                let mut h = Host::new();
                h.fail = Some(failure);
                prepare(&mut h, None).unwrap();
                assert_eq!(
                    h.warnings,
                    [format!(
                        "Compiler checkpoints unavailable; continuing with Lake: {failure}"
                    )]
                );
                assert_eq!(
                    &h.calls[h.calls.len() - 3..],
                    [failure, "warning", "layout"]
                );
                assert_eq!(h.layout_input.unwrap().get("legacy"), Some(&Value::Null));
            }
            let mut h = Host::new();
            h.keys = json!({});
            h.baseline = Some(b"broken".to_vec());
            let err = prepare(&mut h, None).err().unwrap();
            assert!(err.downcast_ref::<serde_json::Error>().is_some());
            assert_eq!(
                h.calls,
                [
                    "limits",
                    "publisher",
                    "directory",
                    "lock",
                    "targets",
                    "base"
                ]
            );
            h.baseline = Some(b"{}".to_vec());
            assert_eq!(
                prepare(&mut h, None).err().unwrap().to_string(),
                "missing targets"
            );
            h.keys = json!({"targets":{"A":{}}});
            h.fail = Some("layout");
            assert_eq!(prepare(&mut h, None).err().unwrap().to_string(), "layout");
            assert!(h.warnings.is_empty());
            assert_eq!(h.calls.last(), Some(&"layout"));
        }
        impl Schedule<Value> for Host {
            fn select(&mut self, plan: Value, base: Value, modules: &Value) -> Result<Value> {
                assert_eq!(plan, self.request["plan"]);
                assert_eq!(base, self.request["base"]);
                assert_eq!(modules, &self.keys["modules"]);
                self.step("select")?;
                Ok(self.selection.clone())
            }
            fn schedule(
                &mut self,
                selection: Value,
                modules: &Value,
                workers: usize,
            ) -> Result<Value> {
                assert_eq!(selection, self.selection);
                assert_eq!(modules, &self.keys["modules"]);
                assert_eq!(workers, 2);
                self.step("schedule")?;
                Ok(json!({"units":{"new":1}}))
            }
        }
        #[test]
        fn checkout_schedules_the_filtered_selection_and_retains_its_plan_for_writing() {
            let mut h = Host::new();
            let mut request = h.request.clone();
            let modules = h.keys["modules"].clone();
            let (plan, run) = schedule(&mut h, &mut request, &modules, 2).unwrap();
            assert_eq!(h.calls, ["select", "schedule"]);
            assert_eq!(plan, h.selection["plan"]);
            assert_ne!(plan, h.request["plan"]);
            assert_eq!(run, json!({"units":{"new":1}}));
            assert_eq!(request, json!({"plan":null,"base":{"old":1}}));
        }
        #[test]
        fn checkout_returns_the_first_selection_or_scheduler_error_without_reusing_the_old_plan() {
            for (failure, n) in [("select", 1), ("schedule", 2)] {
                let mut h = Host::new();
                h.fail = Some(failure);
                let mut request = h.request.clone();
                let modules = h.keys["modules"].clone();
                assert_eq!(
                    schedule(&mut h, &mut request, &modules, 2)
                        .unwrap_err()
                        .to_string(),
                    failure
                );
                assert_eq!(h.calls, ["select", "schedule"][..n]);
                assert_eq!(request["plan"], Value::Null);

                let mut h = Host::new();
                h.fail = Some(failure);
                let detail = match failure {
                    "select" => GraphDiagnostic::MissingEdge { importer: "A".into(), dependency: "B".into() },
                    _ => GraphDiagnostic::Cycle { path: ["B", "C", "B"].map(String::from).to_vec() },
                };
                h.first_diagnostic = Some(detail);
                let mut request = h.request.clone();
                let error = schedule(&mut h, &mut request, &modules, 2).unwrap_err();
                assert_eq!(error.to_string(), failure);
                assert!(match (failure, diagnostic(error.as_ref())) {
                    ("select", Some(GraphDiagnostic::MissingEdge { importer, dependency })) =>
                        importer == "A" && dependency == "B",
                    ("schedule", Some(GraphDiagnostic::Cycle { path })) =>
                        path == &["B", "C", "B"].map(String::from).to_vec(),
                    _ => false,
                });
                assert_eq!(h.calls, ["select", "schedule"][..n]);
                assert_eq!(request["plan"], Value::Null);
            }
        }
        impl Workers<Value> for Host {
            fn recover(&mut self, input: Value) -> Result<Value> {
                assert_eq!(
                    input,
                    json!({"plan":self.selection["plan"],"schedule":{"units":{"new":1}}})
                );
                self.step("recover")?;
                Ok(json!({"units":{"restored":2}}))
            }
            fn capture(&mut self, input: Value) -> Result<Value> {
                assert_eq!(
                    input,
                    json!({"plan":self.selection["plan"],"schedule":{"units":{"restored":2}},"modules":self.keys["modules"]})
                );
                self.step("capture")?;
                Ok(self.snapshot.clone())
            }
        }
        #[test]
        fn checkout_captures_the_recovered_schedule_with_the_same_selected_plan_and_modules() {
            let mut h = Host::new();
            let plan = h.selection["plan"].clone();
            let modules = h.keys["modules"].clone();
            let result = capture(&mut h, &plan, &json!({"units":{"new":1}}), &modules).unwrap();
            assert_eq!(result, h.snapshot);
            assert_eq!(h.calls, ["recover", "capture"]);
        }
        #[test]
        fn checkout_stops_at_recovery_or_capture_without_a_fallback_snapshot() {
            for (failure, n) in [("recover", 1), ("capture", 2)] {
                let mut h = Host::new();
                h.fail = Some(failure);
                let plan = h.selection["plan"].clone();
                let modules = h.keys["modules"].clone();
                assert_eq!(
                    capture(&mut h, &plan, &json!({"units":{"new":1}}), &modules)
                        .unwrap_err()
                        .to_string(),
                    failure
                );
                assert_eq!(h.calls, ["recover", "capture"][..n]);
            }
        }
        #[test]
        fn checkout_requires_a_string_source_before_environment_or_index_diagnostics() {
            for plan in [
                json!({}),
                json!({"source":null}),
                json!({"source":123,"historical_index":true}),
            ] {
                let err = check_current::<Host, _>(
                    b"pinned",
                    &plan,
                    &json!({"environment":77}),
                    &json!({}),
                )
                .unwrap_err();
                assert_eq!(err.to_string(), "missing planned source");
            }
        }
        #[test]
        fn checkout_rechecks_exact_source_bytes_environment_and_history_after_capture() {
            let plan = json!({"source":"π"});
            let keys = json!({"environment":{"k":[1,2]}});
            check_current::<Host, _>("π".as_bytes(), &plan, &keys, &keys).unwrap();
            check_current::<Host, _>(
                b"x",
                &json!({"source":"x","historical_index":"true"}),
                &json!({}),
                &json!({"environment":null}),
            )
            .unwrap();
            for (p, snapshot) in [
                (json!({"source":"Π"}), keys.clone()),
                (plan.clone(), json!({"environment":{"k":[2,1]}})),
                (json!({"source":"π","historical_index":true}), keys.clone()),
            ] {
                assert_eq!(
                    check_current::<Host, _>("π".as_bytes(), &p, &snapshot, &keys)
                        .unwrap_err()
                        .to_string(),
                    "compiler source or environment changed"
                );
            }
        }
        impl Writer<Value> for Host {
            fn compose(&mut self, input: Value) -> Result<Composed<Value>> {
                self.step("compose")?;
                self.composition = Some(input);
                Ok((self.result.clone(), self.layout.clone()))
            }
        }
        #[test]
        fn checkout_composes_the_selected_plan_and_snapshot_preserving_other_request_fields() {
            let mut h = Host::new();
            h.request["keep"] = json!(42);
            h.request["workers"] = json!(99);
            h.request["schedule"] = json!({"old":true});
            let p = prepare(&mut h, Some("pinned".into())).unwrap();
            h.calls.clear();
            let (result, layout) =
                compose(&mut h, &p.info, &p.keys, &p.modules, p.request).unwrap();
            assert_eq!(
                h.calls,
                ["select", "schedule", "recover", "capture", "compose"]
            );
            assert_eq!(
                h.composition.unwrap(),
                json!({"plan":h.selection["plan"],"schedule":h.snapshot,"workers":2,"base":{"old":1},"keep":42})
            );
            assert_eq!(result, h.result);
            assert_eq!(layout, h.layout);
        }
        #[test]
        fn checkout_never_composes_stale_captures_and_preserves_each_stage_error() {
            let order = ["select", "schedule", "recover", "capture", "compose"];
            for (i, &failure) in order.iter().enumerate() {
                let mut h = Host::new();
                let p = prepare(&mut h, Some("pinned".into())).unwrap();
                h.calls.clear();
                h.fail = Some(failure);
                assert_eq!(
                    compose(&mut h, &p.info, &p.keys, &p.modules, p.request)
                        .unwrap_err()
                        .to_string(),
                    failure
                );
                assert_eq!(h.calls, order[..=i]);
            }
            let mut h = Host::new();
            let p = prepare(&mut h, Some("pinned".into())).unwrap();
            h.calls.clear();
            h.snapshot["environment"] = json!("other");
            h.fail = Some("compose");
            assert_eq!(
                compose(&mut h, &p.info, &p.keys, &p.modules, p.request)
                    .unwrap_err()
                    .to_string(),
                "compiler source or environment changed"
            );
            assert_eq!(h.calls, order[..4]);
            assert_eq!(h.composition, None);
        }
        #[test]
        fn checkout_reads_lane_then_shard_shape_before_validating_the_count() {
            for value in [
                json!({}),
                json!({"lanes":null,"shards":[]}),
                json!({"lanes":{}}),
            ] {
                assert_eq!(
                    lane_counts::<Host, _>(&value, 0).unwrap_err().to_string(),
                    "missing compiler lanes"
                );
            }
            for value in [json!({"lanes":[]}), json!({"lanes":[1],"shards":[]})] {
                assert_eq!(
                    lane_counts::<Host, _>(&value, 0).unwrap_err().to_string(),
                    "missing compiler shards"
                );
            }
        }
        #[test]
        fn checkout_accepts_zero_lanes_only_with_workers_and_bounds_lanes_by_workers_and_shards() {
            let empty = json!({"lanes":[],"shards":{}});
            let full = json!({"lanes":[1,2],"shards":{"A":1,"B":2}});
            let spare = json!({"lanes":[1],"shards":{"A":1,"B":2}});
            assert_eq!(lane_counts::<Host, _>(&empty, 1).unwrap(), (0, 0));
            assert_eq!(lane_counts::<Host, _>(&full, 2).unwrap(), (2, 2));
            assert_eq!(lane_counts::<Host, _>(&spare, usize::MAX).unwrap(), (1, 2));
            for (value, workers) in [(empty, 0), (full, 1), (json!({"lanes":[1],"shards":{}}), 2)] {
                assert_eq!(
                    lane_counts::<Host, _>(&value, workers)
                        .unwrap_err()
                        .to_string(),
                    "invalid compiler lane count"
                );
            }
        }
        impl Persist<Value> for Host {
            fn persist(
                &mut self,
                result: &Value,
                layout: &Option<Vec<u8>>,
                full: bool,
            ) -> Result<Option<Vec<u8>>> {
                assert!(full);
                assert_eq!(result, &self.result);
                assert_eq!(layout, &self.layout);
                self.step("persist")?;
                Ok(self.plan_bytes.clone())
            }
        }
        #[test]
        fn checkout_requests_the_full_plan_with_optional_layout_and_preserves_all_bytes() {
            let mut h = Host::new();
            for (layout, bytes) in [
                (None, vec![]),
                (Some(vec![]), vec![0]),
                (Some(vec![1, 255]), b" plan \r\n".to_vec()),
            ] {
                h.layout = layout.clone();
                h.plan_bytes = Some(bytes.clone());
                h.calls.clear();
                let result = h.result.clone();
                assert_eq!(full_plan(&mut h, &result, &layout).unwrap(), bytes);
                assert_eq!(h.calls, ["persist"]);
            }
        }
        #[test]
        fn checkout_distinguishes_missing_plan_bytes_from_a_persistence_error() {
            let mut h = Host::new();
            h.plan_bytes = None;
            let result = h.result.clone();
            let layout = h.layout.clone();
            for (failure, message) in [
                (None, "missing compiler plan"),
                (Some("persist"), "persist"),
            ] {
                h.calls.clear();
                h.fail = failure;
                assert_eq!(
                    full_plan(&mut h, &result, &layout).unwrap_err().to_string(),
                    message
                );
                assert_eq!(h.calls, ["persist"]);
            }
        }
        impl Release<Value> for Host {
            fn release(
                &mut self,
                dir: &String,
                source: &str,
                lanes: usize,
                result: &Value,
                layout: &Option<Vec<u8>>,
            ) -> Result<()> {
                assert_eq!(dir, "runner");
                super::super::publish(self, source, lanes, (result, layout))
            }
        }
        impl PlanPublisher<(&Value, &Option<Vec<u8>>)> for Host {
            type File = ();
            type Error = Box<dyn std::error::Error>;
            fn create(&mut self) -> Result<()> {
                self.step("create")
            }
            fn produce(&mut self, (result, layout): (&Value, &Option<Vec<u8>>)) -> Result<Vec<u8>> {
                full_plan(self, result, layout)
            }
            fn write(&mut self, _file: (), bytes: &[u8], last: u8) -> Result<()> {
                assert_eq!(Some(bytes), self.plan_bytes.as_deref());
                assert_eq!(last, b'\n');
                self.step("write")
            }
            fn verify(&mut self, source: &str) -> Result<()> {
                assert_eq!(source, self.selection["plan"]["source"].as_str().unwrap());
                self.step("verify_plan")
            }
            fn rename(&mut self) -> Result<()> {
                self.step("rename")
            }
            fn discard(&mut self) {
                self.calls.push("discard");
            }
            fn outputs(&mut self, lanes: usize) -> Result<()> {
                assert_eq!(lanes, self.result["lanes"].as_array().unwrap().len());
                self.step("outputs")
            }
        }
        #[test]
        fn checkout_publishes_only_valid_counts_and_reports_lanes_and_shards_after_outputs() {
            let mut h = Host::new();
            let info = start(&mut h, Some("pinned".into())).unwrap();
            h.calls.clear();
            let result = h.result.clone();
            let layout = h.layout.clone();
            assert_eq!(
                finish(&mut h, &info, &json!({"lanes":[1],"shards":{}}), &layout)
                    .unwrap_err()
                    .to_string(),
                "invalid compiler lane count"
            );
            assert!(h.calls.is_empty());
            assert_eq!(
                finish(&mut h, &info, &result, &layout).unwrap(),
                json!({"lanes":1,"shards":2})
            );
            assert_eq!(
                h.calls,
                [
                    "create",
                    "persist",
                    "write",
                    "verify_plan",
                    "rename",
                    "outputs"
                ]
            );
        }
        #[test]
        fn checkout_creates_before_persistence_and_discards_only_failures_before_rename() {
            let order = [
                "create",
                "persist",
                "write",
                "verify_plan",
                "rename",
                "outputs",
            ];
            for (i, &failure) in order.iter().enumerate() {
                let mut h = Host::new();
                let info = start(&mut h, Some("pinned".into())).unwrap();
                let result = h.result.clone();
                let layout = h.layout.clone();
                h.calls.clear();
                h.fail = Some(failure);
                assert_eq!(
                    finish(&mut h, &info, &result, &layout)
                        .unwrap_err()
                        .to_string(),
                    failure
                );
                let mut expected = order[..=i].to_vec();
                if failure != "create" && failure != "outputs" {
                    expected.push("discard");
                }
                assert_eq!(h.calls, expected);
            }
        }
        #[test]
        fn checkout_runs_pinned_misses_and_direct_jobs_through_the_original_pipeline() {
            let mut h = Host::new();
            h.observed = json!({"source":"pinned","targets":{},"volumes":{}});
            assert_eq!(
                super::super::checkout(&mut h, Some("pinned".into())).unwrap(),
                json!({"lanes":1,"shards":2})
            );
            assert_eq!(
                h.calls,
                [
                    "limits",
                    "verify",
                    "directory",
                    "lock",
                    "targets",
                    "base",
                    "derive",
                    "discover",
                    "layout",
                    "select",
                    "schedule",
                    "recover",
                    "capture",
                    "compose",
                    "create",
                    "persist",
                    "write",
                    "verify_plan",
                    "rename",
                    "outputs"
                ]
            );
            assert_eq!(h.layout_input.unwrap()["legacy"], h.observed);
            let mut h = Host::new();
            h.baseline = Some(b"{}".to_vec());
            h.selection["plan"]["source"] = json!("direct");
            h.layout = None;
            h.result = json!({"lanes":[],"shards":{}});
            assert_eq!(
                super::super::checkout(&mut h, None).unwrap(),
                json!({"lanes":0,"shards":0})
            );
            assert_eq!(
                h.calls,
                [
                    "limits",
                    "publisher",
                    "directory",
                    "lock",
                    "targets",
                    "base",
                    "layout",
                    "select",
                    "schedule",
                    "recover",
                    "capture",
                    "compose",
                    "create",
                    "persist",
                    "write",
                    "verify_plan",
                    "rename",
                    "outputs"
                ]
            );
            assert_eq!(h.layout_input.unwrap()["base"], json!({}));
        }
        #[test]
        fn checkout_keeps_the_first_fatal_error_after_warnings_and_stops_before_later_steps() {
            let mut h = Host::new();
            h.fail = Some("discover");
            h.request["plan"]["historical_index"] = json!(true);
            assert_eq!(
                super::super::checkout(&mut h, None)
                    .unwrap_err()
                    .to_string(),
                "historical compiler index requires its original planner"
            );
            assert_eq!(
                h.calls,
                [
                    "limits",
                    "publisher",
                    "directory",
                    "lock",
                    "targets",
                    "base",
                    "derive",
                    "discover",
                    "warning",
                    "layout"
                ]
            );
            assert_eq!(
                h.warnings,
                ["Compiler checkpoints unavailable; continuing with Lake: discover"]
            );
            let mut h = Host::new();
            h.selection["plan"]["historical_index"] = json!(true);
            h.fail = Some("compose");
            assert_eq!(
                super::super::checkout(&mut h, Some("pinned".into()))
                    .unwrap_err()
                    .to_string(),
                "compiler source or environment changed"
            );
            assert_eq!(h.calls.last(), Some(&"capture"));
            let mut h = Host::new();
            h.plan_bytes = None;
            h.fail = Some("write");
            assert_eq!(
                super::super::checkout(&mut h, Some("pinned".into()))
                    .unwrap_err()
                    .to_string(),
                "missing compiler plan"
            );
            assert_eq!(
                &h.calls[h.calls.len() - 3..],
                ["create", "persist", "discard"]
            );
        }
    }
}

// Retain the compiler action cases from test-generation.mjs:944-1012 and
// 1032-1069 on #1116's in-process path. The installed tests additionally
// exercise the real argument, JSON, clean checkout and metadata readers.
#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
mod plan_action {
    use super::*;

    #[derive(Default)]
    struct Mock {
        fail: &'static str,
        calls: Vec<&'static str>,
        partial: Option<Vec<u8>>,
        plan: Option<Vec<u8>>,
    }

    impl Mock {
        fn step(&mut self, name: &'static str) -> Result<(), &'static str> {
            self.calls.push(name);
            if self.fail == name { Err(name) } else { Ok(()) }
        }
    }

    impl PlanPublisher<Vec<u8>> for Mock {
        type File = u8;
        type Error = &'static str;

        fn create(&mut self) -> Result<u8, Self::Error> {
            self.step("create")?;
            self.partial = Some(Vec::new());
            Ok(17)
        }

        fn produce(&mut self, bytes: Vec<u8>) -> Result<Vec<u8>, Self::Error> {
            self.step("produce")?;
            Ok(bytes)
        }

        fn write(&mut self, file: u8, bytes: &[u8], last: u8) -> Result<(), Self::Error> {
            assert_eq!(file, 17);
            let partial = self.partial.as_mut().unwrap();
            partial.extend_from_slice(bytes);
            partial.push(last);
            self.step("write")
        }

        fn verify(&mut self, source: &str) -> Result<(), Self::Error> {
            assert_eq!(source, "pinned");
            self.step("verify")
        }

        fn rename(&mut self) -> Result<(), Self::Error> {
            self.step("rename")?;
            self.plan = self.partial.take();
            Ok(())
        }

        fn discard(&mut self) {
            self.calls.push("discard");
            self.partial.take().unwrap();
        }

        fn outputs(&mut self, lanes: usize) -> Result<(), Self::Error> {
            assert_eq!(lanes, 2);
            self.step("outputs")
        }
    }

    #[test]
    fn replay_normalizes_only_the_final_line_ending_before_rename() {
        let plan = b"  {\"lanes\":[[1],[2]], \"shards\":{}} \t";
        for ending in [b"\n".as_slice(), b"\r\n\n\r", b"", b"\r\n"] {
            let data = replay_payload([plan.as_slice(), ending].concat());
            let mut io = Mock::default();
            publish(&mut io, "pinned", 2, data).unwrap();
            assert_eq!(
                io.calls,
                ["create", "produce", "write", "verify", "rename", "outputs"]
            );
            assert_eq!(io.plan.unwrap(), [plan.as_slice(), b"\n"].concat());
            assert!(io.partial.is_none());
        }
    }

    struct Lookup {
        supported: bool,
        result: Result<Option<u8>, i32>,
        calls: Vec<&'static str>,
    }

    impl PlanReader for Lookup {
        type Saved = u8;
        type Status = &'static str;
        type Error = i32;

        fn read(&mut self) -> (bool, Result<(String, Option<u8>), i32>) {
            self.calls.push("read");
            (
                self.supported,
                self.result.map(|row| ("pinned".into(), row)),
            )
        }

        fn cold(&mut self, source: String) -> Self::Status {
            self.calls.push("cold");
            assert_eq!(source, "pinned");
            "cold"
        }

        fn replay(&mut self, source: String, plan: u8) -> Result<Self::Status, i32> {
            self.calls.push("replay");
            assert_eq!((source.as_str(), plan), ("pinned", 7));
            Ok("replay")
        }

        fn error(&self, _: &'static str) -> i32 {
            1
        }
    }

    #[test]
    fn only_a_replay_miss_runs_the_requested_planner() {
        let mut io = Lookup {
            supported: true,
            result: Ok(None),
            calls: Vec::new(),
        };
        for kind in ["", "report", "compiler "] {
            assert_eq!(select_plan(&mut io, kind.as_bytes()), Err(1));
            assert!(io.calls.is_empty());
        }
        assert_eq!(select_plan(&mut io, b"compiler"), Ok("cold"));
        assert_eq!(io.calls, ["read", "cold"]);
        io.calls.clear();
        io.supported = false;
        assert_eq!(select_plan(&mut io, b"compiler"), Err(1));
        assert_eq!(io.calls, ["read"]);
        for supported in [false, true] {
            io.supported = supported;
            for code in [1, 2, 3] {
                io.calls.clear();
                io.result = Err(code);
                assert_eq!(select_plan(&mut io, b"compiler"), Err(code));
                assert_eq!(io.calls, ["read"]);
            }
            io.calls.clear();
            io.result = Ok(Some(7));
            assert_eq!(select_plan(&mut io, b"compiler"), Ok("replay"));
            assert_eq!(io.calls, ["read", "replay"]);
        }
    }

    #[test]
    fn failure_never_publishes_a_partial_or_falls_back_to_a_different_planner() {
        let order = ["create", "produce", "write", "verify", "rename"];
        for (i, fail) in order.into_iter().enumerate() {
            let mut io = Mock {
                fail,
                plan: Some(b"old".to_vec()),
                ..Mock::default()
            };
            assert_eq!(publish(&mut io, "pinned", 2, b"new".to_vec()), Err(fail));
            let mut expected = order[..=i].to_vec();
            if i != 0 {
                expected.push("discard");
            }
            assert_eq!(io.calls, expected);
            assert_eq!(io.plan.unwrap(), b"old");
            assert!(io.partial.is_none());
        }
    }

    #[test]
    fn replay_reports_counts_only_after_verified_rename() {
        let mut io = Mock {
            fail: "outputs",
            ..Mock::default()
        };
        assert_eq!(
            publish(&mut io, "pinned", 2, b"saved".to_vec()),
            Err("outputs")
        );
        assert_eq!(
            io.calls,
            ["create", "produce", "write", "verify", "rename", "outputs"]
        );
        assert_eq!(io.plan.unwrap(), b"saved\n");
        assert!(io.partial.is_none());
    }
}
