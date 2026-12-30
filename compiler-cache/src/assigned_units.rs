#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (coherent && !legacy && !special)
))]
fn ordinary_assignment(coherent: bool, legacy: bool, special: bool) -> bool {
    coherent && !legacy && !special
}

#[cfg_attr(verus_keep_ghost, verus_spec(shared => ensures
    shared == (plugin && initializer)
))]
fn shared_plugin(plugin: bool, initializer: bool) -> bool {
    plugin && initializer
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count < 512 && used as int + bytes as int <= 49152)
))]
fn fits_lake_batch(count: usize, used: usize, bytes: usize) -> bool {
    count < 512 && used <= 49152 && bytes <= 49152 - used
}

#[cfg_attr(verus_keep_ghost, verus_spec(command => ensures
    bound ==> command.0@ == "lake"@ && command.1 is None,
    !bound ==> command.0@ == "bash"@ && command.1 is Some
        && command.1->Some_0@[0]@ == "tools/scripts/worktree/lean-cache-run.sh"@
        && command.1->Some_0@[1]@ == "lake"@
        && command.1->Some_0@[2]@ == "-d"@
        && command.1->Some_0@[3]@ == "tools/lean-inspector-reg"@,
))]
fn lake_launcher(bound: bool) -> (&'static str, Option<[&'static str; 4]>) {
    if bound {
        ("lake", None)
    } else {
        (
            "bash",
            Some([
                "tools/scripts/worktree/lean-cache-run.sh",
                "lake",
                "-d",
                "tools/lean-inspector-reg",
            ]),
        )
    }
}

// Observations for the original build_roots loop. Formatting one target
// reads its package from the plan. A command either builds the given slice
// in order or returns an error. The loop must not dispatch past a failure.
#[cfg(verus_keep_ghost)]
verus! {
spec fn argument_bytes(batch: Seq<String>) -> nat
    decreases batch.len()
{
    if batch.len() == 0 { 0 } else {
        argument_bytes(batch.drop_last()) + vstd::utf8::encode_utf8(batch.last()@).len() + 1
    }
}

trait Lake {
    type Error;
    spec fn targets(&self) -> spec_fn(String) -> Result<String,Self::Error>;
    spec fn completed(&self) -> Seq<String>;
    spec fn errors(&self) -> Seq<Self::Error>;
    spec fn last_error(&self) -> Option<Self::Error>;

    fn target(&self, root: &String) -> (r: Result<String,Self::Error>)
        ensures r == (self.targets())(*root),
            r is Ok ==> vstd::utf8::encode_utf8(r->Ok_0@).len() < usize::MAX;
    fn empty(&self) -> Self::Error;
    fn build(&mut self, batch: &[String]) -> (r: Result<(),Self::Error>)
        requires
            0 < batch.len() <= 512,
            batch.len() == 1 || argument_bytes(batch@) <= 49152,
        ensures
            final(self).targets() == old(self).targets(),
            match r {
                Ok(()) => final(self).completed() == old(self).completed() + batch@
                    && final(self).errors() == old(self).errors() && final(self).last_error() is None,
                Err(e) => final(self).completed() == old(self).completed()
                    && final(self).errors() == old(self).errors().push(e) && final(self).last_error() == Some(e),
            };
}

spec fn processed<L: Lake>(start: &L, roots: Seq<String>, built: Seq<String>, n: int) -> bool {
    built.len() == start.completed().len() + n &&
    forall|j:int| 0 <= j < n ==> (start.targets())(#[trigger] roots[j]) ==
        Ok(built[start.completed().len()+j])
}
}

#[cfg(not(verus_keep_ghost))]
trait Lake {
    type Error;
    fn target(&self, root: &String) -> Result<String, Self::Error>;
    fn empty(&self) -> Self::Error;
    fn build(&mut self, batch: &[String]) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    roots.len() == 0 ==> result is Err && final(io).completed() == old(io).completed()
        && final(io).errors() == old(io).errors(),
    result is Ok ==> roots.len() > 0 && final(io).errors() == old(io).errors()
        && processed(old(io),roots@,final(io).completed(),roots.len() as int),
    result is Err ==> (final(io).errors() == old(io).errors().push(result->Err_0)
        && final(io).last_error() == Some(result->Err_0))
        || (final(io).errors() == old(io).errors() && (roots.len() == 0 ||
            exists|i:int| 0 <= i < roots.len() && (old(io).targets())(#[trigger] roots@[i]) == Err(result->Err_0))),
))]
fn build_roots<L: Lake>(io: &mut L, roots: &[String]) -> Result<(), L::Error> {
    let mut batch: Vec<String> = Vec::new();
    let mut used = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= roots.len(),
            batch.len() <= 512,
            (i == 0) == (batch.len() == 0),
            i == 0 ==> io.completed() == old(io).completed(),
            used == argument_bytes(batch@),
            batch.len() == 1 || used <= 49152,
            io.targets() == old(io).targets(),
            io.errors() == old(io).errors(),
            processed(old(io),roots@,io.completed() + batch@,i as int),
        decreases roots.len() - i,
    ))]
    while i < roots.len() {
        let target = io.target(&roots[i])?;
        let bytes = target.as_str().as_bytes().len() + 1;
        if !fits_lake_batch(batch.len(), used, bytes) && !batch.is_empty() {
            io.build(batch.as_slice())?;
            used = 0;
            batch.clear();
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(batch@.len() == 0 ==> argument_bytes(batch@) == 0);
            assert(argument_bytes(batch@.push(target)) == used + bytes) by {
                vstd::assert_seqs_equal!(batch@.push(target).drop_last(),batch@);
            }
            assert(processed(old(io),roots@,io.completed() + batch@.push(target),i+1));
        }
        used += bytes;
        batch.push(target);
        i += 1;
    }
    if batch.is_empty() {
        return Err(io.empty());
    }
    io.build(batch.as_slice())
}

use crate::staged_compiler::{ReleaseRow, ShardFields};

const REBUILD: &str = "unexpected rebuild during coherent restore";

#[cfg(verus_keep_ghost)]
verus! {
spec fn wanted<V:ShardFields>(owners:&V,fallbacks:&V,names:Seq<String>,optional:bool,alternate:bool)->Seq<String>
    decreases names.len()
{
    if names.len()==0{Seq::empty()}else{
        let earlier=wanted(owners,fallbacks,names.drop_last(),optional,alternate);
        let map=if alternate{fallbacks}else{owners};
        if !optional || map.item(names.last()@) is Some {earlier.push(names.last())}else{earlier}
    }
}

trait Restore<V:ReleaseRow>:Sized{
    spec fn applied(self,names:Seq<String>,installed:Seq<String>,optional:bool,alternate:bool)
        ->(Self,Result<Option<V>,V::Fault>);
    spec fn decoded(data:V)->Result<Vec<String>,V::Fault>;
    fn apply(&mut self,members:Vec<String>,installed:&[String],candidates:bool,fallbacks:bool)
        ->(out:Result<Option<V>,V::Fault>)
        requires members.len()>0,
        ensures (*final(self),out)==old(self).applied(members@,installed@,candidates,fallbacks);
    fn installed(data:V)->(out:Result<Vec<String>,V::Fault>) ensures out==Self::decoded(data);
}

spec fn restored<V:ReleaseRow,R:Restore<V>>(io:R,owners:&V,backups:&V,installed:Seq<String>,
    members:Seq<String>,optional:bool,alternate:bool)->(R,Seq<String>,Result<bool,V::Fault>){
    let targets=wanted(owners,backups,members,optional,alternate);
    if targets.len()==0{(io,installed,Ok(true))}
    else{
        let (next,result)=io.applied(targets,installed,optional,alternate);
        match result{
            Err(e)=>(next,installed,Err(e)),
            Ok(None)=>(next,installed,Ok(false)),
            Ok(Some(data))=>{
                let pending=data.at("rebuild"@).list();
                if pending is Some && pending.unwrap().len()==0{
                    match R::decoded(data){
                        Ok(all)=>(next,all@,Ok(true)),
                        Err(e)=>(next,installed,Err(e)),
                    }
                }else{(next,installed,Err(V::diagnostic(REBUILD@)))}
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Restore<V: ReleaseRow>: Sized {
    fn apply(
        &mut self,
        members: Vec<String>,
        installed: &[String],
        candidates: bool,
        fallbacks: bool,
    ) -> Result<Option<V>, V::Fault>;
    fn installed(data: V) -> Result<Vec<String>, V::Fault>;
}

// Candidate requests filter by key presence, including present JSON null.
// A required restore always forwards the complete ordered list.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out@==wanted(owners,backups,members@,candidates,fallbacks),
))]
fn wanted_members<V: ShardFields>(
    owners: &V,
    backups: &V,
    members: &[String],
    candidates: bool,
    fallbacks: bool,
) -> Vec<String> {
    let map = if fallbacks { backups } else { owners };
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),
            map==if fallbacks{backups}else{owners},
            out@==wanted(owners,backups,members@.take(i as int),candidates,fallbacks),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        let name = &members[i];
        if !candidates || map.has_field(name.as_str()) {
            out.push(name.clone())
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix=members@.take(i+1);
            assert(prefix.last()==members@[i as int]);
            vstd::assert_seqs_equal!(prefix.drop_last(),members@.take(i as int));
            assert(out@==wanted(owners,backups,prefix,candidates,fallbacks));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(members@.take(i as int),members@);}
    out
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),final(installed)@,out)==restored(*old(io),owners,backups,old(installed)@,members@,candidates,fallbacks),
    out!=Ok(true) ==> final(installed)@==old(installed)@,
))]
fn restore_members<V: ReleaseRow, R: Restore<V>>(
    io: &mut R,
    owners: &V,
    backups: &V,
    installed: &mut Vec<String>,
    members: &[String],
    candidates: bool,
    fallbacks: bool,
) -> Result<bool, V::Fault> {
    let wanted = wanted_members(owners, backups, members, candidates, fallbacks);
    if wanted.is_empty() {
        return Ok(true);
    }
    let Some(data) = io.apply(wanted, installed, candidates, fallbacks)? else {
        return Ok(false);
    };
    let Some(pending) = data.get_field("rebuild").array() else {
        return Err(V::problem(REBUILD));
    };
    if !pending.is_empty() {
        return Err(V::problem(REBUILD));
    }
    *installed = R::installed(data)?;
    Ok(true)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Selection:Sized{
    type Row;
    type Rest;
    spec fn rows(&self)->Map<Seq<char>,Self::Row>;
    spec fn owners(&self)->Map<Seq<char>,Self::Row>;
    spec fn rest(&self)->Self::Rest;
    spec fn as_owner(key:Seq<char>)->Self::Row;
    fn put(&mut self,key:&str,row:&Self::Row)
        ensures final(self).rows()==old(self).rows().insert(key@,*row),
                final(self).owners()==old(self).owners(),final(self).rest()==old(self).rest();
    fn assign(&mut self,name:&str,key:&str)
        ensures final(self).owners()==old(self).owners().insert(name@,Self::as_owner(key@)),
                final(self).rows()==old(self).rows(),final(self).rest()==old(self).rest();
}
spec fn selected<V>(owners:Map<Seq<char>,V>,members:Seq<String>,value:V)->Map<Seq<char>,V>
    decreases members.len()
{
    if members.len()==0{owners}
    else{selected(owners,members.drop_last(),value).insert(members.last()@,value)}
}
}
#[cfg(not(verus_keep_ghost))]
trait Selection: Sized {
    type Row;
    fn put(&mut self, key: &str, row: &Self::Row);
    fn assign(&mut self, name: &str, key: &str);
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures
    final(plan).rows()==old(plan).rows().insert(key@,*row),
    final(plan).rest()==old(plan).rest(),
    final(plan).owners()==selected(old(plan).owners(),members@,P::as_owner(key@)),
))]
fn select_row<P: Selection>(plan: &mut P, key: &str, row: &P::Row, members: &[String]) {
    plan.put(key, row);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),
            plan.rows()==old(plan).rows().insert(key@,*row),plan.rest()==old(plan).rest(),
            plan.owners()==selected(old(plan).owners(),members@.take(i as int),P::as_owner(key@)),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        plan.assign(members[i].as_str(), key);
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix=members@.take(i+1);
            assert(prefix.last()==members@[i as int]);
            vstd::assert_seqs_equal!(prefix.drop_last(),members@.take(i as int));
            assert(plan.owners()==selected(old(plan).owners(),prefix,P::as_owner(key@)));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(members@.take(i as int),members@);}
}

use crate::staged_compiler::JsonShape;

const INITIALIZER: &str = "OmegaChecks.InitCompiler";
const INIT_FACET: &str = "OmegaChecks.InitCompiler:shared";
const INVALID_BACKENDS: &str = "invalid backend list";

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==match module.at("extra_builds"@).list(){
        None=>Err(V::diagnostic(INVALID_BACKENDS@)),
        Some(extra)=>Ok(extra.len()==0),
    },
))]
fn supported<V: ReleaseRow>(module: &V) -> Result<bool, V::Fault> {
    let Some(extra) = module.get_field("extra_builds").array() else {
        return Err(V::problem(INVALID_BACKENDS));
    };
    Ok(extra.is_empty())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==(module.at("plugin_input"@).shape()==JsonShape::Bool(true))
))]
fn plugin_input<V: ReleaseRow>(module: &V) -> bool {
    matches!(
        module.get_field("plugin_input").json_shape(),
        JsonShape::Bool(true)
    )
}

// Sort module references before adding Lake facet suffixes. Sorting the
// formatted targets instead would put A.B before A.
#[cfg(verus_keep_ghost)]
verus! {
spec fn lexical(a:Seq<char>,b:Seq<char>)->bool{
    (a.len()<=b.len() && a==b.take(a.len() as int)) ||
    exists|k:int| 0<=k<a.len() && k<b.len() && #[trigger] a.take(k)==b.take(k) && (a[k] as int)<(b[k] as int)
}
trait PluginOrder:ReleaseRow{
    spec fn ordered(names:Seq<&String>)->Seq<&String>;
    fn sort(names:&mut Vec<&String>)
        ensures final(names)@==Self::ordered(old(names)@),
            final(names)@.to_multiset()==old(names)@.to_multiset(),
            final(names).len()==old(names).len(),
            forall|i:int|0<i<final(names).len() ==>
                lexical(final(names)@[i-1]@,#[trigger] final(names)@[i]@);
}

spec fn plugins<V:PluginOrder>(modules:&V,members:Seq<String>)->(Seq<&String>,bool)
    decreases members.len()
{
    if members.len()==0{(Seq::empty(),false)}else{
        let (names,init)=plugins(modules,members.drop_last());
        let last=members.last();
        if modules.at(last@).at("plugin_input"@).shape()==JsonShape::Bool(true){
            (names.push(&last),init||last@==INITIALIZER@)
        }else{(names,init)}
    }
}
spec fn facets(names:Seq<&String>)->Seq<Seq<char>>{
    Seq::new(names.len(),|i:int| "+"@+names[i]@+":c.o.export"@)
}
spec fn targets<V:PluginOrder>(modules:&V,members:Seq<String>)->Seq<Seq<char>>{
    let (names,init)=plugins(modules,members);
    let result=facets(V::ordered(names));
    if init{result.push(INIT_FACET@)}else{result}
}
}

#[cfg(not(verus_keep_ghost))]
trait PluginOrder: ReleaseRow {
    fn sort(names: &mut Vec<&String>);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out@.map_values(|s:String|s@)==targets(modules,members@),
    V::ordered(plugins(modules,members@).0).to_multiset()==plugins(modules,members@).0.to_multiset(),
    forall|i:int| 0<i<plugins(modules,members@).0.len()==>
        lexical(V::ordered(plugins(modules,members@).0)[i-1]@,
            #[trigger] V::ordered(plugins(modules,members@).0)[i]@),
    out.len()==plugins(modules,members@).0.len()+if plugins(modules,members@).1 {1int}else{0int},
))]
fn plugin_targets<V: PluginOrder>(modules: &V, members: &[String]) -> Vec<String> {
    let mut names = Vec::new();
    let mut shared = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),(names@,shared)==plugins(modules,members@.take(i as int)),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        let name = &members[i];
        let plugin = plugin_input(modules.get_field(name.as_str()));
        shared |= shared_plugin(plugin, name.as_str() == INITIALIZER);
        if plugin {
            names.push(name);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix=members@.take(i+1);
            assert(prefix.last()==members@[i as int]);
            vstd::assert_seqs_equal!(prefix.drop_last(),members@.take(i as int));
            assert((names@,shared)==plugins(modules,prefix));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(members@.take(i as int),members@);}
    V::sort(&mut names);
    let mut args: Vec<String> = Vec::new();
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant j<=names.len(),args.len()==j,
            names@==V::ordered(plugins(modules,members@).0),
            names.len()==plugins(modules,members@).0.len(),
            shared==plugins(modules,members@).1,
            forall|k:int| 0<=k<j ==> #[trigger] args@[k]@=="+"@+names@[k]@+":c.o.export"@,
        decreases names.len()-j,
    ))]
    while j < names.len() {
        let mut arg = String::new();
        arg.push_str("+");
        arg.push_str(names[j].as_str());
        arg.push_str(":c.o.export");
        #[cfg(verus_keep_ghost)]
        proof! {assert(arg@=="+"@+names@[j as int]@+":c.o.export"@);}
        args.push(arg);
        j += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(args@.map_values(|s:String|s@),facets(names@));
    }
    if shared {
        let mut arg = String::new();
        arg.push_str(INIT_FACET);
        args.push(arg);
    }
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(args@.map_values(|s:String|s@),targets(modules,members@)); }
    args
}

#[cfg(verus_keep_ghost)]
verus! {
trait PluginBuild:Sized {
    type Status;
    type Error;
    spec fn response(self,args:Seq<Seq<char>>)->Result<(bool, Self::Status),Self::Error>;
    spec fn failed(status:Self::Status)->Self::Error;
    fn invoke(self,args:Vec<String>)->(out:Result<(bool,Self::Status),Self::Error>)
        requires args.len()>0,
        ensures out==self.response(args@.map_values(|s:String|s@));
    fn problem(status:Self::Status)->(e:Self::Error) ensures e==Self::failed(status);
}
}
#[cfg(not(verus_keep_ghost))]
trait PluginBuild: Sized {
    type Status;
    type Error;
    fn invoke(self, args: Vec<String>) -> Result<(bool, Self::Status), Self::Error>;
    fn problem(status: Self::Status) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out=={
        let args=targets(modules,members@);
        if args.len()==0{Ok(())}else{
            match worker.response(args){
                Err(e)=>Err(e),
                Ok((ok,status))=>if ok{Ok(())}else{Err(W::failed(status))},
            }
        }
    }
))]
fn build_plugins<V: PluginOrder, W: PluginBuild>(
    modules: &V,
    members: &[String],
    worker: W,
) -> Result<(), W::Error> {
    let args = plugin_targets(modules, members);
    if args.is_empty() {
        return Ok(());
    }
    let (ok, status) = worker.invoke(args)?;
    if !ok {
        return Err(W::problem(status));
    }
    Ok(())
}

use crate::module_promotion::receipt_metadata;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

const BAD_SHA: &str = "invalid sha256";
const MISSING_SIZE: &str = "missing compiler cache size";
const BAD_ADDRESS: &str = "invalid late compiler address";
const ACTIONS: &str = "actions-cache";

#[cfg(verus_keep_ghost)]
verus! {
trait Address:ReleaseRow {
    spec fn unsigned(&self,key:Seq<char>)->Option<u64>;
    spec fn addressed(self,version:Seq<char>,size:u64,sha:Seq<char>)->Self;
    fn bytes(&self,key:&str)->(n:Option<u64>) ensures n==self.unsigned(key@);
    fn update(self,version:&str,size:u64,sha:&str)->(row:Self)
        requires self.at("cache_id"@).as_name() is Some,
        ensures row==self.addressed(version@,size,sha@),
            row.unsigned("bytes"@)==Some(size),
            row.at("version"@).as_name()==Some(version),
            row.at("sha256"@).as_name()==Some(sha),
            forall|k:Seq<char>| k!="version"@ && k!="bytes"@ && k!="sha256"@ ==>
                #[trigger] row.item(k)==self.item(k);
}

spec fn admitted(size:u64,sha:Seq<u8>)->bool{
    size>0 && sha.len()==64 && forall|j:int| 0<=j<64 ==>
        (48<=(#[trigger] sha[j])<=57 || 97<=sha[j]<=102)
}
spec fn checked_address<V:Address>(row:V,data:&V)->Result<V,V::Fault>{
    match data.at("sha256"@).as_name(){
        None=>Err(V::diagnostic(BAD_SHA@)),
        Some(sha)=>match data.unsigned("bytes"@){
            None=>Err(V::diagnostic(MISSING_SIZE@)),
            Some(n)=>if admitted(n,sha.spec_bytes()){
                Ok(row.addressed(ACTIONS@,n,sha@))
            }else{Err(V::diagnostic(BAD_ADDRESS@))},
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Address: ReleaseRow {
    fn bytes(&self, key: &str) -> Option<u64>;
    fn update(self, version: &str, size: u64, sha: &str) -> Self;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires row.at("cache_id"@).as_name() is Some,
    ensures out==checked_address(row,data),
    out matches Ok(selected) ==> selected.at("version"@).as_name()==Some(ACTIONS)
        && selected.unsigned("bytes"@)==data.unsigned("bytes"@)
        && selected.at("sha256"@).as_name()==data.at("sha256"@).as_name()
        && forall|k:Seq<char>| k!="version"@ && k!="bytes"@ && k!="sha256"@ ==>
            #[trigger] selected.item(k)==row.item(k),
))]
fn apply_address<V: Address>(row: V, data: &V) -> Result<V, V::Fault> {
    let Some(sha) = data.text_field("sha256") else {
        return Err(V::problem(BAD_SHA));
    };
    let Some(n) = data.bytes("bytes") else {
        return Err(V::problem(MISSING_SIZE));
    };
    if !receipt_metadata(true, n, sha.as_bytes()) {
        return Err(V::problem(BAD_ADDRESS));
    }
    Ok(row.update(ACTIONS, n, sha))
}

struct LookupStatus<S, P> {
    status: S,
    code: Option<i32>,
    ok: bool,
    path: P,
}
#[cfg(verus_keep_ghost)]
enum Notice<E, S> {
    Sdk(E),
    Status(S),
}
type Hit<V> = Result<Option<V>, <V as ReleaseRow>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
trait Lookup<V:Address>:Sized {
    type Status;
    type Path;
    spec fn sdk_result(self,id:Seq<char>)->(Self,Hit<V>);
    spec fn launched(self,id:Seq<char>)->(Self,Result<LookupStatus<Self::Status,Self::Path>,V::Fault>);
    spec fn loaded(self,path:Self::Path)->(Self,Result<V,V::Fault>);
    spec fn logged(self,reason:Notice<V::Fault,Self::Status>)->Self;
    fn sdk(&mut self,id:&str)->(r:Hit<V>) ensures (*final(self),r)==old(self).sdk_result(id@);
    fn script(&mut self,id:&str)->(r:Result<LookupStatus<Self::Status,Self::Path>,V::Fault>)
        ensures (*final(self),r)==old(self).launched(id@);
    fn read(&mut self,path:Self::Path)->(r:Result<V,V::Fault>)
        ensures (*final(self),r)==old(self).loaded(path);
    fn warn_sdk(&mut self,error:V::Fault)
        ensures *final(self)==old(self).logged(Notice::Sdk(error));
    fn warn_script(&mut self,status:Self::Status)
        ensures *final(self)==old(self).logged(Notice::Status(status));
}

spec fn response<V:Address,L:Lookup<V>>(io:L,id:Seq<char>,bound:bool)->(L,bool,Hit<V>){
    if bound{
        let (io,result)=io.sdk_result(id);
        match result{
            Ok(data)=>(io,true,Ok(data)),
            Err(e)=>(io.logged(Notice::Sdk(e)),false,Ok(None)),
        }
    }else{
        let (io,result)=io.launched(id);
        match result{
            Err(e)=>(io,true,Err(e)),
            Ok(s)=>if s.code==Some(4){(io,true,Ok(None))}
                else if !s.ok{(io.logged(Notice::Status(s.status)),false,Ok(None))}
                else{
                    let (io,r)=io.loaded(s.path);
                    match r{
                        Err(e)=>(io,true,Err(e)),
                        Ok(data)=>(io,true,Ok(Some(data))),
                    }
                },
        }
    }
}

spec fn late<V:Address,L:Lookup<V>>(io:L,row:V,enabled:bool,bound:bool)->(L,bool,Hit<V>){
    let key=row.at("cache_id"@).as_name();
    if !enabled || key is None{(io,enabled,Ok(None))}else{
        let (io,next,result)=response::<V,L>(io,key.unwrap()@,bound);
        match result{
            Ok(Some(data))=>match checked_address(row,&data){
                Err(e)=>(io,next,Err(e)),
                Ok(hit)=>(io,next,Ok(Some(hit))),
            },
            _=>(io,next,result),
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Lookup<V: Address>: Sized {
    type Status;
    type Path;
    fn sdk(&mut self, id: &str) -> Hit<V>;
    fn script(&mut self, id: &str) -> Result<LookupStatus<Self::Status, Self::Path>, V::Fault>;
    fn read(&mut self, path: Self::Path) -> Result<V, V::Fault>;
    fn warn_sdk(&mut self,error:V::Fault);
    fn warn_script(&mut self,status:Self::Status);
}

// A lookup outage turns off subsequent probes. A miss, including the
// script's exit 4, leaves the next unit eligible for another lookup.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(enabled),out)==late::<V,L>(*old(io),row,*old(enabled),bound),
    !*old(enabled) ==> *final(io)==*old(io) && !*final(enabled) && out==Ok(None),
    out is Err ==> *final(enabled),
))]
fn late_address<V: Address, L: Lookup<V>>(
    row: V,
    enabled: &mut bool,
    bound: bool,
    io: &mut L,
) -> Hit<V> {
    if !*enabled {
        return Ok(None);
    }
    let Some(id) = row.text_field("cache_id") else {
        return Ok(None);
    };
    let data = if bound {
        match io.sdk(id) {
            Ok(Some(data)) => data,
            Ok(None) => return Ok(None),
            Err(e) => {
                *enabled = false;
                io.warn_sdk(e);
                return Ok(None);
            }
        }
    } else {
        let s = io.script(id)?;
        if s.code == Some(4) {
            return Ok(None);
        }
        if !s.ok {
            *enabled = false;
            io.warn_script(s.status);
            return Ok(None);
        }
        io.read(s.path)?
    };
    Ok(Some(apply_address(row, &data)?))
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{checked as receipts, pending_unit, restore_inputs};
    use crate::module_promotion::runtime::{
        ArchivePlan, MemberRequest, Scratch, apply_restore, checked_compiler_plan, field,
        plugin_paths, save_unit, share_snapshot, verify_checkout,
    };
    use crate::shard_plan::valid_name;
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        env,
        ffi::OsString,
        fs,
        path::PathBuf,
        process::{Command, ExitCode, Stdio},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // verus-boundary 5a4754a72527b1b7d9e671c90e728a21310cd7f569ecf787cf836df7fb4ddeca Decode the original ordered string array with serde_json, propagating its type errors.
    fn names(value: &Value) -> Result<Vec<String>> {
        Ok(serde_json::from_value(value.clone())?)
    }

    impl PluginOrder for Value {
        // verus-boundary 62b6fdaafd04fefd9df647026c6e2d447ada6647ab9cba47cafa6d208d879790 Use Rust's native ascending String order on borrowed names, preserving multiplicity.
        fn sort(names: &mut Vec<&String>) {
            names.sort_unstable();
        }
    }

    struct PluginCommand<F>(F);

    impl<F: FnOnce(&mut Command) -> std::io::Result<std::process::ExitStatus>> PluginBuild
        for PluginCommand<F>
    {
        type Status = std::process::ExitStatus;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 0b10b77ad81e69c0724e03e5ad4fb79704e1b22ef18da4c570a237767326396a Run one lake build with the ordered targets, forward stdout to stderr and observe the native command result.
        fn invoke(self, targets: Vec<String>) -> Result<(bool, Self::Status)> {
            let status = (self.0)(
                Command::new("lake")
                    .arg("build")
                    .args(targets)
                    .stdout(Stdio::from(std::io::stderr())),
            )?;
            Ok((status.success(), status))
        }
        // verus-boundary 000d1cd4755397490d9bf540f9bda4e7fce45e40757d1a1733b075f1eca28c0b Format the unsuccessful native child status in the original Lake diagnostic.
        fn problem(status: Self::Status) -> Self::Error {
            format!("assigned plugin build failed: {status}").into()
        }
    }

    #[test]
    fn assignment_fields_keep_order_and_require_an_array_of_backends() {
        assert_eq!(
            names(&json!(["B", "A", "B", ""])).unwrap(),
            ["B", "A", "B", ""]
        );
        assert!(names(&json!([])).unwrap().is_empty());
        for bad in [json!("A"), json!({"A":1}), json!(null), json!(["A", 1])] {
            assert!(names(&bad).is_err(), "{bad}");
        }
        for module in [
            json!({}),
            json!({"extra_builds":null}),
            json!({"extra_builds":{}}),
            json!({"extra_builds":"C"}),
        ] {
            assert_eq!(
                supported(&module).unwrap_err().to_string(),
                "invalid backend list"
            );
        }
        assert!(supported(&json!({"extra_builds":[]})).unwrap());
        for item in [json!("native"), json!(null), json!(false)] {
            assert!(!supported(&json!({"extra_builds":[item]})).unwrap());
        }
    }

    #[cfg(all(test, unix))]
    #[test]
    fn plugin_build_skips_empty_sets_and_forwards_one_ordered_command() {
        use std::os::unix::process::ExitStatusExt;
        use std::process::ExitStatus;
        let init = "OmegaChecks.InitCompiler";
        let modules = json!({
            "A":{"plugin_input":true},"A.B":{"plugin_input":true},
            "Text":{"plugin_input":"true"},"Number":{"plugin_input":1},
            "Other":{"plugin_input":false},(init):{"plugin_input":true}
        });
        for group in [vec![], vec!["Other", "Text", "Number", "Absent"]] {
            let names: Vec<_> = group.into_iter().map(str::to_owned).collect();
            build_plugins(
                &modules,
                &names,
                PluginCommand(|_: &mut Command| -> std::io::Result<ExitStatus> {
                    panic!("unexpected plugin invocation")
                }),
            )
            .unwrap();
        }
        let names = [init, "A.B", "Other", "Number", "A", init, "Text", "A"].map(str::to_owned);
        for code in [Some(0), Some(17), None] {
            let mut calls = 0;
            let result = build_plugins(
                &modules,
                &names,
                PluginCommand(|cmd: &mut Command| {
                    calls += 1;
                    assert_eq!(cmd.get_program(), "lake");
                    assert_eq!(
                        cmd.get_args().collect::<Vec<_>>(),
                        [
                            "build",
                            "+A:c.o.export",
                            "+A:c.o.export",
                            "+A.B:c.o.export",
                            "+OmegaChecks.InitCompiler:c.o.export",
                            "+OmegaChecks.InitCompiler:c.o.export",
                            "OmegaChecks.InitCompiler:shared"
                        ]
                    );
                    assert!(cmd.get_current_dir().is_none());
                    match code {
                        Some(n) => Ok(ExitStatus::from_raw(n << 8)),
                        None => Err(std::io::Error::other("could not start Lake")),
                    }
                }),
            );
            assert_eq!(calls, 1);
            match code {
                Some(0) => result.unwrap(),
                Some(_) => assert_eq!(
                    result.unwrap_err().to_string(),
                    "assigned plugin build failed: exit status: 17"
                ),
                None => assert_eq!(result.unwrap_err().to_string(), "could not start Lake"),
            }
        }
    }

    fn trace_identities(modules: &Value, scope: &[String]) -> Result<BTreeMap<PathBuf, Value>> {
        let mut traces = BTreeMap::new();
        for name in scope {
            let root = field(&modules[name], "build")?;
            let shared = names(&modules[name]["shared_builds"])?;
            let stem = name.replace('.', "/") + ".trace";
            let mut paths: Vec<_> = std::iter::once(root)
                .chain(shared.iter().map(String::as_str))
                .map(|dir| PathBuf::from(dir).join("lib/lean").join(&stem))
                .collect();
            if modules[name]["plugin_input"] == true {
                paths.extend(
                    plugin_paths(name, root, false)
                        .into_iter()
                        .filter(|p| p.ends_with(".trace"))
                        .map(PathBuf::from),
                );
            }
            for relative in paths {
                let path = PathBuf::from(".lake/build").join(relative);
                let data: Value = serde_json::from_reader(fs::File::open(&path)?)?;
                traces.insert(
                    path,
                    json!([
                        data.get("depHash").ok_or("missing dependency hash")?,
                        data.get("outputs").ok_or("missing trace outputs")?
                    ]),
                );
            }
        }
        Ok(traces)
    }

    #[cfg(test)]
    #[test]
    fn plugin_facets_follow_module_order_and_append_initializer_once() {
        let init = "OmegaChecks.InitCompiler";
        let mut modules = json!({"A":{"plugin_input":true},"A.B":{"plugin_input":true},(init):{"plugin_input":false}});
        let names = ["A.B", init, "A"].map(str::to_owned);
        assert_eq!(
            plugin_targets(&modules, &names),
            ["+A:c.o.export", "+A.B:c.o.export"]
        );
        modules[init]["plugin_input"] = json!(true);
        assert_eq!(
            plugin_targets(&modules, &names),
            [
                "+A:c.o.export",
                "+A.B:c.o.export",
                "+OmegaChecks.InitCompiler:c.o.export",
                "OmegaChecks.InitCompiler:shared"
            ]
        );
    }

    #[cfg(all(test, unix))]
    #[test]
    fn assigned_roots_keep_the_lake_scope_and_stop_on_failure() {
        use std::os::unix::process::ExitStatusExt;
        use std::process::ExitStatus;
        let roots: Vec<_> = (0..513).map(|i| format!("Lib.M{i}")).collect();
        let mut modules = json!({});
        for root in &roots {
            modules[root] = json!({"package":"sample"});
        }
        let mut observed = Vec::new();
        build_roots(&modules, &roots, |cmd| {
            let mut args = cmd.get_args();
            if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
                assert_eq!(cmd.get_program(), "lake");
                assert_eq!(args.next().unwrap(), "build");
                assert!(cmd.get_current_dir().is_none());
            } else {
                assert_eq!(cmd.get_program(), "bash");
                assert_eq!(
                    args.by_ref().take(5).collect::<Vec<_>>(),
                    [
                        "tools/scripts/worktree/lean-cache-run.sh",
                        "lake",
                        "-d",
                        "tools/lean-inspector-reg",
                        "build"
                    ]
                );
            }
            observed.push(
                args.map(|s| s.to_str().unwrap().to_owned())
                    .collect::<Vec<_>>(),
            );
            Ok(ExitStatus::from_raw(0))
        })
        .unwrap();
        assert_eq!(observed.iter().map(Vec::len).collect::<Vec<_>>(), [512, 1]);
        assert_eq!(
            observed.concat(),
            roots
                .iter()
                .map(|s| format!("@sample/+{s}:olean"))
                .collect::<Vec<_>>()
        );
        assert!(build_roots(&modules, &[], |_| panic!("empty build")).is_err());
        let mut calls = 0;
        let error = build_roots(&modules, &roots, |_| {
            calls += 1;
            Ok(ExitStatus::from_raw(17 << 8))
        })
        .unwrap_err();
        assert_eq!(calls, 1);
        assert!(
            error
                .to_string()
                .contains("assigned Lake build failed: exit status: 17")
        );
        assert!(fits_lake_batch(1, 49151, 1));
        assert!(!fits_lake_batch(1, 49151, 2));

        // Account for the argument separator, UTF-8 bytes and an oversized
        // singleton just as in the original loop. No target is truncated.
        let overhead = "@sample/+:olean".len() + 1;
        let first = "界".repeat(8_000);
        let next = "a".repeat(49_152 - first.len() - 2 * overhead);
        let huge = "x".repeat(49_152);
        for name in [&first, &next, &huge] {
            modules[name] = json!({"package":"sample"});
        }
        let mut sizes = Vec::new();
        build_roots(&modules, &[first, next, huge, roots[0].clone()], |cmd| {
            sizes.push(
                cmd.get_args()
                    .filter_map(|s| s.to_str().filter(|arg| arg.starts_with('@')))
                    .map(|s| s.len() + 1)
                    .sum::<usize>(),
            );
            Ok(ExitStatus::from_raw(0))
        })
        .unwrap();
        assert_eq!(
            sizes,
            [49_152, 49_152 + overhead, roots[0].len() + overhead]
        );
    }

    struct Builder<'a, F> {
        modules: &'a Value,
        run: F,
    }

    impl<F: FnMut(&mut Command) -> std::io::Result<std::process::ExitStatus>> Lake for Builder<'_, F> {
        type Error = Box<dyn std::error::Error>;

        // verus-boundary 5091bd5c1f7429acf09b5c594ec0c7bd6f51d2c699de3a5a8d0744821a67093e Read the package field from the original plan and format one owned @package/+module:olean argument. A Rust String fits below usize::MAX bytes.
        fn target(&self, name: &String) -> Result<String> {
            let package = field(&self.modules[name], "package")?;
            Ok(format!("@{package}/+{name}:olean"))
        }

        // verus-boundary 0c451b3de79175a254c1a04e5ef09f2630b9b133699ee87c32d4671d50fc78d1 Convert the empty-root diagnostic into the command error type.
        fn empty(&self) -> Self::Error {
            "empty compiler roots".into()
        }

        // verus-boundary 09ff0a27a9546223361144822b4c25c7dd0c8075f5f396e2cb9ceee558cf7853 Invoke the verified Lake launcher with the supplied batch and forward process I/O errors or its unsuccessful status.
        fn build(&mut self, targets: &[String]) -> Result<()> {
            let (program, args) = lake_launcher(option_env!("LEAN_CACHE_REPOSITORY").is_some());
            let mut command = Command::new(program);
            if let Some(args) = args {
                command.args(args);
            }
            let status = (self.run)(
                command
                    .arg("build")
                    .args(targets)
                    .stdout(Stdio::from(std::io::stderr())),
            )?;
            if !status.success() {
                return Err(format!("assigned Lake build failed: {status}").into());
            }
            Ok(())
        }
    }

    // verus-boundary de4a57c261bbed62d371dd2e2e882f7638facbfd0fadab9b86adb997864123eb Bind the module JSON and process callback to the verified build_roots loop.
    fn build_roots(
        modules: &Value,
        roots: &[String],
        run: impl FnMut(&mut Command) -> std::io::Result<std::process::ExitStatus>,
    ) -> Result<()> {
        super::build_roots(&mut Builder { modules, run }, roots)
    }

    impl Address for Value {
        // verus-boundary 6d00bf8d5aff268e91a80f713862cff4b10970b37f773de131e6e59a571f6fcb Observe the unsigned JSON value without substituting zero for a missing key.
        fn bytes(&self, key: &str) -> Option<u64> {
            self[key].as_u64()
        }
        // verus-boundary d92359d4130e94659da170187d6225ffbeb7baa984771ae46cb0762853249102 Write the three verified address fields into the native object with a string cache_id, preserving its other fields.
        fn update(mut self, version: &str, size: u64, sha: &str) -> Self {
            self["version"] = json!(version);
            self["bytes"] = json!(size);
            self["sha256"] = json!(sha);
            self
        }
    }

    struct CacheLookup<'a, S, R, F, W> {
        root: &'a std::path::Path,
        sdk: S,
        run: R,
        read: F,
        warn: W,
    }

    impl<S, R, F, W> Lookup<Value> for CacheLookup<'_, S, R, F, W>
    where
        S: FnMut(&str) -> Result<Option<Value>>,
        R: FnMut(&mut Command) -> std::io::Result<std::process::ExitStatus>,
        F: FnMut(&std::path::Path) -> std::io::Result<Vec<u8>>,
        W: FnMut(String),
    {
        type Path = PathBuf;
        type Status = std::process::ExitStatus;
        // verus-boundary b856f1e30a6564f24bbd6c1f000ecee4602b3e8b5f36b9fd2144d1335af80269 Delegate a single unit lookup to the bound checkpoint SDK.
        fn sdk(&mut self, id: &str) -> Result<Option<Value>> {
            (self.sdk)(id)
        }
        // verus-boundary c4cea90801ba65b6537613b144ec64d0ffa9f44ed186635926f27702989e80ea Pass the original lookup arguments and destination to the command boundary and observe its native exit status.
        fn script(&mut self, id: &str) -> Result<LookupStatus<Self::Status, PathBuf>> {
            let path = self.root.join(id);
            let status = (self.run)(
                Command::new("node")
                    .args([
                        ".github/actions/lean-cache-shards/run.mjs",
                        "compiler-cache-lookup",
                        "unit",
                        id,
                    ])
                    .arg(&path)
                    .stdout(Stdio::null()),
            )?;
            Ok(LookupStatus {
                code: status.code(),
                ok: status.success(),
                status,
                path,
            })
        }
        // verus-boundary 2545f5b04970b8f0085de01635cf69ff165f768efe8578a756f6c7a2dc03d3f2 Read and deserialize the script output from the requested path with serde_json.
        fn read(&mut self, path: PathBuf) -> Result<Value> {
            Ok(serde_json::from_slice(&(self.read)(&path)?)?)
        }
        // verus-boundary 35bd35ecaf299f4bd7ad5f91bf1343ed9f5a6dcac6b8958ef2d785c8f0cedf4b Format the SDK error for the worker diagnostic stream.
        fn warn_sdk(&mut self, error: Box<dyn std::error::Error>) {
            (self.warn)(format!("Compiler cache lookup unavailable: {error}"));
        }
        // verus-boundary 08770ed70f062add4efe286095d8b337bcb74f024b8db6ef279165aea0a05310 Format the unsuccessful child status for the worker diagnostic stream.
        fn warn_script(&mut self, status: Self::Status) {
            (self.warn)(format!("Compiler cache lookup unavailable: {status}"));
        }
    }

    #[test]
    fn late_lookup_respects_the_sdk_switch_and_preserves_the_row() {
        let row = json!({"key":"unchanged","cache_id":"id","version":"old","bytes":1,"sha256":"old","other":{"keep":true}});
        let sha = "bc".repeat(32);
        let mut calls = 0;
        let mut log = Vec::new();
        let mut enabled = false;
        let mut io = CacheLookup {
            root: std::path::Path::new("unused"),
            sdk: |id: &str| -> Result<Option<Value>> {
                calls += 1;
                assert_eq!(id, "id");
                match calls {
                    1 => Ok(None),
                    2 => Ok(Some(json!({"sha256":sha,"bytes":u64::MAX,"key":"ignored"}))),
                    3 => Err("unavailable".into()),
                    _ => panic!("disabled SDK was called"),
                }
            },
            run: |_: &mut Command| -> std::io::Result<std::process::ExitStatus> {
                panic!("unexpected script")
            },
            read: |_: &std::path::Path| -> std::io::Result<Vec<u8>> { panic!("unexpected read") },
            warn: |s| log.push(s),
        };
        assert!(
            late_address(row.clone(), &mut enabled, true, &mut io)
                .unwrap()
                .is_none()
        );
        enabled = true;
        for missing in [json!({}), json!({"cache_id":null}), json!({"cache_id":31})] {
            assert!(
                late_address(missing, &mut enabled, true, &mut io)
                    .unwrap()
                    .is_none()
            );
            assert!(enabled);
        }
        assert!(
            late_address(row.clone(), &mut enabled, true, &mut io)
                .unwrap()
                .is_none()
        );
        assert!(enabled);
        let hit = late_address(row.clone(), &mut enabled, true, &mut io)
            .unwrap()
            .unwrap();
        assert_eq!(
            hit,
            json!({"key":"unchanged","cache_id":"id","version":"actions-cache","bytes":u64::MAX,"sha256":sha,"other":{"keep":true}})
        );
        assert!(enabled);
        assert!(
            late_address(row.clone(), &mut enabled, true, &mut io)
                .unwrap()
                .is_none()
        );
        assert!(!enabled);
        assert!(
            late_address(row, &mut enabled, true, &mut io)
                .unwrap()
                .is_none()
        );
        assert_eq!(calls, 3);
        assert_eq!(log, ["Compiler cache lookup unavailable: unavailable"]);
    }

    #[test]
    fn late_lookup_rejects_invalid_metadata_in_wire_order() {
        let sha = "f".repeat(64);
        for (data, expected) in [
            (json!({}), "invalid sha256"),
            (json!({"sha256":false,"bytes":0}), "invalid sha256"),
            (json!({"sha256":"bad"}), "missing compiler cache size"),
            (
                json!({"sha256":sha,"bytes":-1}),
                "missing compiler cache size",
            ),
            (
                json!({"sha256":sha,"bytes":"100"}),
                "missing compiler cache size",
            ),
            (
                json!({"sha256":sha,"bytes":0}),
                "invalid late compiler address",
            ),
            (
                json!({"sha256":"A".repeat(64),"bytes":1}),
                "invalid late compiler address",
            ),
            (
                json!({"sha256":"c".repeat(63),"bytes":1}),
                "invalid late compiler address",
            ),
            (
                json!({"sha256":"c".repeat(65),"bytes":1}),
                "invalid late compiler address",
            ),
        ] {
            assert_eq!(
                apply_address(json!({"cache_id":"id"}), &data)
                    .unwrap_err()
                    .to_string(),
                expected
            );
        }
    }

    #[cfg(all(test, unix))]
    #[test]
    fn late_script_distinguishes_misses_outages_and_read_errors() {
        use std::{os::unix::process::ExitStatusExt, process::ExitStatus};
        let sha = "a".repeat(64);
        let row = json!({"cache_id":"id"});
        for (code, file, err, disabled) in [
            (Some(4), None, None, false),
            (Some(12), None, None, true),
            (None, None, Some("launch failed"), false),
            (Some(0), None, Some("read failed"), false),
            (Some(0), Some("!".to_owned()), Some("expected value"), false),
            (
                Some(0),
                Some("{}".to_owned()),
                Some("invalid sha256"),
                false,
            ),
            (
                Some(0),
                Some(json!({"sha256":sha,"bytes":1}).to_string()),
                None,
                false,
            ),
        ] {
            let mut enabled = true;
            let mut log = Vec::new();
            let mut commands = 0;
            let mut reads = 0;
            let mut io = CacheLookup {
                root: std::path::Path::new("lookup"),
                sdk: |_: &str| -> Result<Option<Value>> { panic!("unexpected SDK") },
                run: |cmd: &mut Command| {
                    commands += 1;
                    assert_eq!(cmd.get_program(), "node");
                    assert_eq!(
                        cmd.get_args().collect::<Vec<_>>(),
                        [
                            ".github/actions/lean-cache-shards/run.mjs",
                            "compiler-cache-lookup",
                            "unit",
                            "id",
                            "lookup/id"
                        ]
                    );
                    match code {
                        Some(n) => Ok(ExitStatus::from_raw(n << 8)),
                        None => Err(std::io::Error::other("launch failed")),
                    }
                },
                read: |path: &std::path::Path| {
                    reads += 1;
                    assert_eq!(path, std::path::Path::new("lookup/id"));
                    file.as_ref()
                        .map(|s| s.as_bytes().to_vec())
                        .ok_or_else(|| std::io::Error::other("read failed"))
                },
                warn: |s| log.push(s),
            };
            let result = late_address(row.clone(), &mut enabled, false, &mut io);
            assert_eq!(enabled, !disabled);
            match err {
                Some(prefix) => assert!(result.unwrap_err().to_string().starts_with(prefix)),
                None if code == Some(0) => assert_eq!(
                    result.unwrap(),
                    Some(json!({"cache_id":"id","version":"actions-cache","sha256":sha,"bytes":1}))
                ),
                None => assert!(result.unwrap().is_none()),
            }
            if disabled {
                assert!(
                    late_address(row.clone(), &mut enabled, false, &mut io)
                        .unwrap()
                        .is_none()
                );
                assert_eq!(log, ["Compiler cache lookup unavailable: exit status: 12"]);
            } else {
                assert!(log.is_empty())
            }
            assert_eq!(commands, 1);
            assert_eq!(reads, usize::from(code == Some(0)));
        }
    }

    impl Selection for ArchivePlan {
        type Row = Value;
        // verus-boundary 2ffd239e5a1897ec3d38025e9e8dd1e999fe6423496f03e8fbab703d7fd7bfce Replace one JSON row by key in the archive object, retaining the other native fields.
        fn put(&mut self, key: &str, row: &Value) {
            self.rows[key] = row.clone();
        }
        // verus-boundary ab3036aa241569bc4c12da0bdda66000684655206dfd42d4a61ae86326b4b946 Write the selected owner string into the native JSON object for this member.
        fn assign(&mut self, name: &str, key: &str) {
            self.owners[name] = json!(key);
        }
    }
    #[test]
    fn selecting_a_unit_replaces_only_its_row_and_listed_owners() {
        let mut plan = archive();
        plan.rows = json!({"unit":{"was":true},"other":{"keep":1}});
        let backup = plan.fallbacks.clone();
        let next = json!({"version":"actions-cache","sha256":"abc"});
        select_row(
            &mut plan,
            "unit",
            &next,
            &["A", "D", "A"].map(str::to_owned),
        );
        assert_eq!(plan.rows, json!({"unit":next,"other":{"keep":1}}));
        assert_eq!(plan.owners, json!({"B":null,"D":"unit","A":"unit"}));
        assert_eq!(plan.fallbacks, backup);
        let owners = plan.owners.clone();
        select_row(&mut plan, "empty", &Value::Null, &[]);
        assert_eq!(plan.owners, owners);
        assert!(plan.rows.get("empty").is_some());
        assert_eq!(plan.source, "source");
        assert_eq!(plan.dag, json!({}));
    }

    struct Installer<'a, F> {
        plan: &'a ArchivePlan,
        modules: &'a Value,
        restore: F,
    }
    impl<F: FnMut(&ArchivePlan, &Value, MemberRequest) -> Result<Option<Value>>> Restore<Value>
        for Installer<'_, F>
    {
        // verus-boundary 13e7c76434cdc70147520f5e929695a2075b6a11185911f44008dae879e6aa98 Pass the selected names, current installation and flags to the archive restore callback using the original plan and module table.
        fn apply(
            &mut self,
            members: Vec<String>,
            installed: &[String],
            candidates: bool,
            fallbacks: bool,
        ) -> Result<Option<Value>> {
            (self.restore)(
                self.plan,
                self.modules,
                MemberRequest {
                    members,
                    installed: installed.to_vec(),
                    candidates,
                    fallbacks,
                },
            )
        }
        // verus-boundary 848776fc143c51400b9e51746ccdb74322e90925436afd7cfc8e74948ddb29c0 Decode the installed string array through serde_json only after the empty rebuild check.
        fn installed(mut data: Value) -> Result<Vec<String>> {
            Ok(serde_json::from_value(data["installed"].take())?)
        }
    }
    // verus-boundary f7848f8c5212b289ba41b7181e6ad7fc357897c9c21d4203b1c43fe4622b0eb8 Bind the selected archive maps, module data and apply_restore to the verified restore_members path.
    pub(crate) fn install(
        plan: &ArchivePlan,
        modules: &Value,
        installed: &mut Vec<String>,
        members: &[String],
        candidates: bool,
        fallbacks: bool,
    ) -> Result<bool> {
        restore_members(
            &mut Installer {
                plan,
                modules,
                restore: apply_restore,
            },
            &plan.owners,
            &plan.fallbacks,
            installed,
            members,
            candidates,
            fallbacks,
        )
    }

    #[cfg(test)]
    fn archive() -> ArchivePlan {
        ArchivePlan {
            source: "source".into(),
            dag: json!({}),
            owners: json!({"B":null,"D":"old"}),
            fallbacks: json!({"A":"fallback","D":false}),
            rows: json!({}),
        }
    }

    #[cfg(test)]
    #[test]
    fn restore_preserves_order_and_selects_the_requested_map() -> Result<()> {
        let plan = archive();
        let modules = json!({"input":true});
        for (candidates, fallbacks, expected) in [
            (false, false, vec!["B", "A", "B", "C", "D"]),
            (true, false, vec!["B", "B", "D"]),
            (true, true, vec!["A", "D"]),
        ] {
            let mut calls = 0;
            let mut io = Installer {
                plan: &plan,
                modules: &modules,
                restore: |p: &ArchivePlan, m: &Value, req: MemberRequest| -> Result<Option<Value>> {
                    calls += 1;
                    assert!(std::ptr::eq(p, &plan) && std::ptr::eq(m, &modules));
                    assert_eq!(req.members, expected);
                    assert_eq!(req.installed, ["old"]);
                    assert_eq!((req.candidates, req.fallbacks), (candidates, fallbacks));
                    Ok(Some(json!({"rebuild":[],"installed":["B","old","A"]})))
                },
            };
            let mut installed = vec!["old".to_owned()];
            let members = ["B", "A", "B", "C", "D"].map(str::to_owned);
            assert!(restore_members(
                &mut io,
                &plan.owners,
                &plan.fallbacks,
                &mut installed,
                &members,
                candidates,
                fallbacks
            )?);
            assert_eq!(calls, 1);
            assert_eq!(installed, ["B", "old", "A"]);
        }
        for (keys, optional) in [(vec![], false), (vec!["C".into()], true)] {
            let mut installed = vec!["old".into()];
            let mut io = Installer {
                plan: &plan,
                modules: &modules,
                restore: |_: &ArchivePlan, _: &Value, _: MemberRequest| -> Result<Option<Value>> {
                    panic!("empty restore")
                },
            };
            assert!(restore_members(
                &mut io,
                &plan.owners,
                &plan.fallbacks,
                &mut installed,
                &keys,
                optional,
                true
            )?);
            assert_eq!(installed, ["old"]);
        }
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn restore_rejects_rebuilds_without_changing_the_installed_set() {
        let mut plan = archive();
        // Forward duplicate names to the real archive admission check. It must
        // reject them before looking up a path or touching the file system.
        plan.rows = json!({"old": {}});
        let modules = json!({"D": {}, "prior": {}});
        let mut installed = vec!["prior".into()];
        let duplicate = ["D".to_owned(), "D".to_owned()];
        let err = install(&plan, &modules, &mut installed, &duplicate, true, false).unwrap_err();
        assert_eq!(err.to_string(), "invalid requested compiler member");
        assert_eq!(installed, ["prior"]);
        for (response, expected) in [
            (
                Err("checkpoint read failed".into()),
                "checkpoint read failed",
            ),
            (Ok(None), "miss"),
            (Ok(Some(json!({"installed":["bad"]}))), REBUILD),
            (Ok(Some(json!({"rebuild":null,"installed":null}))), REBUILD),
            (
                Ok(Some(json!({"rebuild":["A"],"installed":["bad"]}))),
                REBUILD,
            ),
            (
                Ok(Some(json!({"rebuild":[],"installed":[1]}))),
                "invalid type: integer",
            ),
        ] {
            let mut result: Option<Result<Option<Value>>> = Some(response);
            let mut io = Installer {
                plan: &plan,
                modules: &Value::Null,
                restore: |_: &ArchivePlan, _: &Value, _: MemberRequest| {
                    result.take().expect("one read")
                },
            };
            let mut installed = vec!["old".into()];
            let out = restore_members(
                &mut io,
                &plan.owners,
                &plan.fallbacks,
                &mut installed,
                &["A".into()],
                false,
                false,
            );
            if expected == "miss" {
                assert!(!out.unwrap());
            } else {
                let err = out.unwrap_err().to_string();
                assert!(err.starts_with(expected), "{err}");
            }
            assert_eq!(installed, ["old"]);
            assert!(result.is_none());
        }
    }

    fn execute(args: &[OsString]) -> Result<ExitCode> {
        let [path, order, received, destination] = args else {
            return Err("usage: run-compiler-units PLAN ASSIGNMENT RECEIPTS OUTPUT".into());
        };
        let (source, plan) = checked_compiler_plan(path)?;
        let order = serde_json::from_slice(&fs::read(order)?)?;
        let mut rows = receipts(&plan, &serde_json::from_slice(&fs::read(received)?)?)?;
        let inputs = restore_inputs(&plan, &order, rows.clone())?;
        let dag = &plan["compiler_dag"];
        let modules = crate::compiler_workers::runtime::checked_modules(dag)?;
        let steps = inputs["steps"]
            .as_array()
            .ok_or("missing compiler assignment")?;
        if steps.is_empty() {
            return Err("empty compiler assignment".into());
        }
        // Reserve exit 5 for whole assignments that still need the workspace's original worker.
        // A failure after the first write must never cause a second worker to run.
        let mut special = false;
        for step in steps {
            let key = field(step, "unit")?;
            if rows.get(key).is_some() {
                continue;
            }
            let unit = &dag["units"][key];
            let members = names(&unit["members"])?;
            let roots = names(&unit["roots"])?;
            if roots.is_empty() || !roots.iter().all(|root| members.contains(root)) {
                return Err("invalid compiler roots".into());
            }
            for name in members.into_iter().chain(names(&step["restore"])?) {
                if !valid_name(&name) {
                    return Err("invalid compiler module".into());
                }
                special |= !supported(&modules[&name])?;
            }
        }
        if !ordinary_assignment(dag["coherent"] == true, !plan["legacy"].is_null(), special) {
            return Ok(ExitCode::from(5));
        }
        crate::module_publication::runtime::check_compiler_worker()?;
        let dest = std::path::absolute(destination)?;
        if dest.try_exists()? {
            return Err("assignment output already exists".into());
        }
        let scratch = Scratch::named(
            dest.parent().ok_or("missing output parent")?,
            "lean-compiler-units",
        )?;
        let mut lookup_io = CacheLookup {
            root: &scratch.0,
            sdk: crate::module_promotion::checkpoint_sdk::runtime::lookup,
            run: Command::status,
            read: |path: &std::path::Path| fs::read(path),
            warn: |message: String| eprintln!("{message}"),
        };
        let mut lookup = env::var("LEAN_COMPILER_UNIT_LOOKUP").as_deref() == Ok("1");
        let mut installed = Vec::new();
        let mut pinned = BTreeMap::new();
        let mut completed = json!({});
        let mut selected = ArchivePlan {
            source: source.clone(),
            dag: dag.clone(),
            owners: inputs["owners"].clone(),
            fallbacks: inputs["fallbacks"].clone(),
            rows: inputs["rows"].clone(),
        };
        for step in steps {
            let key = field(step, "unit")?;
            if let Some(done) = rows.get(key) {
                completed[key] = done.clone();
                continue;
            }
            let unit = &dag["units"][key];
            let members = names(&unit["members"])?;
            let scope = names(&step["restore"])?;
            if !install(&selected, &modules, &mut installed, &scope, false, false)? {
                return Err("required compiler checkpoint is missing".into());
            }
            let before = trace_identities(&modules, &scope)?;
            for (path, identity) in &before {
                if pinned
                    .entry(path.clone())
                    .or_insert_with(|| identity.clone())
                    != identity
                {
                    return Err("compiler prerequisite changed between assignments".into());
                }
            }
            let check = || -> Result<()> {
                if before != trace_identities(&modules, &scope)? {
                    return Err("Lake changed a pinned compiler prerequisite".into());
                }
                Ok(())
            };
            let row = pending_unit(&plan, &rows, key)?;
            if members.iter().all(|name| !installed.contains(name)) {
                if let Some(hit) = late_address(
                    row.clone(),
                    &mut lookup,
                    option_env!("LEAN_CACHE_REPOSITORY").is_some(),
                    &mut lookup_io,
                )? {
                    let old = selected.owners.clone();
                    select_row(&mut selected, key, &hit, &members);
                    if install(&selected, &modules, &mut installed, &members, false, false)? {
                        check()?;
                        pinned.extend(trace_identities(&modules, &members)?);
                        rows[key] = hit.clone();
                        completed[key] = hit;
                        continue;
                    }
                    selected.owners = old;
                }
            }
            install(&selected, &modules, &mut installed, &members, true, false)?;
            install(&selected, &modules, &mut installed, &members, true, true)?;
            check()?;
            build_roots(&modules, &names(&unit["roots"])?, Command::status)?;
            build_plugins(&modules, &members, PluginCommand(Command::status))?;
            check()?;
            let saved = save_unit(
                &source,
                &plan,
                &modules,
                row,
                key,
                None,
                |root, files, manifest| {
                    share_snapshot(root, files, &modules, manifest)?;
                    check()?;
                    pinned.extend(trace_identities(&modules, &members)?);
                    Ok(())
                },
            )?;
            select_row(&mut selected, key, &saved, &members);
            for name in members {
                if !installed.contains(&name) {
                    installed.push(name);
                }
            }
            rows[key] = saved.clone();
            completed[key] = saved;
        }
        let output = scratch.0.join("result.json");
        fs::write(&output, serde_json::to_vec(&completed)?)?;
        verify_checkout(&source)?;
        fs::hard_link(output, dest)?;
        Ok(ExitCode::SUCCESS)
    }

    pub fn assignment_command(args: &[OsString]) -> ExitCode {
        match execute(args) {
            Ok(status) => status,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }
}
