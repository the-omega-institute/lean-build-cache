#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (coherent && !legacy && !special)
))]
fn ordinary_assignment(coherent: bool, legacy: bool, special: bool) -> bool {
    coherent && !legacy && !special
}

#[derive(Clone, Copy)]
enum AssignmentMode {
    Direct,
    Legacy { lookup: bool },
}

#[cfg_attr(verus_keep_ghost,verus_spec(use_legacy => ensures
    use_legacy == (mode is Legacy)
))]
fn legacy_mode(mode: AssignmentMode) -> bool {
    matches!(mode, AssignmentMode::Legacy { .. })
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == if code == 0 {Ok(true)} else if code == 5 {Ok(false)} else {Err(code)}
))]
fn handoff_complete(code: u8) -> Result<bool, u8> {
    match code {
        0 => Ok(true),
        5 => Ok(false),
        other => Err(other),
    }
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

const NO_DEP: &str = "missing dependency hash";
const NO_OUTPUT: &str = "missing trace outputs";

#[cfg(verus_keep_ghost)]
verus! {
trait Traces<V:ReleaseRow>:Sized {
    type Path;
    spec fn build(module:&V)->Result<&str,V::Fault>;
    spec fn roots(value:&V)->Result<Vec<String>,V::Fault>;
    spec fn regular(dir:Seq<char>,stem:Seq<char>)->Self::Path;
    spec fn filename(name:Seq<char>)->Seq<char>;
    spec fn outputs(name:Seq<char>,root:Seq<char>,portable:bool)->Seq<String>;
    spec fn from_string(name:Seq<char>)->Self::Path;
    spec fn read_at(self,path:Self::Path)->(Self,Result<V,V::Fault>);
    spec fn put(self,path:Self::Path,hash:V,outputs:V)->Self;
    spec fn contents(&self)->Map<Self::Path,(V,V)>;

    fn root(module:&V)->(r:Result<&str,V::Fault>) ensures r==Self::build(module);
    fn shared(value:&V)->(r:Result<Vec<String>,V::Fault>) ensures r==Self::roots(value);
    fn stem(name:&str)->(r:String) ensures r@==Self::filename(name@);
    fn lean(dir:&str,stem:&str)->(r:Self::Path) ensures r==Self::regular(dir@,stem@);
    fn plugins(name:&str,root:&str,portable:bool)->(v:Vec<String>) ensures v@==Self::outputs(name@,root@,portable);
    fn file(path:&str)->(r:Self::Path) ensures r==Self::from_string(path@);
    fn read(&mut self,path:&Self::Path)->(r:Result<V,V::Fault>) ensures
        (*final(self),r)==old(self).read_at(*path),
        final(self).contents()==old(self).contents();
    fn record(&mut self,path:&Self::Path,hash:&V,outputs:&V) ensures
        *final(self)==old(self).put(*path,*hash,*outputs),
        final(self).contents()==old(self).contents().insert(*path,(*hash,*outputs));
}
spec fn trace_suffix(bytes:Seq<u8>)->bool{
    bytes.len()>=6 && bytes.skip(bytes.len()-6)==".trace".spec_bytes()
}
spec fn libraries<V:ReleaseRow,T:Traces<V>>(root:Seq<char>,dirs:Seq<String>,stem:Seq<char>)->Seq<T::Path>
    decreases dirs.len()
{
    if dirs.len()==0{seq![T::regular(root,stem)]}
    else{libraries::<V,T>(root,dirs.drop_last(),stem).push(T::regular(dirs.last()@,stem))}
}
spec fn extensions<V:ReleaseRow,T:Traces<V>>(start:Seq<T::Path>,paths:Seq<String>)->Seq<T::Path>
    decreases paths.len()
{
    if paths.len()==0{start}
    else{
        let previous=extensions::<V,T>(start,paths.drop_last());
        if trace_suffix(vstd::utf8::encode_utf8(paths.last()@)){previous.push(T::from_string(paths.last()@))}
        else{previous}
    }
}
spec fn paths_for<V:ReleaseRow,T:Traces<V>>(module:&V,name:Seq<char>)->Result<Seq<T::Path>,V::Fault>{
    match T::build(module){
        Err(e)=>Err(e),
        Ok(root)=>match T::roots(module.at("shared_builds"@)){
            Err(e)=>Err(e),
            Ok(dirs)=>{
                let base=libraries::<V,T>(root@,dirs@,T::filename(name));
                if module.at("plugin_input"@).shape()==JsonShape::Bool(true){
                    Ok(extensions::<V,T>(base,T::outputs(name,root@,false)))
                }else{Ok(base)}
            }
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Traces<V: ReleaseRow>: Sized {
    type Path;
    fn root(module: &V) -> Result<&str, V::Fault>;
    fn shared(value: &V) -> Result<Vec<String>, V::Fault>;
    fn stem(name: &str) -> String;
    fn lean(dir: &str, stem: &str) -> Self::Path;
    fn plugins(name: &str, root: &str, portable: bool) -> Vec<String>;
    fn file(path: &str) -> Self::Path;
    fn read(&mut self, path: &Self::Path) -> Result<V, V::Fault>;
    fn record(&mut self, path: &Self::Path, hash: &V, outputs: &V);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==trace_suffix(path.spec_bytes())))]
fn is_trace(path: &str) -> bool {
    let bytes = path.as_bytes();
    bytes.len() >= 6
        && crate::publication_policy::equal_bytes(&bytes[bytes.len() - 6..], ".trace".as_bytes())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out{
        Err(e)=>paths_for::<V,T>(module,name@)==Err(e),
        Ok(paths)=>paths_for::<V,T>(module,name@)==Ok(paths@),
    }
))]
fn trace_paths<V: ReleaseRow, T: Traces<V>>(
    module: &V,
    name: &str,
) -> Result<Vec<T::Path>, V::Fault> {
    let root = T::root(module)?;
    let shared = T::shared(module.get_field("shared_builds"))?;
    let stem = T::stem(name);
    let mut paths = Vec::new();
    paths.push(T::lean(root, stem.as_str()));
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=shared.len(),paths@==libraries::<V,T>(root@,shared@.take(i as int),stem@),
        decreases shared.len()-i,
    ))]
    while i < shared.len() {
        paths.push(T::lean(shared[i].as_str(), stem.as_str()));
        #[cfg(verus_keep_ghost)]
        proof! {
            let next=shared@.take(i+1);
            assert(next.last()==shared@[i as int]);
            vstd::assert_seqs_equal!(next.drop_last(),shared@.take(i as int));
            assert(paths@==libraries::<V,T>(root@,next,stem@));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(shared@.take(i as int),shared@);}
    if plugin_input(module) {
        let files = T::plugins(name, root, false);
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant j<=files.len(),
                paths@==extensions::<V,T>(libraries::<V,T>(root@,shared@,stem@),files@.take(j as int)),
            decreases files.len()-j,
        ))]
        while j < files.len() {
            if is_trace(files[j].as_str()) {
                paths.push(T::file(files[j].as_str()));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let next=files@.take(j+1);
                assert(next.last()==files@[j as int]);
                vstd::assert_seqs_equal!(next.drop_last(),files@.take(j as int));
                assert(paths@==extensions::<V,T>(libraries::<V,T>(root@,shared@,stem@),next));
            }
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_seqs_equal!(files@.take(j as int),files@);}
    }
    Ok(paths)
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn path_failure<V:ReleaseRow,T:Traces<V>>(io:T,items:Seq<T::Path>,k:int)
    requires 0<=k<=items.len(), all_traces::<V,T>(io,items.take(k)).1 is Err
    ensures all_traces::<V,T>(io,items)==all_traces::<V,T>(io,items.take(k))
    decreases items.len()-k
{
    if k<items.len(){
        let next=items.take(k+1);
        vstd::assert_seqs_equal!(next.drop_last(),items.take(k));
        assert(all_traces::<V,T>(io,items.take(k+1))==all_traces::<V,T>(io,items.take(k)));
        path_failure::<V,T>(io,items,k+1);
    }else{vstd::assert_seqs_equal!(items.take(k),items);}
}
proof fn scope_failure<V:ReleaseRow,T:Traces<V>>(io:T,modules:&V,items:Seq<String>,k:int)
    requires 0<=k<=items.len(), identities(io,modules,items.take(k)).1 is Err
    ensures identities(io,modules,items)==identities(io,modules,items.take(k))
    decreases items.len()-k
{
    if k<items.len(){
        let next=items.take(k+1);
        vstd::assert_seqs_equal!(next.drop_last(),items.take(k));
        assert(identities(io,modules,items.take(k+1))==identities(io,modules,items.take(k)));
        scope_failure::<V,T>(io,modules,items,k+1);
    }else{vstd::assert_seqs_equal!(items.take(k),items);}
}
spec fn one_trace<V:ReleaseRow,T:Traces<V>>(io:T,path:T::Path)->(T,Result<(),V::Fault>){
    let (after,r)=io.read_at(path);
    match r{
        Err(e)=>(after,Err(e)),
        Ok(data)=>if data.item("depHash"@) is None{(after,Err(V::diagnostic(NO_DEP@)))}
            else if data.item("outputs"@) is None{(after,Err(V::diagnostic(NO_OUTPUT@)))}
            else{(after.put(path,*data.at("depHash"@),*data.at("outputs"@)),Ok(()))},
    }
}
spec fn all_traces<V:ReleaseRow,T:Traces<V>>(io:T,paths:Seq<T::Path>)->(T,Result<(),V::Fault>)
    decreases paths.len()
{
    if paths.len()==0{(io,Ok(()))}else{
        let prior=all_traces::<V,T>(io,paths.drop_last());
        if prior.1 is Err{prior}else{one_trace::<V,T>(prior.0,paths.last())}
    }
}
spec fn identities<V:ReleaseRow,T:Traces<V>>(io:T,modules:&V,scope:Seq<String>)->(T,Result<(),V::Fault>)
    decreases scope.len()
{
    if scope.len()==0{(io,Ok(()))}else{
        let prior=identities(io,modules,scope.drop_last());
        if prior.1 is Err{prior}else{
            let name=scope.last()@;
            match paths_for::<V,T>(modules.at(name),name){
                Err(e)=>(prior.0,Err(e)),
                Ok(paths)=>all_traces::<V,T>(prior.0,paths),
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==one_trace::<V,T>(*old(io),*path),
    out is Err ==> final(io).contents()==old(io).contents(),
    out is Ok ==> old(io).read_at(*path).1 is Ok &&
        final(io).contents()==old(io).contents().insert(*path,(
            *(old(io).read_at(*path).1->Ok_0).at("depHash"@),
            *(old(io).read_at(*path).1->Ok_0).at("outputs"@))),
))]
fn read_trace<V: ReleaseRow, T: Traces<V>>(io: &mut T, path: &T::Path) -> Result<(), V::Fault> {
    let data = io.read(path)?;
    if !data.has_field("depHash") {
        return Err(V::problem(NO_DEP));
    }
    if !data.has_field("outputs") {
        return Err(V::problem(NO_OUTPUT));
    }
    io.record(path, data.get_field("depHash"), data.get_field("outputs"));
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==all_traces::<V,T>(*old(io),paths@),
))]
fn read_traces<V: ReleaseRow, T: Traces<V>>(io: &mut T, paths: &[T::Path]) -> Result<(), V::Fault> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=paths.len(),
            (*io,Ok(()))==all_traces::<V,T>(*old(io),paths@.take(i as int)),
        decreases paths.len()-i,
    ))]
    while i < paths.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let next=paths@.take(i+1);
            assert(next.last()==paths@[i as int]);
            vstd::assert_seqs_equal!(next.drop_last(),paths@.take(i as int));
            assert(all_traces::<V,T>(*old(io),next)==one_trace::<V,T>(*io,paths@[i as int]));
        }
        if let Err(e) = read_trace::<V, T>(io, &paths[i]) {
            #[cfg(verus_keep_ghost)]
            proof! {
                path_failure::<V,T>(*old(io),paths@,i+1);
            }
            return Err(e);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(paths@.take(i as int),paths@);}
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==identities(*old(io),modules,scope@),
))]
fn collect_traces<V: ReleaseRow, T: Traces<V>>(
    io: &mut T,
    modules: &V,
    scope: &[String],
) -> Result<(), V::Fault> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=scope.len(),
            (*io,Ok(()))==identities(*old(io),modules,scope@.take(i as int)),
        decreases scope.len()-i,
    ))]
    while i < scope.len() {
        let name = scope[i].as_str();
        let module = modules.get_field(name);
        #[cfg(verus_keep_ghost)]
        proof! {
            let next=scope@.take(i+1);
            assert(next.last()==scope@[i as int]);
            vstd::assert_seqs_equal!(next.drop_last(),scope@.take(i as int));
            assert(identities(*old(io),modules,next)==match paths_for::<V,T>(module,name@){
                Err(e)=>(*io,Err(e)),
                Ok(paths)=>all_traces::<V,T>(*io,paths),
            });
        }
        let result = match trace_paths::<V, T>(module, name) {
            Err(e) => Err(e),
            Ok(paths) => read_traces::<V, T>(io, paths.as_slice()),
        };
        if let Err(e) = result {
            #[cfg(verus_keep_ghost)]
            proof! {
                scope_failure::<V,T>(*old(io),modules,scope@,i+1);
            }
            return Err(e);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(scope@.take(i as int),scope@);}
    Ok(())
}

use crate::shard_plan::valid_name;

const MISSING_STEPS: &str = "missing compiler assignment";
const NO_STEPS: &str = "empty compiler assignment";
const INVALID_UNIT: &str = "invalid unit";
const INVALID_ROOTS: &str = "invalid compiler roots";
const INVALID_MODULE: &str = "invalid compiler module";

#[cfg(verus_keep_ghost)]
verus! {
trait Assignment:ReleaseRow{
    spec fn decoded(&self)->Result<Vec<String>,Self::Fault>;
    spec fn nonempty_object(&self)->bool;
    spec fn receipts(rows:Map<Seq<char>,Self>)->Self;
    fn wrap(values:Self::Assets)->(v:Self) ensures v==Self::receipts(Self::table(&values));
    fn names(&self)->(r:Result<Vec<String>,Self::Fault>) ensures r==self.decoded();
    fn has_fields(&self)->(r:bool) ensures r==self.nonempty_object();
}
spec fn included(members:Seq<String>,name:Seq<char>)->bool{
    exists|i:int| 0<=i<members.len() && #[trigger] members[i]@==name
}
spec fn valid_roots(members:Seq<String>,roots:Seq<String>)->bool{
    roots.len()>0 && forall|i:int| 0<=i<roots.len() ==> included(members,#[trigger] roots[i]@)
}

proof fn backend_failure<V:Assignment>(modules:&V,names:Seq<String>,k:int)
    requires 0<=k<=names.len(),needs_other(modules,names.take(k)) is Err
    ensures needs_other(modules,names)==needs_other(modules,names.take(k))
    decreases names.len()-k
{
    if k<names.len(){
        let next=names.take(k+1);
        vstd::assert_seqs_equal!(next.drop_last(),names.take(k));
        assert(needs_other(modules,next)==needs_other(modules,names.take(k)));
        backend_failure(modules,names,k+1);
    }else{vstd::assert_seqs_equal!(names.take(k),names);}
}
spec fn needs_other<V:Assignment>(modules:&V,names:Seq<String>)->Result<bool,V::Fault>
    decreases names.len()
{
    if names.len()==0{Ok(false)}else{
        match needs_other(modules,names.drop_last()){
            Err(e)=>Err(e),
            Ok(earlier)=>{
                let name=names.last();
                if !crate::shard_plan::module_name(vstd::utf8::encode_utf8(name@)){
                    Err(V::diagnostic(INVALID_MODULE@))
                }else{
                    match modules.at(name@).at("extra_builds"@).list(){
                        None=>Err(V::diagnostic(INVALID_BACKENDS@)),
                        Some(extra)=>Ok(earlier||extra.len()>0),
                    }
                }
            },
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Assignment: ReleaseRow {
    fn wrap(values: Self::Assets) -> Self;
    fn names(&self) -> Result<Vec<String>, Self::Fault>;
    fn has_fields(&self) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == if mode is Legacy {coherent && !special && legacy.nonempty_object()}
        else {coherent && !special && legacy.shape()==JsonShape::Null},
))]
fn accepts_assignment<V: Assignment>(
    mode: AssignmentMode,
    coherent: bool,
    legacy: &V,
    special: bool,
) -> bool {
    if legacy_mode(mode) {
        coherent && !special && legacy.has_fields()
    } else {
        ordinary_assignment(
            coherent,
            !matches!(legacy.json_shape(), JsonShape::Null),
            special,
        )
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==included(members@,name@)))]
fn member(members: &[String], name: &str) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),forall|k:int|0<=k<i ==> #[trigger] members@[k]@!=name@,
        decreases members.len()-i,
    ))]
    while i < members.len() {
        if members[i].as_str() == name {
            #[cfg(verus_keep_ghost)]
            proof! {assert(members@[i as int]@==name@);}
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==valid_roots(members@,roots@)))]
fn roots_in_unit(members: &[String], roots: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=roots.len(),forall|k:int|0<=k<i ==> included(members@,#[trigger] roots@[k]@),
        decreases roots.len()-i,
    ))]
    while i < roots.len() {
        if !member(members, roots[i].as_str()) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!included(members@,roots@[i as int]@));}
            return false;
        }
        i += 1;
    }
    !roots.is_empty()
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==needs_other(modules,names@)))]
fn backend_scan<V: Assignment>(modules: &V, names: &[String]) -> Result<bool, V::Fault> {
    let mut special = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(),Ok(special)==needs_other(modules,names@.take(i as int)),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        let name = names[i].as_str();
        let result = if !valid_name(name) {
            Err(V::problem(INVALID_MODULE))
        } else {
            match supported(modules.get_field(name)) {
                Err(e) => Err(e),
                Ok(ok) => Ok(special || !ok),
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let next=names@.take(i+1);
            vstd::assert_seqs_equal!(next.drop_last(),names@.take(i as int));
            assert(next.last()==names@[i as int]);
            assert(result==needs_other(modules,next));
            if result is Err {backend_failure(modules,names@,i+1);}
        }
        special = result?;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(names@.take(i as int),names@);}
    Ok(special)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn step_needs_other<V:Assignment>(dag:&V,rows:&V,modules:&V,step:&V)->Result<bool,V::Fault>{
    match step.at("unit"@).as_name(){
        None=>Err(V::diagnostic(INVALID_UNIT@)),
        Some(key)=>if rows.item(key@) is Some{Ok(false)}else{
            let unit=dag.at("units"@).at(key@);
            match unit.at("members"@).decoded(){
                Err(e)=>Err(e),
                Ok(members)=>match unit.at("roots"@).decoded(){
                    Err(e)=>Err(e),
                    Ok(roots)=>if !valid_roots(members@,roots@){Err(V::diagnostic(INVALID_ROOTS@))}
                        else{match step.at("restore"@).decoded(){
                            Err(e)=>Err(e),
                            Ok(scope)=>match needs_other(modules,members@){
                                Err(e)=>Err(e),
                                Ok(own)=>match needs_other(modules,scope@){
                                    Err(e)=>Err(e),
                                    Ok(restore)=>Ok(own||restore),
                                }
                            }
                        }},
                }
            }
        }
    }
}
spec fn special_steps<V:Assignment>(dag:&V,rows:&V,modules:&V,steps:Seq<V>)->Result<bool,V::Fault>
    decreases steps.len()
{
    if steps.len()==0{Ok(false)}else{
        match special_steps(dag,rows,modules,steps.drop_last()){
            Err(e)=>Err(e),
            Ok(earlier)=>match step_needs_other(dag,rows,modules,&steps.last()){
                Err(e)=>Err(e),
                Ok(current)=>Ok(earlier||current),
            }
        }
    }
}
proof fn step_failure<V:Assignment>(dag:&V,rows:&V,modules:&V,steps:Seq<V>,k:int)
    requires 0<=k<=steps.len(),special_steps(dag,rows,modules,steps.take(k)) is Err
    ensures special_steps(dag,rows,modules,steps)==special_steps(dag,rows,modules,steps.take(k))
    decreases steps.len()-k
{
    if k<steps.len(){
        let next=steps.take(k+1);
        vstd::assert_seqs_equal!(next.drop_last(),steps.take(k));
        assert(special_steps(dag,rows,modules,next)==special_steps(dag,rows,modules,steps.take(k)));
        step_failure(dag,rows,modules,steps,k+1);
    }else{vstd::assert_seqs_equal!(steps.take(k),steps);}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==step_needs_other(dag,rows,modules,step)))]
fn special_step<V: Assignment>(dag: &V, rows: &V, modules: &V, step: &V) -> Result<bool, V::Fault> {
    let Some(key) = step.text_field("unit") else {
        return Err(V::problem(INVALID_UNIT));
    };
    if rows.has_field(key) {
        return Ok(false);
    }
    let unit = dag.get_field("units").get_field(key);
    let members = unit.get_field("members").names()?;
    let roots = unit.get_field("roots").names()?;
    if !roots_in_unit(&members, &roots) {
        return Err(V::problem(INVALID_ROOTS));
    }
    // The original iterator decoded restore before visiting the first member.
    let scope = step.get_field("restore").names()?;
    let own = backend_scan(modules, &members)?;
    let restore = backend_scan(modules, &scope)?;
    Ok(own || restore)
}

// Only a complete, valid assignment can choose the workspace worker. A
// special module must not hide a subsequent invalid input or select exit
// code 5 after any write.
#[cfg(verus_keep_ghost)]
verus! {
spec fn worker_steps<'a,V:Assignment>(plan:&V,inputs:&'a V,rows:&V,modules:&V,mode:AssignmentMode)
    ->Result<Option<&'a [V]>,V::Fault>{
    match inputs.at("steps"@).list(){
        None=>Err(V::diagnostic(MISSING_STEPS@)),
        Some(steps)=>if steps.len()==0{Err(V::diagnostic(NO_STEPS@))}
        else{match special_steps(plan.at("compiler_dag"@),rows,modules,steps@){
            Err(e)=>Err(e),
            Ok(special)=>{
                let coherent=plan.at("compiler_dag"@).at("coherent"@).shape()==JsonShape::Bool(true);
                let legacy=plan.at("legacy"@);
                if coherent && !special && (if mode is Legacy {legacy.nonempty_object()} else {legacy.shape()==JsonShape::Null}) {
                    Ok(Some(steps))
                }else{Ok(None)}
            },
        }},
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==worker_steps(plan,inputs,rows,modules,mode)
))]
fn preflight<'a, V: Assignment>(
    plan: &V,
    inputs: &'a V,
    rows: &V,
    modules: &V,
    mode: AssignmentMode,
) -> Result<Option<&'a [V]>, V::Fault> {
    let Some(steps) = inputs.get_field("steps").array() else {
        return Err(V::problem(MISSING_STEPS));
    };
    if steps.is_empty() {
        return Err(V::problem(NO_STEPS));
    }
    let dag = plan.get_field("compiler_dag");
    let mut special = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=steps.len(),steps.len()>0,
            inputs.at("steps"@).list()==Some(steps),dag==plan.at("compiler_dag"@),
            Ok(special)==special_steps(dag,rows,modules,steps@.take(i as int)),
        decreases steps.len()-i,
    ))]
    while i < steps.len() {
        let result = special_step(dag, rows, modules, &steps[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            let next=steps@.take(i+1);
            vstd::assert_seqs_equal!(next.drop_last(),steps@.take(i as int));
            assert(next.last()==steps@[i as int]);
            assert(special_steps(dag,rows,modules,next)==match result{
                Err(e)=>Err(e),Ok(value)=>Ok(special||value)
            });
        }
        match result {
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(special_steps(dag,rows,modules,steps@.take(i+1))==Err(e));
                    step_failure(dag,rows,modules,steps@,i+1);
                    assert(special_steps(dag,rows,modules,steps@)==Err(e));
                }
                return Err(e);
            }
            Ok(other) => special |= other,
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(steps@.take(i as int),steps@);}
    let coherent = matches!(
        dag.get_field("coherent").json_shape(),
        JsonShape::Bool(true)
    );
    if accepts_assignment(mode, coherent, plan.get_field("legacy"), special) {
        Ok(Some(steps))
    } else {
        Ok(None)
    }
}

// The original worker returns completed units before deciding how to restore
// or build anything. Only an entire checked batch can take this shortcut.
#[cfg(verus_keep_ghost)]
verus! {
spec fn projected<V:Assignment>(rows:&V,steps:Seq<V>,done:Map<Seq<char>,V>)->Option<V>
    decreases steps.len()
{
    if steps.len()==0 {Some(V::receipts(done))}
    else {match steps[0].at("unit"@).as_name(){
        None=>None,
        Some(key)=>if rows.item(key@) is None {None} else {
            projected(rows,steps.drop_first(),done.insert(key@,*rows.at(key@)))
        }
    }}
}

spec fn replay<V:Assignment>(plan:&V,inputs:&V,rows:&V,mode:AssignmentMode)->Option<V>{
    let dag=plan.at("compiler_dag"@);
    if mode is Legacy && plan.at("legacy"@).shape()==JsonShape::Null &&
        (dag.item("coherent"@) is None || dag.at("coherent"@).shape()==JsonShape::Bool(false)) {
        match inputs.at("steps"@).list(){
            Some(steps) if steps.len()>0 => projected(rows,steps@,Map::empty()),
            _=>None,
        }
    }else{None}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==replay(plan,inputs,rows,mode)))]
fn replay_receipts<V: Assignment>(
    plan: &V,
    inputs: &V,
    rows: &V,
    mode: AssignmentMode,
) -> Option<V> {
    if !legacy_mode(mode) || !matches!(plan.get_field("legacy").json_shape(), JsonShape::Null) {
        return None;
    }
    let dag = plan.get_field("compiler_dag");
    if dag.has_field("coherent")
        && !matches!(dag.get_field("coherent").json_shape(), JsonShape::Bool(false))
    {
        return None;
    }
    let steps = inputs.get_field("steps").array()?;
    if steps.is_empty() {
        return None;
    }
    let mut done = V::new_assets();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(steps@.skip(0),steps@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=steps.len(),
            projected(rows,steps@.skip(i as int),V::table(&done))==replay(plan,inputs,rows,mode),
        decreases steps.len()-i,
    ))]
    while i < steps.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=steps@.skip(i as int);
            assert(left.len()>0 && left[0]==steps@[i as int]);
            vstd::assert_seqs_equal!(left.drop_first(),steps@.skip(i+1));
            reveal_with_fuel(projected,2);
        }
        let key = steps[i].text_field("unit")?;
        if !rows.has_field(key) {
            return None;
        }
        V::register(&mut done, key, rows.get_field(key));
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(steps@.skip(i as int),Seq::<V>::empty());}
    Some(V::wrap(done))
}

#[cfg(verus_keep_ghost)]
verus! {
trait AssignmentOutput:Sized{
    type Error;
    type Rows;
    type Path;
    spec fn encoded(rows:&Self::Rows)->Result<Vec<u8>,Self::Error>;
    spec fn written(self,path:&Self::Path,bytes:Seq<u8>)->(Self,Result<(),Self::Error>);
    spec fn verified(self,source:Seq<char>)->(Self,Result<(),Self::Error>);
    spec fn linked(self,path:&Self::Path,dest:&Self::Path)->(Self,Result<(),Self::Error>);
    fn encode(rows:&Self::Rows)->(out:Result<Vec<u8>,Self::Error>)ensures out==Self::encoded(rows);
    fn write(&mut self,path:&Self::Path,bytes:&[u8])->(out:Result<(),Self::Error>)
        ensures (*final(self),out)==old(self).written(path,bytes@);
    fn verify(&mut self,source:&str)->(out:Result<(),Self::Error>)
        ensures (*final(self),out)==old(self).verified(source@);
    fn link(&mut self,path:&Self::Path,dest:&Self::Path)->(out:Result<(),Self::Error>)
        ensures (*final(self),out)==old(self).linked(path,dest);
}
spec fn published<O:AssignmentOutput>(io:O,rows:&O::Rows,source:Seq<char>,file:&O::Path,dest:&O::Path)
    ->(O,Result<(),O::Error>){
    match O::encoded(rows){
        Err(e)=>(io,Err(e)),
        Ok(bytes)=>{
            let stored=io.written(file,bytes@);
            if stored.1 is Err{stored}else{
                let checked=stored.0.verified(source);
                if checked.1 is Err{checked}else{checked.0.linked(file,dest)}
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait AssignmentOutput: Sized {
    type Error;
    type Rows;
    type Path;
    fn encode(rows: &Self::Rows) -> Result<Vec<u8>, Self::Error>;
    fn write(&mut self, path: &Self::Path, bytes: &[u8]) -> Result<(), Self::Error>;
    fn verify(&mut self, source: &str) -> Result<(), Self::Error>;
    fn link(&mut self, path: &Self::Path, dest: &Self::Path) -> Result<(), Self::Error>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==published(*old(io),rows,source@,file,dest),
))]
fn publish_assignment<O: AssignmentOutput>(
    io: &mut O,
    rows: &O::Rows,
    source: &str,
    file: &O::Path,
    dest: &O::Path,
) -> Result<(), O::Error> {
    let bytes = O::encode(rows)?;
    io.write(file, &bytes)?;
    io.verify(source)?;
    io.link(file, dest)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|e:E| report.requires((e,)),
    ensures match result{
        Ok(status)=>out==status,
        Err(e)=>out==failure && report.ensures((e,),()),
    },
))]
fn finish_assignment<X, E, F: FnOnce(E)>(result: Result<X, E>, failure: X, report: F) -> X {
    match result {
        Ok(status) => status,
        Err(e) => {
            report(e);
            failure
        }
    }
}

const PIN_CHANGED: &str = "compiler prerequisite changed between assignments";
const LAKE_CHANGED: &str = "Lake changed a pinned compiler prerequisite";

#[cfg(verus_keep_ghost)]
verus! {
trait Pinned<'a>:Sized+'a{
    type Key:'a;
    type Value:'a;
    type Iter;
    spec fn map(&self)->Map<Self::Key,Self::Value>;
    spec fn entries(&'a self)->Seq<(&'a Self::Key,&'a Self::Value)>;
    spec fn left(it:&Self::Iter)->Seq<(&'a Self::Key,&'a Self::Value)>;
    fn start(&'a self)->(it:Self::Iter) ensures Self::left(&it)==self.entries();
    fn next(it:&mut Self::Iter)->(out:Option<(&'a Self::Key,&'a Self::Value)>)
        ensures match out{
            None=>Self::left(old(it)).len()==0,
            Some(p)=>Self::left(old(it))==seq![p]+Self::left(final(it)) && Self::left(old(it)).len()>0 && p==Self::left(old(it))[0] &&
                Self::left(final(it))==Self::left(old(it)).drop_first(),
        };
    fn pin<'b>(&'b mut self,key:&Self::Key,id:&Self::Value)->(entry:&'b Self::Value)
        ensures *entry==if old(self).map().contains_key(*key){old(self).map()[*key]}else{*id},
            final(self).map()==if *entry==*id{old(self).map().insert(*key,*id)}else{old(self).map()};
    fn equal(a:&Self::Value,b:&Self::Value)->(r:bool) ensures r==(*a==*b);
    fn same(&self,other:&Self)->(same:bool) ensures same==(self.map()==other.map());
}

spec fn pins<K,V>(map:Map<K,V>,entries:Seq<(&K,&V)>)->(Map<K,V>,Result<(),&'static str>)
    decreases entries.len()
{
    if entries.len()==0{(map,Ok(()))}else{
        let entry=entries[0];
        if map.contains_key(*entry.0) && map[*entry.0]!=*entry.1{(map,Err(PIN_CHANGED))}
        else{pins(map.insert(*entry.0,*entry.1),entries.drop_first())}
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Pinned<'a>: Sized + 'a {
    type Key: 'a;
    type Value: 'a;
    type Iter;
    fn start(&'a self) -> Self::Iter;
    fn next(it: &mut Self::Iter) -> Option<(&'a Self::Key, &'a Self::Value)>;
    fn pin<'b>(&'b mut self, key: &Self::Key, id: &Self::Value) -> &'b Self::Value;
    fn equal(a: &Self::Value, b: &Self::Value) -> bool;
    fn same(&self, other: &Self) -> bool;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (final(pinned).map(),out)==pins(old(pinned).map(),current.entries()),
))]
fn pin_traces<'a, P: Pinned<'a>>(pinned: &mut P, current: &'a P) -> Result<(), &'static str> {
    let mut iter = current.start();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant pins(pinned.map(),P::left(&iter))==pins(old(pinned).map(),current.entries()),
        decreases P::left(&iter).len(),
    ))]
    loop {
        let Some((key, value)) = P::next(&mut iter) else {
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=seq![(key,value)]+P::left(&iter);
            assert(remaining[0]==(key,value));
            vstd::assert_seqs_equal!(remaining.drop_first(),P::left(&iter));
            assert(pins(pinned.map(),remaining)==
                if pinned.map().contains_key(*key) && pinned.map()[*key]!=*value{
                    (pinned.map(),Err(PIN_CHANGED))
                }else{pins(pinned.map().insert(*key,*value),P::left(&iter))});
        }
        if !P::equal(pinned.pin(key, value), value) {
            return Err(PIN_CHANGED);
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==if before.map()==now.map(){Ok(())}else{Err(LAKE_CHANGED)},
))]
fn unchanged<'a, P: Pinned<'a>>(before: &P, now: &P) -> Result<(), &'static str> {
    if !before.same(now) {
        return Err(LAKE_CHANGED);
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn cold(names:Seq<String>,installed:Seq<String>)->bool{
    forall|j:int| 0<=j<names.len() ==> !included(installed,#[trigger] names[j]@)
}
spec fn missing_member(names:Seq<String>,installed:Seq<String>)->bool{
    exists|j:int| 0<=j<names.len() && !included(installed,#[trigger] names[j]@)
}
spec fn including(installed:Seq<String>,names:Seq<String>)->Seq<String>
    decreases names.len()
{
    if names.len()==0{installed}else{
        let current=including(installed,names.drop_last());
        if included(current,names.last()@){current}else{current.push(names.last())}
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==cold(names@,installed@)))]
fn uninstalled(names: &[String], installed: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(),forall|j:int|0<=j<i ==> !included(installed@,#[trigger] names@[j]@),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        if member(installed, names[i].as_str()) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(included(installed@,names@[i as int]@));}
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==missing_member(names@,installed@)))]
fn has_missing_member(names: &[String], installed: &[String]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(),forall|j:int|0<=j<i ==> included(installed@,#[trigger] names@[j]@),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        if !member(installed, names[i].as_str()) {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!included(installed@,names@[i as int]@));}
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures final(installed)@==including(old(installed)@,old(names)@)))]
fn mark_installed(installed: &mut Vec<String>, names: &mut Vec<String>) {
    // Move the strings into the installed set without reordering duplicates.
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(),names.len()==old(names).len(),
            forall|k:int| i<=k<names.len() ==> #[trigger] names@[k]==old(names)@[k],
            installed@==including(old(installed)@,old(names)@.take(i as int)),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof!{assert(names@[i as int]==old(names)@[i as int]);}
        if !member(installed, names[i].as_str()) {
            let mut name = String::new();
            std::mem::swap(&mut names[i], &mut name);
            installed.push(name)
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let next=old(names)@.take(i+1);
            assert(next.last()==old(names)@[i as int]);
            vstd::assert_seqs_equal!(next.drop_last(),old(names)@.take(i as int));
            assert(installed@==including(old(installed)@,next));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(old(names)@.take(i as int),old(names)@);}
}

const HISTORICAL_RESTORE: &str = "missing historical compiler restore result";
const HISTORICAL_SKIPPED: &str = "unexpected skipped historical compiler members";
const HISTORICAL_OUTPUTS: &str = "historical compiler rebuild needs the original output worker";

#[cfg(verus_keep_ghost)]
verus! {
trait HistoricalBuild<V: ReleaseRow>: Sized {
    spec fn pending(data:&V)->Result<Vec<String>,V::Fault>;
    spec fn roots(self,names:Seq<String>)->(Self,Result<(),V::Fault>);
    spec fn plugins(self,names:Seq<String>)->(Self,Result<(),V::Fault>);
    spec fn verified(self,names:Seq<String>)->(Self,Result<(),V::Fault>);

    fn rebuild_names(data:&V)->(out:Result<Vec<String>,V::Fault>)
        ensures out==Self::pending(data);
    fn build(&mut self,names:&[String])->(out:Result<(),V::Fault>)
        requires names.len()>0,
        ensures (*final(self),out)==old(self).roots(names@);
    fn build_facets(&mut self,names:&[String])->(out:Result<(),V::Fault>)
        ensures (*final(self),out)==old(self).plugins(names@);
    fn verify(&mut self,names:&[String])->(out:Result<(),V::Fault>)
        requires names.len()>0,
        ensures (*final(self),out)==old(self).verified(names@);
}

spec fn historical_output<V: ReleaseRow>(module:&V)->Result<(),V::Fault> {
    match module.at("extra_builds"@).list() {
        None=>Err(V::diagnostic(INVALID_BACKENDS@)),
        Some(extra)=>if extra.len()==0 {
            match module.at("shared_builds"@).list() {
                Some(shared)=>if shared.len()==0 {Ok(())}
                    else {Err(V::diagnostic(HISTORICAL_OUTPUTS@))},
                None=>Err(V::diagnostic(HISTORICAL_OUTPUTS@)),
            }
        } else {Err(V::diagnostic(HISTORICAL_OUTPUTS@))},
    }
}

spec fn historical_outputs<V: ReleaseRow>(modules:&V,names:Seq<String>)->Result<(),V::Fault>
    decreases names.len(),
{
    if names.len()==0 {Ok(())}
    else {match historical_output(modules.at(names[0]@)) {
        Err(e)=>Err(e),
        Ok(())=>historical_outputs(modules,names.drop_first()),
    }}
}

spec fn historical_rebuild<V: ReleaseRow,B: HistoricalBuild<V>>(
    io:B,modules:&V,names:Seq<String>,
)->(B,Result<(),V::Fault>) {
    if names.len()==0 {(io,Ok(()))}
    else {match historical_outputs(modules,names) {
        Err(e)=>(io,Err(e)),
        Ok(())=>match io.roots(names) {
            (a,Err(e))=>(a,Err(e)),
            (a,Ok(()))=>match a.plugins(names) {
                (b,Err(e))=>(b,Err(e)),
                (b,Ok(()))=>b.verified(names),
            },
        },
    }}
}

spec fn historical_result<V: ReleaseRow,R: Restore<V>,B: HistoricalBuild<V>>(
    restore:R,io:B,modules:&V,installed:Seq<String>,members:Seq<String>,
)->(R,B,Seq<String>,Result<usize,V::Fault>) {
    if members.len()==0 {(restore,io,installed,Ok(0))}
    else {
        let (after,result)=restore.applied(members,installed,false,false);
        let (next,done,count)=match result {
            Err(e)=>(io,installed,Err(e)),
            Ok(None)=>(io,installed,Err(V::diagnostic(HISTORICAL_RESTORE@))),
            Ok(Some(data))=>if !(data.at("skipped"@).list() is Some)
                || data.at("skipped"@).list().unwrap().len()!=0 {
                (io,installed,Err(V::diagnostic(HISTORICAL_SKIPPED@)))
            } else {match B::pending(&data) {
                Err(e)=>(io,installed,Err(e)),
                Ok(rebuild)=>match R::decoded(data) {
                    Err(e)=>(io,installed,Err(e)),
                    Ok(restored)=>match historical_rebuild(io,modules,rebuild@) {
                        (built,Err(e))=>(built,installed,Err(e)),
                        (built,Ok(()))=>(built,including(restored@,rebuild@),Ok(rebuild@.len() as usize)),
                    },
                },
            }},
        };
        (after,next,done,count)
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait HistoricalBuild<V: ReleaseRow>: Sized {
    fn rebuild_names(data: &V) -> Result<Vec<String>, V::Fault>;
    fn build(&mut self, names: &[String]) -> Result<(), V::Fault>;
    fn build_facets(&mut self, names: &[String]) -> Result<(), V::Fault>;
    fn verify(&mut self, names: &[String]) -> Result<(), V::Fault>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==historical_output(module),
))]
fn check_historical_output<V: ReleaseRow>(module: &V) -> Result<(), V::Fault> {
    if !supported(module)? {
        return Err(V::problem(HISTORICAL_OUTPUTS));
    }
    let Some(shared) = module.get_field("shared_builds").array() else {
        return Err(V::problem(HISTORICAL_OUTPUTS));
    };
    if !shared.is_empty() {
        return Err(V::problem(HISTORICAL_OUTPUTS));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==historical_rebuild(*old(io),modules,names@),
))]
fn rebuild_historical<V: ReleaseRow, B: HistoricalBuild<V>>(
    io: &mut B, modules: &V, names: &[String],
) -> Result<(), V::Fault> {
    if names.is_empty() {
        return Ok(());
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(names@.skip(0)==names@); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=names.len(), *io==*old(io),
            historical_outputs(modules,names@)==historical_outputs(modules,names@.skip(i as int)),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let remaining=names@.skip(i as int);
            assert(remaining[0]==names@[i as int]);
            vstd::assert_seqs_equal!(remaining.drop_first(),names@.skip(i as int+1));
        }
        check_historical_output(modules.get_field(names[i].as_str()))?;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(names@.skip(i as int).len()==0); }
    io.build(names)?;
    io.build_facets(names)?;
    io.verify(names)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(restore),*final(io),final(installed)@,out)
        ==historical_result(*old(restore),*old(io),modules,old(installed)@,members@),
    out is Err ==> final(installed)@==old(installed)@,
))]
fn restore_historical<V: ReleaseRow, R: Restore<V>, B: HistoricalBuild<V>>(
    restore: &mut R, io: &mut B, modules: &V, installed: &mut Vec<String>, members: &[String],
) -> Result<usize, V::Fault> {
    if members.is_empty() {
        return Ok(0);
    }
    let mut request = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(), request@==members@.take(i as int),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        request.push(members[i].clone());
        i += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix=members@.take(i as int);
            assert(prefix.last()==members@[i as int-1]);
            vstd::assert_seqs_equal!(prefix.drop_last(),members@.take(i as int-1));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(request@,members@); }
    let Some(data) = restore.apply(request, installed, false, false)? else {
        return Err(V::problem(HISTORICAL_RESTORE));
    };
    let Some(skipped) = data.get_field("skipped").array() else {
        return Err(V::problem(HISTORICAL_SKIPPED));
    };
    if !skipped.is_empty() {
        return Err(V::problem(HISTORICAL_SKIPPED));
    }
    let mut rebuild = B::rebuild_names(&data)?;
    let mut restored = R::installed(data)?;
    let count = rebuild.len();
    rebuild_historical(io, modules, &rebuild)?;
    mark_installed(&mut restored, &mut rebuild);
    *installed = restored;
    Ok(count)
}

#[cfg(verus_keep_ghost)]
verus! {
// The caller changes only the owner map back on a late miss. The selected
// row remains available just as in the original worker.
trait Checkpoint<V:Assignment>:Sized{
    type Pins;
    spec fn active(&self)->Seq<String>;
    spec fn lookup_result(self,row:V)->(Self,Hit<V>);
    spec fn previous(&self)->V;
    spec fn chosen(self,key:Seq<char>,row:V,members:Seq<String>)->Self;
    spec fn reverted(self,owners:V)->Self;
    spec fn restored(self,scope:Seq<String>,optional:bool,alternate:bool)->(Self,Result<bool,V::Fault>);
    spec fn confirmed(self,before:&Self::Pins,scope:Seq<String>)->(Self,Result<(),V::Fault>);
    spec fn captured(self,members:Seq<String>)->(Self,Result<(),V::Fault>);
    fn installed(&self)->(r:&[String]) ensures r@==self.active();
    fn lookup(&mut self,row:V)->(r:Hit<V>) ensures (*final(self),r)==old(self).lookup_result(row);
    fn owners(&self)->(r:V) ensures r==self.previous();
    fn select(&mut self,key:&str,row:&V,members:&[String]) ensures *final(self)==old(self).chosen(key@,*row,members@);
    fn revert(&mut self,owners:V) ensures *final(self)==old(self).reverted(owners);
    fn restore(&mut self,scope:&[String],optional:bool,alternate:bool)->(r:Result<bool,V::Fault>)
        ensures (*final(self),r)==old(self).restored(scope@,optional,alternate);
    fn confirm(&mut self,before:&Self::Pins,scope:&[String])->(r:Result<(),V::Fault>)
        ensures (*final(self),r)==old(self).confirmed(before,scope@);
    fn capture(&mut self,members:&[String])->(r:Result<(),V::Fault>)
        ensures (*final(self),r)==old(self).captured(members@);
}

spec fn checkpoint_result<V:Assignment,W:Checkpoint<V>>(io:W,key:Seq<char>,pending:&V,members:Seq<String>,
    scope:Seq<String>,before:&W::Pins)->(W,Hit<V>){
    if !cold(members,io.active()){(io,Ok(None))}
    else{
        let (after,result)=io.lookup_result(*pending);
        match result{
            Err(e)=>(after,Err(e)),
            Ok(None)=>(after,Ok(None)),
            Ok(Some(hit))=>{
                let selected=after.chosen(key,hit,members);
                let (attempt,r)=selected.restored(members,false,false);
                match r{
                    Err(e)=>(attempt,Err(e)),
                    Ok(false)=>(attempt.reverted(after.previous()),Ok(None)),
                    Ok(true)=>{
                        let (checked,r)=attempt.confirmed(before,scope);
                        match r{
                            Err(e)=>(checked,Err(e)),
                            Ok(())=>{
                                let (pinned,r)=checked.captured(members);
                                match r{Err(e)=>(pinned,Err(e)),Ok(())=>(pinned,Ok(Some(hit)))}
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
trait Checkpoint<V: Assignment>: Sized {
    type Pins;
    fn installed(&self) -> &[String];
    fn lookup(&mut self, row: V) -> Hit<V>;
    fn owners(&self) -> V;
    fn select(&mut self, key: &str, row: &V, members: &[String]);
    fn revert(&mut self, owners: V);
    fn restore(
        &mut self,
        scope: &[String],
        optional: bool,
        alternate: bool,
    ) -> Result<bool, V::Fault>;
    fn confirm(&mut self, before: &Self::Pins, scope: &[String]) -> Result<(), V::Fault>;
    fn capture(&mut self, members: &[String]) -> Result<(), V::Fault>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==checkpoint_result::<V,W>(*old(io),key@,pending,members@,scope@,before),
    !cold(members@,old(io).active()) ==> *final(io)==*old(io) && out==Ok(None),
))]
fn try_checkpoint<V: Assignment, W: Checkpoint<V>>(
    io: &mut W,
    key: &str,
    pending: &V,
    members: &[String],
    scope: &[String],
    before: &W::Pins,
) -> Hit<V> {
    if !uninstalled(members, io.installed()) {
        return Ok(None);
    }
    let Some(hit) = io.lookup(pending.copy_row())? else {
        return Ok(None);
    };
    let owners = io.owners();
    io.select(key, &hit, members);
    if !io.restore(members, false, false)? {
        io.revert(owners);
        return Ok(None);
    }
    io.confirm(before, scope)?;
    io.capture(members)?;
    Ok(Some(hit))
}

const MISSING_REQUIRED: &str = "required compiler checkpoint is missing";

#[cfg(verus_keep_ghost)]
verus! {
trait Compiler<V:Assignment>:Checkpoint<V>{
    spec fn known(&self,key:Seq<char>)->Option<V>;
    spec fn pinned(self,scope:Seq<String>)->(Self,Result<Self::Pins,V::Fault>);
    spec fn pending(&self,key:Seq<char>)->Result<V,V::Fault>;
    spec fn legacy_restored(self,members:Seq<String>)->(Self,Result<(),V::Fault>);
    spec fn legacy_warned(self,error:V::Fault)->Self;
    spec fn targets(self,roots:Seq<String>)->(Self,Result<(),V::Fault>);
    spec fn built_plugins(self,members:Seq<String>)->(Self,Result<(),V::Fault>);
    spec fn archived(self,key:Seq<char>,row:V,scope:Seq<String>,members:Seq<String>,before:&Self::Pins)->(Self,Result<V,V::Fault>);
    spec fn installed_more(self,names:Seq<String>)->Self;
    spec fn kept(self,key:Seq<char>,row:V)->Self;
    spec fn done(self,key:Seq<char>,row:V)->Self;
    fn received(&self,key:&str)->(row:Option<V>) ensures row==self.known(key@);
    fn pin(&mut self,scope:&[String])->(r:Result<Self::Pins,V::Fault>) ensures (*final(self),r)==old(self).pinned(scope@);
    fn prepare(&self,key:&str)->(r:Result<V,V::Fault>) ensures r==self.pending(key@);
    fn restore_legacy(&mut self,members:&[String])->(r:Result<(),V::Fault>)
        ensures (*final(self),r)==old(self).legacy_restored(members@);
    fn warn_legacy(&mut self,error:V::Fault)
        ensures *final(self)==old(self).legacy_warned(error);
    fn roots(&mut self,roots:&[String])->(r:Result<(),V::Fault>) ensures (*final(self),r)==old(self).targets(roots@);
    fn plugins(&mut self,members:&[String])->(r:Result<(),V::Fault>) ensures (*final(self),r)==old(self).built_plugins(members@);
    fn save(&mut self,key:&str,row:V,scope:&[String],members:&[String],before:&Self::Pins)->(r:Result<V,V::Fault>)
        ensures (*final(self),r)==old(self).archived(key@,row,scope@,members@,before);
    fn include(&mut self,members:Vec<String>)
        ensures *final(self)==old(self).installed_more(members@),final(self).active()==including(old(self).active(),members@);
    fn remember(&mut self,key:&str,row:&V)
        ensures *final(self)==old(self).kept(key@,*row),final(self).known(key@)==Some(*row);
    fn finish(&mut self,key:&str,row:V) ensures *final(self)==old(self).done(key@,row);
}
}

#[cfg(not(verus_keep_ghost))]
trait Compiler<V: Assignment>: Checkpoint<V> {
    fn received(&self, key: &str) -> Option<V>;
    fn pin(&mut self, scope: &[String]) -> Result<Self::Pins, V::Fault>;
    fn prepare(&self, key: &str) -> Result<V, V::Fault>;
    fn restore_legacy(&mut self, members: &[String]) -> Result<(), V::Fault>;
    fn warn_legacy(&mut self, error: V::Fault);
    fn roots(&mut self, roots: &[String]) -> Result<(), V::Fault>;
    fn plugins(&mut self, members: &[String]) -> Result<(), V::Fault>;
    fn save(
        &mut self,
        key: &str,
        row: V,
        scope: &[String],
        members: &[String],
        before: &Self::Pins,
    ) -> Result<V, V::Fault>;
    fn include(&mut self, members: Vec<String>);
    fn remember(&mut self, key: &str, row: &V);
    fn finish(&mut self, key: &str, row: V);
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn legacy_seed<V:Assignment,W:Compiler<V>>(io:W,enabled:bool,members:Seq<String>)->(W,bool){
    if enabled && missing_member(members,io.active()){
        let (restored,r)=io.legacy_restored(members);
        match r {
            Ok(())=>(restored,true),
            Err(error)=>(restored.legacy_warned(error),false),
        }
    }else{(io,enabled)}
}
spec fn compile_result<V:Assignment,W:Compiler<V>>(io:W,legacy:bool,unit:&V,members:Seq<String>,scope:Seq<String>,before:&W::Pins)
    ->(W,bool,Result<(),V::Fault>){
    let (primary,r)=io.restored(members,true,false);
    if r is Err { (primary,legacy,Err(r->Err_0)) } else {
        let (fallback,r)=primary.restored(members,true,true);
        if r is Err { (fallback,legacy,Err(r->Err_0)) } else {
            let (seeded,enabled)=legacy_seed::<V,W>(fallback,legacy,members);
            let (checked,r)=seeded.confirmed(before,scope);
            if r is Err { (checked,enabled,r) } else {
                let roots=unit.at("roots"@).decoded();
                if roots is Err { (checked,enabled,Err(roots->Err_0)) } else {
                    let (built,r)=checked.targets((roots->Ok_0)@);
                    if r is Err { (built,enabled,r) } else {
                        let (plugins,r)=built.built_plugins(members);
                        if r is Err { (plugins,enabled,r) } else {
                            let (confirmed,r)=plugins.confirmed(before,scope);
                            (confirmed,enabled,r)
                        }
                    }
                }
            }
        }
    }
}
spec fn make_unit<V:Assignment,W:Compiler<V>>(io:W,legacy:bool,key:Seq<char>,unit:&V,members:Seq<String>,scope:Seq<String>,before:&W::Pins)
    ->(W,bool,Result<V,V::Fault>){
    let row=io.pending(key);
    if row is Err { (io,legacy,row) } else {
        let (probed,r)=checkpoint_result::<V,W>(io,key,&(row->Ok_0),members,scope,before);
        match r{
            Err(e)=>(probed,legacy,Err(e)),
            Ok(Some(hit))=>(probed,legacy,Ok(hit)),
            Ok(None)=>{
                let (compiled,enabled,r)=compile_result::<V,W>(probed,legacy,unit,members,scope,before);
                match r{
                    Err(e)=>(compiled,enabled,Err(e)),
                    Ok(())=>{
                        let (saved,r)=compiled.archived(key,row->Ok_0,scope,members,before);
                        match r{
                            Err(e)=>(saved,enabled,Err(e)),
                            Ok(value)=>(saved.chosen(key,value,members).installed_more(members),enabled,Ok(value)),
                        }
                    }
                }
            }
        }
    }
}
spec fn process_unit<V:Assignment,W:Compiler<V>>(io:W,legacy:bool,dag:&V,step:&V)->(W,bool,Result<(),V::Fault>){
    let unit_name=step.at("unit"@).as_name();
    if unit_name is None { (io,legacy,Err(V::diagnostic(INVALID_UNIT@))) } else {
        let key=unit_name.unwrap()@;
        let known=io.known(key);
        if known is Some { (io.done(key,known.unwrap()),legacy,Ok(())) } else {
            let unit=dag.at("units"@).at(key);
            let members=unit.at("members"@).decoded();
            if members is Err { (io,legacy,Err(members->Err_0)) } else {
                let restore=step.at("restore"@).decoded();
                if restore is Err { (io,legacy,Err(restore->Err_0)) } else {
                    let scope=(restore->Ok_0)@;
                    let (loaded,r)=io.restored(scope,false,false);
                    match r{
                        Err(e)=>(loaded,legacy,Err(e)),
                        Ok(false)=>(loaded,legacy,Err(V::diagnostic(MISSING_REQUIRED@))),
                        Ok(true)=>{
                            let (pinned,r)=loaded.pinned(scope);
                            match r{
                                Err(e)=>(pinned,legacy,Err(e)),
                                Ok(before)=>{
                                    let (produced,enabled,r)=make_unit::<V,W>(pinned,legacy,key,unit,(members->Ok_0)@,scope,&before);
                                    match r{
                                        Err(e)=>(produced,enabled,Err(e)),
                                        Ok(row)=>(produced.kept(key,row).done(key,row),enabled,Ok(()))
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
spec fn processed_steps<V:Assignment,W:Compiler<V>>(io:W,legacy:bool,dag:&V,steps:Seq<V>)->(W,bool,Result<(),V::Fault>)
    decreases steps.len()
{
    if steps.len()==0{(io,legacy,Ok(()))}else{
        let (next,enabled,r)=process_unit::<V,W>(io,legacy,dag,&steps[0]);
        if r is Err{(next,enabled,r)}else{processed_steps::<V,W>(next,enabled,dag,steps.drop_first())}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ensures
    (*final(io),*final(legacy))==legacy_seed::<V,W>(*old(io),*old(legacy),members@),
    !*old(legacy) ==> !*final(legacy),
))]
fn seed_legacy<V: Assignment, W: Compiler<V>>(io: &mut W, legacy: &mut bool, members: &[String]) {
    if *legacy && has_missing_member(members, io.installed()) {
        if let Err(error) = io.restore_legacy(members) {
            io.warn_legacy(error);
            *legacy = false;
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(legacy),out)==compile_result::<V,W>(*old(io),*old(legacy),unit,members@,scope@,before),
))]
fn compile_unit<V: Assignment, W: Compiler<V>>(
    io: &mut W,
    legacy: &mut bool,
    unit: &V,
    members: &[String],
    scope: &[String],
    before: &W::Pins,
) -> Result<(), V::Fault> {
    io.restore(members, true, false)?;
    io.restore(members, true, true)?;
    seed_legacy(io, legacy, members);
    io.confirm(before, scope)?;
    let roots = unit.get_field("roots").names()?;
    io.roots(&roots)?;
    io.plugins(members)?;
    io.confirm(before, scope)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(legacy),out)==make_unit::<V,W>(*old(io),*old(legacy),key@,unit,members@,scope@,before),
))]
fn obtain_unit<V: Assignment, W: Compiler<V>>(
    io: &mut W,
    legacy: &mut bool,
    key: &str,
    unit: &V,
    members: Vec<String>,
    scope: &[String],
    before: &W::Pins,
) -> Result<V, V::Fault> {
    let row = io.prepare(key)?;
    if let Some(hit) = try_checkpoint(io, key, &row, &members, scope, before)? {
        return Ok(hit);
    }
    compile_unit(io, legacy, unit, &members, scope, before)?;
    let saved = io.save(key, row, scope, &members, before)?;
    io.select(key, &saved, &members);
    io.include(members);
    Ok(saved)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(legacy),out)==process_unit::<V,W>(*old(io),*old(legacy),dag,step),
))]
fn run_unit<V: Assignment, W: Compiler<V>>(
    io: &mut W,
    legacy: &mut bool,
    dag: &V,
    step: &V,
) -> Result<(), V::Fault> {
    let Some(key) = step.text_field("unit") else {
        return Err(V::problem(INVALID_UNIT));
    };
    if let Some(done) = io.received(key) {
        io.finish(key, done);
        return Ok(());
    }
    let unit = dag.get_field("units").get_field(key);
    let members = unit.get_field("members").names()?;
    let scope = step.get_field("restore").names()?;
    if !io.restore(&scope, false, false)? {
        return Err(V::problem(MISSING_REQUIRED));
    }
    let before = io.pin(&scope)?;
    let row = obtain_unit(io, legacy, key, unit, members, &scope, &before)?;
    io.remember(key, &row);
    io.finish(key, row);
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)=={
        let (end,_,r)=processed_steps::<V,W>(*old(io),legacy,dag,steps@);
        (end,r)
    },
))]
fn run_steps<V: Assignment, W: Compiler<V>>(
    io: &mut W,
    dag: &V,
    steps: &[V],
    legacy: bool,
) -> Result<(), V::Fault> {
    let mut i = 0;
    let mut enabled = legacy;
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(steps@.skip(0),steps@); }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=steps.len(),
            processed_steps::<V,W>(*io,enabled,dag,steps@.skip(i as int))==processed_steps::<V,W>(*old(io),legacy,dag,steps@),
        decreases steps.len()-i,
    ))]
    while i < steps.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let left=steps@.skip(i as int);
            assert(left[0]==steps@[i as int]);
            vstd::assert_seqs_equal!(left.drop_first(),steps@.skip(i+1));
            let (next,next_enabled,r)=process_unit::<V,W>(*io,enabled,dag,&steps@[i as int]);
            assert(processed_steps::<V,W>(*io,enabled,dag,left)==if r is Err{
                (next,next_enabled,r)
            }else{processed_steps::<V,W>(next,next_enabled,dag,steps@.skip(i+1))});
        }
        run_unit(io, &mut enabled, dag, &steps[i])?;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(steps@.skip(i as int),Seq::<V>::empty());}
    Ok(())
}
// save_unit invokes this callback on the packed snapshot before publishing it.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires share.requires(()),check.requires(()),pin.requires(()),
    ensures out==Ok(()) ==> share.ensures((),Ok(())) && check.ensures((),Ok(())) && pin.ensures((),Ok(())),
        out matches Err(e) ==> share.ensures((),Err(e))
            || share.ensures((),Ok(())) && check.ensures((),Err(e))
            || share.ensures((),Ok(())) && check.ensures((),Ok(())) && pin.ensures((),Err(e)),
))]
fn before_cache_write<E, S, C, P>(share: S, check: C, pin: P) -> Result<(), E>
where
    S: FnOnce() -> Result<(), E>,
    C: FnOnce() -> Result<(), E>,
    P: FnOnce() -> Result<(), E>,
{
    share()?;
    check()?;
    pin()
}

const ASSIGNMENT_USAGE: &str = "usage: run-compiler-units PLAN ASSIGNMENT RECEIPTS OUTPUT";
const OUTPUT_EXISTS: &str = "assignment output already exists";
const NO_PARENT: &str = "missing output parent";

struct WorkOrder<V> {
    source: String,
    plan: V,
    inputs: V,
    modules: V,
}

#[cfg(verus_keep_ghost)]
verus! {
trait AssignmentIO<V:Assignment>:Sized {
    type Arg;
    type Path;
    type Scratch;
    spec fn plan_at(self,file:&Self::Arg)->(Self,Result<(String,V),V::Fault>);
    spec fn json_at(self,file:&Self::Arg)->(Self,Result<V,V::Fault>);
    spec fn accepted(self,plan:&V,received:&V)->(Self,Result<V,V::Fault>);
    spec fn restored_inputs(self,plan:&V,order:&V,rows:V)->(Self,Result<V,V::Fault>);
    spec fn checked_dag(self,dag:&V)->(Self,Result<V,V::Fault>);
    spec fn authorized(self)->(Self,Result<(),V::Fault>);
    spec fn absolute_path(self,arg:&Self::Arg)->(Self,Result<Self::Path,V::Fault>);
    spec fn present(self,path:&Self::Path)->(Self,Result<bool,V::Fault>);
    spec fn parent_dir(path:&Self::Path)->Option<Self::Path>;
    spec fn allocated(self,parent:&Self::Path,name:Seq<char>)->(Self,Result<Self::Scratch,V::Fault>);
    spec fn environment(self,key:Seq<char>)->(Self,Option<String>);
    spec fn completed(self,job:&WorkOrder<V>,rows:V,steps:Seq<V>,root:&Self::Scratch,lookup:bool,legacy:bool)->(Self,Result<V,V::Fault>);
    spec fn under(root:&Self::Scratch,name:Seq<char>)->Self::Path;

    fn load(&mut self,file:&Self::Arg)->(r:Result<(String,V),V::Fault>) ensures (*final(self),r)==old(self).plan_at(file);
    fn read_json(&mut self,file:&Self::Arg)->(r:Result<V,V::Fault>) ensures (*final(self),r)==old(self).json_at(file);
    fn validate(&mut self,plan:&V,received:&V)->(r:Result<V,V::Fault>) ensures (*final(self),r)==old(self).accepted(plan,received);
    fn inputs(&mut self,plan:&V,order:&V,rows:V)->(r:Result<V,V::Fault>) ensures (*final(self),r)==old(self).restored_inputs(plan,order,rows);
    fn modules(&mut self,dag:&V)->(r:Result<V,V::Fault>) ensures (*final(self),r)==old(self).checked_dag(dag);
    fn authorize(&mut self)->(r:Result<(),V::Fault>) ensures (*final(self),r)==old(self).authorized();
    fn absolute(&mut self,arg:&Self::Arg)->(r:Result<Self::Path,V::Fault>) ensures (*final(self),r)==old(self).absolute_path(arg);
    fn exists(&mut self,path:&Self::Path)->(r:Result<bool,V::Fault>) ensures (*final(self),r)==old(self).present(path);
    fn parent(path:&Self::Path)->(out:Option<Self::Path>) ensures out==Self::parent_dir(path);
    fn scratch(&mut self,parent:&Self::Path,name:&str)->(r:Result<Self::Scratch,V::Fault>)
        ensures (*final(self),r)==old(self).allocated(parent,name@);
    fn env(&mut self,key:&str)->(out:Option<String>) ensures (*final(self),out)==old(self).environment(key@);
    fn perform(&mut self,job:&WorkOrder<V>,rows:V,steps:&[V],root:&Self::Scratch,lookup:bool,legacy:bool)->(r:Result<V,V::Fault>)
        ensures (*final(self),r)==old(self).completed(job,rows,steps@,root,lookup,legacy);
    fn output(root:&Self::Scratch,name:&str)->(out:Self::Path) ensures out==Self::under(root,name@);
}

spec fn loaded_order<V:Assignment,I:AssignmentIO<V>>(io:I,path:&I::Arg,order:&I::Arg,received:&I::Arg)
    ->(I,Result<(WorkOrder<V>,V),V::Fault>){
    let (a,p)=io.plan_at(path);
    if p is Err{(a,Err(p->Err_0))}else{
        let (source,plan)=p->Ok_0;
        let (b,o)=a.json_at(order);
        if o is Err{(b,Err(o->Err_0))}else{
            let (c,raw)=b.json_at(received);
            if raw is Err{(c,Err(raw->Err_0))}else{
                let (d,valid)=c.accepted(&plan,&(raw->Ok_0));
                if valid is Err{(d,Err(valid->Err_0))}else{
                    let rows=valid->Ok_0;
                    let (e,inputs)=d.restored_inputs(&plan,&(o->Ok_0),rows);
                    if inputs is Err{(e,Err(inputs->Err_0))}else{
                        let (f,modules)=e.checked_dag(plan.at("compiler_dag"@));
                        match modules{
                            Err(err)=>(f,Err(err)),
                            Ok(m)=>(f,Ok((WorkOrder{source,plan,inputs:inputs->Ok_0,modules:m},rows)))
                        }
                    }
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait AssignmentIO<V: Assignment>: Sized {
    type Arg;
    type Path;
    type Scratch;
    fn load(&mut self, file: &Self::Arg) -> Result<(String, V), V::Fault>;
    fn read_json(&mut self, file: &Self::Arg) -> Result<V, V::Fault>;
    fn validate(&mut self, plan: &V, received: &V) -> Result<V, V::Fault>;
    fn inputs(&mut self, plan: &V, order: &V, rows: V) -> Result<V, V::Fault>;
    fn modules(&mut self, dag: &V) -> Result<V, V::Fault>;
    fn authorize(&mut self) -> Result<(), V::Fault>;
    fn absolute(&mut self, arg: &Self::Arg) -> Result<Self::Path, V::Fault>;
    fn exists(&mut self, path: &Self::Path) -> Result<bool, V::Fault>;
    fn parent(path: &Self::Path) -> Option<Self::Path>;
    fn scratch(&mut self, parent: &Self::Path, name: &str) -> Result<Self::Scratch, V::Fault>;
    fn env(&mut self, key: &str) -> Option<String>;
    fn perform(
        &mut self,
        job: &WorkOrder<V>,
        rows: V,
        steps: &[V],
        root: &Self::Scratch,
        lookup: bool,
        legacy: bool,
    ) -> Result<V, V::Fault>;
    fn output(root: &Self::Scratch, name: &str) -> Self::Path;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==loaded_order::<V,I>(*old(io),path,order,received),
))]
fn load_order<V: Assignment, I: AssignmentIO<V>>(
    io: &mut I,
    path: &I::Arg,
    order: &I::Arg,
    received: &I::Arg,
) -> Result<(WorkOrder<V>, V), V::Fault> {
    let (source, plan) = io.load(path)?;
    let order = io.read_json(order)?;
    let raw = io.read_json(received)?;
    let rows = io.validate(&plan, &raw)?;
    let inputs = io.inputs(&plan, &order, rows.copy_row())?;
    let modules = io.modules(plan.get_field("compiler_dag"))?;
    Ok((
        WorkOrder {
            source,
            plan,
            inputs,
            modules,
        },
        rows,
    ))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn authorized_output<V:Assignment,I:AssignmentIO<V>>(io:I,destination:&I::Arg)
    ->(I,Result<(I::Path,I::Scratch),V::Fault>){
    let (a,auth)=io.authorized();
    if auth is Err{(a,Err(auth->Err_0))}else{
        let (b,d)=a.absolute_path(destination);
        if d is Err{(b,Err(d->Err_0))}else{
            let dest=d->Ok_0;
            let (c,exists)=b.present(&dest);
            match exists{
                Err(e)=>(c,Err(e)),
                Ok(true)=>(c,Err(V::diagnostic(OUTPUT_EXISTS@))),
                Ok(false)=>match I::parent_dir(&dest){
                    None=>(c,Err(V::diagnostic(NO_PARENT@))),
                    Some(dir)=>{
                        let (next,result)=c.allocated(&dir,"lean-compiler-units"@);
                        match result{
                            Err(e)=>(next,Err(e)),
                            Ok(root)=>(next,Ok((dest,root)))
                        }
                    }
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),out)==authorized_output::<V,I>(*old(io),destination),
))]
fn open_output<V: Assignment, I: AssignmentIO<V>>(
    io: &mut I,
    destination: &I::Arg,
) -> Result<(I::Path, I::Scratch), V::Fault> {
    io.authorize()?;
    let dest = io.absolute(destination)?;
    if io.exists(&dest)? {
        return Err(V::problem(OUTPUT_EXISTS));
    }
    let Some(parent) = I::parent(&dest) else {
        return Err(V::problem(NO_PARENT));
    };
    let scratch = io.scratch(&parent, "lean-compiler-units")?;
    Ok((dest, scratch))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn lookup_setting(setting:Option<String>)->bool{
    match setting{None=>false,Some(s)=>vstd::utf8::encode_utf8(s@)=="1".spec_bytes()}
}

spec fn executed<V:Assignment,I:AssignmentIO<V>,O:AssignmentOutput<Rows=V,Error=V::Fault,Path=I::Path>>
    (io:I,writer:O,args:Seq<I::Arg>,mode:AssignmentMode)->(I,O,Result<u8,V::Fault>){
    if args.len()!=4{(io,writer,Err(V::diagnostic(ASSIGNMENT_USAGE@)))}else{
        let (loaded,r)=loaded_order::<V,I>(io,&args[0],&args[1],&args[2]);
        if r is Err{(loaded,writer,Err(r->Err_0))}else{
            let (job,rows)=r->Ok_0;
            match worker_steps(&job.plan,&job.inputs,&rows,&job.modules,mode){
                Err(e)=>(loaded,writer,Err(e)),
                Ok(None)=>match replay(&job.plan,&job.inputs,&rows,mode){
                    None=>(loaded,writer,Ok(5)),
                    Some(done)=>{
                        let (opened,result)=authorized_output::<V,I>(loaded,&args[3]);
                        match result{
                            Err(e)=>(opened,writer,Err(e)),
                            Ok((dest,root))=>{
                                let file=I::under(&root,"result.json"@);
                                let (written,linked)=published(writer,&done,job.source@,&file,&dest);
                                match linked{
                                    Err(e)=>(opened,written,Err(e)),
                                    Ok(())=>(opened,written,Ok(0))
                                }
                            }
                        }
                    }
                },
                Ok(Some(steps))=>{
                    let (opened,result)=authorized_output::<V,I>(loaded,&args[3]);
                    if result is Err{(opened,writer,Err(result->Err_0))}else{
                        let (dest,root)=result->Ok_0;
                        let (configured,lookup)=match mode {
                            AssignmentMode::Direct=>{
                                let (updated,setting)=opened.environment("LEAN_COMPILER_UNIT_LOOKUP"@);
                                (updated,lookup_setting(setting))
                            },
                            AssignmentMode::Legacy{lookup}=>(opened,lookup),
                        };
                        let (ran,result)=configured.completed(&job,rows,steps@,&root,lookup,mode is Legacy);
                        match result{
                            Err(e)=>(ran,writer,Err(e)),
                            Ok(completed)=>{
                                let file=I::under(&root,"result.json"@);
                                let (written,linked)=published(writer,&completed,job.source@,&file,&dest);
                                match linked{
                                    Err(e)=>(ran,written,Err(e)),
                                    Ok(())=>(ran,written,Ok(0))
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}
}

// Exit 5 hands the whole assignment back to the other worker. No worker
// authorization, scratch allocation, cache write or output can precede it.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(io),*final(writer),out)==executed::<V,I,O>(*old(io),*old(writer),args@,mode),
    out==Ok(5) ==> *final(writer)==*old(writer) && args.len()==4 &&
        *final(io)==loaded_order::<V,I>(*old(io),&args@[0],&args@[1],&args@[2]).0,
))]
fn execute<V, I, O>(
    io: &mut I,
    writer: &mut O,
    args: &[I::Arg],
    mode: AssignmentMode,
) -> Result<u8, V::Fault>
where
    V: Assignment,
    I: AssignmentIO<V>,
    O: AssignmentOutput<Rows = V, Error = V::Fault, Path = I::Path>,
{
    if args.len() != 4 {
        return Err(V::problem(ASSIGNMENT_USAGE));
    }
    let (job, rows) = load_order(io, &args[0], &args[1], &args[2])?;
    let Some(steps) = preflight(&job.plan, &job.inputs, &rows, &job.modules, mode)? else {
        let Some(done) = replay_receipts(&job.plan, &job.inputs, &rows, mode) else {
            return Ok(5);
        };
        let (dest, scratch) = open_output(io, &args[3])?;
        let file = I::output(&scratch, "result.json");
        publish_assignment(writer, &done, &job.source, &file, &dest)?;
        return Ok(0);
    };
    let (dest, scratch) = open_output(io, &args[3])?;
    let lookup = match mode {
        AssignmentMode::Direct => match io.env("LEAN_COMPILER_UNIT_LOOKUP") {
            None => false,
            Some(value) => {
                crate::publication_policy::equal_bytes(value.as_str().as_bytes(), "1".as_bytes())
            }
        },
        AssignmentMode::Legacy { lookup } => lookup,
    };
    let completed = io.perform(&job, rows, steps, &scratch, lookup, legacy_mode(mode))?;
    let file = I::output(&scratch, "result.json");
    publish_assignment(writer, &completed, &job.source, &file, &dest)?;
    Ok(0)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{checked as receipts, pending_unit, restore_inputs};
    use crate::module_promotion::runtime::{
        ArchivePlan, MemberRequest, Scratch, apply_historical_restore, apply_restore,
        apply_restore_with_actions_cache,
        checked_compiler_plan, field, plugin_paths, save_unit, share_snapshot, verify_checkout,
    };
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

    impl Assignment for Value {
        // verus-boundary da7d73c6cfb9ae08e457016c099b797d5642215ae363d0f449724e1d09d1255d Convert the verified receipt map directly to a JSON object.
        fn wrap(values: Self::Assets) -> Self {
            Value::Object(values)
        }
        // verus-boundary 58c334a632e9d8f6712f767af8433dbfdf57939916802c64af2ead1105a55e7f Use the existing serde_json decoder for each ordered assignment string array.
        fn names(&self) -> Result<Vec<String>> {
            names(self)
        }
        // verus-boundary 0d9c1a0ad754a6b7927dac7e2f13b7bc552ad305f1f313bbeceefea4127cc5cd Observe the original JSON object kind without accepting other collections.
        fn has_fields(&self) -> bool {
            self.as_object().is_some_and(|fields| !fields.is_empty())
        }
    }

    #[test]
    fn only_a_complete_valid_assignment_may_select_the_legacy_worker() {
        let plan = json!({"compiler_dag":{"coherent":true,"units":{
            "u":{"members":["C","A.B"],"roots":["A.B","C","A.B"]},
            "v":{"members":["D"],"roots":["D"]}}}});
        let inputs = json!({"steps":[{"unit":"done"},{"unit":"u","restore":["B"]},{"unit":"v","restore":[]}]});
        let rows = json!({"done":null});
        let modules = json!({"A.B":{"extra_builds":[]},"B":{"extra_builds":[]},"C":{"extra_builds":[]},"D":{"extra_builds":[]}});
        let steps = preflight(&plan, &inputs, &rows, &modules, AssignmentMode::Direct)
            .unwrap()
            .unwrap();
        assert!(std::ptr::eq(
            steps,
            inputs["steps"].as_array().unwrap().as_slice()
        ));
        for key in ["C", "A.B", "B", "D"] {
            let mut altered = modules.clone();
            altered[key]["extra_builds"] = json!(["native"]);
            assert!(
                preflight(&plan, &inputs, &rows, &altered, AssignmentMode::Direct)
                    .unwrap()
                    .is_none(),
                "{key}"
            );
        }
        for flag in [json!(false), json!(0), json!("true"), Value::Null] {
            let mut other = plan.clone();
            other["compiler_dag"]["coherent"] = flag;
            assert!(
                preflight(&other, &inputs, &rows, &modules, AssignmentMode::Direct)
                    .unwrap()
                    .is_none()
            );
        }
        let mut other = plan.clone();
        other["legacy"] = json!(false);
        assert!(
            preflight(&other, &inputs, &rows, &modules, AssignmentMode::Direct)
                .unwrap()
                .is_none()
        );
        other["legacy"] = Value::Null;
        assert!(
            preflight(&other, &inputs, &rows, &modules, AssignmentMode::Direct)
                .unwrap()
                .is_some()
        );
        let mut special = modules.clone();
        special["C"]["extra_builds"] = json!([true]);
        for key in ["A.B", "B", "D"] {
            let mut invalid = special.clone();
            invalid[key]["extra_builds"] = Value::Null;
            assert_eq!(
                preflight(&plan, &inputs, &rows, &invalid, AssignmentMode::Direct)
                    .unwrap_err()
                    .to_string(),
                "invalid backend list"
            );
        }
        let mut bad = inputs.clone();
        bad["steps"][2]["unit"] = json!(false);
        assert_eq!(
            preflight(&plan, &bad, &rows, &special, AssignmentMode::Direct)
                .unwrap_err()
                .to_string(),
            "invalid unit"
        );
    }
    #[test]
    fn preflight_preserves_root_and_restore_error_priority() {
        let empty = json!({});
        let plan = json!({"compiler_dag":{"coherent":false,"units":{"u":{"members":["A..B"],"roots":["A..B"]}}}});
        for (steps, msg) in [
            (json!(null), "missing compiler assignment"),
            (json!([]), "empty compiler assignment"),
            (json!([{}]), "invalid unit"),
            (
                json!([{"unit":"u","restore":[]}]),
                "invalid compiler module",
            ),
        ] {
            assert_eq!(
                preflight(
                    &plan,
                    &json!({"steps":steps}),
                    &empty,
                    &empty,
                    AssignmentMode::Direct
                )
                .unwrap_err()
                .to_string(),
                msg
            );
        }
        let input = json!({"steps":[{"unit":"u","restore":false}]});
        let err = preflight(&plan, &input, &empty, &empty, AssignmentMode::Direct)
            .unwrap_err()
            .to_string();
        assert!(err.starts_with("invalid type: boolean"), "{err}");
        for roots in [json!([]), json!(["A..B", "outside"])] {
            let mut plan = plan.clone();
            plan["compiler_dag"]["units"]["u"]["roots"] = roots;
            assert_eq!(
                preflight(&plan, &input, &empty, &empty, AssignmentMode::Direct)
                    .unwrap_err()
                    .to_string(),
                "invalid compiler roots"
            );
        }
        let mut plan = plan.clone();
        plan["compiler_dag"]["units"]["u"] = json!({"members":["A"],"roots":["A"]});
        let input = json!({"steps":[{"unit":"u","restore":["M."]}]});
        assert_eq!(
            preflight(&plan, &input, &empty, &empty, AssignmentMode::Direct)
                .unwrap_err()
                .to_string(),
            "invalid backend list"
        );
        let modules = json!({"A":{"extra_builds":["native"]}});
        assert_eq!(
            preflight(&plan, &input, &empty, &modules, AssignmentMode::Direct)
                .unwrap_err()
                .to_string(),
            "invalid compiler module"
        );
    }

    #[test]
    fn legacy_handoff_preflight_keeps_the_existing_validation_order() {
        let legacy = AssignmentMode::Legacy { lookup: false };
        let mut plan = json!({
            "compiler_dag":{"coherent":true,"units":{"u":{"members":["A"],"roots":["A"]}}},
            "legacy":{"targets":{"A":{"key":"historical"}}}
        });
        let inputs = json!({"steps":[{"unit":"u","restore":["B"]}]});
        let rows = json!({});
        let mut modules = json!({"A":{"extra_builds":[]},"B":{"extra_builds":[]}});
        assert!(
            preflight(&plan, &inputs, &rows, &modules, legacy)
                .unwrap()
                .is_some()
        );
        assert!(
            preflight(&plan, &inputs, &rows, &modules, AssignmentMode::Direct)
                .unwrap()
                .is_none()
        );
        for unsupported in [
            json!(null),
            json!(false),
            json!({}),
            json!([{}]),
            json!("object"),
        ] {
            let mut other = plan.clone();
            other["legacy"] = unsupported;
            assert!(
                preflight(&other, &inputs, &rows, &modules, legacy)
                    .unwrap()
                    .is_none()
            );
        }
        plan["compiler_dag"]["coherent"] = json!(false);
        assert!(
            preflight(&plan, &inputs, &rows, &modules, legacy)
                .unwrap()
                .is_none()
        );
        plan["compiler_dag"]["coherent"] = json!(true);
        for member in ["A", "B"] {
            let mut other = modules.clone();
            other[member]["extra_builds"] = json!(["native"]);
            assert!(
                preflight(&plan, &inputs, &rows, &other, legacy)
                    .unwrap()
                    .is_none()
            );
        }
        modules["A"]["extra_builds"] = json!(["native"]);
        modules["B"]["extra_builds"] = Value::Null;
        assert_eq!(
            preflight(&plan, &inputs, &rows, &modules, legacy)
                .unwrap_err()
                .to_string(),
            "invalid backend list"
        );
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

    struct TraceFiles<F> {
        open: F,
        values: BTreeMap<PathBuf, Value>,
    }

    impl<F, R> Traces<Value> for TraceFiles<F>
    where
        F: FnMut(&std::path::Path) -> std::io::Result<R>,
        R: std::io::Read,
    {
        type Path = PathBuf;
        // verus-boundary a6623e06562af0fa986034aafcaeaeaffeb1adeeca5173b17012bc6e7982b8f1 Read the required build directory from the module JSON through field.
        fn root(module: &Value) -> Result<&str> {
            field(module, "build")
        }
        // verus-boundary 26dc5818191a505d57486c20c318bc047de805be50cc23a3a84773e8d7a751f2 Decode the original shared_builds array through names.
        fn shared(value: &Value) -> Result<Vec<String>> {
            names(value)
        }
        // verus-boundary 595beb5954b85536842133c2cc577e83164c9047a311bc6220f24116985eeebf Format the native Lean trace stem by replacing module dots with path separators.
        fn stem(name: &str) -> String {
            name.replace('.', "/") + ".trace"
        }
        // verus-boundary 8950ba4af72bafa5d79de9eeda230570da17178eedf3ec1f74c1700df74c04c8 Join one output directory and Lean trace stem under the Lake build directory using PathBuf.
        fn lean(dir: &str, stem: &str) -> PathBuf {
            PathBuf::from(".lake/build").join(PathBuf::from(dir).join("lib/lean").join(stem))
        }
        // verus-boundary e44103b99992a0ee2affd42796781bc833788b95cec7b362e819bf932db2b186 Borrow the existing platform plugin output enumeration in its BTreeSet traversal order.
        fn plugins(name: &str, root: &str, portable: bool) -> Vec<String> {
            plugin_paths(name, root, portable).into_iter().collect()
        }
        // verus-boundary 4c577c564023c81a861c4bac6315ada5eafec9cd757d231f7a4cb65e15baf489 Join a selected plugin trace path under the Lake build directory.
        fn file(path: &str) -> PathBuf {
            PathBuf::from(".lake/build").join(path)
        }
        // verus-boundary a1bbe386cb813953a92eda2a543ecbf6a8b55f726a54882c9d6b2ebc641df144 Open the requested trace and parse one JSON value, forwarding native failures.
        fn read(&mut self, path: &PathBuf) -> Result<Value> {
            Ok(serde_json::from_reader((self.open)(path)?)?)
        }
        // verus-boundary fdaddec2d31156f94c468f396a4cf352ee327629d68e18e898ce21078388bfcc Write the selected pair into the native path map with the original JSON array encoding.
        fn record(&mut self, path: &PathBuf, hash: &Value, outputs: &Value) {
            self.values.insert(path.clone(), json!([hash, outputs]));
        }
    }

    // verus-boundary 9cf1e96ae1c53d0a5946d5220ffa4fb93e8482e790b7f0e5c01d7bed00d11113 Bind the trace reader and an empty native map to collect_traces, returning the collected map on success.
    fn traces_from<R: std::io::Read>(
        modules: &Value,
        scope: &[String],
        open: impl FnMut(&std::path::Path) -> std::io::Result<R>,
    ) -> Result<BTreeMap<PathBuf, Value>> {
        let mut io = TraceFiles {
            open,
            values: BTreeMap::new(),
        };
        collect_traces(&mut io, modules, scope)?;
        Ok(io.values)
    }

    // verus-boundary 58f049bb50ed48cc56cf423bdcfe3bababf9e4481727241b8efa8ca7ad872d82 Bind the original native File opener to the trace reader.
    fn trace_identities(modules: &Value, scope: &[String]) -> Result<BTreeMap<PathBuf, Value>> {
        traces_from(modules, scope, |path| fs::File::open(path))
    }

    #[test]
    fn trace_reads_primaries_shared_roots_and_only_plugin_traces_in_order() {
        use std::io::Cursor;
        let modules = json!({
            "A.B":{"build":".","shared_builds":["z","x","z"],"plugin_input":true},
            "Side":{"build":"private","shared_builds":[],"plugin_input":1}
        });
        let mut paths = Vec::new();
        let ids = traces_from(&modules, &["A.B".to_owned(), "Side".to_owned()], |path| {
            paths.push(path.to_owned());
            let n = paths.len();
            Ok(Cursor::new(
                json!({"depHash":n,"outputs":[n,{"x":false}],"other":n}).to_string(),
            ))
        })
        .unwrap();
        let expected = [
            ".lake/build/./lib/lean/A/B.trace",
            ".lake/build/z/lib/lean/A/B.trace",
            ".lake/build/x/lib/lean/A/B.trace",
            ".lake/build/z/lib/lean/A/B.trace",
            ".lake/build/ir/A/B.c.o.export.trace",
            ".lake/build/private/lib/lean/Side.trace",
        ]
        .map(PathBuf::from);
        assert_eq!(paths, expected);
        assert_eq!(ids.len(), 5);
        for (path, n) in expected.iter().zip([1, 4, 3, 4, 5, 6]) {
            assert_eq!(ids[path], json!([n,[n,{"x":false}]]));
        }
        let init = "OmegaChecks.InitCompiler";
        let modules = json!({(init):{"build":"root","shared_builds":[],"plugin_input":true}});
        let mut paths = Vec::new();
        let result = traces_from(&modules, &[init.into()], |path| {
            paths.push(path.to_owned());
            Ok(Cursor::new(br#"{"depHash":null,"outputs":null}"#))
        })
        .unwrap();
        let mut expected = vec![
            PathBuf::from(".lake/build/root/lib/lean/OmegaChecks/InitCompiler.trace"),
            PathBuf::from(".lake/build/root/ir/OmegaChecks/InitCompiler.c.o.export.trace"),
        ];
        let ext = std::env::consts::DLL_EXTENSION;
        if matches!(ext, "so" | "dylib" | "dll") {
            let prefix = if ext == "dll" { "" } else { "lib" };
            expected.push(PathBuf::from(format!(
                ".lake/build/root/lib/{prefix}trureturing_OmegaChecks_InitCompiler.{ext}.trace"
            )));
        }
        assert_eq!(paths, expected);
        assert!(result.values().all(|id| *id == json!([null, null])));
        for (file, expected) in [
            ("x.trace", true),
            (".trace", true),
            ("trace", false),
            ("x.trace.hash", false),
            ("x.otrace", false),
            ("é.trace", true),
        ] {
            assert_eq!(is_trace(file), expected, "{file}");
        }
    }

    #[test]
    fn trace_failure_stops_before_later_inputs_and_preserves_the_first_diagnostic() {
        use std::io::Cursor;
        let modules = json!({"A":{"build":".","shared_builds":["first","last"]},"B":{"build":"."}});
        let no_open = |_: &std::path::Path| -> std::io::Result<Cursor<Vec<u8>>> {
            panic!("unexpected trace open")
        };
        assert!(traces_from(&modules, &[], no_open).unwrap().is_empty());
        assert_eq!(
            traces_from(&modules, &["Unknown".into()], no_open)
                .unwrap_err()
                .to_string(),
            "invalid build"
        );
        assert!(
            traces_from(&modules, &["B".into()], no_open)
                .unwrap_err()
                .to_string()
                .starts_with("invalid type: null")
        );
        for (data, expected) in [
            (None, "access denied"),
            (Some("!"), "expected value"),
            (Some("{}"), "missing dependency hash"),
            (Some(r#"{"outputs":[]}"#), "missing dependency hash"),
            (Some(r#"{"depHash":"d"}"#), "missing trace outputs"),
        ] {
            let mut count = 0;
            let err = traces_from(&modules, &["A".into(), "Unknown".into()], |path| {
                count += 1;
                if count == 1 {
                    return Ok(Cursor::new(r#"{"depHash":"first","outputs":[]}"#));
                }
                assert_eq!(
                    path,
                    std::path::Path::new(".lake/build/first/lib/lean/A.trace")
                );
                data.map(Cursor::new)
                    .ok_or_else(|| std::io::Error::other("access denied"))
            })
            .unwrap_err()
            .to_string();
            assert!(err.starts_with(expected), "{err}");
            assert_eq!(count, 2);
        }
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

    // verus-boundary 6cd787afb20af8d715937b8151f671cbcaec0177228a715ae600368940bea3a5 Bind the module JSON and process callback to the verified build_roots loop.
    pub(crate) fn build_roots(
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
    struct HistoricalBuilder<'a>(&'a Value);

    impl HistoricalBuild<Value> for HistoricalBuilder<'_> {
        // verus-boundary 0536d5ac7935d543700b9cb62e4296ad6f6aed24bfdfd1358feac37fbd39dba9 Decode the rebuild array emitted by the verified archive reader.
        fn rebuild_names(data: &Value) -> Result<Vec<String>> {
            names(&data["rebuild"])
        }

        // verus-boundary b76b535420046f0209a9af271eae8e7c2a294900b3edd4d61bc01769291bfadb Write the original rebuild diagnostic and bind Lake's process status to the existing root launcher.
        fn build(&mut self, members: &[String]) -> Result<()> {
            eprintln!(
                "Rebuilding {} unavailable compiler checkpoint members from source",
                members.len()
            );
            build_roots(self.0, members, Command::status)
        }

        // verus-boundary c662c421484e2532fe3e5f95989aeaf95dc17eedcf515c48aed8d20f078234ad Supply the real process callback to the verified ordinary plugin facet selection.
        fn build_facets(&mut self, members: &[String]) -> Result<()> {
            build_plugins(self.0, members, PluginCommand(Command::status))
        }

        // verus-boundary 0873aaf2ad99774bcb846cf3d9caaffd71473fe0fc83c499e514b17dc05bed56 Verify the rebuilt members through the original compiler file inventory and backend hashes in a scoped private snapshot.
        fn verify(&mut self, members: &[String]) -> Result<()> {
            let lake = std::path::Path::new(".lake");
            let scratch = Scratch::named(lake, "lean-compiler-check")?;
            let members: Vec<Value> = members.iter().cloned().map(Value::String).collect();
            crate::module_promotion::runtime::pack_manifest(
                &lake.join("build"), &scratch, self.0, &members,
            )?;
            Ok(())
        }
    }

    // verus-boundary ee3a3c7aa06cc2a4529e38253eeedc39b761ae103eca46740f5a896459a2673a Bind the historical lane's original archive and filesystem adapters to restore_historical.
    pub(crate) fn install_historical(
        archive: &ArchivePlan,
        modules: &Value,
        installed: &mut Vec<String>,
        members: &[String],
    ) -> Result<usize> {
        restore_historical(
            &mut Installer {
                plan: archive,
                modules,
                restore: apply_historical_restore,
            },
            &mut HistoricalBuilder(modules),
            modules,
            installed,
            members,
        )
    }

    #[cfg(test)]
    mod historical_install_tests {
        use super::*;

        #[derive(Default)]
        struct RebuildProbe {
            calls: Vec<&'static str>,
            fail: Option<&'static str>,
        }

        impl RebuildProbe {
            fn observe(&mut self, op: &'static str, names: &[String]) -> Result<()> {
                assert_eq!(names, ["Conflict", "Miss"]);
                self.calls.push(op);
                if self.fail == Some(op) {
                    return Err(op.into());
                }
                Ok(())
            }
        }

        impl HistoricalBuild<Value> for RebuildProbe {
            fn rebuild_names(data: &Value) -> Result<Vec<String>> {
                HistoricalBuilder::rebuild_names(data)
            }

            fn build(&mut self, names: &[String]) -> Result<()> {
                self.observe("Lake", names)
            }

            fn build_facets(&mut self, names: &[String]) -> Result<()> {
                self.observe("facets", names)
            }

            fn verify(&mut self, names: &[String]) -> Result<()> {
                self.observe("verify", names)
            }
        }

        fn modules() -> Value {
            let normal = json!({"extra_builds":[],"shared_builds":[]});
            json!({"Hit":normal,"Conflict":normal,"Miss":normal})
        }

        #[test]
        fn historical_lane_restores_hits_and_counts_only_verified_rebuilds() -> Result<()> {
            let plan = archive();
            let modules = modules();
            for hot in [false, true] {
                let mut io = RebuildProbe::default();
                let mut installed = vec!["Old".to_owned()];
                let members = ["Hit", "Conflict", "Miss"].map(str::to_owned);
                let mut restore = Installer {
                    plan: &plan,
                    modules: &modules,
                    restore: |_: &ArchivePlan, _: &Value, request: MemberRequest| -> Result<Option<Value>> {
                        assert_eq!(request.members, members);
                        assert_eq!(request.installed, ["Old"]);
                        assert!(!request.candidates && !request.fallbacks);
                        Ok(Some(if hot {
                            json!({"installed":["Old","Hit","Conflict","Miss"],"skipped":[],"rebuild":[]})
                        } else {
                            json!({"installed":["Old","Hit"],"skipped":[],"rebuild":["Conflict","Miss"]})
                        }))
                    },
                };
                assert_eq!(
                    restore_historical(&mut restore, &mut io, &modules, &mut installed, &members)?,
                    if hot { 0 } else { 2 },
                );
                assert_eq!(installed, ["Old", "Hit", "Conflict", "Miss"]);
                assert_eq!(io.calls.as_slice(), if hot { &[][..] } else { &["Lake", "facets", "verify"][..] });
            }
            Ok(())
        }

        #[test]
        fn historical_lane_stops_on_restore_build_and_output_errors() {
            let plan = archive();
            let members = ["Hit", "Conflict", "Miss"].map(str::to_owned);
            let restored = json!({"installed":["Old","Hit"],"skipped":[],"rebuild":["Conflict","Miss"]});
            for (data, restore_error, fail, special, expected, calls) in [
                (None, Some("invalid compiler cache payload"), None, None, "invalid compiler cache payload", &[][..]),
                (None, None, None, None, HISTORICAL_RESTORE, &[][..]),
                (Some(json!({"installed":["Old"],"skipped":["Hit"],"rebuild":[]})), None, None, None, HISTORICAL_SKIPPED, &[][..]),
                (Some(restored.clone()), None, None, Some("extra_builds"), HISTORICAL_OUTPUTS, &[][..]),
                (Some(restored.clone()), None, None, Some("shared_builds"), HISTORICAL_OUTPUTS, &[][..]),
                (Some(restored.clone()), None, Some("Lake"), None, "Lake", &["Lake"][..]),
                (Some(restored.clone()), None, Some("facets"), None, "facets", &["Lake","facets"][..]),
                (Some(restored.clone()), None, Some("verify"), None, "verify", &["Lake","facets","verify"][..]),
            ] {
                let mut modules = modules();
                if let Some(field) = special {
                    modules["Miss"][field] = json!(["overlay"]);
                }
                let mut restore = Installer {
                    plan: &plan,
                    modules: &modules,
                    restore: |_: &ArchivePlan, _: &Value, _: MemberRequest| -> Result<Option<Value>> {
                        match restore_error {
                            Some(error) => Err(error.into()),
                            None => Ok(data.clone()),
                        }
                    },
                };
                let mut io = RebuildProbe { fail, ..RebuildProbe::default() };
                let mut installed = vec!["Old".to_owned()];
                let error = restore_historical(&mut restore, &mut io, &modules, &mut installed, &members)
                    .unwrap_err();
                assert_eq!(error.to_string(), expected);
                assert_eq!(installed, ["Old"]);
                assert_eq!(io.calls.as_slice(), calls);
            }
        }

        #[test]
        fn historical_lane_real_reader_rejects_missing_owner_before_external_io() -> Result<()> {
            let mut plan = archive();
            plan.dag = json!({"coherent":false});
            let modules = modules();
            let mut installed = Vec::new();
            assert_eq!(install_historical(&plan, &modules, &mut installed, &[])?, 0);
            let error = install_historical(&plan, &modules, &mut installed, &["Miss".into()])
                .unwrap_err();
            assert_eq!(error.to_string(), "missing compiler receipt for Miss");
            assert!(installed.is_empty());
            Ok(())
        }
    }

    type RestoreArchive = fn(&ArchivePlan, &Value, MemberRequest) -> Result<Option<Value>>;

    // verus-boundary 9bb51de7b85b3da0738e75421c4ac7ff6c055ca9d43487436d58037cbc717670 Bind the existing environment-backed archive transport to the ordinary module installer.
    pub(crate) fn install(
        plan: &ArchivePlan,
        modules: &Value,
        installed: &mut Vec<String>,
        members: &[String],
        candidates: bool,
        fallbacks: bool,
    ) -> Result<bool> {
        install_with(
            plan,
            modules,
            installed,
            members,
            candidates,
            fallbacks,
            apply_restore,
        )
    }

    // verus-boundary 214e4def1ca0bf0b57e331d5778b0b25dc85f5c21ab053a77fefd4a1d119ac82 Bind the selected archive reader to the existing member install path.
    fn install_with(
        plan: &ArchivePlan,
        modules: &Value,
        installed: &mut Vec<String>,
        members: &[String],
        candidates: bool,
        fallbacks: bool,
        restore: RestoreArchive,
    ) -> Result<bool> {
        restore_members(
            &mut Installer {
                plan,
                modules,
                restore,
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

    impl<'a> Pinned<'a> for BTreeMap<PathBuf, Value> {
        type Key = PathBuf;
        type Value = Value;
        type Iter = std::collections::btree_map::Iter<'a, PathBuf, Value>;
        // verus-boundary 8f6b34d334173741764f03abd5d3c26256daf2c46238488665f07dcdee4ee739 Start the original native BTreeMap iterator in path order.
        fn start(&'a self) -> Self::Iter {
            self.iter()
        }
        // verus-boundary 13e8193aa35aef4a8888196cc763c5cc6d92774891e013896fd0865ae728a16e Read the next path and identity from the native iterator.
        fn next(it: &mut Self::Iter) -> Option<(&'a Self::Key, &'a Self::Value)> {
            it.next()
        }
        // verus-boundary 88c5b60b4c172c0a478f317de8679f99e7f9fef8567ccb5829e2486516496abb Use the native BTreeMap entry and or_insert_with to borrow the first recorded identity.
        fn pin<'b>(&'b mut self, key: &Self::Key, id: &Self::Value) -> &'b Self::Value {
            self.entry(key.clone()).or_insert_with(|| id.clone())
        }
        // verus-boundary 42548b552ecac5e42d71d17ecfd03796e74c9cdbfcf21cec6d71fa57760929f7 Compare the two native serde_json identities without type coercion.
        fn equal(a: &Self::Value, b: &Self::Value) -> bool {
            a == b
        }
        // verus-boundary b8b9ef36ef01af937018873cdf15bbe7dfc1789968db8e592b8946fe1834412f Use equality of the complete native trace maps, including keys and JSON values.
        fn same(&self, other: &Self) -> bool {
            self == other
        }
    }
    #[test]
    fn changed_prerequisites_stop_at_the_first_conflict() {
        let a = PathBuf::from("a.trace");
        let b = PathBuf::from("b.trace");
        let z = PathBuf::from("z.trace");
        let before = BTreeMap::from([
            (a.clone(), json!(["a", []])),
            (b.clone(), json!(["b", []])),
            (z.clone(), json!(["z", []])),
        ]);
        let mut pinned = BTreeMap::from([(b.clone(), json!(["b", ["other"]]))]);
        let err = pin_traces(&mut pinned, &before).unwrap_err();
        assert_eq!(err, "compiler prerequisite changed between assignments");
        assert_eq!(pinned.len(), 2);
        assert_eq!(pinned[&a], before[&a]);
        assert_eq!(pinned[&b], json!(["b", ["other"]]));
        assert!(!pinned.contains_key(&z));
        pinned.clear();
        pin_traces(&mut pinned, &before).unwrap();
        pin_traces(&mut pinned, &before).unwrap();
        assert_eq!(pinned, before);
        unchanged(&before, &pinned).unwrap();
        for id in [Some(json!(["a0", []])), Some(json!(["a", ["extra"]])), None] {
            let mut after = before.clone();
            match id {
                Some(value) => {
                    after.insert(a.clone(), value);
                }
                None => {
                    after.remove(&a);
                }
            }
            assert_eq!(
                unchanged(&before, &after).unwrap_err(),
                "Lake changed a pinned compiler prerequisite"
            );
        }
    }

    struct Output<W, C, L> {
        write: W,
        check: C,
        link: L,
    }
    impl<W, C, L> AssignmentOutput for Output<W, C, L>
    where
        W: FnMut(&PathBuf, &[u8]) -> std::io::Result<()>,
        C: FnMut(&str) -> Result<()>,
        L: FnMut(&PathBuf, &PathBuf) -> std::io::Result<()>,
    {
        type Error = Box<dyn std::error::Error>;
        type Rows = Value;
        type Path = PathBuf;
        // verus-boundary 42f4b678fa3e7ba834dfb4e53d210bbffd5db280b6eb88a26930dfdd84ef2737 Serialize the final JSON object through the original compact serde_json encoder.
        fn encode(rows: &Value) -> Result<Vec<u8>> {
            Ok(serde_json::to_vec(rows)?)
        }
        // verus-boundary 5ac181f1f9f745496f62bda242a6a2eeb352f983c14c3dda9502eb9389d634bf Forward the scratch path and serialized bytes to the supplied file writer.
        fn write(&mut self, path: &PathBuf, bytes: &[u8]) -> Result<()> {
            Ok((self.write)(path, bytes)?)
        }
        // verus-boundary 460094ae2da19b7a95ef3e1331f52ef463228a7ae3e97de51afe5b057982464b Forward the pinned source to the existing checkout verifier.
        fn verify(&mut self, source: &str) -> Result<()> {
            (self.check)(source)
        }
        // verus-boundary bccc78d43570a96bdd28178fdb9bff594fcb44819453de031b7321fdc34cbbe0 Forward the exact scratch and destination paths to the hard link operation.
        fn link(&mut self, path: &PathBuf, dest: &PathBuf) -> Result<()> {
            Ok((self.link)(path, dest)?)
        }
    }

    #[test]
    fn finish_links_the_exact_receipt_only_after_checkout_verification() {
        use std::cell::RefCell;
        let source = "source";
        let file = PathBuf::from("scratch/result.json");
        let dest = PathBuf::from("output");
        let rows = json!({"a":{"extra":true}});
        for (fail, expected) in [
            ("write", vec!["write"]),
            ("verify", vec!["write", "verify"]),
            ("link", vec!["write", "verify", "link"]),
            ("", vec!["write", "verify", "link"]),
        ] {
            let events = RefCell::new(Vec::new());
            let mut io = Output {
                write: |path: &PathBuf, data: &[u8]| {
                    assert_eq!(path, &file);
                    assert_eq!(data, br#"{"a":{"extra":true}}"#);
                    events.borrow_mut().push("write");
                    if fail == "write" {
                        return Err(std::io::Error::other("write"));
                    }
                    Ok(())
                },
                check: |s: &str| -> Result<()> {
                    assert_eq!(s, source);
                    events.borrow_mut().push("verify");
                    if fail == "verify" {
                        return Err("verify".into());
                    }
                    Ok(())
                },
                link: |from: &PathBuf, to: &PathBuf| {
                    assert_eq!((from, to), (&file, &dest));
                    events.borrow_mut().push("link");
                    if fail == "link" {
                        return Err(std::io::Error::other("link"));
                    }
                    Ok(())
                },
            };
            let out = publish_assignment(&mut io, &rows, source, &file, &dest);
            assert_eq!(events.into_inner(), expected);
            let mut stderr = Vec::new();
            let status = finish_assignment(out.map(|_| 0u8), 1, |e| stderr.push(e.to_string()));
            if fail.is_empty() {
                assert_eq!(status, 0);
                assert!(stderr.is_empty());
            } else {
                assert_eq!(status, 1);
                assert_eq!(stderr, [fail]);
            }
        }
        assert_eq!(
            finish_assignment(Ok::<_, &str>(5), 1, |_| panic!("unexpected failure")),
            5
        );
        assert_eq!(
            execute(&[], AssignmentMode::Direct).unwrap_err().to_string(),
            "usage: run-compiler-units PLAN ASSIGNMENT RECEIPTS OUTPUT"
        );
    }

    struct Workspace<'a, L> {
        plan: &'a Value,
        rows: Value,
        completed: Value,
        modules: &'a Value,
        selected: ArchivePlan,
        installed: Vec<String>,
        pinned: BTreeMap<PathBuf, Value>,
        lookup: bool,
        bound: bool,
        restore_archive: RestoreArchive,
        legacy_session: Option<crate::legacy_frames::runtime::Session>,
        io: L,
    }
    impl<L: Lookup<Value>> Checkpoint<Value> for Workspace<'_, L> {
        type Pins = BTreeMap<PathBuf, Value>;
        // verus-boundary 6323bd0e404e010a616e610c53ac6499e302b26415cbae1be7db9f9183f8991f Borrow the native current installation list.
        fn installed(&self) -> &[String] {
            &self.installed
        }
        // verus-boundary 42180abcab9bcf53c3733a9eab97fa6d29033c30fdfb4f551f68187fab9e183a Bind the checked late_address path to the worker lookup flag and original transport.
        fn lookup(&mut self, row: Value) -> Result<Option<Value>> {
            late_address(row, &mut self.lookup, self.bound, &mut self.io)
        }
        // verus-boundary 1587e73c59d9ca20bc6b1c23fd890c36a58acce0ba1bc0ec4aea911ecc57d2e0 Copy the owner map for the original late-miss rollback.
        fn owners(&self) -> Value {
            self.selected.owners.clone()
        }
        // verus-boundary 7797b1f471d9f523631d9a3ed34043575bca0d4de5e888b55d7b74bd3eed6fea Forward one row and its members to the verified select_row operation.
        fn select(&mut self, key: &str, row: &Value, members: &[String]) {
            select_row(&mut self.selected, key, row, members)
        }
        // verus-boundary c8b0945b739f34fb0c1344c675590cd4af3090b66120d5837377d30d43dbf932 Restore only the native owner field from the saved JSON map.
        fn revert(&mut self, owners: Value) {
            self.selected.owners = owners
        }
        // verus-boundary 7d8302f17ef799ba11eb79e2d614d6f5a898b5997cf0656f193116dbf61a0fbd Bind the selected archive, modules and current installation list to install.
        fn restore(&mut self, scope: &[String], optional: bool, alternate: bool) -> Result<bool> {
            install_with(
                &self.selected,
                self.modules,
                &mut self.installed,
                scope,
                optional,
                alternate,
                self.restore_archive,
            )
        }
        // verus-boundary f2271a88883a8f30a41cdd2126e7ef249573af3df3f83fea3ba908d74463a4d8 Reload the scope traces through trace_identities and compare with the pinned map using unchanged.
        fn confirm(&mut self, before: &Self::Pins, scope: &[String]) -> Result<()> {
            Ok(unchanged(before, &trace_identities(self.modules, scope)?)?)
        }
        // verus-boundary 049344e832169948031ef9770726f40b5cd8cf72705eac13814ffd5a767c2c1e Extend the native pinned map with the freshly read member traces.
        fn capture(&mut self, members: &[String]) -> Result<()> {
            self.pinned.extend(trace_identities(self.modules, members)?);
            Ok(())
        }
    }
    #[cfg(test)]
    #[derive(Default)]
    struct Probe {
        events: Vec<String>,
        receipts: Value,
        completed: Value,
        installed: Vec<String>,
        stop: &'static str,
        owners: Value,
        selected: Value,
        legacy_failure: bool,
    }
    #[cfg(test)]
    impl Checkpoint<Value> for Probe {
        type Pins = &'static str;
        fn installed(&self) -> &[String] {
            &self.installed
        }
        fn lookup(&mut self, row: Value) -> Result<Option<Value>> {
            assert_eq!(row, json!({"pending":true}));
            self.events.push("lookup".into());
            match self.stop {
                "miss" | "root failure" | "plugin failure" | "save failure" => Ok(None),
                "invalid" => Err("invalid".into()),
                _ => Ok(Some(json!({"cache_id":"hit"}))),
            }
        }
        fn owners(&self) -> Value {
            self.owners.clone()
        }
        fn select(&mut self, key: &str, row: &Value, members: &[String]) {
            assert_eq!(key, "key");
            assert_eq!(members, ["X", "Y"]);
            self.events.push("select".into());
            self.owners = json!({"X":"key","Y":"key"});
            self.selected = row.clone();
        }
        fn revert(&mut self, owners: Value) {
            self.events.push("revert".into());
            self.owners = owners
        }
        fn restore(&mut self, scope: &[String], optional: bool, alternate: bool) -> Result<bool> {
            self.events.push(format!(
                "restore:{optional}:{alternate}:{}",
                scope.join(",")
            ));
            match self.stop {
                "corrupt" => Err("corrupt".into()),
                "required" if scope == ["P"] => Ok(false),
                "gone" if !optional && scope == ["X", "Y"] => Ok(false),
                _ => Ok(true),
            }
        }
        fn confirm(&mut self, before: &Self::Pins, scope: &[String]) -> Result<()> {
            self.events.push("confirm".into());
            assert_eq!(*before, "pinned");
            assert_eq!(scope, ["P"]);
            if self.stop == "changed" {
                return Err("changed".into());
            }
            Ok(())
        }
        fn capture(&mut self, members: &[String]) -> Result<()> {
            self.events.push("capture".into());
            assert_eq!(members, ["X", "Y"]);
            if self.stop == "incomplete" {
                return Err("incomplete".into());
            }
            Ok(())
        }
    }
    #[test]
    fn late_hit_requires_an_uninstalled_unit_and_reverts_only_owners_on_a_miss() {
        let attempt = |io: &mut Probe| {
            try_checkpoint(
                io,
                "key",
                &json!({"pending":true}),
                &["X", "Y"].map(str::to_owned),
                &["P".to_owned()],
                &"pinned",
            )
        };
        for (stop, expected) in [
            ("already", ""),
            ("miss", "lookup"),
            ("invalid", "lookup"),
            ("corrupt", "lookup select restore:false:false:X,Y"),
            ("gone", "lookup select restore:false:false:X,Y revert"),
            ("changed", "lookup select restore:false:false:X,Y confirm"),
            (
                "incomplete",
                "lookup select restore:false:false:X,Y confirm capture",
            ),
            (
                "success",
                "lookup select restore:false:false:X,Y confirm capture",
            ),
        ] {
            let mut io = Probe {
                stop,
                installed: vec![if stop == "already" {
                    "Y".into()
                } else {
                    "P".into()
                }],
                owners: json!({"X":"previous"}),
                ..Default::default()
            };
            let reply = attempt(&mut io);
            assert_eq!(io.events.join(" "), expected);
            match stop {
                "already" | "miss" | "gone" => assert!(reply.unwrap().is_none()),
                "success" => assert_eq!(reply.unwrap(), Some(json!({"cache_id":"hit"}))),
                _ => assert_eq!(reply.unwrap_err().to_string(), stop),
            }
            assert_eq!(
                io.owners,
                if matches!(stop, "already" | "miss" | "invalid" | "gone") {
                    json!({"X":"previous"})
                } else {
                    json!({"X":"key","Y":"key"})
                }
            );
            if stop == "gone" {
                assert_eq!(io.selected, json!({"cache_id":"hit"}))
            }
        }
        let mut installed = vec!["A".into(), "B".into()];
        let mut names = vec!["B".into(), "C".into(), "D".into(), "C".into(), "A".into()];
        mark_installed(&mut installed, &mut names);
        assert_eq!(installed, ["A", "B", "C", "D"]);
    }

    impl<L: Lookup<Value>> Compiler<Value> for Workspace<'_, L> {
        // verus-boundary 15cd2affed15c27efadd07fb20d1d0935933e7cdb410ede624595fcd031fdd4d Clone only the requested row from the native receipts object, preserving null as present.
        fn received(&self, key: &str) -> Option<Value> {
            self.rows.get(key).cloned()
        }
        // verus-boundary f626cba72df8add080eec67cf664bf47e5afd902424f7a5b68186f1087ad5386 Read the scope through trace_identities and pass it to pin_traces in the shared worker state.
        fn pin(&mut self, scope: &[String]) -> Result<Self::Pins> {
            let before = trace_identities(self.modules, scope)?;
            pin_traces(&mut self.pinned, &before)?;
            Ok(before)
        }
        // verus-boundary 94e1706446d789458321bda0c3f3adc36a4dbab3c29e5f919e08f6eb7312ad5e Forward the plan, current receipts and key to the original pending_unit operation.
        fn prepare(&self, key: &str) -> Result<Value> {
            pending_unit(self.plan, &self.rows, key)
        }
        // verus-boundary d616b7fc8e1cb6c1db347408fc5c8de2ca1859242b30ff9031a9d7d787a3872f Supply only the selected legacy index and existing worker inputs.
        fn restore_legacy(&mut self, members: &[String]) -> Result<()> {
            crate::legacy_frames::runtime::restore(
                self.legacy_session.as_mut().ok_or("missing legacy assignment")?,
                &self.plan["legacy"],
                members,
                &self.installed,
                self.modules,
            )
        }
        // verus-boundary 77355c6ce9d10110f296fb764eb1a8c9fff318613effe2d8abb1a7ba4e79a401 Retain the original seed diagnostic and its first error.
        fn warn_legacy(&mut self, error: Box<dyn std::error::Error>) {
            eprintln!("Compiler seed unavailable; continuing with Lake: {error}");
        }
        // verus-boundary a43219c159eb499bfbd41678acb367d8a9a25c02f44a5cc9914d6ea67f01f093 Supply native command I/O to the verified build_roots loop.
        fn roots(&mut self, roots: &[String]) -> Result<()> {
            build_roots(self.modules, roots, Command::status)
        }
        // verus-boundary e992ff54108fdbd707be4f30237e926ed2e66b6443147e66d914b68a85856319 Supply the original Lake command to build_plugins.
        fn plugins(&mut self, members: &[String]) -> Result<()> {
            build_plugins(self.modules, members, PluginCommand(Command::status))
        }
        // verus-boundary 4e9c74e121e5557d16727e0df8dcb81109409c41bf02a7a602022955fb2c9f9f Pass the original inputs to save_unit and bind its before-save callback to the checked snapshot sequence.
        fn save(
            &mut self,
            key: &str,
            row: Value,
            scope: &[String],
            members: &[String],
            before: &Self::Pins,
        ) -> Result<Value> {
            let modules = self.modules;
            let pinned = &mut self.pinned;
            save_unit(
                &self.selected.source,
                self.plan,
                modules,
                row,
                key,
                None,
                |root, files, manifest| {
                    before_cache_write(
                        || share_snapshot(root, files, modules, manifest),
                        || Ok(unchanged(before, &trace_identities(modules, scope)?)?),
                        || {
                            pinned.extend(trace_identities(modules, members)?);
                            Ok(())
                        },
                    )
                },
            )
        }
        // verus-boundary 49a6da1f69219527f828c395c3085e0beee7cac806b1a8cb5030c9e2f4122560 Pass the worker installation list and owned member names to mark_installed.
        fn include(&mut self, mut members: Vec<String>) {
            mark_installed(&mut self.installed, &mut members)
        }
        // verus-boundary 425ba090fc10375e46582eb120cbe6b476d9bcea7f40f70e04416be178d0634f Clone one verified row into the worker receipt object for later units.
        fn remember(&mut self, key: &str, row: &Value) {
            self.rows[key] = row.clone()
        }
        // verus-boundary afa98c9e0af123ad7fec42d0a8dbe3457634af451c70eae13cfef8b3984cf805 Write the selected JSON value into the completed assignment by key.
        fn finish(&mut self, key: &str, row: Value) {
            self.completed[key] = row
        }
    }
    #[cfg(test)]
    impl Compiler<Value> for Probe {
        fn received(&self, key: &str) -> Option<Value> {
            self.receipts.get(key).cloned()
        }
        fn pin(&mut self, scope: &[String]) -> Result<Self::Pins> {
            self.events.push("pin".into());
            assert_eq!(scope, ["P"]);
            Ok("pinned")
        }
        fn prepare(&self, key: &str) -> Result<Value> {
            assert_eq!(key, "key");
            Ok(json!({"pending":true}))
        }
        fn restore_legacy(&mut self, members: &[String]) -> Result<()> {
            assert_eq!(members, ["X", "Y"]);
            self.events
                .push(format!("legacy:{}", self.installed.join(",")));
            if self.legacy_failure {
                Err("bad legacy frame".into())
            } else {
                Ok(())
            }
        }
        fn warn_legacy(&mut self, error: Box<dyn std::error::Error>) {
            self.events.push(format!("warning:{error}"));
        }
        fn roots(&mut self, roots: &[String]) -> Result<()> {
            self.events.push("roots".into());
            assert_eq!(roots, ["Y"]);
            if self.stop == "root failure" {
                return Err("root failure".into());
            }
            Ok(())
        }
        fn plugins(&mut self, members: &[String]) -> Result<()> {
            self.events.push("plugins".into());
            assert_eq!(members, ["X", "Y"]);
            if self.stop == "plugin failure" {
                return Err("plugin failure".into());
            }
            Ok(())
        }
        fn save(
            &mut self,
            key: &str,
            row: Value,
            scope: &[String],
            members: &[String],
            before: &Self::Pins,
        ) -> Result<Value> {
            self.events.push("save".into());
            assert_eq!(key, "key");
            assert_eq!(row, json!({"pending":true}));
            assert_eq!(scope, ["P"]);
            assert_eq!(members, ["X", "Y"]);
            assert_eq!(*before, "pinned");
            if self.stop == "save failure" {
                return Err("save failure".into());
            }
            Ok(json!({"saved":true}))
        }
        fn include(&mut self, mut members: Vec<String>) {
            self.events.push("include".into());
            mark_installed(&mut self.installed, &mut members);
        }
        fn remember(&mut self, key: &str, row: &Value) {
            self.events.push("remember".into());
            self.receipts[key] = row.clone();
        }
        fn finish(&mut self, key: &str, row: Value) {
            self.events.push(format!("done:{key}"));
            self.completed[key] = row;
        }
    }
    #[test]
    fn worker_steps_restore_in_order_and_reuse_each_completed_result() {
        let dag = json!({"units":{"key":{"members":["X","Y"],"roots":["Y"]}}});
        let step = json!({"unit":"key","restore":["P"]});
        let steps = [json!({"unit":"old"}), step.clone(), step];
        for stop in [
            "success",
            "miss",
            "gone",
            "required",
            "root failure",
            "plugin failure",
            "save failure",
        ] {
            let mut io = Probe {
                stop,
                receipts: json!({"old":{"done":1}}),
                completed: json!({}),
                ..Default::default()
            };
            let result = run_steps(&mut io, &dag, &steps, false);
            let prefix = "done:old restore:false:false:P";
            let build = "restore:true:false:X,Y restore:true:true:X,Y confirm roots";
            let events = io.events.join(" ");
            if stop == "required" {
                assert_eq!(
                    result.unwrap_err().to_string(),
                    "required compiler checkpoint is missing"
                );
                assert_eq!(events, prefix);
            } else if stop == "success" {
                result.unwrap();
                assert_eq!(
                    events,
                    format!(
                        "{prefix} pin lookup select restore:false:false:X,Y confirm capture remember done:key done:key"
                    )
                );
                assert_eq!(
                    io.completed,
                    json!({"old":{"done":1},"key":{"cache_id":"hit"}})
                );
            } else {
                let late = if stop == "gone" {
                    " select restore:false:false:X,Y revert"
                } else {
                    ""
                };
                let start = format!("{prefix} pin lookup{late} {build}");
                if stop.ends_with("failure") {
                    let tail = match stop {
                        "root failure" => "",
                        "plugin failure" => " plugins",
                        _ => " plugins confirm save",
                    };
                    assert_eq!(events, format!("{start}{tail}"));
                    assert_eq!(result.unwrap_err().to_string(), stop);
                    assert_eq!(io.completed, json!({"old":{"done":1}}));
                } else {
                    result.unwrap();
                    assert_eq!(
                        events,
                        format!(
                            "{start} plugins confirm save select include remember done:key done:key"
                        )
                    );
                    assert_eq!(io.installed, ["X", "Y"]);
                    assert_eq!(io.receipts, io.completed);
                    assert_eq!(io.completed, json!({"old":{"done":1},"key":{"saved":true}}));
                }
            }
        }
    }

    #[test]
    fn legacy_seed_only_fills_a_missing_member_and_disables_after_one_failure() {
        let unit = json!({"roots":["Y"]});
        let members = ["X".into(), "Y".into()];
        let scope = ["P".into()];
        let try_compile = |probe: &mut Probe, enabled: &mut bool| {
            compile_unit(probe, enabled, &unit, &members, &scope, &"pinned")
        };
        let mut probe = Probe {
            installed: vec!["X".into()],
            ..Probe::default()
        };
        let mut enabled = true;
        try_compile(&mut probe, &mut enabled).unwrap();
        assert!(enabled);
        let fallback = "restore:true:false:X,Y restore:true:true:X,Y";
        let build = "confirm roots plugins confirm";
        assert_eq!(
            probe.events.join(" "),
            format!("{fallback} legacy:X {build}")
        );

        probe.installed.push("Y".into());
        probe.events.clear();
        try_compile(&mut probe, &mut enabled).unwrap();
        assert_eq!(probe.events.join(" "), format!("{fallback} {build}"));

        probe.installed.pop();
        probe.events.clear();
        probe.legacy_failure = true;
        try_compile(&mut probe, &mut enabled).unwrap();
        try_compile(&mut probe, &mut enabled).unwrap();
        assert!(!enabled);
        assert_eq!(
            probe.events.join(" "),
            format!("{fallback} legacy:X warning:bad legacy frame {build} {fallback} {build}")
        );

        probe.events.clear();
        probe.stop = "changed";
        enabled = true;
        assert_eq!(
            try_compile(&mut probe, &mut enabled)
                .unwrap_err()
                .to_string(),
            "changed"
        );
        assert!(!enabled);
        assert_eq!(
            probe.events.join(" "),
            format!("{fallback} legacy:X warning:bad legacy frame confirm")
        );
    }

    #[test]
    fn snapshot_must_share_then_recheck_before_recording_member_traces() {
        use std::cell::RefCell;
        let stages = ["share", "check", "pin"];
        for fail in 0..=3 {
            let events = RefCell::new(Vec::new());
            let record = |i: usize| {
                events.borrow_mut().push(stages[i]);
                if i == fail { Err(stages[i]) } else { Ok(()) }
            };
            let result = before_cache_write(|| record(0), || record(1), || record(2));
            assert_eq!(result, stages.get(fail).map_or(Ok(()), |s| Err(*s)));
            assert_eq!(events.into_inner(), stages[..(fail + 1).min(3)]);
        }
    }

    struct NativeAssignment;

    impl AssignmentIO<Value> for NativeAssignment {
        type Arg = OsString;
        type Path = PathBuf;
        type Scratch = Scratch;

        // verus-boundary dec3ed57298503c8ac4a7de2d58d2686107afc4b2d4fff2aaa64156c7fbbe50c Delegate the native plan path to the existing source and plan validator.
        fn load(&mut self, file: &OsString) -> Result<(String, Value)> {
            checked_compiler_plan(file)
        }

        // verus-boundary d2d31fa0a83c440b32c437be7347deed8274efa106515f7db77abfa06438ac86 Read bytes at the OS path and decode them with the original serde_json reader.
        fn read_json(&mut self, file: &OsString) -> Result<Value> {
            Ok(serde_json::from_slice(&fs::read(file)?)?)
        }
        // verus-boundary d410ab05c7fb838766056132f3fc3ded4ccf63eb4c58ad49f96e4a61f3591d1d Forward the plan and received JSON to compiler_receipts::checked.
        fn validate(&mut self, plan: &Value, received: &Value) -> Result<Value> {
            receipts(plan, received)
        }
        // verus-boundary 76cfa8f26fe61252db914b2a7005aa12de258538eb4a0d4606da4088daf2e252 Pass the checked rows, assignment and plan to compiler_receipts::restore_inputs.
        fn inputs(&mut self, plan: &Value, order: &Value, rows: Value) -> Result<Value> {
            restore_inputs(plan, order, rows)
        }
        // verus-boundary 0f1312bde026ad53bb2ee756f2be58e9900c7cb8f28614f8ae7c10d056a97f8d Use compiler_workers::checked_modules on the selected compiler DAG.
        fn modules(&mut self, dag: &Value) -> Result<Value> {
            crate::compiler_workers::runtime::checked_modules(dag)
        }
        // verus-boundary b97544a1cafab8f344d76113bdb79d33bc7108523e18cf4d7c320413f2628e17 Read and check the existing worker authorization environment through module_publication.
        fn authorize(&mut self) -> Result<()> {
            crate::module_publication::runtime::check_compiler_worker()
        }
        // verus-boundary d1611163d1cd2a881d9970fbf8f2c8e13ff4e5fd25dfd5ccf86c38d33896fe97 Resolve the destination argument with the native absolute path operation.
        fn absolute(&mut self, arg: &OsString) -> Result<PathBuf> {
            Ok(std::path::absolute(arg)?)
        }
        // verus-boundary 412509aadcce0553b598daf94c70841e4fabaaefab3ec927015176c89bc97190 Observe the native path with try_exists, retaining I/O errors.
        fn exists(&mut self, path: &PathBuf) -> Result<bool> {
            Ok(path.try_exists()?)
        }
        // verus-boundary 080b05f29c81e4742ba405046f469c48778dcbe92a160524deabb3589849118a Copy the parent returned by the native path API, preserving its absence.
        fn parent(path: &PathBuf) -> Option<PathBuf> {
            path.parent().map(std::path::Path::to_path_buf)
        }
        // verus-boundary 54d025f24905fb6260c465aa0cd66e22c308e888b748ee291362e36efda19d54 Delegate the directory and prefix to the existing scratch allocator.
        fn scratch(&mut self, dir: &PathBuf, name: &str) -> Result<Scratch> {
            Scratch::named(dir, name)
        }
        // verus-boundary 564723badb37e6f64d4a0d5b7e1aedb408ffbccac4817cc85620050ea5f21b2f Read the native environment variable as UTF-8, leaving absent or invalid values unset.
        fn env(&mut self, key: &str) -> Option<String> {
            env::var(key).ok()
        }
        // verus-boundary 136f2b67de8e40fc655c9740e5ab4585ac1ed53eef55692238f3de184a4a0da9 Bind native workspace state and SDK or process I/O to run_steps and return its completed JSON rows.
        fn perform(
            &mut self,
            job: &WorkOrder<Value>,
            rows: Value,
            steps: &[Value],
            scratch: &Scratch,
            lookup: bool,
            legacy: bool,
        ) -> Result<Value> {
            let WorkOrder {
                source,
                plan,
                inputs,
                modules,
            } = job;
            let dag = &plan["compiler_dag"];
            let lookup_io = CacheLookup {
                root: &scratch.0,
                sdk: crate::module_promotion::checkpoint_sdk::runtime::lookup,
                run: Command::status,
                read: |path: &std::path::Path| fs::read(path),
                warn: |message: String| eprintln!("{message}"),
            };
            let selected = ArchivePlan {
                source: source.clone(),
                dag: dag.clone(),
                owners: inputs["owners"].clone(),
                fallbacks: inputs["fallbacks"].clone(),
                rows: inputs["rows"].clone(),
            };
            let mut work = Workspace {
                plan,
                rows,
                completed: json!({}),
                modules,
                selected,
                installed: Vec::new(),
                pinned: BTreeMap::new(),
                lookup,
                bound: option_env!("LEAN_CACHE_REPOSITORY").is_some(),
                // The first child receives LEAN_MODULE_ACTIONS_CACHE=1.
                // An in-process handoff preserves that transport selection explicitly.
                legacy_session: legacy.then(crate::legacy_frames::runtime::start).transpose()?,
                restore_archive: if legacy {
                    apply_restore_with_actions_cache
                } else {
                    apply_restore
                },
                io: lookup_io,
            };
            run_steps(&mut work, dag, steps, legacy)?;

            Ok(work.completed)
        }
        // verus-boundary 609216d3704667ad3d2d00002e25c14aa8629f03b0cc9e545e2d5d7438c44dcd Join the result filename to the native scratch path.
        fn output(root: &Scratch, name: &str) -> PathBuf {
            root.0.join(name)
        }
    }

    // verus-boundary a5dd9938d8a929136211accb93188e87941180133437fc69d8db4169b8ae2ee0 Supply native path, file and checkout operations to the verified command and forward the worker exit byte.
    fn execute(args: &[OsString], mode: AssignmentMode) -> Result<u8> {
        let mut io = Output {
            write: |path: &PathBuf, data: &[u8]| fs::write(path, data),
            check: verify_checkout,
            link: |file: &PathBuf, dest: &PathBuf| fs::hard_link(file, dest),
        };
        super::execute(&mut NativeAssignment, &mut io, args, mode)
    }

    // verus-boundary 1ded4d5b006e75e5eb0a41a557c882f0d9c956e77ea5ecaa15a9486198beff24 Bind the dispatched paths and lookup observation, and render a non-worker exit code as a native error.
    pub(crate) fn resume_assignment(paths: &[OsString; 4], lookup: bool) -> Result<bool> {
        super::handoff_complete(execute(paths, AssignmentMode::Legacy { lookup })?)
            .map_err(|code| format!("compiler handoff failed: exit status: {code}").into())
    }

    #[cfg(test)]
    struct ReceiptAssignment {
        plan: Value,
        order: Value,
        received: Value,
        expected: Value,
    }

    #[cfg(test)]
    #[derive(Default)]
    struct Invocation {
        events: Vec<&'static str>,
        stop: &'static str,
        setting: Option<&'static str>,
        expect_lookup: bool,
        nonempty_legacy: bool,
        receipt_assignment: Option<ReceiptAssignment>,
    }

    #[cfg(test)]
    impl Invocation {
        fn record(&mut self, event: &'static str) -> Result<()> {
            self.events.push(event);
            if self.stop == event {
                return Err(event.into());
            }
            Ok(())
        }
    }

    #[cfg(test)]
    impl AssignmentIO<Value> for Invocation {
        type Arg = &'static str;
        type Path = PathBuf;
        type Scratch = PathBuf;

        fn load(&mut self, file: &&'static str) -> Result<(String, Value)> {
            assert_eq!(*file, "plan");
            self.record("load")?;
            if let Some(fixture) = &self.receipt_assignment {
                let source = fixture.plan["source"].as_str().unwrap().to_owned();
                return Ok((source, fixture.plan.clone()));
            }
            Ok((
                "commit".into(),
                json!({
                    "legacy":if self.nonempty_legacy {
                        json!({"targets":{"A":{"key":"historical"}}})
                    } else if self.stop=="legacy" {json!(false)} else {Value::Null},
                    "compiler_dag":{"coherent":self.stop!="incoherent"}
                }),
            ))
        }

        fn read_json(&mut self, file: &&'static str) -> Result<Value> {
            self.record(file)?;
            if let Some(fixture) = &self.receipt_assignment {
                return Ok(match *file {
                    "order" => fixture.order.clone(),
                    "receipts" => fixture.received.clone(),
                    _ => panic!("unexpected assignment input: {file}"),
                });
            }
            Ok(json!([file]))
        }
        fn validate(&mut self, plan: &Value, received: &Value) -> Result<Value> {
            if self.receipt_assignment.is_some() {
                self.record("validate")?;
                return receipts(plan, received);
            }
            assert!(plan["compiler_dag"].is_object());
            assert_eq!(received, &json!(["receipts"]));
            self.record("validate")?;
            Ok(json!({"old":{"done":1}}))
        }
        fn inputs(&mut self, plan: &Value, order: &Value, rows: Value) -> Result<Value> {
            if self.receipt_assignment.is_some() {
                self.record("inputs")?;
                return restore_inputs(plan, order, rows);
            }
            assert!(plan["compiler_dag"].is_object());
            assert_eq!(order, &json!(["order"]));
            assert_eq!(rows, json!({"old":{"done":1}}));
            self.record("inputs")?;
            Ok(match self.stop {
                "empty" => json!({"steps":[]}),
                "missing" => json!({}),
                _ => json!({"steps":[{"unit":"old"}]}),
            })
        }
        fn modules(&mut self, dag: &Value) -> Result<Value> {
            if let Some(fixture) = &self.receipt_assignment {
                assert_eq!(dag, &fixture.plan["compiler_dag"]);
                self.record("modules")?;
                return Ok(json!({
                    "Core":{"extra_builds":[]},
                    "Entry":{"extra_builds":[]},
                    "Side":{"extra_builds":[]}
                }));
            }
            assert_eq!(dag, &json!({"coherent":self.stop!="incoherent"}));
            self.record("modules")?;
            Ok(json!({"module":1}))
        }
        fn authorize(&mut self) -> Result<()> {
            self.record("authorize")
        }
        fn absolute(&mut self, arg: &&'static str) -> Result<PathBuf> {
            assert_eq!(*arg, "output");
            self.record("absolute")?;
            Ok(if self.stop == "no parent" {
                "/"
            } else {
                "/dir/output"
            }
            .into())
        }
        fn exists(&mut self, path: &PathBuf) -> Result<bool> {
            assert_eq!(
                path,
                &PathBuf::from(if self.stop == "no parent" {
                    "/"
                } else {
                    "/dir/output"
                })
            );
            self.record("exists")?;
            Ok(self.stop == "exists already")
        }
        fn parent(path: &PathBuf) -> Option<PathBuf> {
            NativeAssignment::parent(path)
        }
        fn scratch(&mut self, dir: &PathBuf, name: &str) -> Result<PathBuf> {
            assert_eq!(dir, &PathBuf::from("/dir"));
            assert_eq!(name, "lean-compiler-units");
            self.record("scratch")?;
            Ok(dir.join(name))
        }
        fn env(&mut self, key: &str) -> Option<String> {
            assert_eq!(key, "LEAN_COMPILER_UNIT_LOOKUP");
            self.events.push("env");
            self.setting.map(str::to_owned)
        }
        fn perform(
            &mut self,
            job: &WorkOrder<Value>,
            rows: Value,
            steps: &[Value],
            scratch: &PathBuf,
            lookup: bool,
            legacy: bool,
        ) -> Result<Value> {
            assert!(
                self.receipt_assignment.is_none(),
                "receipt-only handoff must skip workspace execution"
            );
            assert_eq!(job.source, "commit");
            assert_eq!(job.modules, json!({"module":1}));
            assert_eq!(steps, [json!({"unit":"old"})]);
            assert_eq!(scratch, &PathBuf::from("/dir/lean-compiler-units"));
            assert_eq!(lookup, self.expect_lookup);
            assert_eq!(legacy, self.nonempty_legacy);
            self.record("perform")?;
            let mut io = Probe {
                receipts: rows,
                completed: json!({}),
                ..Default::default()
            };
            run_steps(&mut io, &job.plan["compiler_dag"], steps, legacy)?;
            assert_eq!(io.events, ["done:old"]);
            Ok(io.completed)
        }
        fn output(root: &PathBuf, name: &str) -> PathBuf {
            assert_eq!(name, "result.json");
            root.join(name)
        }
    }

    #[cfg(test)]
    fn simulate_assignment(
        io: &mut Invocation,
        args: &[&'static str],
    ) -> (Result<u8>, Vec<&'static str>) {
        simulate_assignment_in_mode(io, args, AssignmentMode::Direct)
    }

    #[cfg(test)]
    fn simulate_assignment_in_mode(
        io: &mut Invocation,
        args: &[&'static str],
        mode: AssignmentMode,
    ) -> (Result<u8>, Vec<&'static str>) {
        let stop = io.stop;
        let (source, expected) = match &io.receipt_assignment {
            Some(fixture) => (
                fixture.plan["source"].as_str().unwrap().to_owned(),
                serde_json::to_vec(&fixture.expected).unwrap(),
            ),
            None => ("commit".into(), br#"{"old":{"done":1}}"#.to_vec()),
        };
        let events = std::cell::RefCell::new(Vec::new());
        let temp = PathBuf::from("/dir/lean-compiler-units/result.json");
        let mut writer = Output {
            write: |path: &PathBuf, data: &[u8]| {
                assert_eq!(path, &temp);
                assert_eq!(data, expected.as_slice());
                events.borrow_mut().push("write");
                Ok(())
            },
            check: |actual: &str| {
                assert_eq!(actual, source.as_str());
                events.borrow_mut().push("check");
                if stop == "checkout" {
                    return Err("checkout".into());
                }
                Ok(())
            },
            link: |path: &PathBuf, dest: &PathBuf| {
                assert_eq!(path, &temp);
                assert_eq!(dest, &PathBuf::from("/dir/output"));
                events.borrow_mut().push("link");
                Ok(())
            },
        };
        let result = super::execute(io, &mut writer, args, mode);
        (result, events.into_inner())
    }

    #[cfg(test)]
    const CORE_UNIT: &str = "6520641c444b8eaabccd0c9f386e29e3ea548569eda49011762fea9b8f1ea6a5";
    #[cfg(test)]
    const ENTRY_UNIT: &str = "b7b1ce9bf95a41bd8056bbcf650a8d287d0b6a8bd013f0becb7afafb3c960680";
    #[cfg(test)]
    const SIDE_UNIT: &str = "55c87e8d0897d2a8ea83dfff13729179386355dfb41b3f274006244bdb509237";

    #[cfg(test)]
    fn receipt_assignment() -> ReceiptAssignment {
        // Use the original cc101/v1 keys and row values. Entry binds Core's
        // address and digest. The batch requests Entry and Side, but not Core.
        let source = "f3467ac84a95a19ad5f7b2794ab62f9d06685d52";
        let mut plan = json!({
            "source": source,
            "version": format!("lean-modules-{source}"),
            "kind": "compiler",
            "schema": "lean-module-shards-v1",
            "mathlib": "no-packages",
            "mathlib_version": "no-packages",
            "targets": {},
            "compiler_dag": {
                "coherent": false,
                "names": ["Core", "Entry", "Side"],
                "units": {},
                "seeds": {"owners": {}, "rows": {}}
            }
        });
        let mut received = json!({});
        for (name, unit, input, context, deps, restore, cache_id, digest, bytes) in [
            (
                "Core",
                CORE_UNIT,
                "92a6049d80a208e18e291a1de358df6e7584e2a3c45fcf9fc0c185f180673456",
                "141e6172016c09eca30bc813c001934c7641959f55cfa08d76cb7df00883a8d2",
                &[][..],
                "eAEDAAAAAAE=",
                "02f467c09745e6697eb8a22aa445d65582825b4e8220521ab1677a642f84ced5",
                "da7b6bcb144f24bba8528dfbf146edaff0f47444a40a016bbb04470434da82d8",
                3741,
            ),
            (
                "Entry",
                ENTRY_UNIT,
                "1a2c542fa103bcf23757e87d84969e1f305f44928edd3520bbae6886df122915",
                "4bed3f9721f4ea841e3c64d4fe4f0c2f83d1fe2027161de2bbaea6bb77e0d3b0",
                &[CORE_UNIT][..],
                "eAFjBAAAAgAC",
                "9a98c7e78dae9bbcac07c438a69457ad657db1f973d8b489167cea72b6afe4ba",
                "709149619c98be6f9f7e03f635caf0cd5d741f2c4d261481f955adb8870771fb",
                3726,
            ),
            (
                "Side",
                SIDE_UNIT,
                "e92875385aabac03ce39b2b155fc77133abc4fb13ea60afa5b93c787b521b7b8",
                "4239e70062d79c466538dafc43de5e6955157b47732b4eea8fc4596b03d465bb",
                &[][..],
                "eAEDAAAAAAE=",
                "bbf4dcd1a6950a80f954979a58c74f2fa727891fef628ec57bb03fc4ce787fa3",
                "3e7c37147bf06046c1c0430c88ae6c496b00fb638f2901e83c2c24cdd63e58fb",
                3684,
            ),
        ] {
            plan["targets"][name] = json!({"key": input});
            plan["compiler_dag"]["units"][unit] = json!({
                "members": [name], "roots": [name], "context": context, "deps": deps, "restore": restore
            });
            let asset = format!("compiler-unit-{unit}.tar.gz");
            received[unit] = json!({
                "key": asset, "asset": asset, "fingerprint": unit, "members": [name],
                "artifact_kind": "compiler", "version": "actions-cache", "bytes": bytes,
                "sha256": digest, "cache_id": cache_id
            });
        }
        ReceiptAssignment {
            plan,
            order: json!([ENTRY_UNIT, SIDE_UNIT]),
            expected: json!({(ENTRY_UNIT): received[ENTRY_UNIT], (SIDE_UNIT): received[SIDE_UNIT]}),
            received,
        }
    }

    #[cfg(test)]
    fn noncoherent_handoff_reuses_only_checked_assignment_rows() {
        let args = ["plan", "order", "receipts", "output"];
        let reads = ["load", "order", "receipts", "validate", "inputs", "modules"];
        let authorized = [
            "load",
            "order",
            "receipts",
            "validate",
            "inputs",
            "modules",
            "authorize",
            "absolute",
            "exists",
            "scratch",
        ];
        let resume = AssignmentMode::Legacy { lookup: true };
        let attempt = |fixture: ReceiptAssignment, stop: &'static str, mode: AssignmentMode| {
            let mut io = Invocation {
                stop,
                receipt_assignment: Some(fixture),
                ..Default::default()
            };
            let (result, writes) = simulate_assignment_in_mode(&mut io, &args, mode);
            (result, io.events, writes)
        };

        for omit_coherent in [false, true] {
            let fixture = || {
                let mut fixture = receipt_assignment();
                // The worker returns the normalized row, never caller-supplied extras.
                fixture.received[ENTRY_UNIT]["unverified"] = json!({"extra": true});
                if omit_coherent {
                    fixture.plan["compiler_dag"]
                        .as_object_mut()
                        .unwrap()
                        .remove("coherent");
                }
                fixture
            };
            for explicit_legacy_null in [false, true] {
                let mut direct = fixture();
                let mut handoff = fixture();
                if explicit_legacy_null {
                    direct.plan["legacy"] = Value::Null;
                    handoff.plan["legacy"] = Value::Null;
                }
                let (result, events, writes) = attempt(direct, "", AssignmentMode::Direct);
                assert_eq!(result.unwrap(), 5);
                assert_eq!(events, reads);
                assert!(writes.is_empty());

                let (result, events, writes) = attempt(handoff, "", resume);
                assert_eq!(super::handoff_complete(result.unwrap()), Ok(true));
                assert_eq!(events, authorized);
                assert_eq!(writes, ["write", "check", "link"]);
            }

            let mut missing = fixture();
            missing.order = json!([SIDE_UNIT]);
            missing.received = json!({});
            let mut partial = fixture();
            partial.received.as_object_mut().unwrap().remove(SIDE_UNIT);
            for incomplete in [missing, partial] {
                let (result, events, writes) = attempt(incomplete, "", resume);
                assert_eq!(super::handoff_complete(result.unwrap()), Ok(false));
                assert_eq!(events, reads);
                assert!(writes.is_empty());
            }
        }

        for flag in [
            json!(0),
            json!("false"),
            json!("true"),
            Value::Null,
            json!({}),
            json!([]),
        ] {
            let mut fixture = receipt_assignment();
            fixture.plan["compiler_dag"]["coherent"] = flag;
            let (result, events, writes) = attempt(fixture, "", resume);
            assert_eq!(super::handoff_complete(result.unwrap()), Ok(false));
            assert_eq!(events, reads);
            assert!(writes.is_empty());
        }
        for legacy in [json!(false), json!({}), json!({"targets": {"Side": {}}})] {
            let mut fixture = receipt_assignment();
            fixture.plan["legacy"] = legacy;
            let (result, events, writes) = attempt(fixture, "", resume);
            assert_eq!(super::handoff_complete(result.unwrap()), Ok(false));
            assert_eq!(events, reads);
            assert!(writes.is_empty());
        }

        for mode in [AssignmentMode::Direct, resume] {
            for (unit, field, value, expected) in [
                (
                    ENTRY_UNIT,
                    "members",
                    json!(["Side"]),
                    "compiler receipt differs from planned inputs",
                ),
                (
                    ENTRY_UNIT,
                    "cache_id",
                    json!("bad"),
                    "invalid compiler worker cache address",
                ),
                (
                    CORE_UNIT,
                    "sha256",
                    json!("c".repeat(64)),
                    "compiler checkpoint differs from selected prerequisites",
                ),
            ] {
                let mut fixture = receipt_assignment();
                fixture.received[unit][field] = value;
                let (result, events, writes) = attempt(fixture, "", mode);
                assert_eq!(result.unwrap_err().to_string(), expected);
                assert_eq!(events, reads[..4]);
                assert!(writes.is_empty());
            }
            let mut missing_parent = receipt_assignment();
            missing_parent
                .received
                .as_object_mut()
                .unwrap()
                .remove(CORE_UNIT);
            let (result, events, writes) = attempt(missing_parent, "", mode);
            assert_eq!(
                result.unwrap_err().to_string(),
                "missing compiler prerequisite receipt"
            );
            assert_eq!(events, reads[..4]);
            assert!(writes.is_empty());

            let mut unknown = receipt_assignment();
            unknown.received["f".repeat(64)] = json!({});
            let (result, events, writes) = attempt(unknown, "", mode);
            assert_eq!(result.unwrap_err().to_string(), "unknown compiler receipt");
            assert_eq!(events, reads[..4]);
            assert!(writes.is_empty());

            let mut missing_prerequisite = receipt_assignment();
            missing_prerequisite
                .received
                .as_object_mut()
                .unwrap()
                .remove(CORE_UNIT);
            missing_prerequisite
                .received
                .as_object_mut()
                .unwrap()
                .remove(ENTRY_UNIT);
            let (result, events, writes) = attempt(missing_prerequisite, "", mode);
            assert_eq!(
                result.unwrap_err().to_string(),
                "invalid compiler assignment or missing prerequisites"
            );
            assert_eq!(events, reads[..5]);
            assert!(writes.is_empty());
        }

        for (stop, count, expected, written) in [
            ("authorize", 7, "authorize", &[][..]),
            (
                "exists already",
                9,
                "assignment output already exists",
                &[][..],
            ),
            ("checkout", 10, "checkout", &["write", "check"][..]),
        ] {
            let (result, events, writes) = attempt(receipt_assignment(), stop, resume);
            assert_eq!(result.unwrap_err().to_string(), expected);
            assert_eq!(events, authorized[..count]);
            assert_eq!(writes, written);
        }
    }

    #[test]
    fn legacy_handoff_reuses_receipts_and_keeps_authorization_and_output_checks() {
        assert_eq!(super::handoff_complete(0), Ok(true));
        assert_eq!(super::handoff_complete(5), Ok(false));
        assert_eq!(super::handoff_complete(1), Err(1));
        let args = ["plan", "order", "receipts", "output"];
        let mut io = Invocation {
            nonempty_legacy: true,
            expect_lookup: true,
            ..Invocation::default()
        };
        let (result, writes) = simulate_assignment(&mut io, &args);
        assert_eq!(result.unwrap(), 5);
        let reads = ["load", "order", "receipts", "validate", "inputs", "modules"];
        assert_eq!(io.events, reads);
        assert!(writes.is_empty());

        let mode = AssignmentMode::Legacy { lookup: true };
        for (stop, expected) in [
            ("modules", "modules"),
            ("authorize", "authorize"),
            ("exists already", "assignment output already exists"),
        ] {
            io.events.clear();
            io.stop = stop;
            let (result, writes) = simulate_assignment_in_mode(&mut io, &args, mode);
            assert_eq!(result.unwrap_err().to_string(), expected);
            assert!(!io.events.contains(&"perform"));
            assert!(writes.is_empty());
        }
        io.events.clear();
        io.stop = "";
        let (result, writes) = simulate_assignment_in_mode(&mut io, &args, mode);
        assert_eq!(result.unwrap(), 0);
        assert_eq!(&io.events[..reads.len()], reads);
        assert_eq!(
            &io.events[reads.len()..],
            ["authorize", "absolute", "exists", "scratch", "perform"]
        );
        assert_eq!(writes, ["write", "check", "link"]);

        noncoherent_handoff_reuses_only_checked_assignment_rows();
    }

    #[test]
    fn assignment_command_checks_all_inputs_before_handoff_or_authorization() {
        let args = ["plan", "order", "receipts", "output", "extra"];
        for count in [0, 1, 2, 3, 5] {
            let mut io = Invocation::default();
            let (r, logged) = simulate_assignment(&mut io, &args[..count]);
            assert_eq!(
                r.unwrap_err().to_string(),
                "usage: run-compiler-units PLAN ASSIGNMENT RECEIPTS OUTPUT"
            );
            assert!(io.events.is_empty() && logged.is_empty());
        }
        let reads = ["load", "order", "receipts", "validate", "inputs", "modules"];
        for (pos, stop) in reads.iter().enumerate() {
            let mut io = Invocation {
                stop,
                ..Default::default()
            };
            let (r, logged) = simulate_assignment(&mut io, &args[..4]);
            assert_eq!(r.unwrap_err().to_string(), *stop);
            assert_eq!(io.events, reads[..=pos]);
            assert!(logged.is_empty());
        }
        for stop in ["legacy", "incoherent", "missing", "empty"] {
            let mut io = Invocation {
                stop,
                ..Default::default()
            };
            let (r, logged) = simulate_assignment(&mut io, &args[..4]);
            match stop {
                "missing" => assert_eq!(r.unwrap_err().to_string(), "missing compiler assignment"),
                "empty" => assert_eq!(r.unwrap_err().to_string(), "empty compiler assignment"),
                _ => assert_eq!(r.unwrap(), 5),
            }
            assert_eq!(io.events, reads);
            assert!(logged.is_empty());
        }
    }

    #[test]
    fn assignment_rejects_occupied_output_before_any_work_and_never_links_on_failure() {
        let args = ["plan", "order", "receipts", "output"];
        let events = [
            "load",
            "order",
            "receipts",
            "validate",
            "inputs",
            "modules",
            "authorize",
            "absolute",
            "exists",
            "scratch",
            "env",
            "perform",
        ];
        for (stop, count, expected) in [
            ("authorize", 7, "authorize"),
            ("absolute", 8, "absolute"),
            ("exists", 9, "exists"),
            ("exists already", 9, "assignment output already exists"),
            ("no parent", 9, "missing output parent"),
            ("scratch", 10, "scratch"),
            ("perform", 12, "perform"),
            ("checkout", 12, "checkout"),
        ] {
            let mut io = Invocation {
                stop,
                ..Default::default()
            };
            let (r, logged) = simulate_assignment(&mut io, &args);
            assert_eq!(r.unwrap_err().to_string(), expected);
            assert_eq!(io.events, events[..count]);
            if stop == "checkout" {
                assert_eq!(logged, ["write", "check"]);
            } else {
                assert!(logged.is_empty());
            }
        }
        for (setting, expect_lookup) in [
            (Some("1"), true),
            (Some("01"), false),
            (Some("1 "), false),
            (Some(""), false),
            (None, false),
        ] {
            let mut io = Invocation {
                setting,
                expect_lookup,
                ..Default::default()
            };
            let (r, logged) = simulate_assignment(&mut io, &args);
            assert_eq!(r.unwrap(), 0);
            assert_eq!(io.events, events);
            assert_eq!(logged, ["write", "check", "link"]);
        }
    }

    // verus-boundary 7ed65ff2e0664439452060b9aaabdf588f9e200eaa653c1c85bd7b38eb33b55d Bind the native command to finish_assignment and print its original failure diagnostic to stderr.
    pub fn assignment_command(args: &[OsString]) -> ExitCode {
        finish_assignment(
            execute(args, AssignmentMode::Direct).map(ExitCode::from),
            ExitCode::FAILURE,
            |e| eprintln!("{e}"),
        )
    }
}
