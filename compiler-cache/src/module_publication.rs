//! Actions request and result policy for Lean module publications.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    dev && protected && enabled && matching_publisher
    && (scheduled || manual || (report && completed) || (!report && push))
)))]
fn publisher(
    report: bool,
    dev: bool,
    protected: bool,
    enabled: bool,
    matching_publisher: bool,
    scheduled: bool,
    manual: bool,
    completed: bool,
    push: bool,
) -> bool {
    dev && protected
        && enabled
        && matching_publisher
        && (scheduled || manual || if report { completed } else { push })
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (owner && (parent || (child && manual)))
))]
fn unit_writer(owner: bool, parent: bool, child: bool, manual: bool) -> bool {
    owner && (parent || (child && manual))
}

// The expected repository and branch come from the installed publisher.
// Neither is derived from the running workflow's claims.
#[cfg(verus_keep_ghost)]
verus! {
spec fn authorized(report:bool,worker:bool,expected:Text,branch:Text,repo:Text,event:Text,
    current:Text,git_ref:Text,protected:Text,enabled:Text)->bool {
    let reference = "refs/heads/"@ + branch;
    let prefix = expected + "/.github/workflows/"@;
    let parent = if report { "report-release-publish.yml@"@ } else { "cache-release-publish.yml@"@ };
    let manual = event == "workflow_dispatch"@;
    repo == expected && git_ref == reference
        && protected == "true"@ && enabled == "true"@
        && (current == prefix + parent + reference
            || (worker && manual && current == prefix + "ci-lean-generation-compile.yml@"@ + reference))
        && (event == "schedule"@ || manual || (report && event == "workflow_run"@)
            || (!report && event == "push"@))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok ==
    authorized(report,worker,expected@,branch@,repo@,event@,current@,git_ref@,protected@,enabled@)
))]
fn check_writer(
    report: bool,
    worker: bool,
    expected: &str,
    branch: &str,
    repo: &str,
    event: &str,
    current: &str,
    git_ref: &str,
    protected: &str,
    enabled: &str,
) -> bool {
    let mut reference = String::new();
    reference.push_str("refs/heads/");
    reference.push_str(branch);
    let mut workflow = String::new();
    workflow.push_str(expected);
    workflow.push_str("/.github/workflows/");
    let mut child = workflow.clone();
    workflow.push_str(if report {
        "report-release-publish.yml@"
    } else {
        "cache-release-publish.yml@"
    });
    workflow.push_str(reference.as_str());
    let matching = if worker {
        child.push_str("ci-lean-generation-compile.yml@");
        child.push_str(reference.as_str());
        unit_writer(
            repo == expected,
            current == workflow.as_str(),
            current == child.as_str(),
            event == "workflow_dispatch",
        )
    } else {
        repo == expected && current == workflow.as_str()
    };
    publisher(
        report,
        git_ref == reference.as_str(),
        protected == "true",
        enabled == "true",
        matching,
        event == "schedule",
        event == "workflow_dispatch",
        event == "workflow_run",
        event == "push",
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(bytes => ensures
    (bytes is Some) == (1 <= mib < 2048),
    bytes is Some ==> bytes->Some_0 == mib * 1048576 && bytes->Some_0 < 2147483648
))]
fn capacity(mib: u64) -> Option<u64> {
    if mib == 0 || mib >= 2048 {
        None
    } else {
        Some(mib * 1048576)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (1 <= n <= 9007199254740991)))]
fn valid_workers(n: u64) -> bool {
    n > 0 && n <= 9007199254740991
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (compiler && plan && (current || (bound && lake_root)) && !overlay)
))]
fn checkout_capable(
    compiler: bool, plan: bool, current: bool, bound: bool, lake_root: bool, overlay: bool,
) -> bool {
    compiler && plan && (current || (bound && lake_root)) && !overlay
}

#[cfg_attr(verus_keep_ghost, verus_spec(seed => ensures seed == (
    requested && pr && (current || omega) && !report && !staged
    && (!versioned || (omega && !kind))
)))]
fn lake_seed(
    requested: bool,
    pr: bool,
    current: bool,
    omega: bool,
    report: bool,
    staged: bool,
    versioned: bool,
    kind: bool,
) -> bool {
    requested && pr && (current || omega) && !report && !staged && (!versioned || (omega && !kind))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allow => ensures allow == (
    (!staged || (kind && versioned)) && (!seed || (targets && !staged && !kind && !report_version))
)))]
fn restore_inputs(
    staged: bool,
    kind: bool,
    versioned: bool,
    seed: bool,
    targets: bool,
    report_version: bool,
) -> bool {
    (!staged || (kind && versioned)) && (!seed || (targets && !staged && !kind && !report_version))
}

#[cfg_attr(verus_keep_ghost, verus_spec(optional => ensures
    optional == (restore && code == 3 && !versioned)
))]
fn optional_miss(restore: bool, code: u8, versioned: bool) -> bool {
    restore && code == 3 && !versioned
}

pub enum Promotion {
    Published,
    Superseded,
    Unknown,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Published) == (same && published && !superseded),
    (result is Superseded) == (same && !published && superseded),
    (result is Unknown) == (!same || published == superseded)
))]
fn promotion(same: bool, published: bool, superseded: bool) -> Promotion {
    if same && published && !superseded {
        Promotion::Published
    } else if same && !published && superseded {
        Promotion::Superseded
    } else {
        Promotion::Unknown
    }
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
trait Numbers {
    spec fn trimmed(text:Seq<char>)->Seq<char>;
    spec fn digits(text:Seq<u8>,radix:u32)->Option<u64>;
    spec fn integer(text:Seq<char>)->Option<u64>;
    fn trim(raw:&str)->(out:&str) ensures out@==Self::trimmed(raw@);
    fn unsigned(text:&str,radix:u32)->(out:Option<u64>)
        requires text.spec_bytes().len()>=2, text.spec_bytes()[0]<128, text.spec_bytes()[1]<128,
            radix==2 || radix==8 || radix==16,
        ensures out==Self::digits(text.spec_bytes().skip(2),radix);
    fn numeric(text:&str)->(out:Option<u64>) ensures out==Self::integer(text@);
}

spec fn base(s:Seq<u8>)->u32 {
    if s.len()<2 || s[0]!=48 {0}
    else if s[1]==120 || s[1]==88 {16}
    else if s[1]==111 || s[1]==79 {8}
    else if s[1]==98 || s[1]==66 {2}
    else {0}
}

spec fn decoded<C:Numbers>(raw:Seq<char>)->u64 {
    let text=C::trimmed(raw);
    let s=vstd::utf8::encode_utf8(text);
    let radix=base(s);
    let result=if radix==0 {C::integer(text)}
        else if s.len()>2 && s[2]==43 {None}
        else {C::digits(s.skip(2),radix)};
    match result {Some(n)=>n,None=>0}
}
}
#[cfg(not(verus_keep_ghost))]
trait Numbers {
    fn trim(raw: &str) -> &str;
    fn unsigned(text: &str, radix: u32) -> Option<u64>;
    fn numeric(text: &str) -> Option<u64>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(n=>ensures n==decoded::<C>(raw@)))]
fn action_number<C: Numbers>(raw: &str) -> u64 {
    let text = C::trim(raw);
    let s = text.as_bytes();
    let radix = if s.len() < 2 || s[0] != b'0' {
        0
    } else if s[1] == b'x' || s[1] == b'X' {
        16
    } else if s[1] == b'o' || s[1] == b'O' {
        8
    } else if s[1] == b'b' || s[1] == b'B' {
        2
    } else {
        0
    };
    let parsed = if radix == 0 {
        C::numeric(text)
    } else if s.len() > 2 && s[2] == b'+' {
        None
    } else {
        C::unsigned(text, radix)
    };
    match parsed {
        Some(n) => n,
        None => 0,
    }
}

const SHARD_MIB: &str = "SHARD_MIB";
const WORKERS: &str = "LEAN_COMPILER_WORKERS";
const BAD_CAPACITY: &str = "shard_mib must be between 1 and 2047";
const BAD_WORKERS: &str = "LEAN_COMPILER_WORKERS must be a positive safe integer";

#[cfg(verus_keep_ghost)]
verus! {
type Text = Seq<char>;
type Arguments = Seq<Text>;
trait PlanInputs:Sized {
    type Error;
    type Folder;
    spec fn get(&self,k:Text)->(Self,Result<String,Self::Error>);
    spec fn checked(&self,report:bool)->(Self,Result<(),Self::Error>);
    spec fn temporary(&self)->(Self,Result<Self::Folder,Self::Error>);
    type Codec: Numbers;
    spec fn joined(folder:&Self::Folder,leaf:Text)->Text;
    spec fn formatted(n:u64)->Text;
    spec fn converted(n:u64)->Result<usize,Self::Error>;
    spec fn fault(msg:Text)->Self::Error;
    spec fn rejected(branch:Text)->Self::Error;
    fn denied(branch:&str)->(e:Self::Error) ensures e==Self::rejected(branch@);
    fn read(&mut self,key:&str)->(r:Result<String,Self::Error>)
        ensures (*final(self),r)==old(self).get(key@);
    fn publisher(&mut self,report:bool)->(r:Result<(),Self::Error>)
        ensures (*final(self),r)==old(self).checked(report);
    fn folder(&mut self)->(r:Result<Self::Folder,Self::Error>)
        ensures (*final(self),r)==old(self).temporary();
    fn path(dir:&Self::Folder,name:&str)->(s:String) ensures s@==Self::joined(dir,name@);
    fn decimal(n:u64)->(s:String) ensures s@==Self::formatted(n);
    fn convert(n:u64)->(out:Result<usize,Self::Error>)
        ensures out==Self::converted(n),out matches Ok(v) ==> v==n,
            out.is_ok()==(n<=usize::MAX);
    fn failure(msg:&'static str)->(e:Self::Error) ensures e==Self::fault(msg@);
}

spec fn setting<I:PlanInputs>(io:I,k:Text,default:u64)->(I,Result<u64,I::Error>) {
    match io.get(k) {
        (end,Err(e))=>(end,Err(e)),
        (end,Ok(s))=>(end,Ok(if s@.len()==0 {default} else {decoded::<I::Codec>(s@)})),
    }
}

spec fn scaled<I:PlanInputs>(io:I,error:Text)->(I,Result<u64,I::Error>) {
    match setting(io,SHARD_MIB@,256) {
        (end,Err(e))=>(end,Err(e)),
        (end,Ok(mib))=>if 1<=mib<2048 {(end,Ok((mib*1048576) as u64))}
            else {(end,Err(I::fault(error)))},
    }
}

spec fn expected_report<I:PlanInputs>(io:I)->(I,Result<u64,I::Error>){
    match io.get("INPUT_KIND"@) {
        (end,Err(e))=>(end,Err(e)),
        (next,Ok(k))=>if k@!="report"@ {(next,Err(I::fault("expected a report publication"@)))}
            else {match next.checked(true) {
                (end,Err(e))=>(end,Err(e)),
                (checked,Ok(()))=>scaled(checked,BAD_CAPACITY@),
            }},
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PlanInputs: Sized {
    type Error;
    type Folder;
    fn read(&mut self, key: &str) -> Result<String, Self::Error>;
    fn publisher(&mut self, report: bool) -> Result<(), Self::Error>;
    fn folder(&mut self) -> Result<Self::Folder, Self::Error>;
    type Codec: Numbers;
    fn path(dir: &Self::Folder, name: &str) -> String;
    fn decimal(n: u64) -> String;
    fn convert(n: u64) -> Result<usize, Self::Error>;
    fn denied(branch: &str) -> Self::Error;
    fn failure(msg: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),out)==setting(*old(io),key@,default),
))]
fn number<I: PlanInputs>(io: &mut I, key: &str, default: u64) -> Result<u64, I::Error> {
    let raw = io.read(key)?;
    Ok(if raw.as_str().is_empty() { default } else { action_number::<I::Codec>(&raw) })
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),out)==scaled(*old(io),msg@),
))]
fn shard_bytes<I: PlanInputs>(io: &mut I, msg: &'static str) -> Result<u64, I::Error> {
    match capacity(number(io, SHARD_MIB, 256)?) {
        Some(bytes) => Ok(bytes),
        None => Err(I::failure(msg)),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==expected_report(*old(io))))]
fn report_limit<I: PlanInputs>(io: &mut I) -> Result<u64, I::Error> {
    if io.read("INPUT_KIND")?.as_str() != "report" {
        return Err(I::failure("expected a report publication"));
    }
    io.publisher(true)?;
    shard_bytes(io, BAD_CAPACITY)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn options<I:PlanInputs>(dir:&I::Folder,kind:Text,size:u64)->Arguments {
    let publication=if kind.len()==0 {"compiler"@} else {kind};
    seq!["plan"@,"--kind"@,publication,"--capacity"@,I::formatted(size),"--output"@,
        I::joined(dir,"module-plan.json"@),"--prepare-release"@]
}
spec fn requested<I:PlanInputs>(io:I,kind:Text)->(I,Result<Arguments,I::Error>) {
    match io.checked(kind=="report"@) {
        (end,Err(e))=>(end,Err(e)),
        (validated,Ok(()))=>match validated.temporary() {
            (end,Err(e))=>(end,Err(e)),
            (ready,Ok(dir))=>match scaled(ready,BAD_CAPACITY@) {
                (end,Err(e))=>(end,Err(e)),
                (sized,Ok(bytes))=>{
                    let args=options::<I>(&dir,kind,bytes);
                    if kind.len()>0 && kind!="compiler"@ {(sized,Ok(args))}
                    else {match setting(sized,WORKERS@,500) {
                        (end,Err(e))=>(end,Err(e)),
                        (end,Ok(n))=>if 1<=n<=9007199254740991 {
                            (end,Ok(args.push("--compiler-dag"@).push("--legacy-checkpoints"@)
                                .push("--workers"@).push(I::formatted(n))))
                        } else {(end,Err(I::fault(BAD_WORKERS@)))},
                    }}
                },
            },
        },
    }
}
spec fn admitted<I:PlanInputs>(io:I)->(I,Result<(),I::Error>) {
    match io.get("INPUT_KIND"@) {
        (end,Err(e))=>(end,Err(e)),
        (next,Ok(k))=>if k@.len()>0 && k@!="compiler"@ {(next,Err(I::fault("expected compiler plan"@)))}
            else {match requested(next,"compiler"@) {
                (end,Err(e))=>(end,Err(e)),
                (end,Ok(_))=>(end,Ok(())),
            }},
    }
}
spec fn observed_limits<I:PlanInputs>(io:I)->(I,Result<(u64,usize),I::Error>) {
    match admitted(io) {
        (end,Err(e))=>(end,Err(e)),
        (next,Ok(()))=>match scaled(next,"invalid shard size"@) {
            (end,Err(e))=>(end,Err(e)),
            (ready,Ok(bytes))=>match setting(ready,WORKERS@,500) {
                (end,Err(e))=>(end,Err(e)),
                (end,Ok(n))=>(end,match I::converted(n) {
                    Err(e)=>Err(e), Ok(workers)=>Ok((bytes,workers)),
                }),
            },
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),match out {Ok(args)=>Ok(args.deep_view()),Err(e)=>Err(e)})==
        requested(*old(io),kind@),
))]
fn plan_args<I: PlanInputs>(io: &mut I, kind: &str) -> Result<Vec<String>, I::Error> {
    io.publisher(kind == "report")?;
    let dir = io.folder()?;
    let plan = I::path(&dir, "module-plan.json");
    let bytes = shard_bytes(io, BAD_CAPACITY)?;
    let publication = if kind.is_empty() { "compiler" } else { kind };
    let mut args = Vec::new();
    args.push("plan".to_owned());
    args.push("--kind".to_owned());
    args.push(publication.to_owned());
    args.push("--capacity".to_owned());
    args.push(I::decimal(bytes));
    args.push("--output".to_owned());
    args.push(plan);
    args.push("--prepare-release".to_owned());
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(args.deep_view(),options::<I>(&dir,kind@,bytes));
    }
    if publication == "compiler" {
        let workers = number(io, WORKERS, 500)?;
        if !valid_workers(workers) {
            return Err(I::failure(BAD_WORKERS));
        }
        args.push("--compiler-dag".to_owned());
        args.push("--legacy-checkpoints".to_owned());
        args.push("--workers".to_owned());
        args.push(I::decimal(workers));
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(args.deep_view(),options::<I>(&dir,kind@,bytes)
                .push("--compiler-dag"@).push("--legacy-checkpoints"@)
                .push("--workers"@).push(I::formatted(workers)));
        }
    }
    Ok(args)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==admitted(*old(io))))]
fn admit<I: PlanInputs>(io: &mut I) -> Result<(), I::Error> {
    let kind = io.read("INPUT_KIND")?;
    if !kind.as_str().is_empty() && kind.as_str() != "compiler" {
        return Err(I::failure("expected compiler plan"));
    }
    plan_args(io, "compiler")?;
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(io),out)==observed_limits(*old(io))))]
fn limits<I: PlanInputs>(io: &mut I) -> Result<(u64, usize), I::Error> {
    admit(io)?;
    let bytes = shard_bytes(io, "invalid shard size")?;
    let workers = I::convert(number(io, WORKERS, 500)?)?;
    Ok((bytes, workers))
}

#[cfg(verus_keep_ghost)]
verus! {
trait RestoreInputs: PlanInputs {
    spec fn loaded(&self,file:Text)->(Self,Result<Vec<u8>,Self::Error>);
    spec fn lossy(data:Seq<u8>)->Text;
    spec fn split(text:Text)->Arguments;
    fn contents(&mut self,file:&str)->(r:Result<Vec<u8>,Self::Error>)
        ensures (*final(self),r)==old(self).loaded(file@);
    fn blank(data:&[u8])->(b:bool)
        ensures b==(<Self::Codec as Numbers>::trimmed(Self::lossy(data@)).len()==0);
    fn words(text:&str)->(w:Vec<String>) ensures w.deep_view()==Self::split(text@);
}
}
#[cfg(not(verus_keep_ghost))]
trait RestoreInputs: PlanInputs {
    fn contents(&mut self, file: &str) -> Result<Vec<u8>, Self::Error>;
    fn blank(data: &[u8]) -> bool;
    fn words(text: &str) -> Vec<String>;
}

#[cfg(verus_keep_ghost)]
verus! {
type Selection<I> = Result<Option<Arguments>, <I as PlanInputs>::Error>;
spec fn selected<I:PlanInputs>(r:Result<Option<Vec<String>>,I::Error>)->Selection<I> {
    match r {Err(e)=>Err(e), Ok(None)=>Ok(None), Ok(Some(args))=>Ok(Some(args.deep_view()))}
}
spec fn target_source<I:RestoreInputs>(io:I)->(I,Selection<I>) {
    match io.get("INPUT_TARGETS-FILE"@) {
        (next,Err(e))=>(next,Err(e)),
        (next,Ok(path))=>if path@.len()!=0 {
            match next.loaded(path@) {
                (end,Err(e))=>(end,Err(e)),
                (end,Ok(data))=>if <I::Codec as Numbers>::trimmed(I::lossy(data@)).len()==0 {
                    (end,Ok(None))
                } else {(end,Ok(Some(seq!["--targets-file"@,path@])))},
            }
        } else {
            match next.get("INPUT_TARGETS"@) {
                (end,Err(e))=>(end,Err(e)),
                (end,Ok(raw))=>{
                    let names=I::split(raw@);
                    (end,Ok(Some(if names.len()==0 {seq![]} else {seq!["--targets"@]+names})))
                },
            }
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),selected::<I>(out))==target_source(*old(io)),
))]
fn targets<I: RestoreInputs>(io: &mut I) -> Result<Option<Vec<String>>, I::Error> {
    let path = io.read("INPUT_TARGETS-FILE")?;
    let mut args = Vec::new();
    if !path.as_str().is_empty() {
        if I::blank(&io.contents(&path)?) {
            return Ok(None);
        }
        args.push("--targets-file".to_owned());
        args.push(path);
        #[cfg(verus_keep_ghost)]
        proof! { vstd::assert_seqs_equal!(args.deep_view(),seq!["--targets-file"@,path@]); }
    } else {
        let raw = io.read("INPUT_TARGETS")?;
        let mut names = I::words(&raw);
        #[cfg(verus_keep_ghost)]
        proof! { vstd::assert_seqs_equal!(args.deep_view(),Seq::<Text>::empty()); }
        if !names.is_empty() {
            args.push("--targets".to_owned());
            args.append(&mut names);
            #[cfg(verus_keep_ghost)]
            proof! { vstd::assert_seqs_equal!(args.deep_view(),seq!["--targets"@]+I::split(raw@)); }
        }
    }
    Ok(Some(args))
}

const BAD_STAGED: &str = "--staged requires --kind and --version";
const BAD_SEED: &str = "--lake-seed requires a normal published restore with --targets or --targets-file";

#[cfg(verus_keep_ghost)]
verus! {
spec fn report_suffix(bytes:Seq<u8>)->bool {
    let n="-report".spec_bytes().len();
    bytes.len()>=n && bytes.subrange(bytes.len()-n,bytes.len() as int)=="-report".spec_bytes()
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==report_suffix(version.spec_bytes())))]
fn report_version(version: &str) -> bool {
    let bytes = version.as_bytes();
    let suffix = "-report".as_bytes();
    bytes.len() >= suffix.len()
        && crate::publication_policy::equal_bytes(&bytes[bytes.len()-suffix.len()..bytes.len()], suffix)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn restore_options(kind:Text,version:Text,staged:bool,seed:bool)->Arguments {
    let a=seq!["restore"@];
    let b=if kind.len()>0 {a.push("--kind"@).push(kind)} else {a};
    let c=if staged {b.push("--staged"@)} else {b};
    let d=if version.len()>0 {c.push("--version"@).push(version)} else {c};
    if seed {d.push("--lake-seed"@)} else {d}
}

spec fn restore_choice<I:RestoreInputs>(kind:Text,version:Text,targets:Arguments,
    staged:bool,job:Text,requested:bool,pr:bool)->Selection<I> {
    let omega=job=="omega-batch"@;
    let seed=requested && pr && (job=="current"@ || omega) && kind!="report"@ && !staged
        && (version.len()==0 || (omega && kind.len()==0));
    if staged && (kind.len()==0 || version.len()==0) {Err(I::fault(BAD_STAGED@))}
    else if seed && (targets.len()==0 || kind.len()>0 || report_suffix(vstd::utf8::encode_utf8(version))) {
        Err(I::fault(BAD_SEED@))
    } else {Ok(Some(restore_options(kind,version,staged,seed)+targets))}
}

spec fn restored<I:RestoreInputs>(io:I,kind:Text,version:Text)->(I,Selection<I>) {
    match target_source(io) {
        (end,Err(e))=>(end,Err(e)),
        (end,Ok(None))=>(end,Ok(None)),
        (start,Ok(Some(targets)))=>match start.get("INPUT_STAGED"@) {
            (end,Err(e))=>(end,Err(e)),
            (a,Ok(stage))=>match a.get("GITHUB_JOB"@) {
                (end,Err(e))=>(end,Err(e)),
                (b,Ok(job))=>match b.get("INPUT_LAKE-SEED"@) {
                    (end,Err(e))=>(end,Err(e)),
                    (c,Ok(requested))=>match c.get("GITHUB_EVENT_NAME"@) {
                        (end,Err(e))=>(end,Err(e)),
                        (end,Ok(event))=>(end,restore_choice::<I>(kind,version,targets,
                            stage@=="true"@,job@,requested@=="true"@,event@=="pull_request"@)),
                    },
                },
            },
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),selected::<I>(out))==restored(*old(io),kind@,version@),
))]
fn restore<I: RestoreInputs>(
    io: &mut I, kind: &str, version: &str,
) -> Result<Option<Vec<String>>, I::Error> {
    let mut names = match targets(io)? {
        None => return Ok(None),
        Some(args) => args,
    };
    let staged = io.read("INPUT_STAGED")?.as_str() == "true";
    let job = io.read("GITHUB_JOB")?;
    let seed = lake_seed(
        io.read("INPUT_LAKE-SEED")?.as_str() == "true",
        io.read("GITHUB_EVENT_NAME")?.as_str() == "pull_request",
        job.as_str() == "current",
        job.as_str() == "omega-batch",
        kind == "report",
        staged,
        !version.is_empty(),
        !kind.is_empty(),
    );
    if !restore_inputs(
        staged, !kind.is_empty(), !version.is_empty(), seed, !names.is_empty(), report_version(version),
    ) {
        return Err(I::failure(if staged { BAD_STAGED } else { BAD_SEED }));
    }
    let mut args = Vec::new();
    args.push("restore".to_owned());
    if !kind.is_empty() {
        args.push("--kind".to_owned());
        args.push(kind.to_owned());
    }
    if staged {
        args.push("--staged".to_owned());
    }
    if !version.is_empty() {
        args.push("--version".to_owned());
        args.push(version.to_owned());
    }
    if seed {
        args.push("--lake-seed".to_owned());
    }
    #[cfg(verus_keep_ghost)]
    let original: Ghost<Arguments> = verus_exec_expr!(Ghost(names.deep_view()));
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(args.deep_view(),restore_options(kind@,version@,staged,seed)); }
    args.append(&mut names);
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(args.deep_view(),restore_options(kind@,version@,staged,seed)+original@); }
    Ok(Some(args))
}

const INCOMPLETE_PROMOTION: &str = "promotion requires kind and version";
const BAD_OPERATION: &str = "unsupported module operation";

#[cfg(verus_keep_ghost)]
verus! {
spec fn expected_request<I:RestoreInputs>(io:I,op:Text,kind:Text,version:Text)->(I,Selection<I>) {
    if op=="restore-published"@ {restored(io,kind,version)}
    else if op=="module-plan"@ {
        match requested(io,kind) {
            (end,Err(e))=>(end,Err(e)),
            (end,Ok(args))=>(end,Ok(Some(args))),
        }
    } else {
        match io.checked(kind=="report"@) {
            (end,Err(e))=>(end,Err(e)),
            (next,Ok(()))=>match next.temporary() {
                (end,Err(e))=>(end,Err(e)),
                (end,Ok(dir))=>(end,if op=="module-stage"@ {
                    Ok(Some(seq!["finish"@,"--stage-only"@,"--plan"@,
                        I::joined(&dir,"module-plan.json"@),"--output"@,I::joined(&dir,"module-index.json"@)]))
                } else if op=="module-promote"@ {
                    if kind.len()==0 || version.len()==0 {Err(I::fault(INCOMPLETE_PROMOTION@))}
                    else {Ok(Some(seq!["promote"@,"--kind"@,kind,"--version"@,version]))}
                } else {Err(I::fault(BAD_OPERATION@))}),
            },
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),selected::<I>(out))==expected_request(*old(io),op@,kind@,version@),
))]
fn request<I: RestoreInputs>(
    io: &mut I, op: &str, kind: &str, version: &str,
) -> Result<Option<Vec<String>>, I::Error> {
    if op == "restore-published" {
        return restore(io, kind, version);
    }
    if op == "module-plan" {
        return Ok(Some(plan_args(io, kind)?));
    }
    io.publisher(kind == "report")?;
    let temp = io.folder()?;
    let plan = I::path(&temp, "module-plan.json");
    let mut args = Vec::new();
    if op == "module-stage" {
        args.push("finish".to_owned());
        args.push("--stage-only".to_owned());
        args.push("--plan".to_owned());
        args.push(plan);
        args.push("--output".to_owned());
        args.push(I::path(&temp, "module-index.json"));
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(args.deep_view(),seq!["finish"@,"--stage-only"@,"--plan"@,
                I::joined(&temp,"module-plan.json"@),"--output"@,I::joined(&temp,"module-index.json"@)]);
        }
    } else if op == "module-promote" {
        if kind.is_empty() || version.is_empty() {
            return Err(I::failure(INCOMPLETE_PROMOTION));
        }
        args.push("promote".to_owned());
        args.push("--kind".to_owned());
        args.push(kind.to_owned());
        args.push("--version".to_owned());
        args.push(version.to_owned());
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(args.deep_view(),seq!["promote"@,"--kind"@,kind@,"--version"@,version@]);
        }
    } else {
        return Err(I::failure(BAD_OPERATION));
    }
    Ok(Some(args))
}

const NO_STATUS: &str = "No compiler promotion status was reported.";
const BAD_STATUS: &str = "Unrecognized compiler promotion status.";
const PUBLISHED: &str = "Compiler cache release published and verified (100%).";
const SUPERSEDED: &str = "A newer compiler cache release superseded this version.";

#[cfg(verus_keep_ghost)]
verus! {
trait StatusIO: PlanInputs {
    type Record;
    type Destination;
    spec fn incoming(&self)->(Self,Result<Vec<u8>,Self::Error>);
    spec fn copied(&self,data:Seq<u8>)->(Self,Result<(),Self::Error>);
    spec fn lines(data:Seq<u8>)->Arguments;
    spec fn record(text:Text)->Option<Self::Record>;
    spec fn string(r:&Self::Record,key:Text)->Option<Text>;
    spec fn printed(&self,message:Text)->Self;
    spec fn warned(&self,message:Text)->Self;
    spec fn destination(&self)->(Self,Option<Self::Destination>);
    spec fn empty(path:&Self::Destination)->bool;
    spec fn added(&self,path:Self::Destination,message:Text)->(Self,Result<(),Self::Error>);
    spec fn noted(&self,error:Self::Error)->Self;
    fn receive(&mut self)->(r:Result<Vec<u8>,Self::Error>) ensures (*final(self),r)==old(self).incoming();
    fn echo(&mut self,bytes:&[u8])->(r:Result<(),Self::Error>)
        ensures (*final(self),r)==old(self).copied(bytes@);
    fn last(bytes:&[u8])->(r:Option<Self::Record>)
        ensures r==match last_status(Self::lines(bytes@)) {None=>None,Some(line)=>Self::record(line)};
    fn field<'a>(record:&'a Self::Record,key:&str)->(r:Option<&'a str>)
        ensures r.deep_view()==Self::string(record,key@);
    fn say(&mut self,text:&str) ensures *final(self)==old(self).printed(text@);
    fn warn(&mut self,text:&str) ensures *final(self)==old(self).warned(text@);
    fn summary(&mut self)->(p:Option<Self::Destination>)
        ensures (*final(self),p)==old(self).destination();
    fn is_empty(path:&Self::Destination)->(b:bool) ensures b==Self::empty(path);
    fn append(&mut self,path:Self::Destination,message:&str)->(r:Result<(),Self::Error>)
        ensures (*final(self),r)==old(self).added(path,message@);
    fn summary_error(&mut self,e:Self::Error) ensures *final(self)==old(self).noted(e);
}

spec fn last_status(lines:Arguments)->Option<Text> {
    if lines.len()>0 {Some(lines.last())} else {None}
}

spec fn announcement<I:StatusIO>(data:Seq<u8>,version:Text)->Result<Text,Text> {
    let row=match last_status(I::lines(data)) {
        None=>None, Some(line)=>I::record(line),
    };
    match row {
        None=>Err(NO_STATUS@),
        Some(r)=>{
            let same=version.len()!=0 && I::string(&r,"version"@)==Some(version);
            let status=I::string(&r,"status"@);
            if same && status==Some("published"@) {Ok(PUBLISHED@)}
            else if same && status==Some("superseded"@) {Ok(SUPERSEDED@)}
            else {Err(BAD_STATUS@)}
        },
    }
}
spec fn write_summary<I:StatusIO>(io:I,msg:Text)->I {
    match io.printed(msg).destination() {
        (next,None)=>next,
        (next,Some(path))=>if I::empty(&path) {next}
            else {match next.added(path,msg) {
                (end,Err(e))=>end.noted(e),
                (end,Ok(()))=>end,
            }},
    }
}

spec fn reported<I:StatusIO>(io:I,version:Text)->(I,Result<(),I::Error>) {
    match io.incoming() {
        (end,Err(e))=>(end,Err(e)),
        (start,Ok(data))=>match start.copied(data@) {
            (end,Err(e))=>(end,Err(e)),
            (next,Ok(()))=>match announcement::<I>(data@,version) {
                Err(msg)=>(next.warned(msg),Ok(())),
                Ok(msg)=>(write_summary(next,msg),Ok(())),
            },
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait StatusIO: PlanInputs {
    type Record;
    type Destination;
    fn receive(&mut self) -> Result<Vec<u8>, Self::Error>;
    fn echo(&mut self, bytes: &[u8]) -> Result<(), Self::Error>;
    fn last(bytes: &[u8]) -> Option<Self::Record>;
    fn field<'a>(record: &'a Self::Record, key: &str) -> Option<&'a str>;
    fn say(&mut self, text: &str);
    fn warn(&mut self, text: &str);
    fn summary(&mut self) -> Option<Self::Destination>;
    fn is_empty(path: &Self::Destination) -> bool;
    fn append(&mut self, path: Self::Destination, message: &str) -> Result<(), Self::Error>;
    fn summary_error(&mut self, e: Self::Error);
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    ensures (match r {Ok(m)=>Ok(m@),Err(e)=>Err(e@)})==announcement::<I>(data@,version@),
))]
fn message<I: StatusIO>(data: &[u8], version: &str) -> Result<&'static str, &'static str> {
    let record = match I::last(data) {
        Some(r) => r,
        None => return Err(NO_STATUS),
    };
    let same = !version.is_empty() && I::field(&record, "version") == Some(version);
    let status = I::field(&record, "status");
    match promotion(same, status == Some("published"), status == Some("superseded")) {
        Promotion::Published => Ok(PUBLISHED),
        Promotion::Superseded => Ok(SUPERSEDED),
        Promotion::Unknown => Err(BAD_STATUS),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),out)==reported(*old(io),version@),
))]
fn report_promotion<I: StatusIO>(io: &mut I, version: &str) -> Result<(), I::Error> {
    let data = io.receive()?;
    io.echo(&data)?;
    let text = match message::<I>(&data, version) {
        Err(warning) => {
            io.warn(warning);
            return Ok(());
        }
        Ok(text) => text,
    };
    io.say(text);
    if let Some(path) = io.summary() {
        if !I::is_empty(&path) {
            if let Err(e) = io.append(path, text) {
                io.summary_error(e);
            }
        }
    }
    Ok(())
}

const INVALID_KIND: &str = "invalid publication kind";
const EXPECTED_OPERATION: &str = "expected module operation";
const INVALID_STATUS: &str = "invalid exit code";
const USAGE: &str = "expected module-request OPERATION or module-result OPERATION STATUS";
const COLD: &str = "No published module cache yet. Continuing with the local Lean build.";

#[cfg(verus_keep_ghost)]
verus! {
trait Command: RestoreInputs + StatusIO {
    type Word;
    spec fn unicode(s:&Self::Word)->Option<Text>;
    spec fn number(s:Text)->Result<u8,Self::Error>;
    spec fn support(&self,kind:Text,op:Text)->(Self,bool);
    spec fn response(&self,args:Option<Arguments>,checkout:Option<bool>)->Self;
    spec fn diagnostic(&self,e:Self::Error)->Self;
    fn word(s:&Self::Word)->(r:Option<&str>) ensures r.deep_view()==Self::unicode(s);
    fn status(s:&str)->(n:Result<u8,Self::Error>) ensures n==Self::number(s@);
    fn checkout(&mut self,kind:&str,op:&str)->(b:bool)
        ensures (*final(self),b)==old(self).support(kind@,op@);
    fn reply(&mut self,args:Option<Vec<String>>,checkout:Option<bool>)
        ensures *final(self)==old(self).response(args.deep_view(),checkout);
    fn error(&mut self,e:Self::Error) ensures *final(self)==old(self).diagnostic(e);
}

spec fn completed<I:Command>(io:I,op:Text,kind:Text,version:Text,status:u8)->(I,Result<u8,I::Error>) {
    if op=="restore-published"@ && status==3 && version.len()==0 {(io.printed(COLD@),Ok(0))}
    else if status!=0 {(io,Ok(1))}
    else if op=="module-promote"@ && kind=="compiler"@ {
        match reported(io,version) {
            (end,Err(e))=>(end,Err(e)),
            (end,Ok(()))=>(end,Ok(0)),
        }
    } else {(io,Ok(0))}
}

spec fn answered<I:Command>(io:I,op:Text,kind:Text,version:Text)->(I,Result<u8,I::Error>) {
    match expected_request(io,op,kind,version) {
        (end,Err(e))=>(end,Err(e)),
        (next,Ok(args))=>{
            let (observed,supported)=next.support(kind,op);
            (observed.response(args,if supported {Some(true)} else {None}),Ok(0))
        },
    }
}

spec fn routed<I:Command>(io:I,kind:Text,version:Text,args:Seq<I::Word>)->(I,Result<u8,I::Error>) {
    match if args.len()>=2 {I::unicode(&args[1])} else {None} {
        None=>(io,Err(I::fault(EXPECTED_OPERATION@))),
        Some(op)=>if op!="module-plan"@ && op!="module-stage"@ && op!="module-promote"@
            && op!="restore-published"@ {(io,Err(I::fault(BAD_OPERATION@)))}
        else if args.len()==2 && I::unicode(&args[0])==Some("module-request"@) {
            answered(io,op,kind,version)
        } else if args.len()==3 && I::unicode(&args[0])==Some("module-result"@) {
            match I::unicode(&args[2]) {
                None=>(io,Err(I::fault(INVALID_STATUS@))),
                Some(text)=>match I::number(text) {
                    Err(e)=>(io,Err(e)),
                    Ok(n)=>completed(io,op,kind,version,n),
                }
            }
        } else {(io,Err(I::fault(USAGE@)))},
    }
}

spec fn execution<I:Command>(io:I,args:Seq<I::Word>)->(I,Result<u8,I::Error>) {
    match io.get("INPUT_KIND"@) {
        (end,Err(e))=>(end,Err(e)),
        (next,Ok(k))=>if k@.len()>0 && k@!="compiler"@ && k@!="report"@ {
            (next,Err(I::fault(INVALID_KIND@)))
        } else {match next.get("INPUT_VERSION"@) {
            (end,Err(e))=>(end,Err(e)),
            (start,Ok(v))=>routed(start,k@,v@,args),
        }},
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Command: RestoreInputs + StatusIO {
    type Word;
    fn word(s: &Self::Word) -> Option<&str>;
    fn status(s: &str) -> Result<u8, Self::Error>;
    fn checkout(&mut self, kind: &str, op: &str) -> bool;
    fn reply(&mut self, args: Option<Vec<String>>, checkout: Option<bool>);
    fn error(&mut self, e: Self::Error);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),out)==completed(*old(io),op@,kind@,version@,status),
))]
fn result<I: Command>(
    io: &mut I, op: &str, kind: &str, version: &str, status: u8,
) -> Result<u8, I::Error> {
    if optional_miss(op == "restore-published", status, !version.is_empty()) {
        io.say(COLD);
    } else if status != 0 {
        return Ok(1);
    } else if op == "module-promote" && kind == "compiler" {
        report_promotion(io, version)?;
    }
    Ok(0)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),out)==answered(*old(io),op@,kind@,version@),
))]
fn answer<I: Command>(
    io: &mut I, op: &str, kind: &str, version: &str,
) -> Result<u8, I::Error> {
    let args = request(io, op, kind, version)?;
    // Omit the field on older layouts so the controller can use the
    // same request protocol after rolling back this pin.
    let checkout = if io.checkout(kind, op) { Some(true) } else { None };
    io.reply(args, checkout);
    Ok(0)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),out)==routed(*old(io),kind@,version@,args@),
))]
fn route<I: Command>(
    io: &mut I, kind: &str, version: &str, args: &[I::Word],
) -> Result<u8, I::Error> {
    if args.len() < 2 {
        return Err(I::failure(EXPECTED_OPERATION));
    }
    let op = match I::word(&args[1]) {
        None => return Err(I::failure(EXPECTED_OPERATION)),
        Some(op) => op,
    };
    if op != "module-plan" && op != "module-stage" && op != "module-promote" && op != "restore-published" {
        return Err(I::failure(BAD_OPERATION));
    }
    if args.len() == 2 && I::word(&args[0]) == Some("module-request") {
        answer(io, op, kind, version)
    } else if args.len() == 3 && I::word(&args[0]) == Some("module-result") {
        let code = match I::word(&args[2]) {
            None => return Err(I::failure(INVALID_STATUS)),
            Some(s) => I::status(s)?,
        };
        result(io, op, kind, version, code)
    } else {
        Err(I::failure(USAGE))
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),out)==execution(*old(io),args@),
))]
fn execute<I: Command>(io: &mut I, args: &[I::Word]) -> Result<u8, I::Error> {
    let kind = io.read("INPUT_KIND")?;
    if !kind.as_str().is_empty() && kind.as_str() != "compiler" && kind.as_str() != "report" {
        return Err(I::failure(INVALID_KIND));
    }
    let version = io.read("INPUT_VERSION")?;
    route(io, &kind, &version, args)
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>
    ensures (*final(io),code)==match execution(*old(io),args@) {
        (end,Ok(n))=>(end,n),
        (end,Err(e))=>(end.diagnostic(e),1u8),
    },
))]
fn command<I: Command>(io: &mut I, args: &[I::Word]) -> u8 {
    match execute(io, args) {
        Ok(code) => code,
        Err(e) => {
            io.error(e);
            1
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn writer_checks<I:PlanInputs>(io:I,report:bool,worker:bool,repo:Text,branch:Text)
    ->(I,Result<(),I::Error>)
{
    match io.get("GITHUB_REPOSITORY"@) {
        (end,Err(e))=>(end,Err(e)),
        (a,Ok(owner))=>match a.get("GITHUB_EVENT_NAME"@) {
            (end,Err(e))=>(end,Err(e)),
            (b,Ok(event))=>match b.get("GITHUB_WORKFLOW_REF"@) {
                (end,Err(e))=>(end,Err(e)),
                (c,Ok(flow))=>match c.get("GITHUB_REF"@) {
                    (end,Err(e))=>(end,Err(e)),
                    (d,Ok(reference))=>match d.get("GITHUB_REF_PROTECTED"@) {
                        (end,Err(e))=>(end,Err(e)),
                        (f,Ok(protected))=>match f.get("STRATALINT_CACHE_WRITES"@) {
                            (end,Err(e))=>(end,Err(e)),
                            (end,Ok(enabled))=>(end,if authorized(report,worker,repo,branch,
                                owner@,event@,flow@,reference@,protected@,enabled@) {
                                Ok(())
                            } else {Err(I::rejected(branch))}),
                        },
                    },
                },
            },
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    ensures (*final(io),out)==writer_checks(*old(io),report,worker,repo@,branch@),
))]
fn writer_environment<I: PlanInputs>(
    io: &mut I, report: bool, worker: bool, repo: &str, branch: &str,
) -> Result<(), I::Error> {
    if !check_writer(
        report,
        worker,
        repo,
        branch,
        &io.read("GITHUB_REPOSITORY")?,
        &io.read("GITHUB_EVENT_NAME")?,
        &io.read("GITHUB_WORKFLOW_REF")?,
        &io.read("GITHUB_REF")?,
        &io.read("GITHUB_REF_PROTECTED")?,
        &io.read("STRATALINT_CACHE_WRITES")?,
    ) {
        return Err(I::denied(branch));
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde_json::{Value, json};
    use std::env;
    use std::error::Error;
    use std::ffi::OsString;
    use std::fs;
    use std::io::{self, Read, Write};
    use std::path::PathBuf;
    use std::process::ExitCode;

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    // verus-boundary 400e58325a2b7f4f25a2d9adabe3772bd19c2b6438b1ca25631233c680999c5c Decode an Actions environment variable, preserving invalid Unicode errors and treating absent inputs as empty.
    pub(crate) fn input(key: &str) -> Result<String> {
        match env::var(key) {
            Err(env::VarError::NotPresent) => Ok(String::new()),
            value => Ok(value?),
        }
    }

    use crate::publication_policy::{BRANCH, REPO};

    // verus-boundary 72560349f5e6da00f84c58b2e74d5c71c74e7e63cfd1267de79d8b00fb552bf9 Forward the installed repository, branch and selected publisher role to verified environment admission.
    pub(crate) fn check_publisher(report: bool) -> Result<()> {
        writer_environment(&mut Native, report, false, REPO, BRANCH)
    }

    // verus-boundary 50f833967c452783d5de662100a611c9214ad060a10ee98b159757bbad253aee Forward the installed repository and branch for verified compiler worker admission.
    pub(crate) fn check_compiler_worker() -> Result<()> {
        writer_environment(&mut Native, false, true, REPO, BRANCH)
    }

    struct Native;
    impl Numbers for Native {
        // verus-boundary b0961720dc7a724e892530cb41112609fcb84825bf9f3126d49b72e970337dfb Use native Unicode whitespace and BOM trimming for Actions numbers.
        fn trim(raw: &str) -> &str {
            raw.trim_matches(|c: char| c.is_whitespace() || c == '\u{feff}')
        }

        // verus-boundary c981e3a3920d357f9481095c667d56c918a5148e3c359af1e7f068ddb420b0f4 Parse the digits after the verified two-byte ASCII prefix with Rust's unsigned radix parser.
        fn unsigned(text: &str, radix: u32) -> Option<u64> {
            u64::from_str_radix(&text[2..], radix).ok()
        }

        // verus-boundary d9ead71676d0febec9bc75ebdfc3b5ca9bf23b961e8cda32c2b853adb7adb619 Use Rust f64 parsing, integral-value filtering and the saturating u64 cast for decimal Actions numbers.
        fn numeric(text: &str) -> Option<u64> {
            text.parse::<f64>().ok().filter(|n| n.fract() == 0.0).map(|n| n as u64)
        }
    }

    impl PlanInputs for Native {
        type Error = Box<dyn Error>;
        type Folder = PathBuf;
        type Codec = Native;

        // verus-boundary 04c0f121586a3e6834194b4b02351d974d6cf6feb12187305d1cdae68ac8dd58 Forward one named input to the Actions environment decoder.
        fn read(&mut self, key: &str) -> Result<String> {
            input(key)
        }

        // verus-boundary 78f39d2b6477ab409052374bb1501925a4539b684b030e404b6762f4c78edcc1 Forward the selected publisher role to the existing writer environment reader.
        fn publisher(&mut self, report: bool) -> Result<()> {
            check_publisher(report)
        }

        // verus-boundary 1358af3efe8efb645f51e04b36a71cffed8a7097a435d8a252349d3413c6acf0 Decode the runner's temporary directory and retain the native path.
        fn folder(&mut self) -> Result<PathBuf> {
            Ok(PathBuf::from(env::var("RUNNER_TEMP")?))
        }

        // verus-boundary be81934c132acf0a9f4d47d00f795963b6d7462513593f8d7804f5ccc9de42fe Join the requested leaf with PathBuf and return the lossy Unicode path.
        fn path(dir: &PathBuf, name: &str) -> String {
            dir.join(name).to_string_lossy().into_owned()
        }

        // verus-boundary 0936056d6c30d42052ebb8d6ea14f454748cc08e66699ef21210114fe16cd95c Use the standard decimal formatting of u64.
        fn decimal(n: u64) -> String {
            n.to_string()
        }

        // verus-boundary 4d5118a6667dda6cf7e0bee260d2a895de18cfec85b0cd9fa7916727251d71f8 Use the checked u64 to usize conversion and preserve its native error.
        fn convert(n: u64) -> Result<usize> {
            Ok(usize::try_from(n)?)
        }

        // verus-boundary 9d952276a9f85e3c66d4a6fd33de7d6eb06cecab5a7944cbfe3fb495bcab6e81 Format the installed branch in the native protected Release publisher diagnostic.
        fn denied(branch: &str) -> Self::Error {
            format!("shared cache writes require the protected {branch} Release publisher").into()
        }

        // verus-boundary 897905e752ae455fab852935aac577ba1a60b33abeeb9d91702d0081477c52f7 Box a static diagnostic for the native CLI.
        fn failure(msg: &'static str) -> Self::Error {
            msg.into()
        }
    }

    impl RestoreInputs for Native {
        // verus-boundary 2692d03ac8996c398102bbaf3bb27eb5d246dddeb480a4b603b446ca5b1b62f4 Read the selected targets file as native bytes and retain the filesystem error.
        fn contents(&mut self, file: &str) -> Result<Vec<u8>> {
            Ok(fs::read(file)?)
        }

        // verus-boundary 615255633cccbaf34c02b33e9ebd5589a71f91b7be5573fa40ea587b6bbcf9f3 Decode invalid UTF-8 lossily and test for an empty Unicode and BOM trimmed view.
        fn blank(data: &[u8]) -> bool {
            Native::trim(&String::from_utf8_lossy(data)).is_empty()
        }

        // verus-boundary 4e8c47b029b934f7156dbf9204cee9820f6d19e90da7fc36b53af75d63b51c79 Collect the native whitespace iterator in order with duplicates.
        fn words(text: &str) -> Vec<String> {
            text.split_whitespace().map(String::from).collect()
        }
    }

    // verus-boundary 1c3bdbca64201e39d0bfc0a26966cbd181fd81716e56b5f70aaf01d92d52dd5d Supply the native environment to the verified report capacity path.
    pub(crate) fn report_capacity() -> Result<u64> {
        report_limit(&mut Native)
    }

    // verus-boundary 7f47cc2498280160246c6d3892be72b0a63cfb7d7d2d93229571540b09055d49 Project CLI strings, build-time binding and workspace file metadata into checkout_capable.
    pub(crate) fn checkout_supported(kind: &str, op: &str) -> bool {
        checkout_capable(
            kind == "compiler",
            op == "module-plan",
            std::path::Path::new("src/D5Checks/host_lake.py").is_file(),
            option_env!("LEAN_CACHE_REPOSITORY").is_some(),
            std::path::Path::new("lakefile.toml").is_file(),
            std::path::Path::new("src/OmegaChecks/strict_lake.py").is_file(),
        )
    }

    // verus-boundary eaa4f94474e346463129b0d39187b15a2abbc75b3780f745b3e9fa61e94a3235 Supply the native environment to the verified compiler admission path.
    pub(crate) fn admit_compiler_plan() -> Result<()> {
        admit(&mut Native)
    }

    // verus-boundary ba1a09af9cae4a67d2cc8f2b4e00afdfc62db420910faa24fae164c75b9729b7 Supply the native environment to the verified checkout limits path.
    pub(crate) fn compiler_limits() -> Result<(u64, usize)> {
        limits(&mut Native)
    }

    impl StatusIO for Native {
        type Record = Value;
        type Destination = OsString;

        // verus-boundary ab43443ab270e2bd56071418dd82bc28df440bffeed18b1b5039b784e24e6eb4 Read standard input to EOF and propagate the native read error.
        fn receive(&mut self) -> Result<Vec<u8>> {
            let mut bytes = Vec::new();
            io::stdin().read_to_end(&mut bytes)?;
            Ok(bytes)
        }

        // verus-boundary 160bdc9c2170ed0b77e4a51c5ac2dc6005d0d33f8106b0f26ee0cccf2963482f Write the complete input byte slice to native stdout.
        fn echo(&mut self, data: &[u8]) -> Result<()> {
            Ok(io::stdout().write_all(data)?)
        }

        // verus-boundary 606ec440461aa93f66002ad2fb6005221fa9f56e66f5db7730de9eef43c19b44 Decode the last trimmed lossy UTF-8 line via Rust lines and serde_json, preserving absent or undecodable status.
        fn last(data: &[u8]) -> Option<Value> {
            String::from_utf8_lossy(data).trim().lines().last()
                .and_then(|line| serde_json::from_str(line).ok())
        }

        // verus-boundary f3b67f3304143afac838863dc68d7e90921cb910fc671b036b448f3de4196a95 Project an optional string from a named JSON field.
        fn field<'a>(record: &'a Value, key: &str) -> Option<&'a str> {
            record[key].as_str()
        }

        // verus-boundary 3c84c8c49a95c64c49b4cdb9f6fb73424a83e211c99b26e8e92dd26c381120c6 Print a verified message and newline to stdout.
        fn say(&mut self, text: &str) {
            println!("{text}");
        }

        // verus-boundary 26da7c07f8a590732e17ac5f1054d547e607fe29c0e61d56e8add388741214c8 Print a verified warning and newline to stderr.
        fn warn(&mut self, text: &str) {
            eprintln!("{text}");
        }

        // verus-boundary 8b6e91c51b1bb0483b5f9d79abb1f858ec8d0ef05640f11725ce2de674a03d70 Read the optional native summary path, preserving non-Unicode strings.
        fn summary(&mut self) -> Option<OsString> {
            env::var_os("GITHUB_STEP_SUMMARY")
        }

        // verus-boundary cdb7ae5f5f1a5031efb6145f2b6ad695f9576127041f58908b24f2f3b7c05652 Use OsString emptiness without converting the native path.
        fn is_empty(path: &OsString) -> bool {
            path.is_empty()
        }

        // verus-boundary f793cf111fb6bab389632749e12d5b6a1fa068abcc428124f3b33a47e9c3e2fc Open or create the native job summary in append mode and write one line.
        fn append(&mut self, path: OsString, message: &str) -> Result<()> {
            let mut file = fs::OpenOptions::new().create(true).append(true).open(path)?;
            Ok(writeln!(file, "{message}")?)
        }

        // verus-boundary 70860421e18a7fb042c7ccca93392a6c93471983245338baffc799492f79a3f3 Format the native summary I/O error on stderr.
        fn summary_error(&mut self, error: Self::Error) {
            eprintln!("Could not write the compiler cache job summary: {error}");
        }
    }

    #[derive(serde::Serialize)]
    struct Response {
        args: Option<Vec<String>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        checkout: Option<bool>,
    }

    impl Command for Native {
        type Word = OsString;

        // verus-boundary d5c709ce97b711c0a434e1d747b432e816de58487820806f284411332547833d Borrow a Unicode argument only when native OsString decoding succeeds.
        fn word(s: &OsString) -> Option<&str> {
            s.to_str()
        }

        // verus-boundary 582dd1b286aef1fb90f8dab0295c9d539e898206eec2e7dc68d5d0682d7fa266 Parse one native decimal u8 and retain the numeric parser error.
        fn status(s: &str) -> Result<u8> {
            Ok(s.parse()?)
        }

        // verus-boundary 8d6e893bccf5531df13e9754fe91d00fde86457a9f970c199641b849aea9dd16 Forward the original kind and operation to the checkout capability reader.
        fn checkout(&mut self, kind: &str, op: &str) -> bool {
            checkout_supported(kind, op)
        }

        // verus-boundary dc9d0b8cd0398df31900663eb9f5bbe220cdf3d1b4e97abc4f8e21bbfe2512c0 Serialize the verified response through serde, omitting an absent checkout field, and print one line.
        fn reply(&mut self, args: Option<Vec<String>>, checkout: Option<bool>) {
            println!("{}", json!(Response { args, checkout }));
        }

        // verus-boundary 22add33b08fc72414764f25ac24673c6842aac120d3c558cc0b346feabec6841 Format one native execution error on stderr.
        fn error(&mut self, e: Self::Error) {
            eprintln!("{e}");
        }
    }

    // verus-boundary 503caca0985651cf058c88b010c62635c6b5f7aeb9cbc865d5cd3b7b0df86a7f Supply native arguments and streams and convert the verified command byte to ExitCode.
    pub fn run(args: &[OsString]) -> ExitCode {
        ExitCode::from(command(&mut Native, args))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::collections::VecDeque;

        struct Inputs {
            data: Vec<u8>,
            words: VecDeque<(&'static str, std::result::Result<&'static str, &'static str>)>,
        }

        impl Inputs {
            fn new<const N: usize>(entries: [(&'static str, &'static str); N]) -> Self {
                Self { data: Vec::new(), words: entries.into_iter().map(|(k,v)|(k,Ok(v))).collect() }
            }
            fn step(&mut self, key: &str) -> Result<String> {
                let (expected, value) = self.words.pop_front().expect("unexpected read");
                assert_eq!(key, expected);
                Ok(value?.to_string())
            }
            fn finished(&self) {
                assert!(self.words.is_empty(), "{:?}",self.words);
            }
        }

        impl PlanInputs for Inputs {
            type Error = Box<dyn Error>;
            type Folder = PathBuf;

            fn read(&mut self, key: &str) -> Result<String> {
                self.step(key)
            }
            fn publisher(&mut self, report: bool) -> Result<()> {
                self.step(if report { "report" } else { "compiler" }).map(drop)
            }
            fn folder(&mut self) -> Result<PathBuf> {
                self.step("RUNNER_TEMP").map(PathBuf::from)
            }
            type Codec = Native;
            fn path(dir: &PathBuf, name: &str) -> String {
                Native::path(dir, name)
            }
            fn decimal(n: u64) -> String {
                Native::decimal(n)
            }
            fn convert(n: u64) -> Result<usize> {
                Native::convert(n)
            }
            fn denied(branch: &str) -> Self::Error {
                Native::denied(branch)
            }
            fn failure(msg: &'static str) -> Self::Error {
                msg.into()
            }
        }

        const ADMIT: [(&str, &str); 5] = [
            ("INPUT_KIND",""), ("compiler","ok"), ("RUNNER_TEMP","/path to files"),
            ("SHARD_MIB",""), ("LEAN_COMPILER_WORKERS",""),
        ];

        #[test]
        fn compiler_admission_rejects_wrong_kind_and_preserves_each_first_read_error() {
            let mut io=Inputs::new([("INPUT_KIND","report")]);
            assert_eq!(admit(&mut io).unwrap_err().to_string(),"expected compiler plan");
            io.finished();
            for i in 0..ADMIT.len() {
                let mut io=Inputs::new(ADMIT);
                io.words[i].1=Err("original read error");
                assert_eq!(admit(&mut io).unwrap_err().to_string(),"original read error");
                assert_eq!(io.words.len(),ADMIT.len()-i-1);
            }
        }

        #[test]
        fn checkout_limits_read_again_after_admission_and_preserve_the_second_values() -> Result<()> {
            let mut io=Inputs::new(ADMIT);
            io.words.extend([("SHARD_MIB",Ok("0x2")),("LEAN_COMPILER_WORKERS",Ok("7e0"))]);
            assert_eq!(limits(&mut io)?,(2 * 1048576,7));
            io.finished();
            let mut io=Inputs::new(ADMIT);
            io.words.push_back(("SHARD_MIB",Ok("2048")));
            assert_eq!(limits(&mut io).unwrap_err().to_string(),"invalid shard size");
            io.finished();
            let mut io=Inputs::new(ADMIT);
            io.words.extend([("SHARD_MIB",Ok("")),("LEAN_COMPILER_WORKERS",Err("second worker read"))]);
            assert_eq!(limits(&mut io).unwrap_err().to_string(),"second worker read");
            io.finished();
            Ok(())
        }

        #[test]
        fn plan_arguments_match_default_and_explicit_compiler_but_report_skips_workers() -> Result<()> {
            for kind in ["","compiler"] {
                let mut io=Inputs::new([("compiler","ok"),("RUNNER_TEMP","/path to files"),
                                        ("SHARD_MIB",""),("LEAN_COMPILER_WORKERS","")]);
                assert_eq!(plan_args(&mut io,kind)?,[
                    "plan","--kind","compiler","--capacity","268435456","--output",
                    "/path to files/module-plan.json","--prepare-release","--compiler-dag",
                    "--legacy-checkpoints","--workers","500"
                ]);
                io.finished();
            }
            let mut io=Inputs::new([("report","ok"),("RUNNER_TEMP","/tmp"),("SHARD_MIB","2047")]);
            assert_eq!(plan_args(&mut io,"report")?,["plan","--kind","report","--capacity",
                "2146435072","--output","/tmp/module-plan.json","--prepare-release"]);
            io.finished();
            Ok(())
        }

        #[test]
        fn action_numbers_retain_radix_trimming_integrality_and_worker_bounds() -> Result<()> {
            for text in ["0x1","0X1","1e0","\u{feff}1 ","0b1","0B1","0o1","0O1"] {
                let mut io=Inputs::new([("INPUT_KIND","report"),("report","ok"),("SHARD_MIB",text)]);
                assert_eq!(report_limit(&mut io)?,1048576);
                io.finished();
            }
            for text in ["0","2048","0x+1","0.5","NaN","-1"," ","0b","0O8"] {
                let mut io=Inputs::new([("INPUT_KIND","report"),("report","ok"),("SHARD_MIB",text)]);
                assert_eq!(report_limit(&mut io).unwrap_err().to_string(),"shard_mib must be between 1 and 2047");
                io.finished();
            }
            for text in ["0","1.1","9007199254740992"] {
                let mut io=Inputs::new(ADMIT);
                io.words[4].1=Ok(text);
                assert_eq!(admit(&mut io).unwrap_err().to_string(),
                           "LEAN_COMPILER_WORKERS must be a positive safe integer");
                io.finished();
            }
            let mut io=Inputs::new(ADMIT);
            io.words[0].1=Ok("compiler");
            io.words[4].1=Ok("9007199254740991");
            admit(&mut io)?;
            io.finished();
            Ok(())
        }

        impl RestoreInputs for Inputs {
            fn contents(&mut self, file: &str) -> Result<Vec<u8>> {
                Ok(self.step(file)?.into_bytes())
            }

            fn blank(data: &[u8]) -> bool {
                Native::blank(data)
            }

            fn words(text: &str) -> Vec<String> {
                Native::words(text)
            }
        }

        const RESTORE: [(&str, &str); 6] = [
            ("INPUT_TARGETS-FILE", ""), ("INPUT_TARGETS", "\n A　B A \t"),
            ("INPUT_STAGED", "false"), ("GITHUB_JOB", "omega-batch"),
            ("INPUT_LAKE-SEED", "true"), ("GITHUB_EVENT_NAME", "pull_request"),
        ];

        #[test]
        fn targets_file_preempts_inline_names_and_blank_contents_short_circuit() -> Result<()> {
            for blank in ["", " \u{feff}\r\n"] {
                let mut io = Inputs::new([("INPUT_TARGETS-FILE", "a b"), ("a b", blank)]);
                assert!(restore(&mut io, "compiler", "")?.is_none());
                io.finished();
            }
            let mut io = Inputs::new([("INPUT_TARGETS-FILE", "a b"), ("a b", "A")]);
            io.words[1].1 = Err("unreadable");
            assert_eq!(restore(&mut io, "", "").unwrap_err().to_string(), "unreadable");
            io.finished();
            let mut io = Inputs::new([
                ("INPUT_TARGETS-FILE", "a b"), ("a b", "A"),
                ("INPUT_STAGED", "true"), ("GITHUB_JOB", "current"),
                ("INPUT_LAKE-SEED", "true"), ("GITHUB_EVENT_NAME", "pull_request"),
            ]);
            assert_eq!(restore(&mut io, "compiler", "v")?.unwrap(),
                ["restore", "--kind", "compiler", "--staged", "--version", "v", "--targets-file", "a b"]);
            io.finished();
            assert!(!Native::blank(&[0xff]));
            Ok(())
        }

        #[test]
        fn restore_preserves_duplicate_targets_and_only_eligible_pr_jobs_use_lake_seed() -> Result<()> {
            for (job, kind, version, event, seed) in [
                ("omega-batch", "", "v", "pull_request", true),
                ("current", "", "v", "pull_request", false),
                ("current", "", "", "pull_request", true),
                ("current", "report", "", "pull_request", false),
                ("omega-batch", "compiler", "v", "pull_request", false),
                ("omega-batch", "", "", "push", false),
                ("other", "", "", "pull_request", false),
                ("omega-batch", "", "Ω-reports", "pull_request", true),
            ] {
                let mut io = Inputs::new(RESTORE);
                io.words[3].1 = Ok(job);
                io.words[5].1 = Ok(event);
                let mut expected = vec!["restore"];
                if !kind.is_empty() { expected.extend(["--kind", kind]); }
                if !version.is_empty() { expected.extend(["--version", version]); }
                if seed { expected.push("--lake-seed"); }
                expected.extend(["--targets", "A", "B", "A"]);
                assert_eq!(restore(&mut io, kind, version)?.unwrap(), expected);
                io.finished();
            }
            Ok(())
        }

        #[test]
        fn restore_rejects_staging_and_seed_conflicts_after_ordered_reads() -> Result<()> {
            for i in 0..RESTORE.len() {
                let mut io = Inputs::new(RESTORE);
                io.words[i].1 = Err("read failed");
                assert_eq!(restore(&mut io, "", "").unwrap_err().to_string(), "read failed");
                assert_eq!(io.words.len(), RESTORE.len() - i - 1);
            }
            for (staged, kind, version, targets) in [
                ("true", "", "v", "A"), ("true", "report", "", "A"),
                ("", "", "Ω-report", "A"), ("", "compiler", "", "A"), ("", "", "", " "),
            ] {
                let mut io = Inputs::new(RESTORE);
                io.words[2].1 = Ok(staged);
                io.words[1].1 = Ok(targets);
                let message = if staged == "true" {
                    "--staged requires --kind and --version"
                } else {
                    "--lake-seed requires a normal published restore with --targets or --targets-file"
                };
                assert_eq!(restore(&mut io, kind, version).unwrap_err().to_string(), message);
                io.finished();
            }
            let mut io = Inputs::new(RESTORE);
            io.words[1].1 = Ok("   ");
            io.words[4].1 = Ok("True");
            assert_eq!(restore(&mut io, "", "")?.unwrap(), ["restore"]);
            io.finished();
            Ok(())
        }

        #[test]
        fn request_forwards_restore_and_plan_without_a_second_publisher_check() -> Result<()> {
            let mut io = Inputs::new(RESTORE);
            assert_eq!(request(&mut io, "restore-published", "", "v")?.unwrap(),
                ["restore", "--version", "v", "--lake-seed", "--targets", "A", "B", "A"]);
            io.finished();
            let mut io = Inputs::new([("INPUT_TARGETS-FILE", "empty"), ("empty", "")]);
            assert_eq!(request(&mut io, "restore-published", "compiler", "")?, None);
            io.finished();
            for kind in ["", "compiler", "report"] {
                let mut io = Inputs::new(ADMIT);
                io.words.pop_front();
                if kind == "report" {
                    io.words[0].0 = "report";
                    io.words.pop_back();
                }
                let mut direct = Inputs { data: Vec::new(), words: io.words.clone() };
                assert_eq!(request(&mut io, "module-plan", kind, "")?, Some(plan_args(&mut direct, kind)?));
                io.finished();
                direct.finished();
            }
            Ok(())
        }

        #[test]
        fn stage_and_promote_keep_their_distinct_arguments_and_publishers() -> Result<()> {
            for kind in ["compiler", "report"] {
                let mut io = Inputs::new([(kind, ""), ("RUNNER_TEMP", "/x y")]);
                assert_eq!(request(&mut io, "module-stage", kind, "")?.unwrap(), [
                    "finish", "--stage-only", "--plan", "/x y/module-plan.json",
                    "--output", "/x y/module-index.json",
                ]);
                io.finished();
                let mut io = Inputs::new([(kind, ""), ("RUNNER_TEMP", "/x y")]);
                assert_eq!(request(&mut io, "module-promote", kind, "v Ω")?.unwrap(),
                    ["promote", "--kind", kind, "--version", "v Ω"]);
                io.finished();
            }
            Ok(())
        }

        #[test]
        fn promotion_rejects_incomplete_inputs_only_after_publisher_and_directory() {
            for (kind, version) in [("", ""), ("", "v"), ("compiler", "")] {
                for i in 0..3 {
                    let mut io = Inputs::new([("compiler", ""), ("RUNNER_TEMP", "")]);
                    let expected = ["access", "temp", "promotion requires kind and version"][i];
                    if i < 2 { io.words[i].1 = Err(expected); }
                    assert_eq!(request(&mut io, "module-promote", kind, version).unwrap_err().to_string(), expected);
                    assert_eq!(io.words.len(), usize::from(i == 0));
                }
            }
            let mut io = Inputs::new([("compiler", ""), ("RUNNER_TEMP", "")]);
            assert_eq!(request(&mut io, "unknown", "", "").unwrap_err().to_string(), "unsupported module operation");
            io.finished();
        }

        impl StatusIO for Inputs {
            type Record = Value;
            type Destination = OsString;

            fn receive(&mut self) -> Result<Vec<u8>> {
                self.step("stdin")?;
                Ok(self.data.clone())
            }

            fn echo(&mut self, data: &[u8]) -> Result<()> {
                assert_eq!(data, self.data);
                self.step("echo").map(drop)
            }

            fn last(data: &[u8]) -> Option<Value> {
                Native::last(data)
            }

            fn field<'a>(record: &'a Value, key: &str) -> Option<&'a str> {
                Native::field(record, key)
            }

            fn say(&mut self, text: &str) {
                assert_eq!(self.step("stdout").unwrap(), text);
            }

            fn warn(&mut self, text: &str) {
                assert_eq!(self.step("stderr").unwrap(), text);
            }

            fn summary(&mut self) -> Option<OsString> {
                let name = self.step("summary").unwrap();
                (name != "absent").then(|| name.into())
            }

            fn is_empty(path: &OsString) -> bool {
                Native::is_empty(path)
            }

            fn append(&mut self, path: OsString, message: &str) -> Result<()> {
                assert_eq!(self.step("append")?, path.to_str().unwrap());
                assert_eq!(self.step("line")?, message);
                Ok(())
            }

            fn summary_error(&mut self, e: Self::Error) {
                assert_eq!(self.step("summary error").unwrap(), e.to_string());
            }
        }

        const OK_TEXT: &str = "Compiler cache release published and verified (100%).";
        const NEWER: &str = "A newer compiler cache release superseded this version.";

        #[test]
        fn promotion_echoes_raw_bytes_and_uses_only_the_last_complete_status() -> Result<()> {
            for (status, text) in [("published", OK_TEXT), ("superseded", NEWER)] {
                let mut io = Inputs::new([
                    ("stdin", ""), ("echo", ""), ("stdout", text), ("summary", "a b"),
                    ("append", "a b"), ("line", text),
                ]);
                io.data = b"\xff\n{\"version\":\"v\",\"status\":\"unknown\"}\n".to_vec();
                io.data.extend(format!("{}\r\n \n", json!({"version":"v","status":status})).bytes());
                report_promotion(&mut io, "v")?;
                io.finished();
            }
            Ok(())
        }

        #[test]
        fn promotion_never_announces_an_invalid_last_line_or_mismatched_version() -> Result<()> {
            for (version, record, missing) in [
                ("v", "\r\n", true),
                ("v", "{\"version\":\"v\",\"status\":\"published\"}\nnot-json", true),
                ("v", "null", false),
                ("v", "{\"version\":\"x\",\"status\":\"published\"}", false),
                ("", "{\"version\":\"\",\"status\":\"superseded\"}", false),
                ("v", "{\"version\":\"v\",\"status\":false}", false),
                ("v", "{\"version\":1,\"status\":\"published\"}", false),
            ] {
                let diagnostic = if missing { "No compiler promotion status was reported." }
                    else { "Unrecognized compiler promotion status." };
                let mut io = Inputs::new([("stdin",""), ("echo",""), ("stderr",diagnostic)]);
                io.data = record.as_bytes().to_vec();
                report_promotion(&mut io, version)?;
                io.finished();
            }
            Ok(())
        }

        #[test]
        fn promotion_propagates_stream_errors_but_missing_or_failed_summaries_are_optional() -> Result<()> {
            for i in 0..2 {
                let mut io = Inputs::new([("stdin", ""), ("echo", "")]);
                io.words[i].1 = Err("stream");
                assert_eq!(report_promotion(&mut io, "v").unwrap_err().to_string(), "stream");
                assert_eq!(io.words.len(), 1-i);
            }
            for summary in ["absent", "", "/file"] {
                let mut io = Inputs::new([
                    ("stdin", ""), ("echo", ""), ("stdout", OK_TEXT), ("summary", summary),
                ]);
                if summary == "/file" {
                    io.words.extend([("append", Err("denied")), ("summary error", Ok("denied"))]);
                }
                io.data = br#"{"version":"v","status":"published"}"#.to_vec();
                report_promotion(&mut io, "v")?;
                io.finished();
            }
            Ok(())
        }

        impl Command for Inputs {
            type Word = OsString;

            fn word(s: &OsString) -> Option<&str> {
                Native::word(s)
            }
            fn status(s: &str) -> Result<u8> {
                Native::status(s)
            }
            fn checkout(&mut self, kind: &str, op: &str) -> bool {
                self.step(&format!("checkout {kind} {op}")).unwrap() == "yes"
            }
            fn reply(&mut self, args: Option<Vec<String>>, checkout: Option<bool>) {
                assert_eq!(json!(Response { args, checkout }).to_string(), self.step("json").unwrap());
            }
            fn error(&mut self, e: Self::Error) {
                assert_eq!(self.step("error").unwrap(), e.to_string());
            }
        }

        fn invoke(io: &mut Inputs, words: &[&str]) -> u8 {
            let args: Vec<OsString> = words.iter().map(OsString::from).collect();
            let code = command(io, &args);
            io.finished();
            code
        }

        #[test]
        fn command_preserves_kind_version_operation_and_arity_error_precedence() {
            let mut io = Inputs::new([("INPUT_KIND", "other"), ("error", "invalid publication kind")]);
            assert_eq!(invoke(&mut io, &[]), 1);
            for i in 0..2 {
                let mut io = Inputs::new([("INPUT_KIND","compiler"), ("INPUT_VERSION","")]);
                io.words[i].1 = Err("first read");
                io.words.truncate(i+1);
                io.words.push_back(("error", Ok("first read")));
                assert_eq!(invoke(&mut io, &["invalid", "none"]), 1);
            }
            for (words, error) in [
                (&[][..], "expected module operation"),
                (&["module-result"][..], "expected module operation"),
                (&["bad", "none"][..], "unsupported module operation"),
                (&["module-request", "module-stage", "more"][..],
                    "expected module-request OPERATION or module-result OPERATION STATUS"),
                (&["module-result", "module-stage"][..],
                    "expected module-request OPERATION or module-result OPERATION STATUS"),
                (&["module-result", "module-stage", "256"][..], "number too large to fit in target type"),
            ] {
                let mut io = Inputs::new([("INPUT_KIND",""), ("INPUT_VERSION",""), ("error",error)]);
                assert_eq!(invoke(&mut io, words), 1);
            }
        }

        #[test]
        fn command_distinguishes_non_unicode_operation_and_exit_code() {
            use std::os::unix::ffi::OsStringExt;
            for (i, error) in [(1, "expected module operation"), (2, "invalid exit code")] {
                let mut words = ["module-result", "module-plan", "0"].map(OsString::from);
                words[i] = OsString::from_vec(vec![0xff]);
                let mut io = Inputs::new([("INPUT_KIND",""), ("INPUT_VERSION",""), ("error",error)]);
                assert_eq!(command(&mut io, &words), 1);
                io.finished();
            }
        }

        #[test]
        fn command_only_allows_an_unversioned_restore_to_miss() {
            for (op, version, code, result) in [
                ("restore-published", "", "3", 0),
                ("restore-published", "v", "3", 1),
                ("module-stage", "", "3", 1),
                ("restore-published", "", "4", 1),
                ("module-plan", "", "+0", 0),
                ("module-stage", "", "255", 1),
            ] {
                let mut io = Inputs::new([("INPUT_KIND",""), ("INPUT_VERSION",version)]);
                if result == 0 && code == "3" {
                    io.words.push_back(("stdout", Ok("No published module cache yet. Continuing with the local Lean build.")));
                }
                assert_eq!(invoke(&mut io, &["module-result",op,code]), result);
            }
        }

        #[test]
        fn command_reports_only_successful_explicit_compiler_promotion() {
            let mut io = Inputs::new([
                ("INPUT_KIND","compiler"), ("INPUT_VERSION","v"), ("stdin",""), ("echo",""),
                ("stdout", NEWER), ("summary","absent"),
            ]);
            io.data = br#"{"version":"v","status":"superseded"}"#.to_vec();
            assert_eq!(invoke(&mut io, &["module-result","module-promote","0"]), 0);
            for (kind, status, expected) in [("report","0",0), ("","0",0), ("compiler","1",1)] {
                let mut io = Inputs::new([("INPUT_KIND",kind), ("INPUT_VERSION","v")]);
                assert_eq!(invoke(&mut io, &["module-result","module-promote",status]), expected);
            }
            let mut io = Inputs::new([
                ("INPUT_KIND","compiler"), ("INPUT_VERSION","v"), ("stdin",""), ("echo",""), ("error","broken pipe"),
            ]);
            io.words[3].1 = Err("broken pipe");
            assert_eq!(invoke(&mut io, &["module-result","module-promote","0"]), 1);
        }

        #[test]
        fn request_omits_checkout_for_old_layouts_and_preserves_null_targets() {
            let mut io = Inputs::new([
                ("INPUT_KIND","compiler"), ("INPUT_VERSION","v"), ("INPUT_TARGETS-FILE","list"),
                ("list"," "), ("checkout compiler restore-published","no"), ("json",r#"{"args":null}"#),
            ]);
            assert_eq!(invoke(&mut io, &["module-request","restore-published"]), 0);
            let mut io = Inputs::new([
                ("INPUT_KIND","compiler"), ("INPUT_VERSION",""), ("compiler",""), ("RUNNER_TEMP","/t"),
                ("SHARD_MIB","1"), ("LEAN_COMPILER_WORKERS","4"), ("checkout compiler module-plan","yes"),
                ("json", r#"{"args":["plan","--kind","compiler","--capacity","1048576","--output","/t/module-plan.json","--prepare-release","--compiler-dag","--legacy-checkpoints","--workers","4"],"checkout":true}"#),
            ]);
            assert_eq!(invoke(&mut io, &["module-request","module-plan"]), 0);
            let mut io = Inputs::new([
                ("INPUT_KIND","compiler"), ("INPUT_VERSION",""), ("compiler",""), ("error","refused"),
            ]);
            io.words[2].1 = Err("refused");
            assert_eq!(invoke(&mut io, &["module-request","module-stage"]), 1);
        }

        const WRITER: [(&str, &str); 6] = [
            ("GITHUB_REPOSITORY", "owner/project"),
            ("GITHUB_EVENT_NAME", "push"),
            ("GITHUB_WORKFLOW_REF", "owner/project/.github/workflows/cache-release-publish.yml@refs/heads/stable"),
            ("GITHUB_REF", "refs/heads/stable"),
            ("GITHUB_REF_PROTECTED", "true"),
            ("STRATALINT_CACHE_WRITES", "true"),
        ];

        #[test]
        fn writer_reads_each_action_input_once_before_deciding_and_propagates_the_first_error() -> Result<()> {
            let mut io = Inputs::new(WRITER);
            writer_environment(&mut io, false, false, "owner/project", "stable")?;
            io.finished();
            for i in 0..WRITER.len() {
                let mut io = Inputs::new(WRITER);
                io.words[0].1 = Ok("other/project");
                io.words[i].1 = Err("input encoding");
                let e = writer_environment(&mut io, false, false, "owner/project", "stable").unwrap_err();
                assert_eq!(e.to_string(), "input encoding");
                assert_eq!(io.words.len(), WRITER.len() - i - 1);
            }
            Ok(())
        }

        #[test]
        fn writer_does_not_accept_repository_or_branch_from_the_workflow() {
            let diagnostic = "shared cache writes require the protected stable Release publisher";
            for i in 0..WRITER.len() {
                let mut io = Inputs::new(WRITER);
                io.words[i].1 = Ok("");
                assert_eq!(writer_environment(&mut io, false, false, "owner/project", "stable")
                    .unwrap_err().to_string(), diagnostic);
                io.finished();
            }
            let mut io = Inputs::new(WRITER);
            io.words[2].1 = Ok("owner/project/.github/workflows/cache-release-publish.yml@refs/heads/dev");
            io.words[3].1 = Ok("refs/heads/dev");
            assert_eq!(writer_environment(&mut io, false, false, "owner/project", "stable")
                .unwrap_err().to_string(), diagnostic);
            io.finished();
            let mut io = Inputs::new(WRITER);
            io.words[0].1 = Ok("other/project");
            io.words[2].1 = Ok("other/project/.github/workflows/cache-release-publish.yml@refs/heads/stable");
            assert_eq!(writer_environment(&mut io, false, false, "owner/project", "stable")
                .unwrap_err().to_string(), diagnostic);
            io.finished();
        }

        #[test]
        fn writer_binds_publisher_and_child_workflows_to_their_original_events() {
            let compiler = WRITER[2].1;
            let reports = "owner/project/.github/workflows/report-release-publish.yml@refs/heads/stable";
            let child = "owner/project/.github/workflows/ci-lean-generation-compile.yml@refs/heads/stable";
            for (workflow, event, report, worker, expected) in [
                (compiler, "schedule", false, false, true),
                (compiler, "workflow_dispatch", false, false, true),
                (compiler, "workflow_run", false, false, false),
                (compiler, "push", false, true, true),
                (reports, "workflow_run", true, false, true),
                (reports, "push", true, false, false),
                (reports, "schedule", false, false, false),
                (child, "workflow_dispatch", false, true, true),
                (child, "workflow_dispatch", false, false, false),
                (child, "schedule", false, true, false),
                (child, "push", false, true, false),
            ] {
                let mut io = Inputs::new(WRITER);
                io.words[1].1 = Ok(event);
                io.words[2].1 = Ok(workflow);
                let result = writer_environment(&mut io, report, worker, "owner/project", "stable");
                assert_eq!(result.is_ok(), expected, "{workflow} {event} {report} {worker}");
                io.finished();
            }
        }
    }
}
