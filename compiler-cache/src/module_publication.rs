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
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == ({
    let reference = "refs/heads/"@ + branch@;
    let prefix = expected@ + "/.github/workflows/"@;
    let parent = if report { "report-release-publish.yml@"@ } else { "cache-release-publish.yml@"@ };
    let manual = event@ == "workflow_dispatch"@;
    repo@ == expected@ && git_ref@ == reference
        && protected@ == "true"@ && enabled@ == "true"@
        && (current@ == prefix + parent + reference
            || (worker && manual && current@ == prefix + "ci-lean-generation-compile.yml@"@ + reference))
        && (event@ == "schedule"@ || manual || (report && event@ == "workflow_run"@)
            || (!report && event@ == "push"@))
})))]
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

    // verus-boundary 122bac92906136b0d2d3c98f4698834b34b6f63aa3c4d54d8ee5422dee4d7d40 Forward publisher environment reads for the requested publication type.
    pub(crate) fn check_publisher(report: bool) -> Result<()> {
        writer_environment(report, false)
    }

    // verus-boundary cb4476ded9deb17245e2ca2ea2409ca6744794c8eb5e4eae4b69ed6bb73f8bca Forward the compiler worker's environment to the same reader.
    pub(crate) fn check_compiler_worker() -> Result<()> {
        writer_environment(false, true)
    }

    // verus-boundary cfd2b46b656db4c292c0078d3a6b1d91023140d9517793976c9a75b5b8a65ea5 Read the six Actions inputs, pass the installed policy to check_writer and translate denial into the CLI diagnostic.
    fn writer_environment(report: bool, worker: bool) -> Result<()> {
        use crate::publication_policy::{BRANCH, REPO};
        if !check_writer(
            report,
            worker,
            REPO,
            BRANCH,
            &input("GITHUB_REPOSITORY")?,
            &input("GITHUB_EVENT_NAME")?,
            &input("GITHUB_WORKFLOW_REF")?,
            &input("GITHUB_REF")?,
            &input("GITHUB_REF_PROTECTED")?,
            &input("STRATALINT_CACHE_WRITES")?,
        ) {
            return Err(format!("shared cache writes require the protected {BRANCH} Release publisher").into());
        }
        Ok(())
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

    fn report_promotion(version: &str) -> Result<()> {
        let mut output = Vec::new();
        io::stdin().read_to_end(&mut output)?;
        io::stdout().write_all(&output)?;
        let text = String::from_utf8_lossy(&output);
        let Some(record) = text
            .trim()
            .lines()
            .last()
            .and_then(|s| serde_json::from_str::<Value>(s).ok())
        else {
            eprintln!("No compiler promotion status was reported.");
            return Ok(());
        };
        let message = match promotion(
            !version.is_empty() && record["version"].as_str() == Some(version),
            record["status"] == "published",
            record["status"] == "superseded",
        ) {
            Promotion::Published => "Compiler cache release published and verified (100%).",
            Promotion::Superseded => "A newer compiler cache release superseded this version.",
            Promotion::Unknown => {
                eprintln!("Unrecognized compiler promotion status.");
                return Ok(());
            }
        };
        println!("{message}");
        if let Some(path) = env::var_os("GITHUB_STEP_SUMMARY").filter(|p| !p.is_empty()) {
            if let Err(error) = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
                .and_then(|mut f| writeln!(f, "{message}"))
            {
                eprintln!("Could not write the compiler cache job summary: {error}");
            }
        }
        Ok(())
    }

    fn execute(args: &[OsString]) -> Result<ExitCode> {
        let kind = input("INPUT_KIND")?;
        if !matches!(kind.as_str(), "" | "compiler" | "report") {
            return Err("invalid publication kind".into());
        }
        let version = input("INPUT_VERSION")?;
        let op = args
            .get(1)
            .and_then(|s| s.to_str())
            .ok_or("expected module operation")?;
        if !matches!(
            op,
            "module-plan" | "module-stage" | "module-promote" | "restore-published"
        ) {
            return Err("unsupported module operation".into());
        }
        match args {
            [command, _] if command == "module-request" => {
                let args = request(&mut Native, op, &kind, &version)?;
                let mut response = json!({"args":args});
                // Omit the field on older layouts so the controller can use
                // the same request protocol after rolling back this pin.
                if checkout_supported(&kind, op) {
                    response["checkout"] = json!(true);
                }
                println!("{response}");
            }
            [command, _, code] if command == "module-result" => {
                let status: u8 = code.to_str().ok_or("invalid exit code")?.parse()?;
                if optional_miss(op == "restore-published", status, !version.is_empty()) {
                    println!(
                        "No published module cache yet. Continuing with the local Lean build."
                    );
                } else if status != 0 {
                    return Ok(ExitCode::FAILURE);
                } else if op == "module-promote" && kind == "compiler" {
                    report_promotion(&version)?;
                }
            }
            _ => {
                return Err(
                    "expected module-request OPERATION or module-result OPERATION STATUS".into(),
                );
            }
        }
        Ok(ExitCode::SUCCESS)
    }

    // verus-boundary e0de06f81104dab6551cb3391d752c3e64b7dadd176bb0a1aa77f877650ce666 Forward OS arguments and map execution errors to stderr and the CLI failure code.
    pub fn run(args: &[OsString]) -> ExitCode {
        execute(args).unwrap_or_else(|error| {
            eprintln!("{error}");
            ExitCode::FAILURE
        })
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::collections::VecDeque;

        struct Inputs {
            words: VecDeque<(&'static str, std::result::Result<&'static str, &'static str>)>,
        }

        impl Inputs {
            fn new<const N: usize>(entries: [(&'static str, &'static str); N]) -> Self {
                Self { words: entries.into_iter().map(|(k,v)|(k,Ok(v))).collect() }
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
                let mut direct = Inputs { words: io.words.clone() };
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
    }
}
