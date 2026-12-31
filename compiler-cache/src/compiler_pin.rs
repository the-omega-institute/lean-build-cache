//! Bind a compiler writer and its retries to one source on the protected branch.
use crate::publication_policy::{commit_id, equal_bytes};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures accept == (
    protected && tip@.len() == 40 && forall|i: int| 0 <= i < tip@.len() ==>
        (('0' as u8) <= (#[trigger] tip@[i]) <= ('9' as u8) || ('a' as u8) <= tip@[i] <= ('f' as u8))
)))]
fn protected_tip(protected: bool, tip: &[u8]) -> bool {
    protected && commit_id(tip)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (run > 0 && attempt > 0 && absolute_temp && absolute_output)
))]
fn workflow_environment(run: u64, attempt: u64, absolute_temp: bool, absolute_output: bool) -> bool {
    run != 0 && attempt != 0 && absolute_temp && absolute_output
}

#[cfg_attr(verus_keep_ghost, verus_spec(skipped => ensures
    skipped == (name@ == "Record superseded compiler workflow"@ && conclusion@ == "success"@)
))]
fn superseded_step(name: &str, conclusion: &str) -> bool {
    name == "Record superseded compiler workflow" && conclusion == "success"
}

#[cfg_attr(verus_keep_ghost, verus_spec(fits => ensures
    fits == (limit is None || prior as int + length as int <= limit->Some_0 as int)
))]
fn fits_file_limit(prior: u64, length: usize, limit: Option<u64>) -> bool {
    match limit {
        None => true,
        Some(max) => prior <= max && (length as u64) <= max - prior,
    }
}

enum Start {
    Choose,
    Skip,
    Restore,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
    (plan is Restore) == (matching == 1 && !expired),
    (plan is Reject) == (matching > 1 || expired || (matching == 0 && prior_work)),
    (plan is Choose) == (matching == 0 && !expired && !prior_work && workflow@ == tip@),
    (plan is Skip) == (matching == 0 && !expired && !prior_work && workflow@ != tip@)
))]
fn start(matching: usize, expired: bool, prior_work: bool, workflow: &[u8], tip: &[u8]) -> Start {
    if expired || matching > 1 {
        Start::Reject
    } else if matching == 1 {
        Start::Restore
    } else if prior_work {
        Start::Reject
    } else if equal_bytes(workflow, tip) {
        Start::Choose
    } else {
        Start::Skip
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == ((name@ == "pin".spec_bytes() || name@ == "publish / pin".spec_bytes())
        && success && !skipped_without_pin)
))]
fn pin_expected(name: &[u8], success: bool, skipped_without_pin: bool) -> bool {
    success
        && !skipped_without_pin
        && (equal_bytes(name, "pin".as_bytes()) || equal_bytes(name, "publish / pin".as_bytes()))
}

struct Pin<'a> {
    source: &'a str,
    upload: bool,
}

// Only a fresh choice can create an artifact. A saved pin remains authoritative
// even when selection has moved forward since the first attempt.
#[cfg_attr(verus_keep_ghost, verus_spec(pin => ensures
    (pin is Some) == ((plan is Choose && restored is None) || (plan is Restore && restored is Some)),
    pin is Some ==> (
        (pin->Some_0.upload == (plan is Choose))
        && (plan is Choose ==> pin->Some_0.source@ == selected@)
        && (plan is Restore ==> pin->Some_0.source@ == restored->Some_0@)
    )
))]
fn bind<'a>(plan: &Start, selected: &'a str, restored: Option<&'a str>) -> Option<Pin<'a>> {
    match (plan, restored) {
        (Start::Choose, None) => Some(Pin {
            source: selected,
            upload: true,
        }),
        (Start::Restore, Some(source)) => Some(Pin {
            source,
            upload: false,
        }),
        _ => None,
    }
}

enum Decision {
    Publish,
    Published,
    Older,
    Superseded,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Reject) == (source@ != merge_base@ || (marker@.len() > 0 && source@ != marker@
        && status@ != "ahead".spec_bytes() && status@ != "behind".spec_bytes())),
    !(result is Reject) ==> (
        ((result is Superseded) == (source@ != selected@ && source@ != marker@))
        && ((result is Published) == (source@ == marker@))
        && ((result is Older) == (source@ == selected@ && marker@.len() > 0 && source@ != marker@
            && status@ == "behind".spec_bytes()))
        && ((result is Publish) == (source@ == selected@ && source@ != marker@
            && (marker@.len() == 0 || status@ == "ahead".spec_bytes())))
    )
))]
fn decide(
    source: &[u8],
    merge_base: &[u8],
    selected: &[u8],
    marker: &[u8],
    status: &[u8],
) -> Decision {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("ahead");
        reveal_strlit("behind");
        assert("ahead".is_ascii());
        assert("behind".is_ascii());
        vstd::string::is_ascii_spec_bytes("ahead");
        vstd::string::is_ascii_spec_bytes("behind");
        assert("ahead".spec_bytes().len() != "behind".spec_bytes().len());
    }
    if !equal_bytes(source, merge_base) {
        return Decision::Reject;
    }
    if equal_bytes(source, marker) {
        return Decision::Published;
    }
    let behind = !marker.is_empty() && equal_bytes(status, "behind".as_bytes());
    if !marker.is_empty() && !behind && !equal_bytes(status, "ahead".as_bytes()) {
        return Decision::Reject;
    }
    if !equal_bytes(source, selected) {
        Decision::Superseded
    } else if behind {
        Decision::Older
    } else {
        Decision::Publish
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait Page:Sized {
type Error;
fn rows(&self,key:&str)->(r:Option<&[Self]>) ensures self.array(key@)==match r{Some(v)=>Some(v@),None=>None};
fn text(&self,key:&str)->(r:Option<&str>) ensures r==self.string(key@);
fn problem(msg:&'static str)->(r:Self::Error) ensures r==Self::failure(msg@);
fn take(v:&mut Self)->(r:Self) ensures r==*old(v);
fn jobs(run:&str)->(r:String) ensures r@=="actions/runs/"@+run@+"/jobs?filter=all&per_page=100"@;
spec fn array(&self,key:Seq<char>)->Option<Seq<Self>>;
spec fn string(&self,key:Seq<char>)->Option<&str>;
spec fn failure(msg:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Page: Sized {
    type Error;
    fn rows(&self, key: &str) -> Option<&[Self]>;
    fn text(&self, key: &str) -> Option<&str>;
    fn problem(msg: &'static str) -> Self::Error;
    fn take(v: &mut Self) -> Self;
    fn jobs(run: &str) -> String;
}

const NO_JOBS: &str = "missing run jobs";
const NO_JOB_NAME: &str = "missing job name";
#[cfg(verus_keep_ghost)]
verus! {
spec fn value(s:Option<&str>)->Seq<char>{match s{None=>""@,Some(x)=>x@}}
spec fn skipped<T:Page>(rows:Seq<T>)->bool
    decreases rows.len()
{
    rows.len()>0 && ((value(rows[0].string("name"@))=="Record superseded compiler workflow"@
        && value(rows[0].string("conclusion"@))=="success"@) || skipped(rows.drop_first()))
}
spec fn jobs_result<T:Page>(rows:Seq<T>)->Result<bool,T::Error>
    decreases rows.len()
{
    if rows.len()==0{Ok(false)}else{
        let job=rows[0];
        match job.string("name"@){
            None=>Err(T::failure(NO_JOB_NAME@)),
            Some(name)=>if (name.spec_bytes()=="pin".spec_bytes() || name.spec_bytes()=="publish / pin".spec_bytes())
                && value(job.string("conclusion"@))=="success"@
                && !(job.array("steps"@) matches Some(xs) && skipped(xs)){
                    Ok(true)
                }else{jobs_result(rows.drop_first())}
        }
    }
}
spec fn earlier_jobs<T:Page>(pages:Seq<T>)->Result<bool,T::Error>
    decreases pages.len()
{
    if pages.len()==0{Ok(false)}else{match pages[0].array("jobs"@){
        None=>Err(T::failure(NO_JOBS@)),
        Some(rows)=>match jobs_result(rows){
            Ok(false)=>earlier_jobs(pages.drop_first()),other=>other,
        }
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r@==value(s)))]
fn text_or_empty(s: Option<&str>) -> &str {
    match s {
        Some(x) => x,
        None => "",
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==skipped(steps@)))]
fn recorded_skip<T: Page>(steps: &[T]) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! {assert(steps@.skip(0)==steps@);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=steps.len(),skipped(steps@.skip(i as int))==skipped(steps@),
        decreases steps.len()-i,
    ))]
    while i < steps.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(steps@.skip(i as int)[0]==steps@[i as int]);
            assert(steps@.skip(i as int).drop_first()==steps@.skip(i+1));
        }
        let step = &steps[i];
        if superseded_step(
            text_or_empty(step.text("name")),
            text_or_empty(step.text("conclusion")),
        ) {
            return true;
        }
        i += 1;
    }
    false
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==jobs_result(rows@)))]
fn successful_job<T: Page>(rows: &[T]) -> Result<bool, T::Error> {
    #[cfg(verus_keep_ghost)]
    proof! {assert(rows@.skip(0)==rows@);}
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),jobs_result(rows@.skip(i as int))==jobs_result(rows@),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            assert(rows@.skip(i as int).drop_first()==rows@.skip(i+1));
        }
        let job = &rows[i];
        let skipped = match job.rows("steps") {
            None => false,
            Some(steps) => recorded_skip(steps),
        };
        let Some(name) = job.text("name") else {
            return Err(T::problem(NO_JOB_NAME));
        };
        if pin_expected(
            name.as_bytes(),
            text_or_empty(job.text("conclusion")) == "success",
            skipped,
        ) {
            return Ok(true);
        }
        i += 1;
    }
    Ok(false)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires forall|p:&str| #[trigger] fetch.requires((p,)),
    ensures exists|p:&str,reply| #[trigger] fetch.ensures((p,),reply)
        && p@=="actions/runs/"@+run@+"/jobs?filter=all&per_page=100"@
        && r==match reply{Err(e)=>Err(e),Ok(pages)=>earlier_jobs(pages@)},
))]
fn prior_work<T: Page, F: FnOnce(&str) -> Result<Vec<T>, T::Error>>(
    run: &str,
    fetch: F,
) -> Result<bool, T::Error> {
    let endpoint = T::jobs(run);
    let path = endpoint.as_str();
    let fetched = fetch(path)?;
    #[cfg(verus_keep_ghost)]
    proof! {assert(fetched@.skip(0)==fetched@);}
    let mut pages = fetched;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=pages.len(),
            path@=="actions/runs/"@+run@+"/jobs?filter=all&per_page=100"@,
            fetch.ensures((path,),Ok(fetched)),
            earlier_jobs(pages@.skip(i as int))==earlier_jobs(fetched@),
        decreases pages.len()-i,
    ))]
    while i < pages.len() {
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<T>> = verus_exec_expr!(Ghost(pages@.skip(i as int)));
        let page = T::take(&mut pages[i]);
        #[cfg(verus_keep_ghost)]
        proof! {assert(prior@.drop_first()==pages@.skip(i+1));}
        let Some(jobs) = page.rows("jobs") else {
            return Err(T::problem(NO_JOBS));
        };
        if successful_job(jobs)? {
            return Ok(true);
        }
        i += 1;
    }
    Ok(false)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Artifact:Page {
fn flag(&self,key:&str)->(r:Option<bool>) ensures r==self.boolean(key@);
spec fn boolean(&self,key:Seq<char>)->Option<bool>;
}
}
#[cfg(not(verus_keep_ghost))]
trait Artifact: Page {
    fn flag(&self, key: &str) -> Option<bool>;
}

const NO_ARTIFACTS: &str = "missing artifacts";
const NO_NAME: &str = "missing artifact name";
const NO_EXPIRY: &str = "missing pin expiry";

struct Inventory {
    any: bool,
    matching: usize,
    expired: bool,
}
#[cfg(verus_keep_ghost)]
verus! {
spec fn quantity<T:Page>(pages:Seq<T>)->nat
    decreases pages.len()
{
    if pages.len()==0{0}else{
        let n=match pages[0].array("artifacts"@){None=>0,Some(xs)=>xs.len()};
        n+quantity(pages.drop_first())
    }
}
spec fn tally<T:Artifact>(rows:Seq<T>,name:Seq<char>,prior:Inventory)->Result<Inventory,T::Error>
    decreases rows.len()
{
    if rows.len()==0{Ok(prior)}else{
        match rows[0].string("name"@){
            None=>Err(T::failure(NO_NAME@)),
            Some(k)=>if k@==name{
                match rows[0].boolean("expired"@){
                    None=>Err(T::failure(NO_EXPIRY@)),
                    Some(expired)=>tally(rows.drop_first(),name,Inventory{any:true,matching:(prior.matching+1) as usize,expired:prior.expired||expired}),
                }
            }else{tally(rows.drop_first(),name,Inventory{any:true,..prior})},
        }
    }
}
spec fn inventory_of<T:Artifact>(pages:Seq<T>,name:Seq<char>,prior:Inventory)->Result<Inventory,T::Error>
    decreases pages.len()
{
    if pages.len()==0{Ok(prior)}else{match pages[0].array("artifacts"@){
        None=>Err(T::failure(NO_ARTIFACTS@)),
        Some(rows)=>match tally(rows,name,prior){Err(e)=>Err(e),Ok(next)=>inventory_of(pages.drop_first(),name,next)}
    }}
}
spec fn empty_inventory()->Inventory{Inventory{any:false,matching:0,expired:false}}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires prior.matching as int+rows.len()<=usize::MAX,
    ensures r==tally(rows@,name@,prior),r matches Ok(after) ==> after.matching<=prior.matching as int +rows.len(),
))]
fn count_artifacts<T: Artifact>(
    rows: &[T],
    name: &str,
    prior: Inventory,
) -> Result<Inventory, T::Error> {
    let mut scan = prior;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(rows@.skip(0)==rows@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),prior.matching as int+rows.len()<=usize::MAX,scan.matching<=prior.matching as int+i,
            tally(rows@.skip(i as int),name@,scan)==tally(rows@,name@,prior),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            assert(rows@.skip(i as int).drop_first()==rows@.skip(i+1));
        }
        let item = &rows[i];
        scan.any = true;
        let Some(key) = item.text("name") else {
            return Err(T::problem(NO_NAME));
        };
        if key == name {
            scan.matching += 1;
            let Some(expired) = item.flag("expired") else {
                return Err(T::problem(NO_EXPIRY));
            };
            scan.expired |= expired;
        }
        i += 1;
    }
    Ok(scan)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>
    requires quantity(fetched@)<=usize::MAX,
    ensures r==inventory_of(fetched@,name@,empty_inventory()),
))]
fn inventory<T: Artifact>(fetched: Vec<T>, name: &str) -> Result<Inventory, T::Error> {
    #[cfg(verus_keep_ghost)]
    proof! {assert(fetched@.skip(0)==fetched@);}
    let mut pages = fetched;
    let mut scan = Inventory {
        any: false,
        matching: 0,
        expired: false,
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=pages.len(),scan.matching as int+quantity(pages@.skip(i as int))<=usize::MAX,
            inventory_of(pages@.skip(i as int),name@,scan)==inventory_of(fetched@,name@,empty_inventory()),
        decreases pages.len()-i,
    ))]
    while i < pages.len() {
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<T>> = verus_exec_expr!(Ghost(pages@.skip(i as int)));
        let page = T::take(&mut pages[i]);
        #[cfg(verus_keep_ghost)]
        proof! {assert(prior@.drop_first()==pages@.skip(i+1));assert(prior@[0]==page);}
        let Some(rows) = page.rows("artifacts") else {
            return Err(T::problem(NO_ARTIFACTS));
        };
        scan = count_artifacts(rows, name, scan)?;
        i += 1;
    }
    Ok(scan)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Workflow:Sized {
type Row:Artifact<Error=Self::Error>;
type Error;
fn endpoint(run:&str)->(r:String) ensures r@=="actions/runs/"@+run@+"/artifacts?per_page=100"@;
fn artifacts(&mut self,path:&str)->(r:Result<Vec<Self::Row>,Self::Error>) ensures (*final(self),r)==old(self).pages(path@),r matches Ok(v) ==> quantity(v@)<=usize::MAX;
fn tip(&mut self)->(r:Result<String,Self::Error>) ensures (*final(self),r)==old(self).protected();
fn prior(&mut self,run:&str)->(r:Result<bool,Self::Error>) ensures (*final(self),r)==old(self).record(run@);
spec fn pages(self,path:Seq<char>)->(Self,Result<Vec<Self::Row>,Self::Error>);
spec fn protected(self)->(Self,Result<String,Self::Error>);
spec fn record(self,run:Seq<char>)->(Self,Result<bool,Self::Error>);
}
}
#[cfg(not(verus_keep_ghost))]
trait Workflow: Sized {
    type Row: Artifact<Error = Self::Error>;
    type Error;
    fn endpoint(run: &str) -> String;
    fn artifacts(&mut self, path: &str) -> Result<Vec<Self::Row>, Self::Error>;
    fn tip(&mut self) -> Result<String, Self::Error>;
    fn prior(&mut self, run: &str) -> Result<bool, Self::Error>;
}

#[cfg(verus_keep_ghost)]
verus! {
type Planned<E>=Result<(Start,String),E>;
spec fn action(scan:Inventory,prior:bool,workflow:&str,tip:String)->Start{
    if scan.expired || scan.matching>1 {Start::Reject}
    else if scan.matching==1 {Start::Restore}
    else if prior {Start::Reject}
    else if workflow.spec_bytes()==vstd::utf8::encode_utf8(tip@){Start::Choose}
    else{Start::Skip}
}
spec fn after_inventory<S:Workflow>(s:S,run:Seq<char>,retry:bool,workflow:&str,scan:Inventory)->(S,Planned<S::Error>){
    let (s,tip)=s.protected();
    match tip{Err(e)=>(s,Err(e)),Ok(tip)=>{
        let (s,r)=if retry && !scan.any {s.record(run)}else{(s,Ok(retry && scan.any))};
        (s,match r{Err(e)=>Err(e),Ok(work)=>Ok((action(scan,work,workflow,tip),tip))})
    }}
}
spec fn planned<S:Workflow>(s:S,run:Seq<char>,retry:bool,workflow:&str,name:Seq<char>)->(S,Planned<S::Error>){
    if !retry{after_inventory(s,run,false,workflow,empty_inventory())}
    else{
        let (s,r)=s.pages("actions/runs/"@+run+"/artifacts?per_page=100"@);
        match r{Err(e)=>(s,Err(e)),Ok(pages)=>match inventory_of(pages@,name,empty_inventory()){
            Err(e)=>(s,Err(e)),Ok(scan)=>after_inventory(s,run,true,workflow,scan)
        }}
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==planned(*old(s),run@,retry,workflow,name@),
))]
fn plan<S: Workflow>(
    s: &mut S,
    run: &str,
    retry: bool,
    workflow: &str,
    name: &str,
) -> Result<(Start, String), S::Error> {
    let Inventory {
        any,
        matching,
        expired,
    } = if retry {
        let path = S::endpoint(run);
        inventory(s.artifacts(path.as_str())?, name)?
    } else {
        Inventory {
            any: false,
            matching: 0,
            expired: false,
        }
    };
    let tip = s.tip()?;
    let work = retry && (any || s.prior(run)?);
    Ok((
        start(
            matching,
            expired,
            work,
            workflow.as_bytes(),
            tip.as_str().as_bytes(),
        ),
        tip,
    ))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Restore:Sized {
type Error;
type Dir;
type File;
fn scratch(&mut self,prefix:&str)->(r:Result<Self::Dir,Self::Error>) ensures (*final(self),r)==old(self).created(prefix@);
fn download(&mut self,id:&str,name:&str,dir:&Self::Dir)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).retrieved(id@,name@,*dir);
fn path(dir:&Self::Dir,name:&str)->(r:Self::File) ensures r==Self::child(*dir,name@);
fn regular(&mut self,file:&Self::File)->(r:Result<bool,Self::Error>) ensures (*final(self),r)==old(self).stat(*file);
fn read(&mut self,file:&Self::File)->(r:Result<String,Self::Error>) ensures (*final(self),r)==old(self).contents(*file);
fn trim(raw:&str)->(r:String) ensures r@==Self::trimmed(raw@);
fn failure(s:&'static str)->(r:Self::Error) ensures r==Self::error(s@);
spec fn created(self,prefix:Seq<char>)->(Self,Result<Self::Dir,Self::Error>);
spec fn retrieved(self,id:Seq<char>,name:Seq<char>,dir:Self::Dir)->(Self,Result<(),Self::Error>);
spec fn child(dir:Self::Dir,name:Seq<char>)->Self::File;
spec fn stat(self,f:Self::File)->(Self,Result<bool,Self::Error>);
spec fn contents(self,f:Self::File)->(Self,Result<String,Self::Error>);
spec fn trimmed(s:Seq<char>)->Seq<char>;
spec fn error(s:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Restore: Sized {
    type Error;
    type Dir;
    type File;
    fn scratch(&mut self, prefix: &str) -> Result<Self::Dir, Self::Error>;
    fn download(&mut self, id: &str, name: &str, dir: &Self::Dir) -> Result<(), Self::Error>;
    fn path(dir: &Self::Dir, name: &str) -> Self::File;
    fn regular(&mut self, file: &Self::File) -> Result<bool, Self::Error>;
    fn read(&mut self, file: &Self::File) -> Result<String, Self::Error>;
    fn trim(raw: &str) -> String;
    fn failure(s: &'static str) -> Self::Error;
}

const NOT_REGULAR: &str = "missing regular source pin";
#[cfg(verus_keep_ghost)]
verus! {
spec fn restored<S:Restore>(s:S,id:Seq<char>,name:Seq<char>)->(S,Result<Seq<char>,S::Error>){
    let (s,tmp)=s.created("compiler-source"@);
    match tmp{Err(e)=>(s,Err(e)),Ok(dir)=>{
        let (s,r)=s.retrieved(id,name,dir);
        match r{Err(e)=>(s,Err(e)),Ok(())=>{
            let file=S::child(dir,"source"@);
            let (s,kind)=s.stat(file);
            match kind{
                Err(e)=>(s,Err(e)),Ok(false)=>(s,Err(S::error(NOT_REGULAR@))),
                Ok(true)=>{
                    let (s,data)=s.contents(file);
                    (s,match data{Err(e)=>Err(e),Ok(raw)=>Ok(S::trimmed(raw@))})
                }
            }
        }}
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),match r{Err(e)=>Err(e),Ok(v)=>Ok(v@)})==restored(*old(s),id@,name@),
))]
fn restore<S: Restore>(s: &mut S, id: &str, name: &str) -> Result<String, S::Error> {
    let dir = s.scratch("compiler-source")?;
    s.download(id, name, &dir)?;
    let file = S::path(&dir, "source");
    if !s.regular(&file)? {
        return Err(S::failure(NOT_REGULAR));
    }
    let raw = s.read(&file)?;
    Ok(S::trim(raw.as_str()))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Output:Sized {
type Error;
type File;
type Path;
fn open(&mut self)->(r:Result<Self::File,Self::Error>) ensures (*final(self),r)==old(self).opened();
fn line(source:&str)->(r:String) ensures r@==source@+"\n"@;
fn limit(&mut self,prior:u64,data:&str)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).checked(prior,data@);
fn directory(&self,name:&str)->(r:Self::Path) ensures r==self.base(name@);
fn child(dir:&Self::Path,name:&str)->(r:Self::Path) ensures r==Self::leaf(*dir,name@);
fn mkdir(&mut self,dir:&Self::Path,mode:u32)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).created(*dir,mode);
fn exists(e:&Self::Error)->(r:bool) ensures r==Self::already(*e);
fn is_dir(&mut self,dir:&Self::Path)->(r:Result<bool,Self::Error>) ensures (*final(self),r)==old(self).observed(*dir);
fn create(&mut self,path:&Self::Path,mode:u32)->(r:Result<Self::File,Self::Error>) ensures (*final(self),r)==old(self).exclusive(*path,mode);
fn write(&mut self,file:&mut Self::File,data:&str)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).written(*old(file),data@);
fn fields(&mut self,file:&mut Self::File,data:&str)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).appended(*old(file),data@);
fn remove(&mut self,path:Self::Path)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).removed(path);
spec fn opened(self)->(Self,Result<Self::File,Self::Error>);
spec fn checked(self,prior:u64,data:Seq<char>)->(Self,Result<(),Self::Error>);
spec fn base(&self,name:Seq<char>)->Self::Path;
spec fn leaf(dir:Self::Path,name:Seq<char>)->Self::Path;
spec fn created(self,dir:Self::Path,mode:u32)->(Self,Result<(),Self::Error>);
spec fn already(e:Self::Error)->bool;
spec fn observed(self,dir:Self::Path)->(Self,Result<bool,Self::Error>);
spec fn exclusive(self,path:Self::Path,mode:u32)->(Self,Result<Self::File,Self::Error>);
spec fn written(self,file:Self::File,line:Seq<char>)->(Self,Result<(),Self::Error>);
spec fn appended(self,file:Self::File,fields:Seq<char>)->(Self,Result<(),Self::Error>);
spec fn removed(self,path:Self::Path)->(Self,Result<(),Self::Error>);
}
}
#[cfg(not(verus_keep_ghost))]
trait Output: Sized {
    type Error;
    type File;
    type Path;
    fn open(&mut self) -> Result<Self::File, Self::Error>;
    fn line(source: &str) -> String;
    fn limit(&mut self, prior: u64, data: &str) -> Result<(), Self::Error>;
    fn directory(&self, name: &str) -> Self::Path;
    fn child(dir: &Self::Path, name: &str) -> Self::Path;
    fn mkdir(&mut self, dir: &Self::Path, mode: u32) -> Result<(), Self::Error>;
    fn exists(e: &Self::Error) -> bool;
    fn is_dir(&mut self, dir: &Self::Path) -> Result<bool, Self::Error>;
    fn create(&mut self, path: &Self::Path, mode: u32) -> Result<Self::File, Self::Error>;
    fn write(&mut self, file: &mut Self::File, data: &str) -> Result<(), Self::Error>;
    fn fields(&mut self, file: &mut Self::File, data: &str) -> Result<(), Self::Error>;
    fn remove(&mut self, path: Self::Path) -> Result<(), Self::Error>;
}

#[cfg(verus_keep_ghost)]
verus! {
type Written<S>=(S,Result<(),<S as Output>::Error>);
spec fn prepared<S:Output>(s:S,dir:S::Path)->Written<S>{
    let (s,r)=s.created(dir,448);
    match r{
        Ok(())=>(s,Ok(())),
        Err(e)=>if !S::already(e){(s,Err(e))}else{
            let (s,d)=s.observed(dir);
            (s,match d{Err(f)=>Err(f),Ok(false)=>Err(e),Ok(true)=>Ok(())})
        }
    }
}
spec fn committed<S:Output>(s:S,file:S::Path,out:S::File,line:Seq<char>,fields:Seq<char>)->Written<S>{
    let (s,r)=s.exclusive(file,384);
    match r{Err(e)=>(s,Err(e)),Ok(target)=>{
        let (s,r)=s.written(target,line);
        let (s,r)=match r{Err(e)=>(s,Err(e)),Ok(())=>s.appended(out,fields)};
        match r{
            Ok(())=>(s,Ok(())),
            Err(e)=>{
                let (s,rm)=s.removed(file);
                (s,match rm{Ok(())=>Err(e),Err(cleanup)=>Err(cleanup)})
            }
        }
    }}
}
spec fn emitted<S:Output>(s:S,source:Option<&str>,fields:Seq<char>)->Written<S>{
    let (s,r)=s.opened();
    match r{Err(e)=>(s,Err(e)),Ok(out)=>match source{
        None=>s.appended(out,fields),
        Some(id)=>{
            let line=id@+"\n"@;
            let (s,r)=s.checked(0,line);
            match r{Err(e)=>(s,Err(e)),Ok(())=>{
                let dir=s.base("pin"@);
                let (s,r)=prepared(s,dir);
                match r{Err(e)=>(s,Err(e)),Ok(())=>committed(s,S::leaf(dir,"source"@),out,line,fields)}
            }}
        }
    }}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==prepared(*old(s),*dir)))]
fn prepare<S: Output>(s: &mut S, dir: &S::Path) -> Result<(), S::Error> {
    match s.mkdir(dir, 0o700) {
        Ok(()) => Ok(()),
        Err(e) => {
            if S::exists(&e) && s.is_dir(dir)? {
                Ok(())
            } else {
                Err(e)
            }
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==committed(*old(s),file,out,line@,fields@),
))]
fn commit<S: Output>(
    s: &mut S,
    file: S::Path,
    out: S::File,
    line: &str,
    fields: &str,
) -> Result<(), S::Error> {
    let mut output = out;
    let mut target = s.create(&file, 0o600)?;
    let result = match s.write(&mut target, line) {
        Ok(()) => s.fields(&mut output, fields),
        Err(e) => Err(e),
    };
    if let Err(error) = result {
        s.remove(file)?;
        return Err(error);
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==emitted(*old(s),source,fields@),
))]
fn emit<S: Output>(s: &mut S, source: Option<&str>, fields: &str) -> Result<(), S::Error> {
    let mut output = s.open()?;
    let Some(source) = source else {
        return s.fields(&mut output, fields);
    };
    let line = S::line(source);
    s.limit(0, line.as_str())?;
    let dir = s.directory("pin");
    prepare(s, &dir)?;
    let file = S::child(&dir, "source");
    commit(s, file, output, line.as_str(), fields)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Compare:Sized {
type Error;
type Row;
fn path(from:&str,to:&str)->(r:String) ensures r@=="compare/"@+from@+"..."@+to@+"?per_page=1"@;
fn api(&mut self,path:&str)->(r:Result<Self::Row,Self::Error>) ensures (*final(self),r)==old(self).response(path@);
fn base(row:&Self::Row)->(r:Option<&str>) ensures r==Self::merge(row);
fn status(row:&Self::Row)->(r:Option<&str>) ensures r==Self::relation(row);
fn failure(reason:&'static str)->(r:Self::Error) ensures r==Self::error(reason@);
spec fn response(self,path:Seq<char>)->(Self,Result<Self::Row,Self::Error>);
spec fn merge(row:&Self::Row)->Option<&str>;
spec fn relation(row:&Self::Row)->Option<&str>;
spec fn error(reason:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Compare: Sized {
    type Error;
    type Row;
    fn path(from: &str, to: &str) -> String;
    fn api(&mut self, path: &str) -> Result<Self::Row, Self::Error>;
    fn base(row: &Self::Row) -> Option<&str>;
    fn status(row: &Self::Row) -> Option<&str>;
    fn failure(reason: &'static str) -> Self::Error;
}

const INVALID_COMMIT: &str = "invalid pinned commit";
const NO_BASE: &str = "missing merge base";
const NO_STATUS: &str = "missing compiler history status";
#[cfg(verus_keep_ghost)]
verus! {
spec fn valid_source(b:Seq<u8>)->bool{
    b.len()==40 && forall|i:int|0<=i<40 ==> (48<=#[trigger] b[i]<=57 || 97<=b[i]<=102)
}
spec fn endpoint(from:&str,to:&str)->Seq<char>{
    "compare/"@+from@+"..."@+to@+"?per_page=1"@
}
spec fn order(source:&str,selected:&str,marker:&str,status:Seq<u8>)->Decision{
    if source.spec_bytes()==marker.spec_bytes(){Decision::Published}
    else if marker.spec_bytes().len()>0 && status!="ahead".spec_bytes() && status!="behind".spec_bytes(){Decision::Reject}
    else if source.spec_bytes()!=selected.spec_bytes(){Decision::Superseded}
    else if marker.spec_bytes().len()>0 && status=="behind".spec_bytes(){Decision::Older}
    else{Decision::Publish}
}
spec fn compared<S:Compare>(s:S,source:&str,tip:&str,selected:&str,marker:&str)->(S,Result<Decision,S::Error>){
    if !valid_source(source.spec_bytes()){(s,Err(S::error(INVALID_COMMIT@)))}else{
        let (s,base)=if source.spec_bytes()==tip.spec_bytes(){(s,Ok(tip.spec_bytes()))}else{
            let (s,r)=s.response(endpoint(source,tip));
            (s,match r{Err(e)=>Err(e),Ok(v)=>match S::merge(&v){
                None=>Err(S::error(NO_BASE@)),Some(id)=>Ok(id.spec_bytes())
            }})
        };
        match base{Err(e)=>(s,Err(e)),Ok(id)=>if id!=source.spec_bytes(){(s,Ok(Decision::Reject))}
        else if marker.spec_bytes().len()==0 || source.spec_bytes()==marker.spec_bytes(){
            (s,Ok(order(source,selected,marker,"".spec_bytes())))
        }else{
            let (s,r)=s.response(endpoint(marker,source));
            (s,match r{Err(e)=>Err(e),Ok(v)=>match S::relation(&v){
                None=>Err(S::error(NO_STATUS@)),Some(status)=>Ok(order(source,selected,marker,status.spec_bytes()))
            }})
        }}
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==compared(*old(s),source,tip,selected,marker),
))]
fn compare<S: Compare>(
    s: &mut S,
    source: &str,
    tip: &str,
    selected: &str,
    marker: &str,
) -> Result<Decision, S::Error> {
    if !commit_id(source.as_bytes()) {
        return Err(S::failure(INVALID_COMMIT));
    }
    let comparison;
    let base = if !equal_bytes(source.as_bytes(), tip.as_bytes()) {
        comparison = s.api(S::path(source, tip).as_str())?;
        let Some(sha) = S::base(&comparison) else {
            return Err(S::failure(NO_BASE));
        };
        sha
    } else {
        tip
    };
    let history;
    let status = if equal_bytes(source.as_bytes(), base.as_bytes())
        && !marker.as_bytes().is_empty()
        && !equal_bytes(source.as_bytes(), marker.as_bytes())
    {
        history = s.api(S::path(marker, source).as_str())?;
        let Some(status) = S::status(&history) else {
            return Err(S::failure(NO_STATUS));
        };
        status
    } else {
        ""
    };
    Ok(decide(
        source.as_bytes(),
        base.as_bytes(),
        selected.as_bytes(),
        marker.as_bytes(),
        status.as_bytes(),
    ))
}

#[cfg(verus_keep_ghost)]
verus! {
trait Attempt:Sized {
type Error;
fn name(id:&str,workspace:Option<&str>)->(r:String) ensures r@==pin_name(id@,workspace);
fn start(&mut self,name:&str)->(r:Result<(Start,String),Self::Error>) ensures (*final(self),r)==old(self).began(name@);
fn select(&mut self,tip:&str,preferred:Option<&str>)->(r:Result<(Option<String>,String),Self::Error>) ensures (*final(self),r)==old(self).selected(tip@,preferred);
fn restore(&mut self,name:&str)->(r:Result<String,Self::Error>) ensures (*final(self),r)==old(self).saved(name@);
fn compare(&mut self,source:&str,tip:&str,selected:&str,marker:&str)->(r:Result<Decision,Self::Error>) ensures (*final(self),r)==old(self).compared(source@,tip@,selected@,marker@);
fn fields(source:&str,upload:bool,extra:&str)->(r:String) ensures r@=="source="@+source@+"\nupload="@+(if upload{"true"@}else{"false"@})+"\n"@+extra@;
fn emit(&mut self,source:Option<&str>,fields:&str)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).output(optional(source),fields@);
fn fail(reason:&'static str)->(r:Self::Error) ensures r==Self::error(reason@);
spec fn began(self,name:Seq<char>)->(Self,Result<(Start,String),Self::Error>);
spec fn selected(self,tip:Seq<char>,preferred:Option<&str>)->(Self,Result<(Option<String>,String),Self::Error>);
spec fn saved(self,name:Seq<char>)->(Self,Result<String,Self::Error>);
spec fn compared(self,source:Seq<char>,tip:Seq<char>,selected:Seq<char>,marker:Seq<char>)->(Self,Result<Decision,Self::Error>);
spec fn output(self,source:Option<Seq<char>>,fields:Seq<char>)->(Self,Result<(),Self::Error>);
spec fn error(reason:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Attempt: Sized {
    type Error;
    fn name(id: &str, workspace: Option<&str>) -> String;
    fn start(&mut self, name: &str) -> Result<(Start, String), Self::Error>;
    fn select(
        &mut self,
        tip: &str,
        preferred: Option<&str>,
    ) -> Result<(Option<String>, String), Self::Error>;
    fn restore(&mut self, name: &str) -> Result<String, Self::Error>;
    fn compare(
        &mut self,
        source: &str,
        tip: &str,
        selected: &str,
        marker: &str,
    ) -> Result<Decision, Self::Error>;
    fn fields(source: &str, upload: bool, extra: &str) -> String;
    fn emit(&mut self, source: Option<&str>, fields: &str) -> Result<(), Self::Error>;
    fn fail(reason: &'static str) -> Self::Error;
}

const UNPINNED: &str = "source=\nupload=false\nsuperseded=true\nskipped_unpinned=true\n";
const STALE: &str = "source=\nupload=false\nsuperseded=true\n";
const REJECTED: &str = "missing, expired or duplicate compiler source pin";
const INCONSISTENT: &str = "inconsistent compiler pin";
const OUTSIDE: &str = "compiler pin is outside the protected publication history";
const DONE: &str = "already_published=true\n";
const OLDER: &str = "superseded=true\n";

#[cfg(verus_keep_ghost)]
verus! {
type PinResultOf<S>=(S,Result<(),<S as Attempt>::Error>);
spec fn optional(s:Option<&str>)->Option<Seq<char>>{match s{None=>None,Some(x)=>Some(x@)}}
spec fn pin_name(id:Seq<char>,workspace:Option<&str>)->Seq<char>{
    let root="generation-pin-"@+id;
    match workspace{None=>root,Some(name)=>(root+"-workspace-"@)+name@}
}
spec fn final_fields(source:Seq<char>,upload:bool,extra:Seq<char>)->Seq<char>{
    "source="@+source+"\nupload="@+(if upload{"true"@}else{"false"@})+"\n"@+extra
}
spec fn publish<S:Attempt>(s:S,source:Seq<char>,tip:Seq<char>,selected:Seq<char>,marker:Seq<char>,upload:bool)->PinResultOf<S>{
    let (s,r)=s.compared(source,tip,selected,marker);
    match r{
        Err(e)=>(s,Err(e)),
        Ok(Decision::Superseded)=>s.output(None,STALE@),
        Ok(Decision::Reject)=>(s,Err(S::error(OUTSIDE@))),
        Ok(decision)=>{
            let suffix=if decision is Published{DONE@}else if decision is Older{OLDER@}else{""@};
            s.output(Some(source),final_fields(source,upload,suffix))
        }
    }
}
spec fn pinned<S:Attempt>(s:S,id:Seq<char>,preferred:Option<&str>,workspace:Option<&str>)->PinResultOf<S>{
    let name=pin_name(id,workspace);
    let (s,r)=s.began(name);
    match r{
        Err(e)=>(s,Err(e)),
        Ok((Start::Skip,_))=>s.output(None,UNPINNED@),
        Ok((Start::Reject,_))=>(s,Err(S::error(REJECTED@))),
        Ok((plan,tip))=>{
            let (s,r)=s.selected(tip@,preferred);
            match r{
                Err(e)=>(s,Err(e)),Ok((m,selected))=>{
                    let marker=match m{None=>""@,Some(id)=>id@};
                    if plan is Restore{
                        let (s,r)=s.saved(name);
                        match r{Err(e)=>(s,Err(e)),Ok(source)=>publish(s,source@,tip@,selected@,marker,false)}
                    }else{publish(s,selected@,tip@,selected@,marker,true)}
                }
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==publish(*old(s),source@,tip@,selected@,marker@,upload),
))]
fn publish_pin<S: Attempt>(
    s: &mut S,
    source: &str,
    tip: &str,
    selected: &str,
    marker: &str,
    upload: bool,
) -> Result<(), S::Error> {
    let extra = match s.compare(source, tip, selected, marker)? {
        Decision::Publish => "",
        Decision::Published => DONE,
        Decision::Older => OLDER,
        Decision::Superseded => return s.emit(None, STALE),
        Decision::Reject => return Err(S::fail(OUTSIDE)),
    };
    s.emit(Some(source), S::fields(source, upload, extra).as_str())
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==pinned(*old(s),id@,preferred,workspace),
))]
fn pin<S: Attempt>(s: &mut S, id: &str, preferred: Option<&str>, workspace: Option<&str>) -> Result<(), S::Error> {
    let name = S::name(id, workspace);
    let (plan, tip) = s.start(name.as_str())?;
    match plan {
        Start::Choose | Start::Restore => (),
        Start::Skip => return s.emit(None, UNPINNED),
        Start::Reject => return Err(S::fail(REJECTED)),
    }
    let (marker, selected) = s.select(tip.as_str(), preferred)?;
    let prior = if matches!(plan, Start::Restore) {
        Some(s.restore(name.as_str())?)
    } else {
        None
    };
    let previous = match &prior {
        Some(x) => Some(x.as_str()),
        None => None,
    };
    let Some(Pin { source, upload }) = bind(&plan, selected.as_str(), previous) else {
        return Err(S::fail(INCONSISTENT));
    };
    let marker = match &marker {
        Some(id) => id.as_str(),
        None => "",
    };
    publish_pin(s, source, tip.as_str(), selected.as_str(), marker, upload)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Environment:Sized {
type Error;
type Location;
type Native;
type Client;
fn path(&mut self,k:&str)->(r:Option<Self::Location>) ensures (*final(self),r)==old(self).location(k@);
fn var(&mut self,k:&str)->(r:Result<String,Self::Error>) ensures (*final(self),r)==old(self).text(k@);
fn number(s:&str)->(r:Result<u64,Self::Error>) ensures r==Self::parsed(s@);
fn absolute(p:&Self::Location)->(r:bool) ensures r==Self::rooted(*p);
fn client(&mut self,repo:&str,server:&str,temp:&Self::Location)->(r:Self::Client) ensures (*final(self),r)==old(self).connected(repo@,server@,*temp);
fn native(&mut self,k:&str)->(r:Option<Self::Native>) ensures (*final(self),r)==old(self).os(k@);
fn utf8(v:&Self::Native)->(r:Option<&str>) ensures r==Self::string(v);
fn run(&mut self,client:&Self::Client,id:&str,retry:bool,workflow:&str,preferred:Option<&str>,temp:&Self::Location,output:&Self::Location)->(r:Result<(),Self::Error>) ensures (*final(self),r)==old(self).called(*client,id@,retry,workflow@,optional(preferred),*temp,*output);
fn failure(reason:&'static str)->(r:Self::Error) ensures r==Self::error(reason@);
spec fn location(self,key:Seq<char>)->(Self,Option<Self::Location>);
spec fn text(self,key:Seq<char>)->(Self,Result<String,Self::Error>);
spec fn parsed(s:Seq<char>)->Result<u64,Self::Error>;
spec fn rooted(p:Self::Location)->bool;
spec fn connected(self,repo:Seq<char>,server:Seq<char>,temp:Self::Location)->(Self,Self::Client);
spec fn os(self,key:Seq<char>)->(Self,Option<Self::Native>);
spec fn string(val:&Self::Native)->Option<&str>;
spec fn called(self,c:Self::Client,id:Seq<char>,retry:bool,workflow:Seq<char>,preferred:Option<Seq<char>>,temp:Self::Location,output:Self::Location)->(Self,Result<(),Self::Error>);
spec fn error(reason:Seq<char>)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Environment: Sized {
    type Error;
    type Location;
    type Native;
    type Client;
    fn path(&mut self, k: &str) -> Option<Self::Location>;
    fn var(&mut self, k: &str) -> Result<String, Self::Error>;
    fn number(s: &str) -> Result<u64, Self::Error>;
    fn absolute(p: &Self::Location) -> bool;
    fn client(&mut self, repo: &str, server: &str, temp: &Self::Location) -> Self::Client;
    fn native(&mut self, k: &str) -> Option<Self::Native>;
    fn utf8(v: &Self::Native) -> Option<&str>;
    fn run(
        &mut self,
        client: &Self::Client,
        id: &str,
        retry: bool,
        workflow: &str,
        preferred: Option<&str>,
        temp: &Self::Location,
        output: &Self::Location,
    ) -> Result<(), Self::Error>;
    fn failure(reason: &'static str) -> Self::Error;
}

const TEMP_ERROR: &str = "missing RUNNER_TEMP";
const OUTPUT_ERROR: &str = "missing GITHUB_OUTPUT";
const ENV_ERROR: &str = "invalid compiler workflow environment";
const REPO_ERROR: &str = "unexpected compiler repository";
const RESUME_ERROR: &str = "invalid compiler resume source";

#[cfg(verus_keep_ghost)]
verus! {
type Executed<S>=(S,Result<(),<S as Environment>::Error>);
spec fn with_client<S:Environment>(s:S,c:S::Client,id:Seq<char>,attempt:u64,temp:S::Location,output:S::Location)->Executed<S>{
    let (s,raw)=s.os("COMPILER_RESUME_SOURCE"@);
    let pref=match raw{
        None=>Ok(None),
        Some(v)=>match S::string(&v){Some(hint)=>Ok(Some(hint@)),None=>Err(S::error(RESUME_ERROR@))},
    };
    match pref{
        Err(e)=>(s,Err(e)),
        Ok(hint)=>{
            let (s,w)=s.text("GITHUB_WORKFLOW_SHA"@);
            match w{Err(e)=>(s,Err(e)),Ok(workflow)=>s.called(c,id,attempt>1,workflow@,hint,temp,output)}
        }
    }
}
spec fn configured<S:Environment>(s:S,expected:Seq<char>,id:Seq<char>,attempt:u64,temp:S::Location,output:S::Location)->Executed<S>{
    let (s,r)=s.text("GITHUB_REPOSITORY"@);
    match r{Err(e)=>(s,Err(e)),Ok(repo)=>if repo@!=expected{(s,Err(S::error(REPO_ERROR@)))}
    else{
        let (s,r)=s.text("GITHUB_SERVER_URL"@);
        match r{Err(e)=>(s,Err(e)),Ok(server)=>{
            let (s,c)=s.connected(repo@,server@,temp);
            with_client(s,c,id,attempt,temp,output)
        }}
    }}
}
spec fn numbered<S:Environment>(id:String,attempt:u64,temp:S::Location,output:S::Location)->Result<(),S::Error>{
    if !(forall|i:int|0<=i<vstd::utf8::encode_utf8(id@).len() ==> 48<=#[trigger] vstd::utf8::encode_utf8(id@)[i]<=57){Err(S::error(ENV_ERROR@))}
    else{match S::parsed(id@){
        Err(e)=>Err(e),
        Ok(n)=>if n>0 && attempt>0 && S::rooted(temp) && S::rooted(output){Ok(())}else{Err(S::error(ENV_ERROR@))}
    }}
}
spec fn identified<S:Environment>(s:S,expected:Seq<char>,temp:S::Location,output:S::Location)->Executed<S>{
    let (s,r)=s.text("GITHUB_RUN_ID"@);
    match r{Err(e)=>(s,Err(e)),Ok(id)=>{
        let (s,r)=s.text("GITHUB_RUN_ATTEMPT"@);
        match r{Err(e)=>(s,Err(e)),Ok(raw)=>match S::parsed(raw@){
            Err(e)=>(s,Err(e)),Ok(attempt)=>match numbered::<S>(id,attempt,temp,output){
                Err(e)=>(s,Err(e)),Ok(())=>configured(s,expected,id@,attempt,temp,output)
            }
        }}
    }}
}
spec fn executed<S:Environment>(s:S,expected:Seq<char>)->Executed<S>{
    let (s,t)=s.location("RUNNER_TEMP"@);
    match t{None=>(s,Err(S::error(TEMP_ERROR@))),Some(temp)=>{
        let (s,o)=s.location("GITHUB_OUTPUT"@);
        match o{None=>(s,Err(S::error(OUTPUT_ERROR@))),Some(output)=>identified(s,expected,temp,output)}
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==with_client(*old(s),*client,id@,attempt,*temp,*output),
))]
fn invoke<S: Environment>(
    s: &mut S,
    client: &S::Client,
    id: &str,
    attempt: u64,
    temp: &S::Location,
    output: &S::Location,
) -> Result<(), S::Error> {
    let raw = s.native("COMPILER_RESUME_SOURCE");
    let preferred = match &raw {
        None => None,
        Some(v) => match S::utf8(v) {
            Some(hint) => Some(hint),
            None => return Err(S::failure(RESUME_ERROR)),
        },
    };
    let workflow = s.var("GITHUB_WORKFLOW_SHA")?;
    s.run(
        client,
        id,
        attempt > 1,
        workflow.as_str(),
        preferred,
        temp,
        output,
    )
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(s),r)==configured(*old(s),expected@,id@,attempt,*temp,*output),
))]
fn configured_run<S: Environment>(
    s: &mut S,
    expected: &str,
    id: &str,
    attempt: u64,
    temp: &S::Location,
    output: &S::Location,
) -> Result<(), S::Error> {
    let repo = s.var("GITHUB_REPOSITORY")?;
    if repo.as_str() != expected {
        return Err(S::failure(REPO_ERROR));
    }
    let server = s.var("GITHUB_SERVER_URL")?;
    let client = s.client(repo.as_str(), server.as_str(), temp);
    invoke(s, &client, id, attempt, temp, output)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==numbered::<S>(*id,attempt,*temp,*output)))]
fn validate_run<S: Environment>(
    id: &String,
    attempt: u64,
    temp: &S::Location,
    output: &S::Location,
) -> Result<(), S::Error> {
    if !crate::utility_inputs::digits_only(id.as_str().as_bytes())
        || !workflow_environment(
            S::number(id.as_str())?,
            attempt,
            S::absolute(temp),
            S::absolute(output),
        )
    {
        return Err(S::failure(ENV_ERROR));
    }
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==executed(*old(s),expected@)))]
fn execute<S: Environment>(s: &mut S, expected: &str) -> Result<(), S::Error> {
    let Some(temp) = s.path("RUNNER_TEMP") else {
        return Err(S::failure(TEMP_ERROR));
    };
    let Some(output) = s.path("GITHUB_OUTPUT") else {
        return Err(S::failure(OUTPUT_ERROR));
    };
    let id = s.var("GITHUB_RUN_ID")?;
    let attempt = S::number(s.var("GITHUB_RUN_ATTEMPT")?.as_str())?;
    validate_run::<S>(&id, attempt, &temp, &output)?;
    configured_run(s, expected, id.as_str(), attempt, &temp, &output)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Decision, Start, protected_tip};
    use crate::module_promotion::runtime::Scratch;
    use serde_json::Value;

    use std::{
        env, fs,
        io::Write,
        os::unix::fs::{DirBuilderExt, OpenOptionsExt},
        path::{Path, PathBuf},
        process::ExitCode,
    };
    pub(crate) type PinResult<T> = Result<T, Box<dyn std::error::Error>>;
    pub(crate) trait Reads {
        fn api(&self, endpoint: &str) -> PinResult<Value>;
        fn optional(&self, endpoint: &str) -> PinResult<Option<Value>>;
        fn pages(&self, endpoint: &str) -> PinResult<Vec<Value>>;
        fn asset(&self, id: u64) -> PinResult<Vec<u8>>;
        fn history(&self, tip: &str, marker: Option<&str>) -> PinResult<Vec<String>>;
        fn download(&self, run: &str, name: &str, destination: &Path) -> PinResult<()>;
    }

    struct Run<'a> {
        id: &'a str,
        retry: bool,
        workflow: &'a str,
        preferred: Option<&'a str>,
        workspace: Option<&'a str>,
        temp: &'a Path,
        output: &'a Path,
    }

    impl super::Page for Value {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 5392f72d6eb8dc4b8264cf8bc5c014bb238a2bc263dca5d120aecf6f3d6fbf42 Borrow the JSON array at the requested key, retaining non-arrays as absent.
        fn rows(&self, key: &str) -> Option<&[Self]> {
            self[key].as_array().map(Vec::as_slice)
        }
        // verus-boundary 89dbbbd7199410b795da9e377a7d5b7e20df250788406ec1dccbd2d78eccde23 Borrow the exact JSON string, without coercion.
        fn text(&self, key: &str) -> Option<&str> {
            self[key].as_str()
        }
        // verus-boundary acd9622c8b97940fcabfc1fe47c85b7f023ad201da9b35a96ee4a1fec89788b6 Box the supplied diagnostic unchanged.
        fn problem(msg: &'static str) -> Self::Error {
            msg.into()
        }
        // verus-boundary ecc65d9025c0dc7dfbd63e15bf2a7e5349da5c8385aba77c35b52ff6c5810080 Move the current JSON page out of the consumed vector slot.
        fn take(v: &mut Self) -> Self {
            v.take()
        }
        // verus-boundary 1a50f0c6e3489cbb8fd1030ada9fc66856c09cda2e479d8479524f20015a2a2e Format the existing all-attempt job listing endpoint.
        fn jobs(run: &str) -> String {
            format!("actions/runs/{run}/jobs?filter=all&per_page=100")
        }
    }
    // verus-boundary 75af42111e51a41acd253e83d944bd1e82e4d03f9e49a2f3fa9ff929ae800372 Bind prior_work to the original paginated GitHub transport.
    fn prior_work(reads: &impl Reads, run: &str) -> PinResult<bool> {
        super::prior_work(run, |path| reads.pages(path))
    }

    // verus-boundary 3180d0e85992951f9d316e71c3e0cc117bb765f2cc1ba1078ac969a408a9d63e Read the configured branch from GitHub, pass the protection flag and commit bytes to protected_tip and report a rejected observation.
    pub(crate) fn dev_tip(reads: &impl Reads) -> PinResult<String> {
        let branch = reads.api(&format!("branches/{}", crate::publication_policy::BRANCH))?;
        let tip = branch["commit"]["sha"]
            .as_str()
            .ok_or("missing publication branch commit")?;
        if !protected_tip(branch["protected"] == true, tip.as_bytes()) {
            return Err("expected a protected publication branch tip".into());
        }
        Ok(tip.to_owned())
    }

    impl super::Artifact for Value {
        // verus-boundary 05c89fb9ccc549299e8d0eaac4dc52a5313ad1252511038b86dcb0b275a6a9cf Observe the JSON boolean without coercion.
        fn flag(&self, key: &str) -> Option<bool> {
            self[key].as_bool()
        }
    }

    struct Reader<'a, R>(&'a R);
    impl<R: Reads> super::Workflow for Reader<'_, R> {
        type Row = Value;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary d9bf813d9d2b9bc030bfd982dabd31672a6e6f17e6ab6996b85c5bd48736bbfc Format the existing run artifacts endpoint.
        fn endpoint(run: &str) -> String {
            format!("actions/runs/{run}/artifacts?per_page=100")
        }
        // verus-boundary c9a57e7e50e6849b99dc561c9ecabcfdf1f7c8c5460616f43b573e12163a9409 Use the owned Vec<Value> returned together by pages. Each array row occupies distinct, nonzero storage while all pages coexist, so their total row count fits usize.
        fn artifacts(&mut self, path: &str) -> Result<Vec<Self::Row>, Self::Error> {
            self.0.pages(path)
        }
        // verus-boundary f6ddd29dbad367b3e95f5ce8f95bc2cf4e3692f1cd2ec09107c31b3063d83575 Forward the protected branch observation to dev_tip.
        fn tip(&mut self) -> Result<String, Self::Error> {
            dev_tip(self.0)
        }
        // verus-boundary d03868ddee24180bceb357a2013086606f6ffbd61efc9dcb72d78b1af18f8e6f Bind prior_work to the same reader and supplied run.
        fn prior(&mut self, run: &str) -> Result<bool, Self::Error> {
            prior_work(self.0, run)
        }
    }
    // verus-boundary bab5c6d7bcbe28c417c5e4492ff26ffd30eb33f01a72ac3645d9620310451443 Supply the run fields and reader to the verified plan.
    fn plan(reads: &impl Reads, run: &Run<'_>, name: &str) -> PinResult<(Start, String)> {
        super::plan(&mut Reader(reads), run.id, run.retry, run.workflow, name)
    }

    struct Saved<'a, R> {
        temp: &'a Path,
        reads: &'a R,
    }
    impl<R: Reads> super::Restore for Saved<'_, R> {
        type Error = Box<dyn std::error::Error>;
        type Dir = Scratch;
        type File = PathBuf;
        // verus-boundary 5df9f5568ad7154857166f7752dd6f8fc75a76325b33fa9515621d8b2ca1592e Allocate the original temporary directory under RUNNER_TEMP.
        fn scratch(&mut self, prefix: &str) -> Result<Self::Dir, Self::Error> {
            Scratch::named(self.temp, prefix)
        }
        // verus-boundary 807c34a41df54bac3b26e3a0cd6b9f84d09f47b30dc2f4908d38b6cde342a9b7 Use the original Reads download boundary and supplied scratch location.
        fn download(&mut self, id: &str, name: &str, dir: &Self::Dir) -> Result<(), Self::Error> {
            self.reads.download(id, name, &dir.0)
        }
        // verus-boundary 8cb94a360edcd665ea40650fdba33d3b733818c2b5d018ca0b017ddbdfd84ceb Join the supplied leaf name to the scratch directory.
        fn path(dir: &Self::Dir, name: &str) -> Self::File {
            dir.0.join(name)
        }
        // verus-boundary c80d71f1a30227d33a3f0a6c3290aed0fab7f42193d4aa3335e96bac084af8f2 Observe the file type without following a final symlink.
        fn regular(&mut self, file: &Self::File) -> Result<bool, Self::Error> {
            Ok(fs::symlink_metadata(file)?.is_file())
        }
        // verus-boundary c701a8f724e3e47d64a5ce6d418a5d9b6cf05d4dc779b7a1fdb91ae188b61f0c Read the supplied file as UTF-8, preserving filesystem errors.
        fn read(&mut self, file: &Self::File) -> Result<String, Self::Error> {
            Ok(fs::read_to_string(file)?)
        }
        // verus-boundary 19e9de00d5bf0ec0e36cc49a7c7a2806e72c74e0ed47e7dba9553b72a7936680 Copy the native whitespace-trimmed text.
        fn trim(raw: &str) -> String {
            raw.trim().to_owned()
        }
        // verus-boundary b2760edf601f47376fd67c0682decc943445becb3c31da72bbcceade8d783d5f Box the supplied source-pin diagnostic.
        fn failure(s: &'static str) -> Self::Error {
            s.into()
        }
    }
    // verus-boundary afc5b7d9b961738755792aa9bb5cd86f8e2df9890090234dcbd852bcfe2e9fdf Supply the original temporary directory, bound reader and run ID to restore.
    fn restore(reads: &impl Reads, run: &Run<'_>, name: &str) -> PinResult<String> {
        super::restore(
            &mut Saved {
                temp: run.temp,
                reads,
            },
            run.id,
            name,
        )
    }

    // Exceeding RLIMIT_FSIZE can terminate the process before write_all
    // returns an error, leaving a partial Actions field or source pin.
    // verus-boundary f6acb39bbe56cac4eac41ef44cc217cb0d04f09064cbef9a73833c7b9dd20465 Supply the OS file size limit to fits_file_limit and return the filesystem error on denial.
    pub(crate) fn check_size(prior: u64, data: &str) -> std::io::Result<()> {
        use rustix::process::{Resource, getrlimit};
        if !super::fits_file_limit(prior, data.len(), getrlimit(Resource::Fsize).current) {
            return Err(std::io::ErrorKind::FileTooLarge.into());
        }
        Ok(())
    }

    // The runner consumes the step's command file even after a failed step.
    // Keep any earlier outputs and retract an incomplete set of pin fields.
    // verus-boundary ce69e443e3967c69374e82e269223fbe8950d69e2e9620f884c3bc78924603c7 Append the fields to the runner output and truncate a failed write to the previously observed file length.
    pub(crate) fn append(output: &mut fs::File, fields: &str) -> std::io::Result<()> {
        let prior = output.metadata()?.len();
        check_size(prior, fields)?;
        if let Err(error) = output.write_all(fields.as_bytes()) {
            output.set_len(prior)?;
            return Err(error);
        }
        Ok(())
    }

    struct Destination<'a> {
        temp: &'a Path,
        output: &'a Path,
    }
    impl super::Output for Destination<'_> {
        type Error = std::io::Error;
        type File = fs::File;
        type Path = PathBuf;
        // verus-boundary df2c4279b71c4442fe75331aff8543e741a53e8d19b5769b8c3c7e22581dc7e7 Open the existing command file in append mode.
        fn open(&mut self) -> Result<Self::File, Self::Error> {
            fs::OpenOptions::new().append(true).open(self.output)
        }
        // verus-boundary 11700ac124eb6eb641600d3fca601b49139ba55a0297e8bae310aa69574a839d Format the source with the original single trailing line feed.
        fn line(source: &str) -> String {
            format!("{source}\n")
        }
        // verus-boundary 878ff3d1337eb859505419bf39e21617e9ab6aae9ff5716652750577fe3da23d Forward to the file size and resource limit check.
        fn limit(&mut self, prior: u64, data: &str) -> Result<(), Self::Error> {
            check_size(prior, data)
        }
        // verus-boundary 0dbc995c72f8fa4ba6a84dcdf0925d5f9547a14a9d05fcd4b6b6391d4b5a15a0 Resolve the relative directory under the supplied temporary root.
        fn directory(&self, name: &str) -> Self::Path {
            self.temp.join(name)
        }
        // verus-boundary 76ba48b675e7ca13ec9c2c5cc8f4d9f7e52a8cebd6011525b3698477d1d76758 Join the supplied filename to the pin directory.
        fn child(dir: &Self::Path, name: &str) -> Self::Path {
            dir.join(name)
        }
        // verus-boundary 64cdb8e96e1c8584acfd7130962b57880300db50f49336239dc2dbc2e93068f0 Execute a single directory creation with the supplied mode.
        fn mkdir(&mut self, dir: &Self::Path, mode: u32) -> Result<(), Self::Error> {
            fs::DirBuilder::new().mode(mode).create(dir)
        }
        // verus-boundary 8b3e3aff970db98a0c218bac3bb72140bd07a44ef8f52497c899c2031ad82472 Observe the native AlreadyExists error kind.
        fn exists(e: &Self::Error) -> bool {
            e.kind() == std::io::ErrorKind::AlreadyExists
        }
        // verus-boundary 0cea9073b174e58705903fb74e06fb0bdbd20c5f456a06c1d40ac00bcf643a89 Read the directory type without following a final symlink.
        fn is_dir(&mut self, dir: &Self::Path) -> Result<bool, Self::Error> {
            Ok(fs::symlink_metadata(dir)?.is_dir())
        }
        // verus-boundary 77a0d5f36d2dca6c097c054066648c479580bf1e808503ee72933bf64a3c2695 Exclusively create a writable pin with the specified mode.
        fn create(&mut self, path: &Self::Path, mode: u32) -> Result<Self::File, Self::Error> {
            fs::OpenOptions::new()
                .create_new(true)
                .write(true)
                .mode(mode)
                .open(path)
        }
        // verus-boundary 8594a52043db2942dc64a03eb488140f24ada1ad08c606cbc106e4edc23bdf92 Write the complete UTF-8 line to the new file.
        fn write(&mut self, file: &mut Self::File, data: &str) -> Result<(), Self::Error> {
            file.write_all(data.as_bytes())
        }
        // verus-boundary ce44210d54c0dd2a1aa82f03db0efdf8024f137867054739c01bbab8b66750fc Forward to the original append and incomplete-field rollback operation.
        fn fields(&mut self, file: &mut Self::File, data: &str) -> Result<(), Self::Error> {
            append(file, data)
        }
        // verus-boundary ea06a7d35dd970206adaec1e69c4c81cd7ae50feaaf3be3a979343be1066ab23 Remove the supplied pin path and propagate the native result.
        fn remove(&mut self, path: Self::Path) -> Result<(), Self::Error> {
            fs::remove_file(path)
        }
    }
    // verus-boundary 6632f7563a8dbd2224c135ef33192cb03261d2e276f8edcd259b58ea2f775db8 Bind the run paths to emit and propagate its original I/O error as a boxed error.
    fn emit(run: &Run<'_>, source: Option<&str>, fields: &str) -> PinResult<()> {
        Ok(super::emit(
            &mut Destination {
                temp: run.temp,
                output: run.output,
            },
            source,
            fields,
        )?)
    }

    impl<R: Reads> super::Compare for Reader<'_, R> {
        type Error = Box<dyn std::error::Error>;
        type Row = Value;
        // verus-boundary 4003ca39e466811401b3181c37eed95e233038f090570c1081e6de69894686bf Format the original one-page comparison endpoint.
        fn path(from: &str, to: &str) -> String {
            format!("compare/{from}...{to}?per_page=1")
        }
        // verus-boundary 4246144d8758b7beb0af94b042bd9a51c8cd1da715218681e9a87fe7cd95ec1a Request a comparison using the supplied endpoint.
        fn api(&mut self, path: &str) -> Result<Self::Row, Self::Error> {
            self.0.api(path)
        }
        // verus-boundary 8dc21aa4697b1aa6309e9ded0dd118f77df7e9826298cf79cd21647539874309 Project the optional merge-base SHA without coercion.
        fn base(row: &Self::Row) -> Option<&str> {
            row["merge_base_commit"]["sha"].as_str()
        }
        // verus-boundary 68dfd06dd281a1c3e5279b6fd6c5af45bea5b4a9bd3f948ae3bbe42504ab0967 Project the optional history status.
        fn status(row: &Self::Row) -> Option<&str> {
            row["status"].as_str()
        }
        // verus-boundary 7a48ff344ad050be3e5e229c277e50d51adf200610a8f359ff568d4b969cc173 Box the supplied history error.
        fn failure(reason: &'static str) -> Self::Error {
            reason.into()
        }
    }

    struct Current<'a, 'b, R> {
        reads: &'a R,
        run: &'a Run<'b>,
    }
    impl<R: Reads> super::Attempt for Current<'_, '_, R> {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary bd89422198bde19840a755936f2e57013f1e886bb3e17671d9232706ccbbdeae Format the generation pin artifact name with the optional workspace suffix.
        fn name(id: &str, workspace: Option<&str>) -> String {
            match workspace {
                None => format!("generation-pin-{id}"),
                Some(name) => format!("generation-pin-{id}-workspace-{name}"),
            }
        }
        // verus-boundary c8fe682cc70db7b3d110dd9584948cfbb78100f251180a719071aacf6479e113 Pass the run and pin name to the verified planner.
        fn start(&mut self, name: &str) -> Result<(Start, String), Self::Error> {
            plan(self.reads, self.run, name)
        }
        // verus-boundary 8bd875246246985c6f2b9a8a2a33181fef3cf362e0884133a40e0e77c2058363 Forward the protected tip, resume preference and configured workspace to pin_selection.
        fn select(
            &mut self,
            tip: &str,
            preferred: Option<&str>,
        ) -> Result<(Option<String>, String), Self::Error> {
            crate::pin_selection::runtime::select(self.reads, tip, preferred, self.run.workspace)
        }
        // verus-boundary 2e338395c0c575f1a7e59fe7b72a6439fb1c1da00e4b2ca5bd8ad01043132258 Bind the selected run to the verified saved-pin reader.
        fn restore(&mut self, name: &str) -> Result<String, Self::Error> {
            restore(self.reads, self.run, name)
        }
        // verus-boundary 36c529568ac1741d94d348243a4ca5eb535d0bbaef0d50cba98b6e86221b8cde Forward the bound pin and observations to the verified history comparison.
        fn compare(
            &mut self,
            source: &str,
            tip: &str,
            selected: &str,
            marker: &str,
        ) -> Result<Decision, Self::Error> {
            super::compare(&mut Reader(self.reads), source, tip, selected, marker)
        }
        // verus-boundary d7bbc1526244d64addc83daa882b6fb7c1ef750c2503a8128d698122d6bd9e55 Format the original output bytes with the supplied flag and suffix.
        fn fields(source: &str, upload: bool, extra: &str) -> String {
            format!("source={source}\nupload={upload}\n{extra}")
        }
        // verus-boundary 66285efd5f1a65977a1c960a365ff639b26f46a057377b699f446c09fca82fd8 Bind the exact Action outputs and optional source to emit.
        fn emit(&mut self, source: Option<&str>, fields: &str) -> Result<(), Self::Error> {
            emit(self.run, source, fields)
        }
        // verus-boundary 8e169a2e29877c04e4a74b11249ad778e8a9163b934ab5c190e83e548abd3df0 Box the supplied compiler pin error.
        fn fail(reason: &'static str) -> Self::Error {
            reason.into()
        }
    }
    // verus-boundary 3ccc9c4316b7a22641d5a75c4525b2d001b3f2df4d0bcb63de19b6f7fe411019 Supply the run identifier, workspace, preferred source and bound reader to the verified pin operation.
    fn pin(reads: &impl Reads, run: &Run<'_>) -> PinResult<()> {
        super::pin(&mut Current { reads, run }, run.id, run.preferred, run.workspace)
    }

    struct Actions;
    impl super::Environment for Actions {
        type Error = Box<dyn std::error::Error>;
        type Location = PathBuf;
        type Native = std::ffi::OsString;
        type Client = crate::pin_transport::runtime::Github;
        // verus-boundary a2a8c3869605c98f1f8528cd217c42e26bb3105a515d1f21e27e08e8233ba6fc Read the native path variable as an optional PathBuf.
        fn path(&mut self, k: &str) -> Option<Self::Location> {
            env::var_os(k).map(PathBuf::from)
        }
        // verus-boundary 4f85e4d081ccc627a814327dc16de291c347b05bc8e0924823c2c78699677415 Read the required UTF-8 variable and propagate the native error.
        fn var(&mut self, k: &str) -> Result<String, Self::Error> {
            Ok(env::var(k)?)
        }
        // verus-boundary 97bc5592597d0c1c2a4d7e9df9ce87f2a6f6e122bb1115e4fe7526c14f8ddc6b Use the original u64 parser and preserve its parse error.
        fn number(s: &str) -> Result<u64, Self::Error> {
            Ok(s.parse::<u64>()?)
        }
        // verus-boundary 91f5c450d8879bf120691be941d76d3686d36d66e44600b1854bfb73d4168302 Observe whether this native path is absolute.
        fn absolute(p: &Self::Location) -> bool {
            p.is_absolute()
        }
        // verus-boundary b06ffb58baf8287b3055628a72570061958ffd157e5c85adc16019294fb999b8 Construct the original GitHub reader with the supplied repository, server URL and temp path.
        fn client(&mut self, repo: &str, server: &str, temp: &Self::Location) -> Self::Client {
            crate::pin_transport::runtime::Github::new(repo, server, temp)
        }
        // verus-boundary a1aa0f5a077b3801a8d0711f44474f91c5c67e4e2b1f7ec8d7c90f40efb65cb6 Read the original optional OS variable without lossy conversion.
        fn native(&mut self, k: &str) -> Option<Self::Native> {
            env::var_os(k)
        }
        // verus-boundary 95bfc83029d6b5f02b3727ca5e3e8190dbf6e7df72361ec89c4524742405c211 Borrow the OS value as UTF-8 only if representable.
        fn utf8(v: &Self::Native) -> Option<&str> {
            v.to_str()
        }
        // verus-boundary 4ed978b93e652fb8e9958cd706e87f63ef6dcc5b73721815de00bf8f17806804 Bind the verified invocation and native workspace configuration to the retained pin entry.
        fn run(
            &mut self,
            client: &Self::Client,
            id: &str,
            retry: bool,
            workflow: &str,
            preferred: Option<&str>,
            temp: &Self::Location,
            output: &Self::Location,
        ) -> Result<(), Self::Error> {
            let workspace = crate::publication_policy::compiler_workspace()?;
            pin(
                client,
                &Run {
                    id,
                    retry,
                    workflow,
                    preferred,
                    workspace: workspace.as_deref(),
                    temp,
                    output,
                },
            )
        }
        // verus-boundary 7a48ff344ad050be3e5e229c277e50d51adf200610a8f359ff568d4b969cc173 Box the original environment diagnostic.
        fn failure(reason: &'static str) -> Self::Error {
            reason.into()
        }
    }
    // verus-boundary 04d7c6ff88082b2c153dcb3ad6523b034d147064eb193c8843749f1a0c5c222b Bind the original process environment and configured repository to execute.
    fn execute() -> PinResult<()> {
        super::execute(&mut Actions, crate::publication_policy::REPO)
    }

    // verus-boundary 4774bb86abfdc33b31639fb2160122925aa00f060d742aebe3d2f5ba7d0bf6ba Forward the pin operation's result to stderr and the process exit status.
    pub(crate) fn run() -> ExitCode {
        match execute() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                let _ = writeln!(std::io::stderr(), "{e}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::super::{decide, workflow_environment};
        use super::*;
        use serde_json::json;

        const TIP: &str = "1111111111111111111111111111111111111111";
        const OLD: &str = "2222222222222222222222222222222222222222";

        #[derive(Default)]
        struct RunLog {
            artifacts: Vec<Value>,
            jobs: Vec<Value>,
            saved: Option<&'static str>,
            base: Option<&'static str>,
        }

        impl Reads for RunLog {
            fn api(&self, endpoint: &str) -> PinResult<Value> {
                match endpoint {
                    path if path == format!("branches/{}", crate::publication_policy::BRANCH) =>
                        Ok(json!({"protected":true,"commit":{"sha":TIP}})),
                    "git/matching-refs/heads/lean-modules-published" => Ok(json!([])),
                    _ => {
                        assert_eq!(endpoint, format!("compare/{OLD}...{TIP}?per_page=1"));
                        Ok(json!({"merge_base_commit":{"sha":self.base.unwrap()}}))
                    }
                }
            }

            fn pages(&self, endpoint: &str) -> PinResult<Vec<Value>> {
                match endpoint {
                    "actions/runs/45/artifacts?per_page=100" => Ok(self.artifacts.clone()),
                    "actions/runs/45/jobs?filter=all&per_page=100" => Ok(self.jobs.clone()),
                    "git/matching-refs/tags/lean-modules-?per_page=100" => Ok(vec![json!([])]),
                    _ => panic!("unexpected request to {endpoint}"),
                }
            }

            fn download(&self, run: &str, name: &str, dir: &Path) -> PinResult<()> {
                assert_eq!((run, name), ("45", "generation-pin-45"));
                fs::write(dir.join("source"), self.saved.unwrap())?;
                Ok(())
            }

            fn history(&self, _: &str, _: Option<&str>) -> PinResult<Vec<String>> {
                unreachable!()
            }
            fn asset(&self, _: u64) -> PinResult<Vec<u8>> {
                unreachable!()
            }
            fn optional(&self, _: &str) -> PinResult<Option<Value>> {
                unreachable!()
            }
        }

        fn recorded() -> Value {
            json!({"artifacts":[{"name":"generation-pin-45","expired":false}]})
        }

        fn sandbox() -> Scratch {
            let dir = Scratch::named(
                &env::temp_dir(),
                &format!("test-pin-{}", uuid::Uuid::new_v4()),
            )
            .unwrap();
            fs::write(dir.0.join("outputs"), "earlier=kept\n").unwrap();
            dir
        }

        fn retry<'a>(dir: &'a Scratch, output: &'a Path) -> Run<'a> {
            Run {
                id: "45",
                retry: true,
                workflow: OLD,
                preferred: None,
                workspace: None,
                temp: &dir.0,
                output,
            }
        }

        #[test]
        fn workflow_inputs_require_a_positive_run_and_absolute_command_files() {
            assert!(workflow_environment(1, 2, true, true));
            for (run, attempt, temp, output) in [
                (0, 1, true, true),
                (1, 0, true, true),
                (1, 1, false, true),
                (1, 1, true, false),
            ] {
                assert!(!workflow_environment(run, attempt, temp, output));
            }
            assert!(!crate::utility_inputs::digits_only(b"+1"));
            assert!(crate::utility_inputs::digits_only(b"123"));
        }

        #[test]
        fn successful_pin_requires_a_unique_live_artifact_across_pages() {
            let dir = sandbox();
            let output = dir.0.join("outputs");
            let run = retry(&dir, &output);
            let done = json!({"jobs":[{"name":"publish / pin","conclusion":"success"}]});
            let mut reads = RunLog {
                jobs: vec![json!({"jobs":[]}), done],
                ..Default::default()
            };
            for artifacts in [
                vec![],
                vec![recorded(), recorded()],
                vec![json!({"artifacts":[{"name":"generation-pin-45","expired":true}]})],
                vec![json!({"artifacts":[{"name":"plan"}]})],
            ] {
                reads.artifacts = artifacts;
                assert!(pin(&reads, &run).is_err());
                assert!(!dir.0.join("pin/source").exists());
                assert_eq!(fs::read_to_string(&output).unwrap(), "earlier=kept\n");
            }
            reads.artifacts = vec![json!({"artifacts":[]}), recorded()];
            reads.saved = Some(TIP);
            pin(&reads, &run).unwrap();
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                format!("earlier=kept\nsource={TIP}\nupload=false\n")
            );
            assert_eq!(
                fs::read_to_string(dir.0.join("pin/source")).unwrap(),
                format!("{TIP}\n")
            );
        }

        #[test]
        fn generation_pin_timeout_retries_the_saved_plan_without_repinning_tip() -> PinResult<()> {
            use crate::pin_transport::runtime::tests::{mock, output};
            use crate::publication_policy::BRANCH;
            use sha2::{Digest, Sha256};
            use std::sync::{
                Arc,
                atomic::{AtomicUsize, Ordering},
            };

            const TIMEOUT: &str = "Release operation deadline exhausted";
            const LIST: &str = "actions/runs/45/artifacts?per_page=100";
            let dir = sandbox();
            let fields = dir.0.join("outputs");
            let run = retry(&dir, &fields);
            let tag = format!("lean-modules-{OLD}");
            let plan = serde_json::to_vec(&json!({
                "version":tag, "source":OLD, "kind":"compiler", "schema":"lean-module-shards-v1"
            }))?;
            let release = json!({
                "tag_name":tag, "draft":false, "prerelease":false,
                "assets":[{"name":"compiler-plan-v2.json", "id":7, "state":"uploaded",
                           "size":plan.len(), "digest":format!("sha256:{:x}", Sha256::digest(&plan))}]
            });

            // Each call is a separate workflow retry of run 45, with the same saved plan.
            for (fault, expected_calls) in [
                ("page", 2),
                ("plan", 15),
                ("digest", 15),
                ("download", 16),
                ("success", 17),
            ] {
                let calls = Arc::new(AtomicUsize::new(0));
                let observed = calls.clone();
                let plan = plan.clone();
                let release = release.clone();
                let root = dir.0.clone();
                let client = mock(&dir.0, move |program, args, seconds| {
                    let step = observed.fetch_add(1, Ordering::Relaxed) + 1;
                    let api = |path: &str, body: Value| {
                        assert_eq!((program, seconds), ("gh", 120));
                        assert_eq!(
                            args,
                            ["api", "--include", &format!("repos/owner/repo/{path}")]
                        );
                        // The matching pin on page one does not establish uniqueness.
                        let link = if path == LIST {
                            "Link: <1>; rel=\"next\"\n"
                        } else {
                            ""
                        };
                        output(0, format!("HTTP/2 200\n{link}\n{body}"), "")
                    };
                    Ok(match step {
                        1 => api(LIST, recorded()),
                        2 => {
                            let page = api(&format!("{LIST}&page=2"), json!({"artifacts":[]}));
                            if fault == "page" {
                                return Err(TIMEOUT.into());
                            }
                            page
                        }
                        3 => api(
                            &format!("branches/{BRANCH}"),
                            json!({"protected":true,"commit":{"sha":TIP}}),
                        ),
                        4 => api("git/matching-refs/heads/lean-modules-published", json!([])),
                        // The published-index pass and the pending-plan pass see the same tag.
                        5 | 10 => api(
                            "git/matching-refs/tags/lean-modules-?per_page=100",
                            json!([{
                                "ref":format!("refs/tags/lean-modules-{OLD}"), "object":{"type":"commit","sha":OLD}
                            }]),
                        ),
                        6 | 11 => {
                            assert_eq!((program, seconds), ("git", 30));
                            assert!(matches!(args.as_slice(), ["init", "--bare", "--quiet", d]
                                if Path::new(d).parent() == Some(root.as_path())));
                            output(0, "", "")
                        }
                        7 | 12 => {
                            assert_eq!((program, seconds), ("git", 300));
                            assert!(
                                matches!(args.as_slice(), ["-C", d, "fetch", "--quiet", "--no-tags",
                                "--filter=tree:0", "https://github.com/owner/repo.git", TIP]
                                if Path::new(d).parent() == Some(root.as_path()))
                            );
                            output(0, "", "")
                        }
                        8 | 13 => {
                            assert_eq!((program, seconds), ("git", 60));
                            assert!(
                                matches!(args.as_slice(), ["-C", d, "rev-list", "--first-parent", TIP]
                                if Path::new(d).parent() == Some(root.as_path()))
                            );
                            output(0, format!("{TIP}\n{OLD}\n"), "")
                        }
                        9 | 14 => api(
                            &format!("releases/tags/lean-modules-{OLD}"),
                            release.clone(),
                        ),
                        15 => {
                            assert_eq!((program, seconds), ("gh", 120));
                            assert_eq!(
                                args,
                                [
                                    "api",
                                    "-H",
                                    "Accept: application/octet-stream",
                                    "repos/owner/repo/releases/assets/7"
                                ]
                            );
                            if fault == "plan" {
                                return Err(TIMEOUT.into());
                            }
                            let mut asset = output(0, &plan, "");
                            if fault == "digest" {
                                asset.stdout[0] ^= 1;
                            }
                            asset
                        }
                        16 => {
                            assert_eq!((program, seconds), ("gh", 120));
                            let [
                                "run",
                                "download",
                                "45",
                                "-R",
                                "owner/repo",
                                "-n",
                                "generation-pin-45",
                                "--dir",
                                path,
                            ] = args.as_slice()
                            else {
                                panic!("unexpected download {args:?}");
                            };
                            assert_eq!(Path::new(path).parent(), Some(root.as_path()));
                            let file = Path::new(path).join("source");
                            if fault == "download" {
                                fs::write(file, &OLD[..8])?;
                                return Err(TIMEOUT.into());
                            }
                            fs::write(file, format!("{OLD}\n"))?;
                            output(0, "", "")
                        }
                        17 => api(
                            &format!("compare/{OLD}...{TIP}?per_page=1"),
                            json!({"merge_base_commit":{"sha":OLD}}),
                        ),
                        _ => panic!("unexpected command {program} {args:?}"),
                    })
                });
                let result = pin(&client, &run);
                assert_eq!(
                    calls.load(Ordering::Relaxed),
                    expected_calls,
                    "{fault}: {result:?}"
                );
                if fault == "success" {
                    result?;
                    assert_eq!(
                        fs::read_to_string(dir.0.join("pin/source"))?,
                        format!("{OLD}\n")
                    );
                    assert_eq!(
                        fs::read_to_string(&fields)?,
                        format!("earlier=kept\nsource={OLD}\nupload=false\n")
                    );
                } else {
                    let error = if fault == "digest" {
                        "Release asset compiler-plan-v2.json differs from its digest or size"
                    } else {
                        TIMEOUT
                    };
                    assert_eq!(result.unwrap_err().to_string(), error);
                    assert_eq!(fs::read_to_string(&fields)?, "earlier=kept\n");
                    assert_eq!(fs::read_dir(&dir.0)?.count(), 1);
                }
            }
            Ok(())
        }

        #[test]
        fn skipped_workflow_and_stale_retry_are_distinct() {
            let dir = sandbox();
            let output = dir.0.join("outputs");
            let run = retry(&dir, &output);
            let mut reads = RunLog {
                jobs: vec![
                    json!({"jobs":[{"name":"pin","conclusion":"success","steps":[
                {"name":"Record superseded compiler workflow","conclusion":"success"}]}]}),
                ],
                ..Default::default()
            };
            pin(&reads, &run).unwrap();
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                "earlier=kept\nsource=\nupload=false\nsuperseded=true\nskipped_unpinned=true\n"
            );
            fs::write(&output, "").unwrap();
            reads.artifacts = vec![recorded()];
            reads.saved = Some("invalid");
            assert!(pin(&reads, &run).is_err());
            reads.saved = Some(OLD);
            reads.base = Some(TIP);
            assert!(pin(&reads, &run).is_err());
            assert!(fs::read(&output).unwrap().is_empty());
            reads.base = Some(OLD);
            pin(&reads, &run).unwrap();
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                "source=\nupload=false\nsuperseded=true\n"
            );
            assert!(!dir.0.join("pin/source").exists());
            assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
        }

        #[test]
        fn fresh_pin_refuses_to_overwrite_and_recovers() {
            let dir = sandbox();
            let output = dir.0.join("outputs");
            let run = Run {
                workflow: TIP,
                retry: false,
                ..retry(&dir, &output)
            };
            let reads = RunLog::default();
            fs::create_dir(dir.0.join("pin")).unwrap();
            let path = dir.0.join("pin/source");
            fs::write(&path, "existing").unwrap();
            assert!(pin(&reads, &run).is_err());
            assert_eq!(fs::read_to_string(&path).unwrap(), "existing");
            fs::remove_file(&path).unwrap();
            pin(&reads, &run).unwrap();
            assert_eq!(fs::read_to_string(&path).unwrap(), format!("{TIP}\n"));
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                format!("earlier=kept\nsource={TIP}\nupload=true\n")
            );
        }

        #[test]
        fn history_precedes_supersession_and_publication() {
            let tip = TIP.as_bytes();
            let old = OLD.as_bytes();
            assert!(matches!(decide(old, tip, tip, old, b""), Decision::Reject));
            assert!(matches!(
                decide(old, old, tip, tip, b"diverged"),
                Decision::Reject
            ));
            assert!(matches!(
                decide(old, old, tip, old, b""),
                Decision::Published
            ));
            assert!(matches!(
                decide(old, old, old, tip, b"behind"),
                Decision::Older
            ));
            assert!(matches!(
                decide(tip, tip, tip, old, b"ahead"),
                Decision::Publish
            ));
        }

        #[test]
        fn prior_work_checks_exact_job_and_step_results_and_stops_at_first_pin() {
            let skipped =
                json!({"name":"Record superseded compiler workflow","conclusion":"success"});
            for name in ["pin", "publish / pin"] {
                let mut reads = RunLog {
                    jobs: vec![json!({"jobs":[
                    {"name":"pin ","conclusion":"success"},
                    {"name":name,"conclusion":"cancelled"},
                    {"name":name,"conclusion":"success","steps":[{},skipped]}
                    ]})],
                    ..Default::default()
                };
                assert!(!prior_work(&reads, "45").unwrap());
                reads.jobs.extend([json!({"jobs":[
 {"name":name,"conclusion":"success","steps":[{"name":"Record superseded compiler workflow","conclusion":"failure"}]},{}
 ]}),Value::Null]);
                assert!(prior_work(&reads, "45").unwrap());
            }
        }
        #[test]
        fn prior_work_keeps_transport_page_and_missing_name_errors_in_order() {
            let named = json!({"name":"pin","conclusion":"success","steps":"not an array"});
            let mut reads = RunLog {
                jobs: vec![json!({"jobs":[named]}), Value::Null],
                ..Default::default()
            };
            assert!(prior_work(&reads, "45").unwrap());
            reads
                .jobs
                .insert(0, json!({"jobs":[{"conclusion":"failure"}]}));
            assert_eq!(
                prior_work(&reads, "45").unwrap_err().to_string(),
                "missing job name"
            );
            reads.jobs.insert(0, json!({"jobs":false}));
            assert_eq!(
                prior_work(&reads, "45").unwrap_err().to_string(),
                "missing run jobs"
            );
            let err = super::super::prior_work::<Value, _>("2", |path| {
                assert_eq!(path, "actions/runs/2/jobs?filter=all&per_page=100");
                Err("jobs unavailable".into())
            })
            .unwrap_err();
            assert_eq!(err.to_string(), "jobs unavailable");
        }

        #[test]
        fn artifacts_keep_expiry_across_pages_and_only_read_matching_expiry() {
            let name = "generation-pin-45";
            let pages = vec![
                json!({"artifacts":[{"name":"unknown"},{"name":name,"expired":true}]}),
                json!({"artifacts":[]}),
                recorded(),
            ];
            let scan = super::super::inventory(pages, name).unwrap();
            assert!(scan.any && scan.expired);
            assert_eq!(scan.matching, 2);
            let unrelated = super::super::inventory(
                vec![json!({"artifacts":[{"name":"other","expired":"bad"}]})],
                name,
            )
            .unwrap();
            assert!(unrelated.any && !unrelated.expired);
            assert_eq!(unrelated.matching, 0);
        }
        #[test]
        fn artifact_pages_do_not_hide_missing_fields_after_an_expired_duplicate() {
            let name = "generation-pin-45";
            for (bad, expected) in [
                (Value::Null, "missing artifacts"),
                (
                    json!({"artifacts":[{"name":null},{"name":name}]}),
                    "missing artifact name",
                ),
                (
                    json!({"artifacts":[{"name":name,"expired":"true"},{}]}),
                    "missing pin expiry",
                ),
            ] {
                let pages = vec![
                    recorded(),
                    json!({"artifacts":[{"name":name,"expired":true}]}),
                    bad,
                ];
                assert_eq!(
                    super::super::inventory(pages, name)
                        .err()
                        .unwrap()
                        .to_string(),
                    expected
                );
            }
        }

        #[derive(Default)]
        struct ObservedRun {
            calls: Vec<&'static str>,
            pages: Vec<Value>,
            fail_tip: bool,
        }
        impl super::super::Workflow for ObservedRun {
            type Row = Value;
            type Error = Box<dyn std::error::Error>;
            fn endpoint(run: &str) -> String {
                assert_eq!(run, "45");
                "artifacts".into()
            }
            fn artifacts(&mut self, path: &str) -> PinResult<Vec<Value>> {
                assert_eq!(path, "artifacts");
                self.calls.push("artifacts");
                Ok(std::mem::take(&mut self.pages))
            }
            fn tip(&mut self) -> PinResult<String> {
                self.calls.push("tip");
                if self.fail_tip {
                    Err("branch unavailable".into())
                } else {
                    Ok(TIP.into())
                }
            }
            fn prior(&mut self, run: &str) -> PinResult<bool> {
                assert_eq!(run, "45");
                self.calls.push("jobs");
                Err("job lookup failed".into())
            }
        }
        #[test]
        fn plan_reads_tip_before_jobs_and_skips_jobs_for_any_artifact() {
            let mut r = ObservedRun::default();
            let name = "generation-pin-45";
            assert!(matches!(
                super::super::plan(&mut r, "45", false, TIP, name),
                Ok((Start::Choose, _))
            ));
            assert_eq!(r.calls, ["tip"]);
            r.calls.clear();
            r.pages = vec![json!({"artifacts":[{"name":"other"}]})];
            assert!(matches!(
                super::super::plan(&mut r, "45", true, TIP, name),
                Ok((Start::Reject, _))
            ));
            assert_eq!(r.calls, ["artifacts", "tip"]);
            r.calls.clear();
            r.pages = vec![json!({"artifacts":[]}), recorded()];
            assert!(matches!(
                super::super::plan(&mut r, "45", true, OLD, name),
                Ok((Start::Restore, _))
            ));
            assert_eq!(r.calls, ["artifacts", "tip"]);
        }
        #[test]
        fn plan_propagates_inventory_then_tip_then_job_errors() {
            let name = "generation-pin-45";
            let mut r = ObservedRun {
                fail_tip: true,
                pages: vec![recorded(), Value::Null],
                ..Default::default()
            };
            assert_eq!(
                super::super::plan(&mut r, "45", true, TIP, name)
                    .err()
                    .unwrap()
                    .to_string(),
                "missing artifacts"
            );
            assert_eq!(r.calls, ["artifacts"]);
            r.calls.clear();
            assert_eq!(
                super::super::plan(&mut r, "45", true, OLD, name)
                    .err()
                    .unwrap()
                    .to_string(),
                "branch unavailable"
            );
            assert_eq!(r.calls, ["artifacts", "tip"]);
            r.calls.clear();
            r.fail_tip = false;
            assert_eq!(
                super::super::plan(&mut r, "45", true, OLD, name)
                    .err()
                    .unwrap()
                    .to_string(),
                "job lookup failed"
            );
            assert_eq!(r.calls, ["artifacts", "tip", "jobs"]);
        }

        struct RestoreLog {
            stop: &'static str,
            calls: Vec<&'static str>,
        }
        impl RestoreLog {
            fn record(&mut self, op: &'static str) -> Result<(), &'static str> {
                self.calls.push(op);
                if self.stop == op { Err(op) } else { Ok(()) }
            }
        }
        impl super::super::Restore for RestoreLog {
            type Error = &'static str;
            type Dir = u64;
            type File = u64;
            fn scratch(&mut self, prefix: &str) -> Result<u64, Self::Error> {
                assert_eq!(prefix, "compiler-source");
                self.record("create")?;
                Ok(1)
            }
            fn download(&mut self, id: &str, name: &str, dir: &u64) -> Result<(), Self::Error> {
                assert_eq!((id, name, *dir), ("45", "generation-pin-45", 1));
                self.record("download")
            }
            fn path(dir: &u64, name: &str) -> u64 {
                assert_eq!((*dir, name), (1, "source"));
                2
            }
            fn regular(&mut self, file: &u64) -> Result<bool, Self::Error> {
                assert_eq!(*file, 2);
                self.record("stat")?;
                Ok(self.stop != "link")
            }
            fn read(&mut self, file: &u64) -> Result<String, Self::Error> {
                assert_eq!(*file, 2);
                self.record("read")?;
                Ok("  not-an-id\r\n".into())
            }
            fn trim(raw: &str) -> String {
                raw.trim().to_owned()
            }
            fn failure(s: &'static str) -> Self::Error {
                s
            }
        }
        #[test]
        fn restore_stops_at_the_first_scratch_download_metadata_or_read_error() {
            let steps = ["create", "download", "stat", "read"];
            for (i, &stop) in steps.iter().enumerate() {
                let mut io = RestoreLog {
                    stop,
                    calls: vec![],
                };
                assert_eq!(
                    super::super::restore(&mut io, "45", "generation-pin-45"),
                    Err(stop)
                );
                assert_eq!(io.calls, steps[..=i]);
            }
        }
        #[test]
        fn restore_refuses_nonregular_source_and_leaves_commit_validation_to_pin() {
            let mut io = RestoreLog {
                stop: "link",
                calls: vec![],
            };
            assert_eq!(
                super::super::restore(&mut io, "45", "generation-pin-45"),
                Err("missing regular source pin")
            );
            assert_eq!(io.calls, ["create", "download", "stat"]);
            let dir = sandbox();
            let output = dir.0.join("outputs");
            let run = retry(&dir, &output);
            let log = RunLog {
                saved: Some("  not-an-id\r\n"),
                ..Default::default()
            };
            assert_eq!(
                restore(&log, &run, "generation-pin-45").unwrap(),
                "not-an-id"
            );
            assert_eq!(fs::read_to_string(output).unwrap(), "earlier=kept\n");
        }

        #[derive(Default)]
        struct CommandFile {
            stop: &'static str,
            cleanup_fails: bool,
            existing: bool,
            not_dir: bool,
            calls: Vec<&'static str>,
        }
        impl CommandFile {
            fn step(&mut self, name: &'static str) -> Result<(), &'static str> {
                self.calls.push(name);
                if name == self.stop || name == "remove" && self.cleanup_fails {
                    Err(name)
                } else {
                    Ok(())
                }
            }
        }
        impl super::super::Output for CommandFile {
            type File = u8;
            type Path = u8;
            type Error = &'static str;
            fn open(&mut self) -> Result<u8, Self::Error> {
                self.step("open")?;
                Ok(1)
            }
            fn line(s: &str) -> String {
                format!("{s}\n")
            }
            fn limit(&mut self, prior: u64, data: &str) -> Result<(), Self::Error> {
                assert_eq!((prior, data), (0, "src\n"));
                self.step("limit")
            }
            fn directory(&self, name: &str) -> u8 {
                assert_eq!(name, "pin");
                2
            }
            fn child(dir: &u8, name: &str) -> u8 {
                assert_eq!((*dir, name), (2, "source"));
                3
            }
            fn mkdir(&mut self, dir: &u8, mode: u32) -> Result<(), Self::Error> {
                assert_eq!((*dir, mode), (2, 0o700));
                self.step("mkdir")?;
                if self.existing {
                    Err("already exists")
                } else {
                    Ok(())
                }
            }
            fn exists(e: &&'static str) -> bool {
                *e == "already exists"
            }
            fn is_dir(&mut self, dir: &u8) -> Result<bool, Self::Error> {
                assert_eq!(*dir, 2);
                self.step("stat")?;
                Ok(!self.not_dir)
            }
            fn create(&mut self, p: &u8, mode: u32) -> Result<u8, Self::Error> {
                assert_eq!((*p, mode), (3, 0o600));
                self.step("create")?;
                Ok(4)
            }
            fn write(&mut self, file: &mut u8, data: &str) -> Result<(), Self::Error> {
                assert_eq!((*file, data), (4, "src\n"));
                self.step("write")
            }
            fn fields(&mut self, file: &mut u8, data: &str) -> Result<(), Self::Error> {
                assert_eq!((*file, data), (1, "fields"));
                self.step("append")
            }
            fn remove(&mut self, file: u8) -> Result<(), Self::Error> {
                assert_eq!(file, 3);
                self.step("remove")
            }
        }
        #[test]
        fn emit_rolls_back_only_a_new_pin_and_reports_cleanup_failure_first() {
            let steps = ["open", "limit", "mkdir", "create", "write", "append"];
            for (i, &stop) in steps.iter().enumerate() {
                for cleanup_fails in [false, true] {
                    let mut io = CommandFile {
                        stop,
                        cleanup_fails,
                        ..Default::default()
                    };
                    let mut expected = steps[..=i].to_vec();
                    if i >= 4 {
                        expected.push("remove");
                    }
                    let expected_error = if i >= 4 && cleanup_fails {
                        "remove"
                    } else {
                        stop
                    };
                    assert_eq!(
                        super::super::emit(&mut io, Some("src"), "fields"),
                        Err(expected_error)
                    );
                    assert_eq!(io.calls, expected);
                }
            }
        }
        #[test]
        fn emit_checks_existing_directory_and_skips_pin_io_without_source() {
            for (stop, not_dir, result) in [
                ("", false, Ok(())),
                ("", true, Err("already exists")),
                ("stat", false, Err("stat")),
            ] {
                let mut io = CommandFile {
                    existing: true,
                    stop,
                    not_dir,
                    ..Default::default()
                };
                assert_eq!(super::super::emit(&mut io, Some("src"), "fields"), result);
                if result.is_ok() {
                    assert_eq!(
                        io.calls,
                        [
                            "open", "limit", "mkdir", "stat", "create", "write", "append"
                        ]
                    );
                } else {
                    assert_eq!(io.calls, ["open", "limit", "mkdir", "stat"]);
                }
            }
            let mut io = CommandFile {
                stop: "append",
                ..Default::default()
            };
            assert_eq!(super::super::emit(&mut io, None, "fields"), Err("append"));
            assert_eq!(io.calls, ["open", "append"]);
        }

        struct HistoryLog(Vec<(String, Value)>);
        impl super::super::Compare for HistoryLog {
            type Row = Value;
            type Error = &'static str;
            fn path(from: &str, to: &str) -> String {
                format!("{from}/{to}")
            }
            fn api(&mut self, path: &str) -> Result<Value, Self::Error> {
                let (p, v) = self.0.remove(0);
                assert_eq!(path, p);
                if v.is_null() {
                    Err("api failure")
                } else {
                    Ok(v)
                }
            }
            fn base(row: &Value) -> Option<&str> {
                row["base"].as_str()
            }
            fn status(row: &Value) -> Option<&str> {
                row["status"].as_str()
            }
            fn failure(s: &'static str) -> Self::Error {
                s
            }
        }
        #[test]
        fn pin_comparison_rejects_non_ancestor_before_history_and_preserves_faults() {
            use super::super::compare;
            let mut reads = HistoryLog(vec![]);
            assert_eq!(
                compare(&mut reads, "invalid", TIP, OLD, TIP).err(),
                Some("invalid pinned commit")
            );
            for (reply, msg) in [
                (Value::Null, "api failure"),
                (json!({}), "missing merge base"),
            ] {
                reads.0.push((format!("{OLD}/{TIP}"), reply));
                assert_eq!(compare(&mut reads, OLD, TIP, OLD, TIP).err(), Some(msg));
            }
            reads.0.push((format!("{OLD}/{TIP}"), json!({"base":TIP})));
            assert!(matches!(
                compare(&mut reads, OLD, TIP, OLD, TIP),
                Ok(Decision::Reject)
            ));
            assert!(reads.0.is_empty());
        }
        #[test]
        fn pin_comparison_uses_marker_to_source_after_confirming_merge_base() {
            use super::super::compare;
            let mut log = HistoryLog(vec![]);
            assert!(matches!(
                compare(&mut log, TIP, TIP, OLD, TIP),
                Ok(Decision::Published)
            ));
            for reply in [json!({}), json!({"status":"behind"})] {
                log.0.extend([
                    (format!("{OLD}/{TIP}"), json!({"base":OLD})),
                    (format!("{TIP}/{OLD}"), reply.clone()),
                ]);
                let result = compare(&mut log, OLD, TIP, OLD, TIP);
                if reply.get("status").is_some() {
                    assert!(matches!(result, Ok(Decision::Older)));
                } else {
                    assert_eq!(result.err(), Some("missing compiler history status"));
                }
                assert!(log.0.is_empty());
            }
        }

        struct AttemptLog {
            start: Start,
            decision: Decision,
            fail: &'static str,
            calls: Vec<&'static str>,
            output: Option<(Option<String>, String)>,
        }
        impl AttemptLog {
            fn step(&mut self, k: &'static str) -> Result<(), &'static str> {
                self.calls.push(k);
                if self.fail == k { Err(k) } else { Ok(()) }
            }
        }
        impl super::super::Attempt for AttemptLog {
            type Error = &'static str;
            fn name(id: &str, _: Option<&str>) -> String {
                format!("generation-pin-{id}")
            }
            fn start(&mut self, name: &str) -> Result<(Start, String), Self::Error> {
                assert_eq!(name, "generation-pin-45");
                self.step("plan")?;
                Ok((
                    std::mem::replace(&mut self.start, Start::Reject),
                    TIP.into(),
                ))
            }
            fn select(
                &mut self,
                tip: &str,
                hint: Option<&str>,
            ) -> Result<(Option<String>, String), Self::Error> {
                assert_eq!((tip, hint), (TIP, Some(OLD)));
                self.step("select")?;
                Ok((Some(TIP.to_owned()), TIP.to_owned()))
            }
            fn restore(&mut self, name: &str) -> Result<String, Self::Error> {
                assert_eq!(name, "generation-pin-45");
                self.step("restore")?;
                Ok(OLD.into())
            }
            fn compare(
                &mut self,
                source: &str,
                tip: &str,
                selected: &str,
                marker: &str,
            ) -> Result<Decision, Self::Error> {
                assert_eq!((tip, selected, marker), (TIP, TIP, TIP));
                assert_eq!(
                    source,
                    if self.calls.contains(&"restore") {
                        OLD
                    } else {
                        TIP
                    }
                );
                self.step("compare")?;
                Ok(std::mem::replace(&mut self.decision, Decision::Reject))
            }
            fn fields(s: &str, upload: bool, extra: &str) -> String {
                format!("source={s}\nupload={upload}\n{extra}")
            }
            fn emit(&mut self, s: Option<&str>, data: &str) -> Result<(), Self::Error> {
                self.step("emit")?;
                self.output = Some((s.map(str::to_owned), data.to_owned()));
                Ok(())
            }
            fn fail(m: &'static str) -> Self::Error {
                m
            }
        }
        #[test]
        fn pin_propagates_first_failure_before_later_reads_or_output() {
            let steps = ["plan", "select", "restore", "compare", "emit"];
            for (i, &fail) in steps.iter().enumerate() {
                let mut io = AttemptLog {
                    start: Start::Restore,
                    decision: Decision::Older,
                    fail,
                    calls: vec![],
                    output: None,
                };
                assert_eq!(super::super::pin(&mut io, "45", Some(OLD), None), Err(fail));
                assert_eq!(io.calls, steps[..=i]);
                assert!(io.output.is_none());
            }
        }
        #[test]
        fn pin_distinguishes_unpinned_skip_from_superseded_saved_and_published_fields() {
            for (start, decision, source, expected) in [
                (
                    Start::Skip,
                    Decision::Reject,
                    None,
                    "source=\nupload=false\nsuperseded=true\nskipped_unpinned=true\n".into(),
                ),
                (
                    Start::Restore,
                    Decision::Superseded,
                    None,
                    "source=\nupload=false\nsuperseded=true\n".into(),
                ),
                (
                    Start::Restore,
                    Decision::Older,
                    Some(OLD),
                    format!("source={OLD}\nupload=false\nsuperseded=true\n"),
                ),
                (
                    Start::Choose,
                    Decision::Published,
                    Some(TIP),
                    format!("source={TIP}\nupload=true\nalready_published=true\n"),
                ),
                (
                    Start::Choose,
                    Decision::Publish,
                    Some(TIP),
                    format!("source={TIP}\nupload=true\n"),
                ),
            ] {
                let mut io = AttemptLog {
                    start,
                    decision,
                    fail: "",
                    calls: vec![],
                    output: None,
                };
                super::super::pin(&mut io, "45", Some(OLD), None).unwrap();
                assert_eq!(io.output, Some((source.map(str::to_owned), expected)));
                if io.calls.len() == 2 {
                    assert_eq!(io.calls, ["plan", "emit"]);
                }
            }
        }

        struct Vars {
            missing: &'static str,
            id: &'static str,
            attempt: &'static str,
            repo: &'static str,
            resume: Option<Option<&'static str>>,
            calls: Vec<String>,
            retries: Vec<bool>,
        }
        impl Default for Vars {
            fn default() -> Self {
                Self {
                    missing: "",
                    id: "0045",
                    attempt: "1",
                    repo: "owner/repo",
                    resume: None,
                    calls: Vec::new(),
                    retries: Vec::new(),
                }
            }
        }
        impl super::super::Environment for Vars {
            type Error = &'static str;
            type Location = String;
            type Native = Option<&'static str>;
            type Client = usize;
            fn path(&mut self, k: &str) -> Option<String> {
                self.calls.push(k.into());
                (self.missing != k).then(|| format!("/{k}"))
            }
            fn var(&mut self, k: &str) -> Result<String, Self::Error> {
                self.calls.push(k.into());
                if self.missing == k {
                    return Err("missing variable");
                }
                Ok(match k {
                    "GITHUB_RUN_ID" => self.id,
                    "GITHUB_RUN_ATTEMPT" => self.attempt,
                    "GITHUB_REPOSITORY" => self.repo,
                    "GITHUB_SERVER_URL" => "server",
                    "GITHUB_WORKFLOW_SHA" => TIP,
                    _ => panic!("unexpected variable {k}"),
                }
                .into())
            }
            fn number(s: &str) -> Result<u64, Self::Error> {
                s.parse().map_err(|_| "invalid number")
            }
            fn absolute(p: &String) -> bool {
                p.starts_with('/')
            }
            fn client(&mut self, repo: &str, server: &str, temp: &String) -> usize {
                assert_eq!(
                    (repo, server, temp.as_str()),
                    ("owner/repo", "server", "/RUNNER_TEMP")
                );
                self.calls.push("client".into());
                45
            }
            fn native(&mut self, k: &str) -> Option<Self::Native> {
                assert_eq!(k, "COMPILER_RESUME_SOURCE");
                self.calls.push(k.into());
                self.resume
            }
            fn utf8(v: &Self::Native) -> Option<&str> {
                *v
            }
            fn run(
                &mut self,
                client: &usize,
                id: &str,
                retry: bool,
                workflow: &str,
                preferred: Option<&str>,
                temp: &String,
                output: &String,
            ) -> Result<(), Self::Error> {
                assert_eq!(
                    (
                        *client,
                        id,
                        workflow,
                        preferred,
                        temp.as_str(),
                        output.as_str()
                    ),
                    (
                        45,
                        "0045",
                        TIP,
                        self.resume.flatten(),
                        "/RUNNER_TEMP",
                        "/GITHUB_OUTPUT"
                    )
                );
                self.retries.push(retry);
                self.calls.push("pin".into());
                if self.missing == "pin" {
                    Err("pin failure")
                } else {
                    Ok(())
                }
            }
            fn failure(reason: &'static str) -> Self::Error {
                reason
            }
        }
        #[test]
        fn execute_preserves_run_id_resume_and_retry_threshold() {
            let expected = [
                "RUNNER_TEMP",
                "GITHUB_OUTPUT",
                "GITHUB_RUN_ID",
                "GITHUB_RUN_ATTEMPT",
                "GITHUB_REPOSITORY",
                "GITHUB_SERVER_URL",
                "client",
                "COMPILER_RESUME_SOURCE",
                "GITHUB_WORKFLOW_SHA",
                "pin",
            ];
            for (attempt, retry, resume) in [
                ("1", false, None),
                ("2", true, Some(Some(OLD))),
                ("0003", true, Some(Some(""))),
            ] {
                let mut io = Vars {
                    attempt,
                    resume,
                    ..Vars::default()
                };
                super::super::execute(&mut io, "owner/repo").unwrap();
                assert_eq!(io.calls, expected);
                assert_eq!(io.retries, [retry]);
            }
        }
        #[test]
        fn execute_preserves_environment_error_precedence_before_pin() {
            let expected = [
                "RUNNER_TEMP",
                "GITHUB_OUTPUT",
                "GITHUB_RUN_ID",
                "GITHUB_RUN_ATTEMPT",
                "GITHUB_REPOSITORY",
                "GITHUB_SERVER_URL",
                "client",
                "COMPILER_RESUME_SOURCE",
                "GITHUB_WORKFLOW_SHA",
                "pin",
            ];
            for (mut io, n, error) in [
                (
                    Vars {
                        missing: "RUNNER_TEMP",
                        ..Vars::default()
                    },
                    1,
                    "missing RUNNER_TEMP",
                ),
                (
                    Vars {
                        missing: "GITHUB_OUTPUT",
                        ..Vars::default()
                    },
                    2,
                    "missing GITHUB_OUTPUT",
                ),
                (
                    Vars {
                        missing: "GITHUB_RUN_ID",
                        ..Vars::default()
                    },
                    3,
                    "missing variable",
                ),
                (
                    Vars {
                        id: "+1",
                        attempt: "bad",
                        ..Vars::default()
                    },
                    4,
                    "invalid number",
                ),
                (
                    Vars {
                        id: "+1",
                        ..Vars::default()
                    },
                    4,
                    "invalid compiler workflow environment",
                ),
                (
                    Vars {
                        id: "",
                        ..Vars::default()
                    },
                    4,
                    "invalid number",
                ),
                (
                    Vars {
                        attempt: "0",
                        ..Vars::default()
                    },
                    4,
                    "invalid compiler workflow environment",
                ),
                (
                    Vars {
                        repo: "another",
                        missing: "GITHUB_SERVER_URL",
                        ..Vars::default()
                    },
                    5,
                    "unexpected compiler repository",
                ),
                (
                    Vars {
                        missing: "GITHUB_SERVER_URL",
                        ..Vars::default()
                    },
                    6,
                    "missing variable",
                ),
                (
                    Vars {
                        resume: Some(None),
                        missing: "GITHUB_WORKFLOW_SHA",
                        ..Vars::default()
                    },
                    8,
                    "invalid compiler resume source",
                ),
                (
                    Vars {
                        missing: "GITHUB_WORKFLOW_SHA",
                        ..Vars::default()
                    },
                    9,
                    "missing variable",
                ),
                (
                    Vars {
                        missing: "pin",
                        ..Vars::default()
                    },
                    10,
                    "pin failure",
                ),
            ] {
                assert_eq!(super::super::execute(&mut io, "owner/repo"), Err(error));
                assert_eq!(io.calls, expected[..n]);
            }
        }
    }
}
