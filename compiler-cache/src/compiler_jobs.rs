//! Match compiler dispatches and resolve outcomes for one outstanding run.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (workflow && title && bot && dispatched && dev && repository && head)
))]
fn matches_run(
    workflow: bool,
    title: bool,
    bot: bool,
    dispatched: bool,
    dev: bool,
    repository: bool,
    head: bool,
) -> bool {
    workflow && title && bot && dispatched && dev && repository && head
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    (delay > 0) == (matches == 0 && observed < 5),
    delay <= 40,
    matches == 0 && observed == 0 ==> delay == 1,
    matches == 0 && observed == 1 ==> delay == 4,
    matches == 0 && observed == 2 ==> delay == 10,
    matches == 0 && observed == 3 ==> delay == 20,
    matches == 0 && observed == 4 ==> delay == 40
))]
fn lookup_delay(observed: u64, matches: usize) -> u64 {
    if matches != 0 || observed >= 5 {
        0
    } else if observed == 0 {
        1
    } else if observed == 1 {
        4
    } else if observed == 2 {
        10
    } else if observed == 3 {
        20
    } else {
        40
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (1 <= observed && observed <= 5 && matches == 1 && identifier > 0)
))]
fn confirmed_child(observed: u64, matches: usize, identifier: u64) -> bool {
    observed > 0 && observed <= 5 && matches == 1 && identifier > 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected == actual && first && unique)
))]
fn belongs(expected: u64, actual: u64, first: bool, unique: bool) -> bool {
    expected == actual && first && unique
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (finished || terminal)
))]
fn resolved(finished: bool, terminal: bool) -> bool {
    finished || terminal
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (unique && live && artifact > 0 && expected > 0 && owner == expected)
))]
fn result_artifact(unique: bool, live: bool, artifact: u64, expected: u64, owner: u64) -> bool {
    unique && live && artifact > 0 && expected > 0 && owner == expected
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (unique && !encrypted && consistent && central@ == name@ && local@ == name@)
))]
fn result_member(
    central: &[u8],
    local: &[u8],
    name: &[u8],
    unique: bool,
    encrypted: bool,
    consistent: bool,
) -> bool {
    unique
        && !encrypted
        && consistent
        && crate::publication_policy::equal_bytes(central, name)
        && crate::publication_policy::equal_bytes(local, name)
}

// A name can be temporarily absent from a listing. Once a ZIP has
// been supplied, exactly one live artifact must authorize reading it.
#[derive(Debug, PartialEq, Eq)]
enum Ticket {
    Absent,
    Missing,
    Invalid,
    Id(u64),
    Download(usize),
}

struct Metadata {
    id: u64,
    live: bool,
    owner: Option<u64>,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Artifact {
    spec fn named(&self,name:Seq<char>)->bool;
    spec fn fields(&self)->Metadata;
    fn matches_name(&self,name:&str)->(ok:bool)
        ensures ok==self.named(name@);
    fn metadata(&self)->(m:Metadata)
        ensures m==self.fields();
}

spec fn unique<T:Artifact>(rows:Seq<T>,name:Seq<char>,i:int)->bool {
    0<=i<rows.len() && rows[i].named(name) &&
        forall |j:int| 0<=j<rows.len() && #[trigger] rows[j].named(name) ==> j==i
}

spec fn eligible<T:Artifact>(rows:Seq<T>,name:Seq<char>,expected:u64,i:int)->bool {
    unique(rows,name,i) && expected>0 && rows[i].fields().id>0 &&
        rows[i].fields().live && (rows[i].fields().owner.is_none() || rows[i].fields().owner==Some(expected))
}
}

#[cfg(not(verus_keep_ghost))]
trait Artifact {
    fn matches_name(&self, name: &str) -> bool;
    fn metadata(&self) -> Metadata;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Ticket::Absent=>!archive && forall|i:int| 0<=i<rows.len() ==> !(#[trigger] rows@[i].named(name@)),
        Ticket::Missing=>archive && forall|i:int| 0<=i<rows.len() ==> !(#[trigger] rows@[i].named(name@)),
        Ticket::Invalid=>(exists|i:int|0<=i<rows.len() && #[trigger] rows@[i].named(name@)) &&
            (forall |i:int| 0<=i<rows.len() ==> !(#[trigger] eligible(rows@,name@,expected,i))),
        Ticket::Id(id)=> !archive && id>0 && exists |i:int| 0<=i<rows.len() &&
            #[trigger] eligible(rows@,name@,expected,i) && rows@[i].fields().id==id,
        Ticket::Download(i)=> archive && i<rows.len() && eligible(rows@,name@,expected,i as int),
    },
))]
fn ticket<T: Artifact>(rows: &[T], name: &str, expected: u64, archive: bool) -> Ticket {
    let mut selected: Option<usize> = None;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),
            match selected {
                None=>forall|j:int|0<=j<i ==> !(#[trigger] rows@[j].named(name@)),
                Some(k)=> k<i && rows@[k as int].named(name@) &&
                    forall|j:int|0<=j<i && #[trigger] rows@[j].named(name@) ==> j==k,
            },
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        if rows[i].matches_name(name) {
            if let Some(_first) = selected {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(rows@[_first as int].named(name@));
                    assert forall|k:int| 0<=k<rows.len() implies !eligible(rows@,name@,expected,k) by {
                        if unique(rows@,name@,k) {
                            assert(k==_first);assert(k==i);
                        }
                    }
                }
                return Ticket::Invalid;
            }
            selected = Some(i);
        }
        i += 1;
    }
    let Some(index) = selected else {
        return if archive {
            Ticket::Missing
        } else {
            Ticket::Absent
        };
    };
    let m = rows[index].metadata();
    let owner = match m.owner {
        Some(n) => n,
        None => expected,
    };
    if !result_artifact(true, m.live, m.id, expected, owner) {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|k:int| 0<=k<rows.len() implies !eligible(rows@,name@,expected,k) by {
                if unique(rows@,name@,k) {assert(k==index);}
            }
        }
        return Ticket::Invalid;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(eligible(rows@,name@,expected,index as int));}
    if archive {
        Ticket::Download(index)
    } else {
        Ticket::Id(m.id)
    }
}

#[derive(Debug, Copy, Clone, PartialEq, Eq)]
enum Container {
    Stored,
    Deflated,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Ok(container)=>unique && !encrypted && !local_encrypted && consistent &&
            central@==b"result.json"@ && local@==b"result.json"@ &&
            (container==Container::Stored)==stored && (container==Container::Deflated)==(!stored && deflated),
        Err(msg)=> if !unique || encrypted || local_encrypted || !consistent ||
                central@!=b"result.json"@ || local@!=b"result.json"@ {
                msg@=="unexpected child result archive contents"@
            } else { !stored && !deflated && msg@=="unsupported child result compression"@ },
    },
))]
fn container(
    central: &[u8],
    local: &[u8],
    unique: bool,
    encrypted: bool,
    local_encrypted: bool,
    consistent: bool,
    stored: bool,
    deflated: bool,
) -> Result<Container, &'static str> {
    if !result_member(
        central,
        local,
        b"result.json",
        unique,
        encrypted || local_encrypted,
        consistent,
    ) {
        return Err("unexpected child result archive contents");
    }
    if stored {
        Ok(Container::Stored)
    } else if deflated {
        Ok(Container::Deflated)
    } else {
        Err("unsupported child result compression")
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires read.requires(()),
    ensures match out {
        None=>observed@ != digest@,
        Some(result)=>observed@==digest@ && read.ensures((),result),
    },
))]
fn checked_archive<T, F: FnOnce() -> T>(observed: &[u8], digest: &[u8], read: F) -> Option<T> {
    if crate::publication_policy::equal_bytes(observed, digest) {
        Some(read())
    } else {
        None
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Dispatch {
    workflow_id: u64,
    repo: String,
    title: String,
}

struct RunClaims {
    workflow: bool,
    title: bool,
    bot: bool,
    dispatched: bool,
    branch: bool,
    repo: bool,
    head: bool,
    id: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
trait Run {
    spec fn observation(&self,dispatch:&Dispatch)->RunClaims;
    fn claims(&self,dispatch:&Dispatch)->(out:RunClaims)
        ensures out==self.observation(dispatch);
}

spec fn trusted(x:RunClaims)->bool {
    x.workflow && x.title && x.bot && x.dispatched && x.branch && x.repo && x.head
}

spec fn collect_runs<R:Run>(d:&Dispatch,rows:Seq<R>,ids:Seq<u64>)->Option<Seq<u64>>
    decreases rows.len()
{
    if rows.len()==0 {Some(ids)}
    else {
        let c=rows[0].observation(d);
        if !trusted(c) {collect_runs(d,rows.drop_first(),ids)}
        else if c.id==0 {None}
        else {collect_runs(d,rows.drop_first(),ids.push(c.id))}
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Run {
    fn claims(&self, dispatch: &Dispatch) -> RunClaims;
}

impl Dispatch {
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
        ok==(self.workflow_id>0 && self.repo@.len()>0 && self.title@.len()>0),
    ))]
    fn valid(&self) -> bool {
        self.workflow_id != 0 && !self.repo.is_empty() && !self.title.is_empty()
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        (out is Some)==trusted(row.observation(self)),
        out is Some ==> out.unwrap()==row.observation(self).id,
    ))]
    fn matched<R: Run>(&self, row: &R) -> Option<u64> {
        let c = row.claims(self);
        if matches_run(
            c.workflow,
            c.title,
            c.bot,
            c.dispatched,
            c.branch,
            c.repo,
            c.head,
        ) {
            Some(c.id)
        } else {
            None
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        collect_runs(self,rows@,Seq::empty())==match out{Some(ids)=>Some(ids@),None=>None},
    ))]
    fn select<R: Run>(&self, rows: &[R]) -> Option<Vec<u64>> {
        let mut ids = Vec::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(rows@.skip(0)==rows@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=rows.len(),collect_runs(self,rows@.skip(i as int),ids@)==collect_runs(self,rows@,Seq::empty()),
            decreases rows.len()-i,
        ))]
        while i < rows.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(rows@.skip(i as int)[0]==rows@[i as int]);
                assert(rows@.skip(i as int).drop_first()==rows@.skip(i+1));
            }
            if let Some(id) = self.matched(&rows[i]) {
                if id == 0 {
                    return None;
                }
                ids.push(id);
            }
            i += 1;
        }
        Some(ids)
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Resolution {
    Wait(u64, u64),
    Found(u64),
    Multiple,
    Exhausted,
}

// An uncertain POST can only be followed by reads. Two matching rows
// cannot be collapsed, even when both pages carry the same run ID.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Err(msg)=> if observed==0 && count>0 {
            msg@=="unexpected initial compiler listing"@
        } else { (observed>5 || (observed==0 && ids.len()>0)) && msg@=="invalid compiler run observation"@ },
        Ok(Resolution::Wait(delay,next))=>ids.len()==0 && observed<5 && next==observed+1 &&
            (observed>0 || count==0) &&
            delay==(if observed==0{1u64}else if observed==1{4u64}else if observed==2{10u64}else if observed==3{20u64}else{40u64}),
        Ok(Resolution::Found(id))=>1<=observed<=5 && ids.len()==1 && id>0 && id==ids@[0],
        Ok(Resolution::Multiple)=>1<=observed<=5 && ids.len()>0 && (ids.len()>1 || ids@[0]==0),
        Ok(Resolution::Exhausted)=>observed==5 && ids.len()==0,
    }
))]
fn resolve(observed: u64, count: usize, ids: &[u64]) -> Result<Resolution, &'static str> {
    if observed == 0 && count > 0 {
        return Err("unexpected initial compiler listing");
    }
    if observed > 5 || (observed == 0 && !ids.is_empty()) {
        return Err("invalid compiler run observation");
    }
    let delay = lookup_delay(observed, ids.len());
    if delay != 0 {
        return Ok(Resolution::Wait(delay, observed + 1));
    }
    let id = if ids.is_empty() { 0 } else { ids[0] };
    if confirmed_child(observed, ids.len(), id) {
        return Ok(Resolution::Found(id));
    }
    if !ids.is_empty() {
        return Ok(Resolution::Multiple);
    }
    Ok(Resolution::Exhausted)
}

#[derive(Debug)]
enum Request {
    Outcomes,
    Selected(Vec<u64>),
    Resolved(Resolution),
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn resolution_for(ids:Seq<u64>,poll:u64,r:Resolution)->bool{
    match r {
        Resolution::Wait(delay,next)=>ids.len()==0 && poll<5 && next==poll+1 &&
            delay==(if poll==0{1u64}else if poll==1{4u64}else if poll==2{10u64}else if poll==3{20u64}else{40u64}),
        Resolution::Found(id)=>1<=poll<=5 && ids.len()==1 && id>0 && id==ids[0],
        Resolution::Multiple=>1<=poll<=5 && ids.len()>0 && (ids.len()>1 || ids[0]==0),
        Resolution::Exhausted=>poll==5 && ids.len()==0,
    }
}
}

impl Dispatch {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        if self.workflow_id==0 || self.repo@.len()==0 || self.title@.len()==0 {
            out is Err && out->Err_0@=="invalid compiler dispatch"@
        } else if !select && !resolve_run {out is Ok && out.unwrap() is Outcomes}
        else if rows is None {out is Err && out->Err_0@=="missing compiler runs"@}
        else {
            let data=rows.unwrap()@;
            let sel=collect_runs(self,data,Seq::empty());
            if sel is None {out is Err && out->Err_0@=="missing compiler run id"@}
            else if select {match out {Ok(Request::Selected(ids))=>ids@==sel.unwrap(),_=>false}}
            else if poll is None {out is Err && out->Err_0@=="missing compiler poll number"@}
            else if poll==Some(0u64) && data.len()>0 {out is Err && out->Err_0@=="unexpected initial compiler listing"@}
            else if poll.unwrap()>5 || (poll==Some(0u64) && sel.unwrap().len()>0) {
                out is Err && out->Err_0@=="invalid compiler run observation"@
            } else {
                match out {Ok(Request::Resolved(r))=>resolution_for(sel.unwrap(),poll.unwrap(),r),_=>false}
            }
        },
    ))]
    fn request<R: Run>(
        &self,
        select: bool,
        resolve_run: bool,
        rows: Option<&[R]>,
        poll: Option<u64>,
    ) -> Result<Request, &'static str> {
        if !self.valid() {
            return Err("invalid compiler dispatch");
        }
        if !select && !resolve_run {
            return Ok(Request::Outcomes);
        }
        let Some(rows) = rows else {
            return Err("missing compiler runs");
        };
        let Some(ids) = self.select(rows) else {
            return Err("missing compiler run id");
        };
        if select {
            return Ok(Request::Selected(ids));
        }
        let Some(observed) = poll else {
            return Err("missing compiler poll number");
        };
        match resolve(observed, rows.len(), &ids) {
            Ok(r) => Ok(Request::Resolved(r)),
            Err(e) => Err(e),
        }
    }
}

#[derive(Debug, PartialEq, Eq)]
enum Read {
    Invalid,
    Pending,
    FetchRun,
    Untrusted,
    Serial(u64),
    FetchJobs,
    Matrix,
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(attempt is None || attempt==Some(true)),ok==(attempt!=Some(false)),))]
fn first(attempt: Option<bool>) -> bool {
    match attempt {
        None => true,
        Some(one) => one,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures match out{
    Ok(status)=>value==Some(status),
    Err(e)=>value is None && e@=="missing compiler conclusion"@,
}))]
fn conclusion(value: Option<&str>) -> Result<&str, &'static str> {
    match value {
        Some(status) => Ok(status),
        None => Err("missing compiler conclusion"),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(
    id!=0 && 1<=batches.len()<=256 && (matrix || batches.len()==1) &&
    distinct==batches.len() && forall|i:int|0<=i<batches.len() ==> batches@[i]>0
),))]
fn valid_poll(id: u64, matrix: bool, batches: &[u64], distinct: usize) -> bool {
    if id == 0
        || batches.is_empty()
        || batches.len() > 256
        || (!matrix && batches.len() != 1)
        || distinct != batches.len()
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=batches.len(),forall|j:int|0<=j<i ==> batches@[j]>0,
        decreases batches.len()-i,
    ))]
    while i < batches.len() {
        if batches[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

struct Observed {
    empty: bool,
    terminal: bool,
    active: bool,
    attempt: Option<bool>,
    id: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn decision(id:u64,matrix:bool,batches:&[u64],distinct:usize,row:&Observed,matched:bool,exact:bool,jobs:bool)->Read{
    if id==0 || batches.len()==0 || batches.len()>256 || (!matrix && batches.len()!=1)
       || distinct!=batches.len() || (exists |i:int|0<=i<batches.len() && batches@[i]==0){
        Read::Invalid
    } else if !matrix && !row.terminal && !row.empty {Read::Pending}
    else if !matched && !exact {Read::FetchRun}
    else if id!=row.id || (matrix && row.attempt==Some(false)) || (!matched && row.terminal) {Read::Untrusted}
    else if !matched || (!row.terminal && !row.active) {Read::Pending}
    else if !matrix {Read::Serial(batches@[0])}
    else if !jobs {Read::FetchJobs}
    else {Read::Matrix}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==decision(id,matrix,batches,distinct,row,matched,exact,jobs),
    out is Matrix ==> matched && matrix && jobs && id==row.id && id>0 && row.attempt!=Some(false) && 1<=batches.len()<=256,
))]
fn classify(
    id: u64,
    matrix: bool,
    batches: &[u64],
    distinct: usize,
    row: &Observed,
    matched: bool,
    exact: bool,
    jobs: bool,
) -> Read {
    if !valid_poll(id, matrix, batches, distinct) {
        return Read::Invalid;
    }
    if !matrix && !row.terminal && !row.empty {
        return Read::Pending;
    }
    if !matched && !exact {
        return Read::FetchRun;
    }
    if !belongs(id, row.id, !matrix || first(row.attempt), true) || (!matched && row.terminal) {
        return Read::Untrusted;
    }
    if !matched || (!row.terminal && !row.active) {
        return Read::Pending;
    }
    if !matrix {
        return Read::Serial(batches[0]);
    }
    if !jobs {
        return Read::FetchJobs;
    }
    Read::Matrix
}

#[cfg_attr(verus_keep_ghost,verus_spec(code=>requires
    result is Ok ==> stdout.requires((result->Ok_0,)),
    result is Err ==> stderr.requires((result->Err_0,)),
    ensures match result {
        Ok(v)=>code==0 && stdout.ensures((v,),()),
        Err(e)=>code==1 && stderr.ensures((e,),()),
    },
))]
fn emit<T, E, Out: FnOnce(T), ErrOut: FnOnce(E)>(
    result: Result<T, E>,
    stdout: Out,
    stderr: ErrOut,
) -> u8 {
    match result {
        Ok(v) => {
            stdout(v);
            0
        }
        Err(e) => {
            stderr(e);
            1
        }
    }
}

type Index<'a, J> = std::collections::BTreeMap<&'a str, &'a J>;

#[derive(Debug, PartialEq, Eq)]
enum JobError<'a> {
    Unnamed,
    Rejected(&'a str),
}

#[cfg(verus_keep_ghost)]
verus! {
trait Job:Sized{
    spec fn title(&self)->Option<&str>;
    spec fn owner(&self)->u64;
    spec fn attempt(&self)->Option<bool>;
    spec fn tracked(name:&str)->bool;
    spec fn label(batch:u64)->Seq<char>;
    spec fn entries<'a>(m:&Index<'a,Self>)->Map<Seq<char>,&'a Self>;
    spec fn finished(&self)->bool;
    spec fn status(&self)->Option<&str>;

    fn copy_status(s:&str)->(v:String) ensures v@==s@;
    fn missing_status(s:&str)->(v:String) ensures v@=="missing completed job in "@+s@+" matrix"@;
    fn name(&self)->(v:Option<&str>) ensures v==self.title();
    fn metadata(&self)->(v:(u64,Option<bool>)) ensures v==(self.owner(),self.attempt());
    fn is_batch(name:&str)->(v:bool) ensures v==Self::tracked(name);
    fn empty<'a>()->(m:Index<'a,Self>) ensures Self::entries(&m)==Map::<Seq<char>,&Self>::empty();
    fn put<'a>(&'a self,m:&mut Index<'a,Self>,key:&'a str)->(v:bool)
        ensures v==!Self::entries(old(m)).dom().contains(key@),
            Self::entries(final(m))==Self::entries(old(m)).insert(key@,self);
    fn get<'a>(m:&Index<'a,Self>,batch:u64)->(v:Option<&'a Self>)
        ensures v==lookup(Self::entries(m),Self::label(batch));
    fn completed(&self)->(v:bool) ensures v==self.finished();
    fn outcome(&self)->(v:Option<&str>) ensures v==self.status();
}

spec fn lookup<'a,J>(table:Map<Seq<char>,&'a J>,key:Seq<char>)->Option<&'a J> {
    if table.dom().contains(key){Some(table[key])}else{None}
}

spec fn scan<'a,J:Job>(jobs:Seq<J>,identifier:u64,seen:Map<Seq<char>,&'a J>)->Result<Map<Seq<char>,&'a J>,JobError<'a>>
    decreases jobs.len()
{
    if jobs.len()==0 {Ok(seen)} else {
        let job=&jobs[0];
        match job.title(){
            None=>Err(JobError::Unnamed),
            Some(name)=>if !J::tracked(name) {scan(jobs.drop_first(),identifier,seen)}
            else if job.owner()!=identifier || job.attempt()==Some(false) || seen.dom().contains(name@) {
                Err(JobError::Rejected(name))
            } else {scan(jobs.drop_first(),identifier,seen.insert(name@,job))}
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Job: Sized {
    fn copy_status(s: &str) -> String;
    fn missing_status(s: &str) -> String;
    fn name(&self) -> Option<&str>;
    fn metadata(&self) -> (u64, Option<bool>);
    fn is_batch(name: &str) -> bool;
    fn empty<'a>() -> Index<'a, Self>;
    fn put<'a>(&'a self, m: &mut Index<'a, Self>, key: &'a str) -> bool;
    fn get<'a>(m: &Index<'a, Self>, batch: u64) -> Option<&'a Self>;
    fn completed(&self) -> bool;
    fn outcome(&self) -> Option<&str>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    scan::<J>(jobs@,identifier,Map::empty())==match out {
        Ok(indexed)=>Ok(J::entries(&indexed)),Err(e)=>Err(e)
    },
))]
fn index_jobs<J: Job>(jobs: &[J], identifier: u64) -> Result<Index<'_, J>, JobError<'_>> {
    let mut indexed = J::empty();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(jobs@.skip(0)==jobs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=jobs.len(),
           scan::<J>(jobs@.skip(i as int),identifier,J::entries(&indexed))==scan::<J>(jobs@,identifier,Map::empty()),
        decreases jobs.len()-i,
    ))]
    while i < jobs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(jobs@.skip(i as int)[0]==jobs@[i as int]);
            assert(jobs@.skip(i as int).drop_first()==jobs@.skip(i+1));
        }
        let job = &jobs[i];
        let Some(name) = job.name() else {
            return Err(JobError::Unnamed);
        };
        if J::is_batch(name) {
            let (id, attempt) = job.metadata();
            if !belongs(identifier, id, first(attempt), job.put(&mut indexed, name)) {
                return Err(JobError::Rejected(name));
            }
        }
        i += 1;
    }
    Ok(indexed)
}

#[cfg(verus_keep_ghost)]
verus! {
type Rows = Seq<(u64,Seq<char>)>;
spec fn wire(rows:Seq<(u64,String)>)->Rows {rows.map(|i:int,x:(u64,String)|(x.0,x.1@))}

spec fn append_status(batch:u64,info:Option<&str>,missing:bool,rows:Rows)->Option<Rows> {
    match info {
        None=>None,
        Some(text)=>Some(rows.push((batch,if missing {"missing completed job in "@ + text@ + " matrix"@} else {text@}))),
    }
}

spec fn gather<J:Job>(index:Map<Seq<char>,&J>,batches:Seq<u64>,terminal:bool,overall:Option<&str>,rows:Rows)->Option<Rows>
    decreases batches.len()
{
    if batches.len()==0 {Some(rows)} else {
        let batch=batches[0];
        let found=lookup(index,J::label(batch));
        let next=if found is Some && found.unwrap().finished() {
            append_status(batch,found.unwrap().status(),false,rows)
        } else if terminal {append_status(batch,overall,true,rows)} else {Some(rows)};
        match next {
            None=>None,
            Some(more)=>gather::<J>(index,batches.drop_first(),terminal,overall,more),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Ok(rows)=>gather::<J>(J::entries(indexed),batches@,terminal,overall,Seq::empty())==Some(wire(rows@)),
        Err(e)=>e@=="missing compiler conclusion"@ && gather::<J>(J::entries(indexed),batches@,terminal,overall,Seq::empty()) is None,
    },
))]
fn outcomes<J: Job>(
    indexed: &Index<'_, J>,
    batches: &[u64],
    terminal: bool,
    overall: Option<&str>,
) -> Result<Vec<(u64, String)>, &'static str> {
    let mut rows = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(batches@.skip(0)==batches@);assert(wire(rows@)==Seq::<(u64,Seq<char>)>::empty());}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=batches.len(),
            gather::<J>(J::entries(indexed),batches@.skip(i as int),terminal,overall,wire(rows@))==gather::<J>(J::entries(indexed),batches@,terminal,overall,Seq::empty()),
        decreases batches.len()-i,
    ))]
    while i < batches.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(batches@.skip(i as int)[0]==batches@[i as int]);
            assert(batches@.skip(i as int).drop_first()==batches@.skip(i+1));
        }
        let batch = batches[i];
        let job = J::get(indexed, batch);
        let complete = match job {
            Some(j) => j.completed(),
            None => false,
        };
        if resolved(complete, terminal) {
            let text = match job {
                Some(j) if complete => match conclusion(j.outcome()) {
                    Ok(s) => J::copy_status(s),
                    Err(e) => return Err(e),
                },
                _ => match conclusion(overall) {
                    Ok(s) => J::missing_status(s),
                    Err(e) => return Err(e),
                },
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(wire(rows@.push((batch,text)))==wire(rows@).push((batch,text@)));
            }
            rows.push((batch, text));
        }
        i += 1;
    }
    Ok(rows)
}

enum Reply<'a> {
    Invalid,
    Untrusted,
    FetchRun,
    FetchJobs,
    Incomplete(&'static str),
    BadJob(JobError<'a>),
    Results(Vec<(u64, String)>),
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn presents(out:Reply,rows:Option<Rows>)->bool {
    match out {
        Reply::Results(v)=>rows==Some(wire(v@)),
        Reply::Incomplete(e)=>rows is None && e@=="missing compiler conclusion"@,
        _=>false,
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match decision(id,matrix,batches,distinct,row,matched,exact,jobs is Some){
        Read::Invalid=>out is Invalid,
        Read::Pending=>presents(out,Some(Seq::empty())),
        Read::FetchRun=>out is FetchRun,
        Read::Untrusted=>out is Untrusted,
        Read::FetchJobs=>out is FetchJobs,
        Read::Serial(batch)=>presents(out,append_status(batch,overall,false,Seq::empty())),
        Read::Matrix=>jobs is Some && match scan::<J>(jobs.unwrap()@,id,Map::empty()){
            Err(e)=>match out {Reply::BadJob(x)=>x==e,_=>false},
            Ok(table)=>presents(out,gather::<J>(table,batches@,row.terminal,overall,Seq::empty())),
        }
    },
))]
fn answer<'a, J: Job>(
    id: u64,
    matrix: bool,
    batches: &[u64],
    distinct: usize,
    row: &Observed,
    matched: bool,
    exact: bool,
    jobs: Option<&'a [J]>,
    overall: Option<&str>,
) -> Reply<'a> {
    match classify(
        id,
        matrix,
        batches,
        distinct,
        row,
        matched,
        exact,
        jobs.is_some(),
    ) {
        Read::Invalid => Reply::Invalid,
        Read::Pending => {
            #[cfg(verus_keep_ghost)]
            proof! {assert(wire(Seq::empty())==Seq::empty());}
            Reply::Results(Vec::new())
        }
        Read::FetchRun => Reply::FetchRun,
        Read::Untrusted => Reply::Untrusted,
        Read::FetchJobs => Reply::FetchJobs,
        Read::Serial(batch) => match conclusion(overall) {
            Err(e) => Reply::Incomplete(e),
            Ok(s) => {
                let mut rows = Vec::new();
                rows.push((batch, J::copy_status(s)));
                #[cfg(verus_keep_ghost)]
                proof! {assert(wire(rows@)==Seq::empty().push((batch,s@)));}
                Reply::Results(rows)
            }
        },
        Read::Matrix => {
            let indexed = match index_jobs(jobs.unwrap(), id) {
                Ok(indexed) => indexed,
                Err(e) => return Reply::BadJob(e),
            };
            match outcomes(&indexed, batches, row.terminal, overall) {
                Ok(rows) => Reply::Results(rows),
                Err(e) => Reply::Incomplete(e),
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    impl Run for Value {
        // verus-boundary 1de4d8248fe83084de0e83da24da20efe5a5820f4c267d8d3ff407927d3b119c Read exact JSON equalities against dispatch and platform constants. A missing or non-unsigned id maps to zero for select to reject on a match.
        fn claims(&self, dispatch: &Dispatch) -> RunClaims {
            RunClaims {
                workflow: self["workflow_id"] == dispatch.workflow_id,
                title: self["display_title"] == dispatch.title,
                bot: self["actor"]["login"] == "github-actions[bot]",
                dispatched: self["event"] == "workflow_dispatch",
                branch: self["head_branch"] == crate::publication_policy::BRANCH,
                repo: self["repository"]["full_name"] == dispatch.repo,
                head: self["head_repository"]["full_name"] == dispatch.repo,
                id: self["id"].as_u64().unwrap_or(0),
            }
        }
    }
    impl Job for Value {
        // verus-boundary 1274068b5ec2eab36b8ee30803700739f6dbbc07fd18cbba2eaeaab3779a3194 Copy a borrowed string with the original UTF-8 bytes using str::to_owned.
        fn copy_status(s: &str) -> String {
            s.to_owned()
        }
        // verus-boundary 10b433e422271dde39fcc029bb501283ccc13012f0aecddf18c58021969493d2 Interpolate the matrix conclusion in the fixed diagnostic format.
        fn missing_status(s: &str) -> String {
            format!("missing completed job in {s} matrix")
        }
        // verus-boundary f27663f4f481b2c773ca4a1aa4b1e0ca06188a62a171269866eb5cb29f97b2bb Read the optional name as an exact JSON string.
        fn name(&self) -> Option<&str> {
            self["name"].as_str()
        }
        // verus-boundary 3845b2b33730ce441848e8e2f65f48a2ffeae4ecdd5780b7e2a65d61743db103 Read the unsigned run_id or zero, and distinguish absent run_attempt from the equality of a present value to integer one.
        fn metadata(&self) -> (u64, Option<bool>) {
            (
                self["run_id"].as_u64().unwrap_or(0),
                self.get("run_attempt").map(|x| x == 1),
            )
        }
        // verus-boundary 85d1856d0bad51380322ce8e660da16f2eb0ee61c60c5214387b37970ac7b156 Observe str::starts_with for the exact compiler batch prefix including its final space.
        fn is_batch(name: &str) -> bool {
            name.starts_with("compiler batch ")
        }
        // verus-boundary b984f1f913e677dad15f70d130eefa185ba97939a20ef33df0c76febf1ad6490 Construct the empty standard BTreeMap of borrowed job names and rows.
        fn empty<'a>() -> Index<'a, Self> {
            BTreeMap::new()
        }
        // verus-boundary 7c9f704134623e1855c3e9356a13c709e716de391b96a7f48be0ffcc46b7ea2b Expose the previous absence and updated binding returned by BTreeMap::insert for this exact name.
        fn put<'a>(&'a self, m: &mut Index<'a, Self>, key: &'a str) -> bool {
            m.insert(key, self).is_none()
        }
        // verus-boundary 754436b682bf6ab39afff6a6d508bcf1d5929e8c08ef483d3c3a7b6695e95e47 Use the original decimal label and BTreeMap::get by string content to borrow the corresponding job.
        fn get<'a>(m: &Index<'a, Self>, batch: u64) -> Option<&'a Self> {
            m.get(format!("compiler batch {batch}").as_str()).copied()
        }
        // verus-boundary 35c01889225f81444407e3af7c9aaefa5225d209ce37f55bafed5735c24fe807 Observe equality of the JSON status to completed.
        fn completed(&self) -> bool {
            self["status"] == "completed"
        }
        // verus-boundary 874a82ea292523e6a53a42a78d51222c93389ab521755e9428b23f3fb4f84df1 Read the optional conclusion as a JSON string without coercion.
        fn outcome(&self) -> Option<&str> {
            self["conclusion"].as_str()
        }
    }

    #[derive(Deserialize)]
    struct Poll {
        identifier: u64,
        matrix: bool,
        batches: Vec<u64>,
        row: Value,
        #[serde(default)]
        exact: bool,
        jobs: Option<Vec<Value>>,
    }

    // verus-boundary 47ea16e192518dadea0d08baac3f0d41afd883d4d210605470f41f0b132d5497 Read the JSON status fields and the standard BTreeSet cardinality, pass observations into answer and render its reply as the original JSON or diagnostic.
    fn results(dispatch: &Dispatch, poll: Poll) -> Result<Value> {
        let Poll {
            identifier,
            matrix,
            batches,
            row,
            exact,
            jobs,
        } = poll;
        let distinct = batches.iter().collect::<BTreeSet<_>>().len();
        let observed = Observed {
            empty: row.is_null(),
            terminal: row["status"] == "completed",
            active: row["status"] == "in_progress",
            attempt: row.get("run_attempt").map(|x| x == 1),
            id: row["id"].as_u64().unwrap_or(0),
        };
        match answer(
            identifier,
            matrix,
            &batches,
            distinct,
            &observed,
            dispatch.matched(&row).is_some(),
            exact,
            jobs.as_deref(),
            row.outcome(),
        ) {
            Reply::Invalid => Err("invalid compiler poll".into()),
            Reply::Untrusted => Err(format!("untrusted compiler workflow run {identifier}").into()),
            Reply::FetchRun => Ok(json!({"fetch":"run"})),
            Reply::FetchJobs => Ok(json!({"fetch":"jobs"})),
            Reply::Results(rows) => Ok(json!({"results":rows})),
            Reply::Incomplete(e) => Err(e.into()),
            Reply::BadJob(JobError::Unnamed) => Err("missing job name".into()),
            Reply::BadJob(JobError::Rejected(name)) => Err(format!(
                "ambiguous or untrusted job {name} in compiler run {identifier}"
            )
            .into()),
        }
    }

    // verus-boundary 7415b125d7fb2d133c348a1781f703ebcc41e7dd9cb5065b59eff83b7f9ad96c Read request JSON, compare the two OsStr selectors, and encode each decision of Dispatch::request or pass the decoded poll to results. Preserve the difference between an error value and a failed command.
    fn execute(path: &OsStr, command: &OsStr) -> Result<Value> {
        let mut request: Value = serde_json::from_slice(&fs::read(path)?)?;
        let dispatch: Dispatch = serde_json::from_value(request["dispatch"].take())?;
        match dispatch.request(
            command == "select-compiler-runs",
            command == "resolve-compiler-dispatch",
            request["rows"].as_array().map(Vec::as_slice),
            request["poll"].as_u64(),
        )? {
            Request::Outcomes => results(&dispatch, serde_json::from_value(request)?),
            Request::Selected(ids) => Ok(json!(ids)),
            Request::Resolved(r) => match r {
                Resolution::Wait(delay, poll) => Ok(json!({"delay":delay,"poll":poll})),
                Resolution::Found(id) => Ok(json!({"identifier":id})),
                Resolution::Multiple => {
                    Err(format!("multiple workflow runs match dispatch {}", dispatch.title).into())
                }
                Resolution::Exhausted => Ok(
                    json!({"error":format!("cannot identify the child run for {}",dispatch.title)}),
                ),
            },
        }
    }

    #[derive(Deserialize)]
    struct ArtifactRequest {
        identifier: u64,
        attempt: u64,
        batch: u64,
        artifacts: Vec<Value>,
    }

    // verus-boundary 63a1e8ae51faa3697fbbe21accdd0abfd957be123fec2ddf5d10d71b65a42f55 Supply the SHA-256 bytes and rawzip headers to checked_archive and container. Stream the selected mode through rawzip size and CRC checks and deserialize the result.
    fn read_archive(raw: &[u8], digest: &str) -> Result<Value> {
        use rawzip::{CompressionMethod, ZipArchive};
        use sha2::{Digest, Sha256};
        use std::io::Read;

        let observed = format!("sha256:{:x}", Sha256::digest(raw));
        checked_archive(
            observed.as_bytes(),
            digest.as_bytes(),
            || -> Result<Value> {
                let archive = ZipArchive::from_slice(raw)?;
                let mut entries = archive.entries();
                let entry = entries.next_entry()?.ok_or("empty child result archive")?;
                let member = archive.get_entry(entry.wayfinder())?;
                let local = member.local_header();
                let method = entry.compression_method();
                let format = container(
                    entry.file_path().as_bytes(),
                    local.file_path().as_bytes(),
                    entries.next_entry()?.is_none(),
                    entry.flags().is_encrypted(),
                    local.flags().is_encrypted(),
                    method == local.compression_method(),
                    method == CompressionMethod::STORE,
                    method == CompressionMethod::DEFLATE,
                )?;
                let reader: Box<dyn Read + '_> = match format {
                    Container::Stored => Box::new(member.data()),
                    Container::Deflated => {
                        Box::new(flate2::bufread::DeflateDecoder::new(member.data()))
                    }
                };
                // Parse to EOF so the reader checks both size and CRC before returning any JSON.
                Ok(serde_json::from_reader(member.verifying_reader(reader))?)
            },
        )
        .ok_or("child result archive digest differs")?
    }

    impl Artifact for Value {
        // verus-boundary 1d4bf9e5043b8bced625e469fe3c74a52917f8a817c7f605f69210c2055be491 Read the exact serde name of a listed artifact without coercion.
        fn matches_name(&self, name: &str) -> bool {
            self["name"] == name
        }
        // verus-boundary d5b249186655968d6c27d8c73569adee8348e52b2b5c51fc6990e81dd6608215 Extract an unsigned ID, exact JSON false for expiry and the optional run object. Malformed present IDs are represented by zero.
        fn metadata(&self) -> Metadata {
            Metadata {
                id: self["id"].as_u64().unwrap_or(0),
                live: self["expired"] == false,
                owner: self
                    .get("workflow_run")
                    .map(|run| run["id"].as_u64().unwrap_or(0)),
            }
        }
    }

    // verus-boundary 709f19c10e09dba8dc1cba718fb223c3593d57ba214b17fd8a65c933019f4c2e Decode the request, format the exact attempt and batch name and route the verified ticket to the original JSON response, file read or diagnostic.
    fn artifact(path: &OsStr, archive: Option<&OsStr>) -> Result<Value> {
        let request: ArtifactRequest = serde_json::from_slice(&fs::read(path)?)?;
        let name = format!("compiler-result-{}-{}", request.attempt, request.batch);
        match ticket(
            &request.artifacts,
            &name,
            request.identifier,
            archive.is_some(),
        ) {
            Ticket::Absent => Ok(Value::Null),
            Ticket::Missing => Err("missing child result artifact".into()),
            Ticket::Invalid => Err(format!(
                "child {} has no unique live result artifact",
                request.identifier
            )
            .into()),
            Ticket::Id(id) => Ok(json!(id)),
            Ticket::Download(i) => read_archive(
                &fs::read(archive.ok_or("missing child result artifact")?)?,
                request.artifacts[i]["digest"]
                    .as_str()
                    .ok_or("missing child result digest")?,
            ),
        }
    }

    // verus-boundary 97ea178e9ca231240f452edb40967c4547c67a79dae64fa7e27fde394bd3c72b Forward the optional ZIP path to artifact and return the exit code of write_result.
    pub fn artifact_command(path: &OsStr, archive: Option<&OsStr>) -> ExitCode {
        write_result(artifact(path, archive))
    }

    // verus-boundary 9db37d6787138ccb4628fbfe81de0d09c687be0d30eb9482ef963cd01223d9eb Forward the two OsStr inputs and route the command result to write_result.
    pub fn run(path: &OsStr, command: &OsStr) -> ExitCode {
        write_result(execute(path, command))
    }

    // verus-boundary 1f42d23ff40b5784034306a80f87ba06d056d308ebf4fc7548ea6bac59ebc992 Bind emit to the standard JSON stdout and diagnostic stderr printers, converting its exact byte to ExitCode.
    fn write_result(result: Result<Value>) -> ExitCode {
        ExitCode::from(emit(
            result,
            |value| println!("{value}"),
            |error| eprintln!("{error}"),
        ))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn matrix_checks_every_batch_name_before_using_any_conclusion() {
            let d = Dispatch {
                workflow_id: 1,
                title: "compile".into(),
                repo: "r".into(),
            };
            let mut row = json!({"id":32,"actor":{"login":"github-actions[bot]"},"event":"workflow_dispatch","workflow_id":1,
                "display_title":"compile","head_branch":crate::publication_policy::BRANCH,
                "repository":{"full_name":"r"},"head_repository":{"full_name":"r"},"status":"in_progress"});
            let check = |row: &Value, jobs: Value| {
                results(&d,serde_json::from_value(json!({"identifier":32,"matrix":true,"batches":[7,2,99],"row":row,"jobs":jobs})).unwrap())
                .map_err(|e|e.to_string())
            };
            let mut seven = json!({"name":"compiler batch 7","run_id":32,"status":"completed"});
            let two = json!({"name":"compiler batch 2","run_id":32,"run_attempt":1,"status":"completed","conclusion":"success"});
            let bad = json!({"name":"compiler batch 1","run_id":32,"run_attempt":null});
            assert_eq!(
                check(&row, json!([seven, {}, bad])),
                Err("missing job name".into())
            );
            assert_eq!(
                check(&row, json!([seven, bad, {}])),
                Err("ambiguous or untrusted job compiler batch 1 in compiler run 32".into())
            );
            assert_eq!(
                check(&row, json!([two, seven, two])),
                Err("ambiguous or untrusted job compiler batch 2 in compiler run 32".into())
            );
            assert_eq!(
                check(&row, json!([two, seven])),
                Err("missing compiler conclusion".into())
            );
            seven["conclusion"] = json!("cancelled");
            let other = json!({"name":"compiler batch","run_id":0});
            let queued = json!({"name":"compiler batch 99","run_id":32,"status":"queued","conclusion":"success"});
            let jobs = json!([two, queued, other, seven]);
            assert_eq!(
                check(&row, jobs.clone()),
                Ok(json!({"results":[[7,"cancelled"],[2,"success"]]}))
            );
            row["status"] = json!("completed");
            assert_eq!(
                check(&row, jobs.clone()),
                Err("missing compiler conclusion".into())
            );
            row["conclusion"] = json!("failure");
            assert_eq!(
                check(&row, jobs),
                Ok(
                    json!({"results":[[7,"cancelled"],[2,"success"],[99,"missing completed job in failure matrix"]]})
                )
            );
        }

        #[test]
        fn all_256_jobs_can_finish_out_of_listing_order() {
            let jobs:Vec<_>=(1..=256u64).rev().map(|b|json!({"name":format!("compiler batch {b}"),"run_id":8,"status":"completed","conclusion":b.to_string()})).collect();
            let indexed = index_jobs(&jobs, 8).unwrap();
            let batches: Vec<_> = (1..=256u64).collect();
            let expected: Vec<_> = batches.iter().map(|b| (*b, b.to_string())).collect();
            assert_eq!(outcomes(&indexed, &batches, true, None).unwrap(), expected);
        }

        #[test]
        fn batch_limits_and_input_errors_precede_run_lookup() {
            let mut data = json!({"identifier":8,"matrix":true,"batches":[1],"row":null});
            let dispatch = Dispatch {
                workflow_id: 7,
                title: "t".into(),
                repo: "r".into(),
            };
            let test = |v: &Value| {
                results(&dispatch, serde_json::from_value(v.clone()).unwrap())
                    .map_err(|e| e.to_string())
            };
            for batches in [vec![], vec![1, 1], vec![0], vec![1, 0], (1..=257).collect()] {
                data["batches"] = json!(batches);
                assert_eq!(test(&data), Err("invalid compiler poll".into()));
            }
            data["batches"] = json!((1..=256).collect::<Vec<u64>>());
            assert_eq!(test(&data), Ok(json!({"fetch":"run"})));
            data["matrix"] = json!(false);
            assert_eq!(test(&data), Err("invalid compiler poll".into()));
            data["batches"] = json!([u64::MAX]);
            data["identifier"] = json!(0);
            assert_eq!(test(&data), Err("invalid compiler poll".into()));
            data["identifier"] = json!(8);
            assert_eq!(test(&data), Ok(json!({"fetch":"run"})));
            data["row"] = json!({"id":3,"status":"queued"});
            assert_eq!(test(&data), Ok(json!({"results":[]})));
            data["matrix"] = json!(true);
            assert_eq!(test(&data), Ok(json!({"fetch":"run"})));
            data["exact"] = json!(true);
            assert_eq!(test(&data), Err("untrusted compiler workflow run 8".into()));
            data["row"]["id"] = json!(8);
            assert_eq!(test(&data), Ok(json!({"results":[]})));
            for bad in [Value::Null, json!(false), json!(0), json!(2), json!("1")] {
                data["row"]["run_attempt"] = bad;
                assert_eq!(test(&data), Err("untrusted compiler workflow run 8".into()));
            }
            data["row"]["run_attempt"] = json!(1);
            data["row"]["status"] = json!("completed");
            assert_eq!(test(&data), Err("untrusted compiler workflow run 8".into()));
        }

        #[test]
        fn emit_sends_only_the_selected_stream_with_the_original_exit_code() {
            let mut successes = Vec::new();
            let mut errors = Vec::new();
            for (result, code) in [(Ok(4), 0), (Err("failed"), 1)] {
                assert_eq!(
                    emit(result, |v| successes.push(v), |e| errors.push(e)),
                    code
                );
            }
            assert_eq!(successes, [4]);
            assert_eq!(errors, ["failed"]);
        }

        #[test]
        fn selection_rejects_missing_matched_ids_and_keeps_order_and_multiplicity() {
            let d = Dispatch {
                workflow_id: 7,
                repo: "example/repo".into(),
                title: "job 8".into(),
            };
            let row = json!({"workflow_id":7,"display_title":"job 8","actor":{"login":"github-actions[bot]"},"event":"workflow_dispatch","head_branch":crate::publication_policy::BRANCH,"repository":{"full_name":d.repo},"head_repository":{"full_name":d.repo},"id":13});
            let mut invalid = row.clone();
            invalid["id"] = Value::Null;
            assert_eq!(d.select(&[row.clone(), invalid.clone()]), None);
            let mut other = row.clone();
            other["id"] = json!(2);
            for key in [
                "workflow_id",
                "display_title",
                "actor",
                "event",
                "head_branch",
                "repository",
                "head_repository",
            ] {
                let mut bad = invalid.clone();
                bad[key] = Value::Null;
                assert_eq!(
                    d.select(&[row.clone(), bad, other.clone(), row.clone()]),
                    Some(vec![13, 2, 13])
                );
            }
            assert_eq!(resolve(1, 2, &[13, 13]), Ok(Resolution::Multiple));
            assert_eq!(
                resolve(0, 1, &[]),
                Err("unexpected initial compiler listing")
            );
            assert_eq!(resolve(0, 0, &[1]), Err("invalid compiler run observation"));
            assert_eq!(resolve(6, 0, &[]), Err("invalid compiler run observation"));
            for (n, delay) in [1, 4, 10, 20, 40].into_iter().enumerate() {
                assert_eq!(
                    resolve(n as u64, 0, &[]),
                    Ok(Resolution::Wait(delay, n as u64 + 1))
                );
            }
            assert_eq!(resolve(5, 0, &[]), Ok(Resolution::Exhausted));
            assert_eq!(resolve(5, 1, &[13]), Ok(Resolution::Found(13)));
        }

        #[test]
        fn resolve_reports_the_first_bad_field_before_reading_the_poll_number() {
            let dir = std::env::temp_dir().join(format!("job-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&dir).unwrap();
            let path = dir.join("request");
            let attempt = |request: &Value, command: &str| {
                fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
                execute(path.as_os_str(), OsStr::new(command)).map_err(|e| e.to_string())
            };
            let resolve = "resolve-compiler-dispatch";
            let mut req = json!({"dispatch":{"workflow_id":0,"title":"t","repo":"r"}});
            assert_eq!(
                attempt(&req, resolve),
                Err("invalid compiler dispatch".into())
            );
            req["dispatch"]["workflow_id"] = json!(7);
            assert_eq!(attempt(&req, resolve), Err("missing compiler runs".into()));
            req["rows"] = json!([{"workflow_id":7,"display_title":"t","actor":{"login":"github-actions[bot]"},"event":"workflow_dispatch","head_branch":crate::publication_policy::BRANCH,"repository":{"full_name":"r"},"head_repository":{"full_name":"r"}}]);
            assert_eq!(
                attempt(&req, resolve),
                Err("missing compiler run id".into())
            );
            req["rows"][0]["id"] = json!(6);
            assert_eq!(
                attempt(&req, resolve),
                Err("missing compiler poll number".into())
            );
            assert_eq!(attempt(&req, "select-compiler-runs"), Ok(json!([6])));
            req["poll"] = json!(0);
            assert_eq!(
                attempt(&req, resolve),
                Err("unexpected initial compiler listing".into())
            );
            req["poll"] = json!(1);
            assert_eq!(attempt(&req, resolve), Ok(json!({"identifier":6})));
            req["rows"] = json!([req["rows"][0], req["rows"][0]]);
            assert_eq!(
                attempt(&req, resolve),
                Err("multiple workflow runs match dispatch t".into())
            );
            req["rows"] = json!([]);
            req["poll"] = json!(5);
            assert_eq!(
                attempt(&req, resolve),
                Ok(json!({"error":"cannot identify the child run for t"}))
            );
            fs::remove_dir_all(dir).unwrap();
        }

        #[test]
        fn archive_rejects_a_wrong_digest_before_decoding_and_checks_both_headers() {
            let skipped = checked_archive(b"different", b"digest", || -> u64 {
                panic!("decoded untrusted bytes")
            });
            assert_eq!(skipped, None);
            assert_eq!(
                checked_archive(b"equal", b"equal", || Err::<(), _>("crc")),
                Some(Err("crc"))
            );
            for (stored, deflated, expected) in [
                (true, false, Ok(Container::Stored)),
                (false, true, Ok(Container::Deflated)),
                (false, false, Err("unsupported child result compression")),
            ] {
                let name = b"result.json";
                assert_eq!(
                    container(name, name, true, false, false, true, stored, deflated),
                    expected
                );
                for flag in 0..6 {
                    let bad = b"other.json".as_slice();
                    assert_eq!(
                        container(
                            if flag == 4 { bad } else { name },
                            if flag == 5 { bad } else { name },
                            flag != 0,
                            flag == 1,
                            flag == 2,
                            flag != 3,
                            stored,
                            deflated
                        ),
                        Err("unexpected child result archive contents")
                    );
                }
            }
        }

        #[test]
        fn artifact_owner_fallback_requires_actual_absence_and_unique_metadata() {
            let dir = std::env::temp_dir().join(format!("job-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&dir).unwrap();
            let path = dir.join("request");
            let missing = dir.join("missing.zip");
            let check = |rows: Value, archive: bool| {
                fs::write(
                    &path,
                    serde_json::to_vec(
                        &json!({"attempt":2,"batch":22,"identifier":31,"artifacts":rows}),
                    )
                    .unwrap(),
                )
                .unwrap();
                artifact(path.as_os_str(), archive.then_some(missing.as_os_str()))
            };
            let row = json!({"id":43,"name":"compiler-result-2-22","expired":false});
            let other = json!({"name":"compiler-result-1-22","expired":false});
            let invalid = "child 31 has no unique live result artifact";
            assert_eq!(check(json!([other]), false).unwrap(), Value::Null);
            assert_eq!(
                check(json!([other]), true).unwrap_err().to_string(),
                "missing child result artifact"
            );
            assert_eq!(check(json!([other, row, other]), false).unwrap(), json!(43));
            assert_eq!(
                check(json!([row, other, row]), false)
                    .unwrap_err()
                    .to_string(),
                invalid
            );
            for (k, v) in [
                ("workflow_run", Value::Null),
                ("workflow_run", json!({})),
                ("workflow_run", json!({"id":"31"})),
                ("workflow_run", json!({"id":30})),
                ("id", json!(false)),
                ("expired", Value::Null),
                ("expired", json!(0)),
            ] {
                let mut wrong = row.clone();
                wrong[k] = v;
                assert_eq!(
                    check(json!([wrong]), false).unwrap_err().to_string(),
                    invalid
                );
                assert_eq!(
                    check(json!([wrong, row]), true).unwrap_err().to_string(),
                    invalid
                );
            }
            let e = check(json!([row]), true).unwrap_err();
            assert_eq!(
                e.downcast_ref::<std::io::Error>().unwrap().kind(),
                std::io::ErrorKind::NotFound
            );
            fs::write(&missing, b"broken").unwrap();
            assert_eq!(
                check(json!([row]), true).unwrap_err().to_string(),
                "missing child result digest"
            );
            let mut wrong = row.clone();
            wrong["digest"] = json!("wrong");
            assert_eq!(
                check(json!([wrong]), true).unwrap_err().to_string(),
                "child result archive digest differs"
            );
            fs::remove_dir_all(dir).unwrap();
        }
    }
}
