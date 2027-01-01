//! Read GitHub observations and the protected first-parent range for a compiler pin.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

enum Reply {
    Body,
    Missing,
    CheckLimit,
    Refused,
}

// gh can print headers before a read fails. Only its final not-found
// diagnostic with exit code 1 establishes the absence of an optional Release.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (out is Body) == (exit == 0 && (status == 0 || 200 <= status < 300)),
    (out is Missing) == (optional && exit == 1 && status == 404
        && message.len() >= 10
        && message@.subrange(message.len() - 10, message.len() as int) == "(HTTP 404)".spec_bytes()),
    (out is CheckLimit) == (exit == 1 && attempt < 3 && (status == 403 || status == 429)),
    (out is Refused) == (!(out is Body) && !(out is Missing) && !(out is CheckLimit)),
))]
fn reply(exit: i32, status: u16, optional: bool, attempt: u8, message: &[u8]) -> Reply {
    if exit == 0 && (status == 0 || (status >= 200 && status < 300)) {
        Reply::Body
    } else if optional
        && exit == 1
        && status == 404
        && message.len() >= 10
        && equal_bytes(
            &message[message.len() - 10..message.len()],
            "(HTTP 404)".as_bytes(),
        )
    {
        Reply::Missing
    } else if exit == 1 && attempt < 3 && (status == 403 || status == 429) {
        Reply::CheckLimit
    } else {
        Reply::Refused
    }
}

// Without Retry-After, a quota reset can extend the normal backoff, never shorten it.
#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    (wait is Some) == (delay <= remaining && (explicit || fallback <= remaining)),
    wait is Some ==> wait->Some_0 == if explicit || delay >= fallback { delay } else { fallback },
))]
fn pin_wait(explicit: bool, delay: u64, fallback: u64, remaining: u64) -> Option<u64> {
    let seconds = if explicit || delay >= fallback {
        delay
    } else {
        fallback
    };
    if seconds <= remaining {
        Some(seconds)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(more => ensures
    more == (exists|j: int| 0 <= j && j + 10 <= link.len()
        && #[trigger] link@.subrange(j, j + 10) == "rel=\"next\"".spec_bytes()),
))]
fn has_next(link: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= link.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] link@.subrange(j, j + 10) != "rel=\"next\"".spec_bytes(),
        decreases link.len() - i,
    ))]
    while link.len() - i >= 10 {
        if equal_bytes(&link[i..i + 10], "rel=\"next\"".as_bytes()) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(link@.subrange(i as int, i as int + 10) == "rel=\"next\"".spec_bytes()); }
            return true;
        }
        i += 1;
    }
    false
}

// Compiler case of history_plan at 1dd1368b. This reader always obtains its
// own comparison. It has no Report caller supplying a comparison document.
enum History<'a> {
    Empty,
    Full,
    Compare(&'a str),
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
    (plan is Empty) == (marker is Some && marker->Some_0.spec_bytes() == tip.spec_bytes()),
    (plan is Full) == (marker is None),
    (plan is Compare) == (marker is Some && marker->Some_0.spec_bytes() != tip.spec_bytes()),
    plan is Compare ==> marker is Some && plan == History::Compare(marker->Some_0),
))]
fn history_plan<'a>(tip: &str, marker: Option<&'a str>) -> History<'a> {
    if let Some(stop) = marker {
        if !equal_bytes(tip.as_bytes(), stop.as_bytes()) {
            return History::Compare(stop);
        }
        History::Empty
    } else {
        History::Full
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(depth => ensures
    (depth is Some) == (base@ == marker@ && 0 < ahead < u64::MAX),
    depth is Some ==> depth->Some_0 == ahead + 1,
))]
fn fetch_depth(base: &[u8], marker: &[u8], ahead: u64) -> Option<u64> {
    if equal_bytes(base, marker) && ahead > 0 && ahead < u64::MAX {
        Some(ahead + 1)
    } else {
        None
    }
}

// Compare proves ancestry in the DAG. The marker must also occur in rev-list --first-parent.
#[cfg_attr(verus_keep_ghost, verus_spec(range => ensures
    (range is Some) == (commits.len() > 0 && commits@[0]@ == tip@
        && (marker is None || exists|j:int| 0 <= j < commits.len() &&
            (#[trigger] commits@[j])@ == marker->Some_0@)),
    range is Some ==> range->Some_0@ == commits@.subrange(0, range->Some_0.len() as int),
    range is Some && marker is None ==> range->Some_0@ == commits@,
    range is Some && marker is Some ==> range->Some_0.len() < commits.len()
        && commits@[range->Some_0.len() as int]@ == marker->Some_0@
        && forall|j: int| 0 <= j < range->Some_0.len() ==> (#[trigger] commits@[j])@ != marker->Some_0@,
))]
fn history_prefix<'a>(
    commits: &'a [&'a [u8]],
    tip: &[u8],
    marker: Option<&[u8]>,
) -> Option<&'a [&'a [u8]]> {
    if commits.is_empty() || !equal_bytes(commits[0], tip) {
        return None;
    }
    let Some(stop) = marker else {
        return Some(commits);
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= commits.len(), marker == Some(stop),
            commits.len() > 0, commits@[0]@ == tip@,
            forall|j:int| 0 <= j < i ==> (#[trigger] commits@[j])@ != stop@,
        decreases commits.len() - i,
    ))]
    while i < commits.len() {
        if equal_bytes(commits[i], stop) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(commits@[i as int]@ == stop@); }
            return Some(&commits[0..i]);
        }
        i += 1;
    }
    None
}

// Only the next relation comes from the Link header. Every request uses the
// original endpoint, with no suffix on the first page.
type Suffix = Option<(char, usize)>;
type PageResult<T, E> = Result<Option<(T, bool)>, E>;

#[cfg(verus_keep_ghost)]
verus! {
trait PageReader {
    type Body;
    type Error;
    spec fn reads(&self) -> Seq<(Suffix, PageResult<Self::Body, Self::Error>)>;
    fn read(&mut self, suffix: Suffix) -> (r: PageResult<Self::Body, Self::Error>)
        ensures final(self).reads() == old(self).reads().push((suffix, r));
}

spec fn request(query: bool, i: int) -> Suffix {
    if i == 0 { None } else { Some((if query { '&' } else { '?' }, (i + 1) as usize)) }
}

spec fn continued<T, E>(reads: Seq<(Suffix, PageResult<T, E>)>, query: bool, n: int) -> bool {
    0 <= n <= reads.len() && forall|i: int| 0 <= i < n ==> {
        let row = #[trigger] reads[i];
        row.0 == request(query, i) && row.1 is Ok && row.1->Ok_0 is Some
            && row.1->Ok_0->Some_0.1
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait PageReader {
    type Body;
    type Error;
    fn read(&mut self, suffix: Suffix) -> PageResult<Self::Body, Self::Error>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires old(reader).reads().len() == 0,
        forall|s: &'static str| #[trigger] error.requires((s,)),
    ensures ({
        let reads = final(reader).reads();
        let last = reads.len() - 1;
        0 < reads.len() <= usize::MAX && continued(reads, query, last)
            && reads[last].0 == request(query, last)
            && match reads[last].1 {
                Err(e) => out == Err(e),
                Ok(None) => out is Err && error.ensures(("missing GitHub page",), out->Err_0),
                Ok(Some((_, true))) => reads.len() == usize::MAX && out is Err
                    && error.ensures(("GitHub page number overflow",), out->Err_0),
                Ok(Some((_, false))) => out is Ok && out->Ok_0.len() == reads.len()
                    && forall|i: int| 0 <= i < reads.len() ==>
                        (#[trigger] out->Ok_0@[i]) == reads[i].1->Ok_0->Some_0.0,
            }
    }),
))]
fn collect_pages<R: PageReader>(
    reader: &mut R,
    query: bool,
    error: impl Fn(&'static str) -> R::Error,
) -> Result<Vec<R::Body>, R::Error> {
    let mut pages = Vec::new();
    let mut suffix = None;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            pages.len() < usize::MAX, reader.reads().len() == pages.len(),
            suffix == request(query, pages.len() as int),
            continued(reader.reads(), query, pages.len() as int),
            forall|i: int| 0 <= i < pages.len() ==>
                (#[trigger] pages@[i]) == reader.reads()[i].1->Ok_0->Some_0.0,
            forall|s: &'static str| #[trigger] error.requires((s,)),
        decreases usize::MAX - pages.len(),
    ))]
    loop {
        let reply = reader.read(suffix);
        #[cfg(verus_keep_ghost)]
        proof! { assert(continued(reader.reads(), query, pages.len() as int)); }
        let Some((body, more)) = reply? else {
            return Err(error("missing GitHub page"));
        };
        pages.push(body);
        if !more {
            return Ok(pages);
        }
        let Some(next) = pages.len().checked_add(1) else {
            return Err(error("GitHub page number overflow"));
        };
        suffix = Some((if query { '&' } else { '?' }, next));
    }
}

pub(crate) struct Github {
    repository: String,
    #[cfg(not(verus_keep_ghost))]
    server_url: String,
    #[cfg(not(verus_keep_ghost))]
    temp: std::path::PathBuf,
    #[cfg(not(verus_keep_ghost))]
    run: Box<runtime::Runner>,
    #[cfg(not(verus_keep_ghost))]
    sleep: fn(std::time::Duration),
}
impl Github {
    #[cfg(verus_keep_ghost)]
    verus! {pub(crate) closed spec fn slug(&self)->Seq<char>{self.repository@}}
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==self.slug()))]
    pub(crate) fn repository(&self) -> &str {
        self.repository.as_str()
    }
}
type Headers = std::collections::BTreeMap<String, String>;
const REMAINING: &str = "x-ratelimit-remaining";
const RESET: &str = "x-ratelimit-reset";
const FILTER: &str = ".resources.core | select(.remaining == 0) | .reset";
#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
type Fields=Map<Text,Text>;
trait Quota:Sized{
    type Error;
    spec fn command(self,p:Text,args:Seq<Text>,seconds:u64)->(Self,Result<(bool,Vec<u8>),Self::Error>);
    spec fn fields(h:&Headers)->Fields;
    spec fn seconds(out:Seq<u8>)->Option<u64>;
    spec fn decimal(n:u64)->Text;
    fn rate(&mut self,p:&str,args:&[&str],seconds:u64)->(r:Result<(bool,Vec<u8>),Self::Error>)
        ensures (*final(self),r)==old(self).command(p@,args.deep_view(),seconds);
    fn number(out:&[u8])->(r:Option<u64>) ensures r==Self::seconds(out@);
    fn set(h:&mut Headers,k:&str,n:u64)
        ensures Self::fields(final(h))==Self::fields(old(h)).insert(k@,Self::decimal(n));
}
spec fn query_args()->Seq<Text>{seq!["api"@,"rate_limit"@,"--jq"@,FILTER@]}
spec fn observed_quota<Q:Quota>(s:Q,h:Fields)->(Q,Fields,Result<(),Q::Error>){
    let (s,r)=s.command("gh"@,query_args(),30);
    match r{
        Err(e)=>(s,h,Err(e)),Ok((ok,out))=>{
            let next=match Q::seconds(out@){
                Some(n) if ok=>h.insert(REMAINING@,Q::decimal(0)).insert(RESET@,Q::decimal(n)),
                _=>h,
            };
            (s,next,Ok(()))
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Quota {
    type Error;
    fn rate(
        &mut self,
        p: &str,
        args: &[&str],
        seconds: u64,
    ) -> Result<(bool, Vec<u8>), Self::Error>;
    fn number(out: &[u8]) -> Option<u64>;
    fn set(h: &mut Headers, k: &str, n: u64);
}
// gh run download does not expose rate limit headers.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(q),Q::fields(final(h)),out)==observed_quota(*old(q),Q::fields(old(h))),
))]
fn quota<Q: Quota>(q: &mut Q, h: &mut Headers) -> Result<(), Q::Error> {
    let args: &[&str] = &["api", "rate_limit", "--jq", FILTER];
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(args.deep_view(),query_args());}
    let (ok, stdout) = q.rate("gh", args, 30)?;
    if ok {
        if let Some(n) = Q::number(&stdout) {
            Q::set(h, REMAINING, 0);
            Q::set(h, RESET, n);
        }
    }
    Ok(())
}

const NEED_EMPTY: &str = "source pin download requires an empty directory";
struct Wire {
    code: i32,
    success: bool,
    message: String,
    stdout: Vec<u8>,
}
enum Observation<R> {
    Finished(Option<R>),
    Limited(R, String),
}
#[cfg(verus_keep_ghost)]
verus! {
trait Http:Quota {
type Command;
type Response;
type Deadline;
type Dir:?Sized;
fn deadline(&mut self,seconds:u64)->(r:Self::Deadline) ensures (*final(self),r)==old(self).started(seconds);
fn directory(&mut self,p:&Self::Dir)->(r:Result<bool,Self::Error>) ensures (*final(self),r)==old(self).directory_at(p);
fn nonempty(&mut self,p:&Self::Dir)->(r:Result<bool,Self::Error>) ensures (*final(self),r)==old(self).item_at(p);
fn invoke(&mut self,c:&mut Self::Command,seconds:u64)->(r:Result<Wire,Self::Error>) ensures (*final(self),*final(c),r)==old(self).ran(*old(c),seconds);
fn parse(out:Vec<u8>,msg:&str,json:bool,success:bool)->(r:Result<Self::Response,Self::Error>) ensures r==Self::decoded(out@,msg@,json,success);
fn status(v:&Self::Response)->(r:u16) ensures r==Self::http(*v);
fn suffix(m:&str)->(r:&str) ensures r@==Self::trim_end(m@);
fn terminal(m:&str,status:u16)->(r:bool) ensures r==Self::ends(m@,status);
fn typed(m:&str,status:u16)->(r:Self::Error) ensures r==Self::http_error(m@,status);
fn plain(m:&str,status:u16)->(r:Self::Error) ensures r==Self::failure(m@,status);
fn problem(msg:&'static str)->(r:Self::Error) ensures r==Self::error(msg@);
spec fn started(self,n:u64)->(Self,Self::Deadline);
spec fn directory_at(self,p:&Self::Dir)->(Self,Result<bool,Self::Error>);
spec fn item_at(self,p:&Self::Dir)->(Self,Result<bool,Self::Error>);
spec fn ran(self,c:Self::Command,n:u64)->(Self,Self::Command,Result<Wire,Self::Error>);
spec fn decoded(b:Seq<u8>,msg:Text,json:bool,ok:bool)->Result<Self::Response,Self::Error>;
spec fn http(v:Self::Response)->u16;
spec fn trim_end(t:Text)->Text;
spec fn ends(t:Text,status:u16)->bool;
spec fn http_error(t:Text,status:u16)->Self::Error;
spec fn failure(t:Text,status:u16)->Self::Error;
spec fn error(t:Text)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Http: Quota {
    type Command;
    type Response;
    type Deadline;
    type Dir: ?Sized;
    fn deadline(&mut self, seconds: u64) -> Self::Deadline;
    fn directory(&mut self, p: &Self::Dir) -> Result<bool, Self::Error>;
    fn nonempty(&mut self, p: &Self::Dir) -> Result<bool, Self::Error>;
    fn invoke(&mut self, c: &mut Self::Command, seconds: u64) -> Result<Wire, Self::Error>;
    fn parse(
        out: Vec<u8>,
        msg: &str,
        json: bool,
        success: bool,
    ) -> Result<Self::Response, Self::Error>;
    fn status(v: &Self::Response) -> u16;
    fn suffix(m: &str) -> &str;
    fn terminal(m: &str, status: u16) -> bool;
    fn typed(m: &str, status: u16) -> Self::Error;
    fn plain(m: &str, status: u16) -> Self::Error;
    fn problem(msg: &'static str) -> Self::Error;
}

#[cfg(verus_keep_ghost)]
verus! {
type Outcome<S>=Result<Observation<<S as Http>::Response>,<S as Quota>::Error>;
spec fn ready<S:Http>(s:S,dir:Option<&S::Dir>)->(S,Result<(),S::Error>){
    match dir{
        None=>(s,Ok(())),Some(p)=>{
            let (s,r)=s.directory_at(p);
            match r{
                Err(e)=>(s,Err(e)),Ok(false)=>(s,Err(S::error(NEED_EMPTY@))),Ok(true)=>{
                    let (s,r)=s.item_at(p);
                    match r{Err(e)=>(s,Err(e)),Ok(true)=>(s,Err(S::error(NEED_EMPTY@))),Ok(false)=>(s,Ok(()))}
                }
            }
        }
    }
}
spec fn classified<S:Http>(w:Wire,json:bool,optional:bool,attempt:u8)->Outcome<S>{
    match S::decoded(w.stdout@,w.message@,json,w.success){
        Err(e)=>Err(e),
        Ok(v)=>{
            let t=S::http(v);
            let end=S::trim_end(w.message@);
            let b=vstd::utf8::encode_utf8(end);
            if w.code==0 && (t==0 || 200<=t<300){Ok(Observation::Finished(Some(v)))}
            else if optional && w.code==1 && t==404 && b.len()>=10 && b.subrange(b.len()-10,b.len() as int)=="(HTTP 404)".spec_bytes(){
                Ok(Observation::Finished(None))
            }else if w.code==1 && attempt<3 && (t==403 || t==429){Ok(Observation::Limited(v,w.message))}
            else if json && w.code==1 && t>=400 && S::ends(end,t){Err(S::http_error(w.message@,t))}
            else{Err(S::failure(w.message@,t))}
        }
    }
}
spec fn tried<S:Http>(s:S,c:S::Command,dir:Option<&S::Dir>,json:bool,optional:bool,attempt:u8)->(S,S::Command,Outcome<S>){
    let (s,r)=ready(s,dir);
    match r{Err(e)=>(s,c,Err(e)),Ok(())=>{
        let (s,c,r)=s.ran(c,120);
        match r{Err(e)=>(s,c,Err(e)),Ok(w)=>(s,c,classified::<S>(w,json,optional,attempt))}
    }}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==classified::<S>(w,json,optional,attempt)))]
fn classify<S: Http>(
    w: Wire,
    json: bool,
    optional: bool,
    attempt: u8,
) -> Result<Observation<S::Response>, S::Error> {
    let msg = w.message.as_str();
    let response = S::parse(w.stdout, msg, json, w.success)?;
    let status = S::status(&response);
    let end = S::suffix(msg);
    match reply(w.code, status, optional, attempt, end.as_bytes()) {
        Reply::Body => Ok(Observation::Finished(Some(response))),
        Reply::Missing => Ok(Observation::Finished(None)),
        Reply::CheckLimit => Ok(Observation::Limited(response, w.message)),
        Reply::Refused => {
            if json && w.code == 1 && status >= 400 && S::terminal(end, status) {
                return Err(S::typed(msg, status));
            }
            Err(S::plain(msg, status))
        }
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),*final(c),out)==tried(*old(s),*old(c),dir,json,optional,attempt),
))]
fn read_once<S: Http>(
    s: &mut S,
    c: &mut S::Command,
    dir: Option<&S::Dir>,
    json: bool,
    optional: bool,
    attempt: u8,
) -> Result<Observation<S::Response>, S::Error> {
    if let Some(path) = dir {
        if !s.directory(path)? || s.nonempty(path)? {
            return Err(S::problem(NEED_EMPTY));
        }
    }
    classify::<S>(s.invoke(c, 120)?, json, optional, attempt)
}

const AFTER: &str = "retry-after";
const EXHAUSTED: &str = "GitHub read attempts exhausted";
#[cfg(verus_keep_ghost)]
verus! {
trait Retry:Http {
fn headers(v:&mut Self::Response)->(r:&mut Headers) ensures Self::fields(r)==Self::head(*old(v)),Self::head(*final(v))==Self::fields(final(r));
fn exceeded(msg:&str)->(r:bool) ensures r==Self::limited(msg@);
fn suggest(&mut self,status:u16,h:&Headers,msg:&str,i:u8)->(r:Result<Option<u64>,Self::Error>) ensures (*final(self),r)==old(self).delay(status,Self::fields(h),msg@,i);
fn explicit(h:&Headers)->(r:bool) ensures r==Self::fields(h).contains_key(AFTER@);
fn left(&mut self,deadline:&Self::Deadline)->(r:u64) ensures (*final(self),r)==old(self).remaining(*deadline);
fn sleep(&mut self,n:u64) ensures *final(self)==old(self).waited(n);
fn refused(status:u16,msg:&str)->(r:Self::Error) ensures r==Self::refusal(status,msg@);
fn budget(msg:&str)->(r:Self::Error) ensures r==Self::over(msg@);
spec fn head(v:Self::Response)->Fields;
spec fn limited(t:Text)->bool;
spec fn delay(self,t:u16,h:Fields,msg:Text,n:u8)->(Self,Result<Option<u64>,Self::Error>);
spec fn remaining(self,d:Self::Deadline)->(Self,u64);
spec fn waited(self,n:u64)->Self;
spec fn refusal(t:u16,msg:Text)->Self::Error;
spec fn over(msg:Text)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Retry: Http {
    fn headers(v: &mut Self::Response) -> &mut Headers;
    fn exceeded(msg: &str) -> bool;
    fn suggest(
        &mut self,
        status: u16,
        h: &Headers,
        msg: &str,
        i: u8,
    ) -> Result<Option<u64>, Self::Error>;
    fn explicit(h: &Headers) -> bool;
    fn left(&mut self, deadline: &Self::Deadline) -> u64;
    fn sleep(&mut self, n: u64);
    fn refused(status: u16, msg: &str) -> Self::Error;
    fn budget(msg: &str) -> Self::Error;
}

#[cfg(verus_keep_ghost)]
verus! {
type ReadEnd<S>=Result<Option<<S as Http>::Response>,<S as Quota>::Error>;
type Done<S>=(S,<S as Http>::Command,ReadEnd<S>);
spec fn pause<S:Retry>(s:S,download:bool,status:u16,h:Fields,msg:Text,i:u8,d:S::Deadline)->(S,Result<(),S::Error>){
    let (s,h,r)=if download && S::limited(msg){observed_quota(s,h)}else{(s,h,Ok(()))};
    match r{Err(e)=>(s,Err(e)),Ok(())=>{
        let (s,r)=s.delay(status,h,msg,i);
        match r{Err(e)=>(s,Err(e)),Ok(None)=>(s,Err(S::refusal(status,msg))),Ok(Some(n))=>{
            let (s,left)=s.remaining(d);
            let minimum=if i==0{60u64}else if i==1{120u64}else if i==2{240u64}else{480u64};
            let wait=if h.contains_key(AFTER@) || n>=minimum{n}else{minimum};
            if wait>left{(s,Err(S::over(msg)))}else{(s.waited(wait),Ok(()))}
        }}
    }}
}
spec fn attempts<S:Retry>(s:S,c:S::Command,dir:Option<&S::Dir>,json:bool,optional:bool,i:u8,d:S::Deadline)->Done<S>
    decreases 4-i
{
    if i>=4{(s,c,Err(S::error(EXHAUSTED@)))}else{
        let (s,c,r)=tried(s,c,dir,json,optional,i);
        match r{
            Err(e)=>(s,c,Err(e)),Ok(Observation::Finished(v))=>(s,c,Ok(v)),Ok(Observation::Limited(v,m))=>{
                let (s,r)=pause(s,dir.is_some(),S::http(v),S::head(v),m@,i,d);
                match r{Err(e)=>(s,c,Err(e)),Ok(())=>attempts(s,c,dir,json,optional,(i+1) as u8,d)}
            }
        }
    }
}
spec fn requested<S:Retry>(s:S,c:S::Command,dir:Option<&S::Dir>,json:bool,optional:bool)->Done<S>{
    let (s,d)=s.started(3900);
    attempts(s,c,dir,json,optional,0,d)
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires i<4,
    ensures (*final(s),out)==pause(*old(s),download,status,S::fields(old(h)),msg@,i,*deadline),
))]
fn backoff<S: Retry>(
    s: &mut S,
    download: bool,
    status: u16,
    h: &mut Headers,
    msg: &str,
    i: u8,
    deadline: &S::Deadline,
) -> Result<(), S::Error> {
    if download && S::exceeded(msg) {
        quota(s, h)?;
    }
    let Some(delay) = s.suggest(status, h, msg, i)? else {
        return Err(S::refused(status, msg));
    };
    let explicit = S::explicit(h);
    let fallback = 60u64 << i;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(fallback==if i==0{60u64}else if i==1{120u64}else if i==2{240u64}else{480u64}) by(bit_vector)
            requires i<4,fallback==60u64<<i;
    }
    let Some(seconds) = pin_wait(explicit, delay, fallback, s.left(deadline)) else {
        // The Report coordinator consumes the original GitHub diagnostic.
        return Err(S::budget(msg));
    };
    s.sleep(seconds);
    Ok(())
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (*final(s),*final(c),out)==requested(*old(s),*old(c),dir,json,optional),
))]
fn gh<S: Retry>(
    s: &mut S,
    c: &mut S::Command,
    dir: Option<&S::Dir>,
    json: bool,
    optional: bool,
) -> Result<Option<S::Response>, S::Error> {
    let deadline = s.deadline(65 * 60);
    let mut i = 0u8;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=4,attempts(*s,*c,dir,json,optional,i,deadline)==requested(*old(s),*old(c),dir,json,optional),
        decreases 4-i,
    ))]
    while i < 4 {
        match read_once(s, c, dir, json, optional, i)? {
            Observation::Finished(r) => return Ok(r),
            Observation::Limited(mut v, m) => {
                let status = S::status(&v);
                backoff(
                    s,
                    dir.is_some(),
                    status,
                    S::headers(&mut v),
                    m.as_str(),
                    i,
                    &deadline,
                )?;
            }
        }
        i += 1;
    }
    Err(S::problem(EXHAUSTED))
}

use crate::publication_policy::commit_id;
const INVALID_REV: &str = "invalid protected {branch} revision";
const NO_BASE: &str = "missing merge base";
const BAD_AHEAD: &str = "invalid comparison depth";
const BAD_RANGE: &str = "invalid protected {branch} comparison";
const MISSING_TIP: &str = "missing tip or marker in protected {branch} first-parent history";
const BAD_PARENT: &str = "invalid protected {branch} first parent";
const FIRST_PARENTS: &str = "compiler-pin-first-parents";
#[cfg(verus_keep_ghost)]
verus! {
trait Ancestry:Quota {
type Metadata;
type Scratch;
type Fetch;
fn comparison(&mut self,tip:&str,stop:&str)->(r:Result<Self::Metadata,Self::Error>) ensures (*final(self),r)==old(self).compare(tip@,stop@);
fn base(v:&Self::Metadata)->(r:Option<&str>) ensures r==Self::merge_base(v);
fn ahead(v:&Self::Metadata)->(r:Option<u64>) ensures r==Self::distance(*v);
fn scratch(&mut self,name:&str)->(r:Result<Self::Scratch,Self::Error>) ensures (*final(self),r)==old(self).created(name@);
fn init(&mut self,dir:&Self::Scratch,args:&[&str],timeout:u64)->(r:Result<Vec<u8>,Self::Error>) ensures (*final(self),r)==old(self).initialized(*dir,args.deep_view(),timeout);
fn fetch(dir:&Self::Scratch,args:&[&str])->(r:Self::Fetch) ensures r==Self::command_for(*dir,args.deep_view());
fn limit(c:&mut Self::Fetch,n:u64) ensures *final(c)==Self::bounded(*old(c),n);
fn obtain(&mut self,c:Self::Fetch,tip:&str,timeout:u64)->(r:Result<Vec<u8>,Self::Error>) ensures (*final(self),r)==old(self).fetched(c,tip@,timeout);
fn list(&mut self,dir:&Self::Scratch,args:&[&str],timeout:u64)->(r:Result<Vec<u8>,Self::Error>) ensures (*final(self),r)==old(self).listed(*dir,args.deep_view(),timeout);
fn lines(bytes:&[u8])->(r:Result<Vec<&[u8]>,Self::Error>) ensures Self::decoded_lines(bytes@)==match r{Ok(xs)=>Ok(xs@),Err(e)=>Err(e)};
fn owned(row:&[u8])->(r:Result<String,Self::Error>) ensures r==Self::decoded_row(row@);
fn invalid(msg:&'static str)->(r:Self::Error) ensures r==Self::reason(msg@);
spec fn compare(self,tip:Text,stop:Text)->(Self,Result<Self::Metadata,Self::Error>);
spec fn merge_base(v:&Self::Metadata)->Option<&str>;
spec fn distance(v:Self::Metadata)->Option<u64>;
spec fn created(self,name:Text)->(Self,Result<Self::Scratch,Self::Error>);
spec fn initialized(self,dir:Self::Scratch,args:Seq<Text>,t:u64)->(Self,Result<Vec<u8>,Self::Error>);
spec fn command_for(dir:Self::Scratch,args:Seq<Text>)->Self::Fetch;
spec fn bounded(c:Self::Fetch,n:u64)->Self::Fetch;
spec fn fetched(self,c:Self::Fetch,tip:Text,t:u64)->(Self,Result<Vec<u8>,Self::Error>);
spec fn listed(self,dir:Self::Scratch,args:Seq<Text>,t:u64)->(Self,Result<Vec<u8>,Self::Error>);
spec fn decoded_lines<'a>(b:Seq<u8>)->Result<Seq<&'a [u8]>,Self::Error>;
spec fn decoded_row(b:Seq<u8>)->Result<String,Self::Error>;
spec fn reason(msg:Text)->Self::Error;
}
}
#[cfg(not(verus_keep_ghost))]
trait Ancestry: Quota {
    type Metadata;
    type Scratch;
    type Fetch;
    fn comparison(&mut self, tip: &str, stop: &str) -> Result<Self::Metadata, Self::Error>;
    fn base(v: &Self::Metadata) -> Option<&str>;
    fn ahead(v: &Self::Metadata) -> Option<u64>;
    fn scratch(&mut self, name: &str) -> Result<Self::Scratch, Self::Error>;
    fn init(
        &mut self,
        dir: &Self::Scratch,
        args: &[&str],
        timeout: u64,
    ) -> Result<Vec<u8>, Self::Error>;
    fn fetch(dir: &Self::Scratch, args: &[&str]) -> Self::Fetch;
    fn limit(c: &mut Self::Fetch, n: u64);
    fn obtain(&mut self, c: Self::Fetch, tip: &str, timeout: u64) -> Result<Vec<u8>, Self::Error>;
    fn list(
        &mut self,
        dir: &Self::Scratch,
        args: &[&str],
        timeout: u64,
    ) -> Result<Vec<u8>, Self::Error>;
    fn lines(bytes: &[u8]) -> Result<Vec<&[u8]>, Self::Error>;
    fn owned(row: &[u8]) -> Result<String, Self::Error>;
    fn invalid(msg: &'static str) -> Self::Error;
}

#[cfg(verus_keep_ghost)]
verus! {
type Walk<S>=(S,Result<Seq<String>,<S as Quota>::Error>);
spec fn valid(b:Seq<u8>)->bool{
    b.len()==40 && forall|i:int|0<=i<40 ==> (48<=#[trigger] b[i]<=57 || 97<=b[i]<=102)
}
spec fn span<S:Ancestry>(s:S,tip:&str,stop:&str)->(S,Result<u64,S::Error>){
    let (s,r)=s.compare(tip@,stop@);
    match r{Err(e)=>(s,Err(e)),Ok(v)=>match S::merge_base(&v){
        None=>(s,Err(S::reason(NO_BASE@))),Some(base)=>match S::distance(v){
            None=>(s,Err(S::reason(BAD_AHEAD@))),Some(n)=>if base.spec_bytes()==stop.spec_bytes() && 0<n<u64::MAX{
                (s,Ok((n+1) as u64))
            }else{(s,Err(S::reason(BAD_RANGE@)))}
        }
    }}
}
spec fn revisions<S:Ancestry>(rows:Seq<&[u8]>,seen:Seq<String>)->Result<Seq<String>,S::Error>
    decreases rows.len()
{
    if rows.len()==0{Ok(seen)}else if !valid(rows[0]@){Err(S::reason(BAD_PARENT@))}else{
        match S::decoded_row(rows[0]@){
            Err(e)=>Err(e),Ok(id)=>revisions::<S>(rows.drop_first(),seen.push(id)),
        }
    }
}
spec fn first(rows:Seq<&[u8]>,marker:Option<&str>,j:int)->bool{
    match marker{None=>j==rows.len(),Some(stop)=>0<=j<rows.len() && rows[j]@==stop.spec_bytes()
        && forall|i:int|0<=i<j ==> (#[trigger] rows[i])@!=stop.spec_bytes()}
}
spec fn ordered<S:Ancestry>(b:Seq<u8>,tip:&str,marker:Option<&str>,r:Result<Seq<String>,S::Error>)->bool{
    match S::decoded_lines(b){
        Err(e)=>r==Err(e),
        Ok(rows)=>if rows.len()==0 || rows[0]@!=tip.spec_bytes() || (marker matches Some(stop)
            && !(exists|i:int|0<=i<rows.len() && (#[trigger] rows[i])@==stop.spec_bytes())){
            r==Err(S::reason(MISSING_TIP@))
        }else{exists|j:int| #[trigger] first(rows,marker,j) && r==revisions::<S>(rows.take(j),Seq::empty())}
    }
}
spec fn init_flags()->Seq<Text>{seq!["init"@,"--bare"@,"--quiet"@]}
spec fn fetch_flags()->Seq<Text>{seq!["fetch"@,"--quiet"@,"--no-tags"@,"--filter=tree:0"@]}
spec fn parent_flags(tip:Text)->Seq<Text>{seq!["rev-list"@,"--first-parent"@,tip]}
spec fn observed<S:Ancestry>(s:S,tip:&str,depth:Option<u64>)->(S,Result<Vec<u8>,S::Error>){
    let (s,r)=s.created(FIRST_PARENTS@);
    match r{Err(e)=>(s,Err(e)),Ok(dir)=>{
        let (s,r)=s.initialized(dir,init_flags(),30);
        match r{Err(e)=>(s,Err(e)),Ok(_)=>{
            let c=S::command_for(dir,fetch_flags());
            let c=match depth{None=>c,Some(n)=>S::bounded(c,n)};
            let (s,r)=s.fetched(c,tip@,300);
            match r{Err(e)=>(s,Err(e)),Ok(_)=>s.listed(dir,parent_flags(tip@),60)}
        }}
    }}
}
spec fn walk<S:Ancestry>(s:S,tip:&str,marker:Option<&str>,out:Walk<S>)->bool{
    if !valid(tip.spec_bytes()) || (marker matches Some(id) && !valid(id.spec_bytes())){out==(s,Err(S::reason(INVALID_REV@)))}
    else if marker matches Some(id) && id.spec_bytes()==tip.spec_bytes(){out==(s,Ok(Seq::empty()))}
    else{
        let (s,r)=match marker{
            None=>(s,Ok(None)),Some(stop)=>{let (s,r)=span(s,tip,stop);(s,match r{Err(e)=>Err(e),Ok(n)=>Ok(Some(n))})}
        };
        match r{Err(e)=>out==(s,Err(e)),Ok(depth)=>{
            let (s,r)=observed(s,tip,depth);
            match r{Err(e)=>out==(s,Err(e)),Ok(b)=>out.0==s && ordered::<S>(b@,tip,marker,out.1)}
        }}
    }
}
spec fn ids<E>(r:Result<Vec<String>,E>)->Result<Seq<String>,E>{match r{Err(e)=>Err(e),Ok(xs)=>Ok(xs@)}}
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures (*final(s),r)==span(*old(s),tip,stop)))]
fn comparison_depth<S: Ancestry>(s: &mut S, tip: &str, stop: &str) -> Result<u64, S::Error> {
    let v = s.comparison(tip, stop)?;
    let Some(base) = S::base(&v) else {
        return Err(S::invalid(NO_BASE));
    };
    let Some(ahead) = S::ahead(&v) else {
        return Err(S::invalid(BAD_AHEAD));
    };
    let Some(n) = fetch_depth(base.as_bytes(), stop.as_bytes(), ahead) else {
        return Err(S::invalid(BAD_RANGE));
    };
    Ok(n)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures ids(r)==revisions::<S>(rows@,Seq::empty())))]
fn checked_rows<S: Ancestry>(rows: &[&[u8]]) -> Result<Vec<String>, S::Error> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(rows@.skip(0),rows@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(),revisions::<S>(rows@.skip(i as int),out@)==revisions::<S>(rows@,Seq::empty()),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(rows@.skip(i as int)[0]==rows@[i as int]);
            vstd::assert_seqs_equal!(rows@.skip(i as int).drop_first(),rows@.skip(i+1));
        }
        if !commit_id(rows[i]) {
            return Err(S::invalid(BAD_PARENT));
        }
        out.push(S::owned(rows[i])?);
        i += 1;
    }
    Ok(out)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures ordered::<S>(bytes@,tip,marker,ids(r))))]
fn first_parents<S: Ancestry>(
    bytes: &[u8],
    tip: &str,
    marker: Option<&str>,
) -> Result<Vec<String>, S::Error> {
    let rows = S::lines(bytes)?;
    let stop = match marker {
        None => None,
        Some(id) => Some(id.as_bytes()),
    };
    let Some(range) = history_prefix(&rows, tip.as_bytes(), stop) else {
        return Err(S::invalid(MISSING_TIP));
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(first(rows@,marker,range.len() as int));
        assert(range@==rows@.take(range.len() as int));
    }
    checked_rows::<S>(range)
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    walk(*old(s),tip,marker,(*final(s),ids(r))),
))]
fn history<S: Ancestry>(
    s: &mut S,
    tip: &str,
    marker: Option<&str>,
) -> Result<Vec<String>, S::Error> {
    if !commit_id(tip.as_bytes()) {
        return Err(S::invalid(INVALID_REV));
    }
    if let Some(id) = marker {
        if !commit_id(id.as_bytes()) {
            return Err(S::invalid(INVALID_REV));
        }
    }
    let depth = match history_plan(tip, marker) {
        History::Empty => return Ok(Vec::new()),
        History::Full => None,
        History::Compare(stop) => Some(comparison_depth(s, tip, stop)?),
    };
    let dir = s.scratch(FIRST_PARENTS)?;
    let init: &[&str] = &["init", "--bare", "--quiet"];
    let args: &[&str] = &["fetch", "--quiet", "--no-tags", "--filter=tree:0"];
    let list: &[&str] = &["rev-list", "--first-parent", tip];
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(init.deep_view(),init_flags());
        vstd::assert_seqs_equal!(args.deep_view(),fetch_flags());
        vstd::assert_seqs_equal!(list.deep_view(),parent_flags(tip@));
    }
    s.init(&dir, init, 30)?;
    let mut fetch = S::fetch(&dir, args);
    if let Some(n) = depth {
        S::limit(&mut fetch, n);
    }
    s.obtain(fetch, tip, 300)?;
    let bytes = s.list(&dir, list, 60)?;
    first_parents::<S>(&bytes, tip, marker)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Wire, has_next};
    use crate::{
        catalog_rate::runtime::retry_delay,
        catalog_transport::runtime::{Response, parse},
        compiler_pin::runtime::{PinResult, Reads},
        module_promotion::runtime::Scratch,
        operation_budget::output_until,
    };
    use serde_json::Value;
    use std::{
        collections::BTreeMap,
        fs,
        path::Path,
        process::{Command, Output},
        time::{Duration, Instant},
    };

    pub(super) type Runner = dyn Fn(&mut Command, u64) -> PinResult<Output> + Send + Sync;

    impl super::Http for Session<'_> {
        type Command = Command;
        type Response = Response;
        type Deadline = Instant;
        type Dir = Path;
        // verus-boundary cae6977d50015bf7fa7a0e9d80300bdbe646c72596ecd8d7b3d401c27f5d3e62 Measure the original deadline with the native monotonic clock.
        fn deadline(&mut self, seconds: u64) -> Self::Deadline {
            Instant::now() + Duration::from_secs(seconds)
        }
        // verus-boundary 2790eb925767b72b3a33ae29e61059a877ed5fd63be99b9ba903b1d98aa48b42 Inspect the directory without following a final symlink.
        fn directory(&mut self, p: &Self::Dir) -> Result<bool, Self::Error> {
            Ok(p.symlink_metadata()?.is_dir())
        }
        // verus-boundary 09655ec7c56c3107795186e53649e16c044dd5a13871e79ac06f00c62b3c74e7 Observe the presence of a first native directory entry, including an entry error.
        fn nonempty(&mut self, p: &Self::Dir) -> Result<bool, Self::Error> {
            Ok(fs::read_dir(p)?.next().is_some())
        }
        // verus-boundary 1605a91c3ccc3efd72cb068bc2c24b8033949240f2c2ee0545ba5910e29b62cb Run the bound command and observe stdout, lossy stderr and the native exit status.
        fn invoke(&mut self, c: &mut Self::Command, seconds: u64) -> Result<Wire, Self::Error> {
            let out = (self.client.run)(c, seconds)?;
            Ok(Wire {
                message: String::from_utf8(out.stderr)
                    .unwrap_or_else(|e| String::from_utf8_lossy(e.as_bytes()).into_owned()),
                stdout: out.stdout,
                success: out.status.success(),
                code: out.status.code().unwrap_or(-1),
            })
        }
        // verus-boundary cf2b3e9649fcef0cb642a6b1fd1ac4793b16f0c32cd13cc47e1c08c6fce26918 Use the original response parser and opaque asset handling.
        fn parse(
            out: Vec<u8>,
            msg: &str,
            json: bool,
            success: bool,
        ) -> Result<Self::Response, Self::Error> {
            response(out, msg, json, success)
        }
        // verus-boundary 16880383421eeb81991fb3c51d59b9e97933802ad2a632754e8b233e9ab463bc Read the native parsed HTTP status.
        fn status(v: &Self::Response) -> u16 {
            v.status
        }
        // verus-boundary 7106fa4fc98ea039f2c908c27c98032714ee72d6a5b8353d05972488e6d9a956 Trim trailing whitespace only.
        fn suffix(m: &str) -> &str {
            m.trim_end()
        }
        // verus-boundary 3045cf580c3a33e20d7fa2b191a452115bbc81497be830a81cf292551d731dee Match the formatted terminal HTTP status exactly.
        fn terminal(m: &str, status: u16) -> bool {
            m.ends_with(&format!("(HTTP {status})"))
        }
        // verus-boundary 2fc6335afc759807d55ba34343826a30a638612f92283312a68a9d972e57ba26 Box an HTTP status and its trimmed diagnostic.
        fn typed(m: &str, status: u16) -> Self::Error {
            HttpFailure {
                status,
                message: m.trim().into(),
            }
            .into()
        }
        // verus-boundary cfe8c0988c73ddd9488ed97fd11f88956eb88b4fff195df646a51ff3bf3b4065 Format the untyped GitHub read failure.
        fn plain(m: &str, status: u16) -> Self::Error {
            format!("GitHub read failed (HTTP {status}): {}", m.trim()).into()
        }
        // verus-boundary acd9622c8b97940fcabfc1fe47c85b7f023ad201da9b35a96ee4a1fec89788b6 Convert the original static failure text to a boxed error.
        fn problem(msg: &'static str) -> Self::Error {
            msg.into()
        }
    }

    use super::Headers;
    impl super::Retry for Session<'_> {
        // verus-boundary fd52f6ee0f2d4b1ae39553b8b44d00cdd3f81d6d0364422c1ed9a7940bcf10d8 Borrow just the response header map.
        fn headers(v: &mut Self::Response) -> &mut Headers {
            &mut v.headers
        }
        // verus-boundary f2ed7f81aa0f34b5c78c8797e72689c3a0893fc141cb412a020a918ef8e3a5c3 Observe the original case-insensitive rate limit substring.
        fn exceeded(msg: &str) -> bool {
            msg.to_ascii_lowercase().contains("api rate limit exceeded")
        }
        // verus-boundary b7b98eb9064a0bfcd9e23a55c6ef00e935661322828111ba57774e617679b13a Forward the complete rate-limit inputs to the existing catalog_rate delay function.
        fn suggest(
            &mut self,
            status: u16,
            h: &Headers,
            msg: &str,
            i: u8,
        ) -> Result<Option<u64>, Self::Error> {
            retry_delay(status, h, msg, i)
        }
        // verus-boundary d4fef5d2e297b201d6dfb0c219eaadaa6738575af19cc29579f855c1e2de7820 Observe Retry-After header presence, including empty values.
        fn explicit(h: &Headers) -> bool {
            h.contains_key(super::AFTER)
        }
        // verus-boundary b9d3e2802ac7f0818cbc10a11b9c9525caf6b59457abac1f7abeab2377ff360a Read the remaining monotonic whole seconds with saturating subtraction.
        fn left(&mut self, deadline: &Self::Deadline) -> u64 {
            deadline.saturating_duration_since(Instant::now()).as_secs()
        }
        // verus-boundary 69619e1448ff2d1aa7b0647548ec6eaff42d37b5062adb95acfcadddcfe71066 Print the retry diagnostic and invoke the bound wait with those seconds.
        fn sleep(&mut self, n: u64) {
            eprintln!("GitHub rate limit on compiler pin read, retry in {n}s");
            (self.client.sleep)(Duration::from_secs(n));
        }
        // verus-boundary b7a1535ba601e77a53aec614bb4a82d8bd2d21944c64b2ba576db44f9f1bd63d Render the untyped refusal with its status and trimmed diagnostic.
        fn refused(status: u16, msg: &str) -> Self::Error {
            format!("GitHub read refused (HTTP {status}): {}", msg.trim()).into()
        }
        // verus-boundary dff73ec5ab97fb268a1ae00642ce6574b2f10347c80ebcfca20ca3dd16e307bb Preserve the GitHub diagnostic in the retry budget error.
        fn budget(msg: &str) -> Self::Error {
            format!(
                "GitHub rate limit exceeds the pin retry budget: {}",
                msg.trim()
            )
            .into()
        }
    }

    impl super::Ancestry for Session<'_> {
        type Metadata = Value;
        type Scratch = Scratch;
        type Fetch = Command;
        // verus-boundary f289f7621b6dc266afefc61de2678c3f01e6d0a39bbd6b6a47b2442c4e5a979e Read one GitHub comparison with the original formatted range.
        fn comparison(&mut self, tip: &str, stop: &str) -> Result<Self::Metadata, Self::Error> {
            self.client
                .api(&format!("compare/{stop}...{tip}?per_page=1"))
        }
        // verus-boundary 1db63ec2135c09c2db750f3f31703f5078daa69f58ceaa71d5515c6329cda088 Borrow the original serde_json merge-base SHA field.
        fn base(v: &Self::Metadata) -> Option<&str> {
            v["merge_base_commit"]["sha"].as_str()
        }
        // verus-boundary 706b44d2b7cce8cad97b32b102ca170891fe836fb59f28b136589e170509ccb2 Read the original serde_json ahead count.
        fn ahead(v: &Self::Metadata) -> Option<u64> {
            v["ahead_by"].as_u64()
        }
        // verus-boundary e842a2558e4ccca656ad0da8b2015b6dfef80a2bf3f8619317466d9a45d03380 Create the original temporary directory with Scratch::named.
        fn scratch(&mut self, name: &str) -> Result<Self::Scratch, Self::Error> {
            Scratch::named(&self.client.temp, name)
        }
        // verus-boundary 8b3602d95f37c53b5914486224d5f2bdd857bcbad761006d7b0aeff2687e363e Run the supplied initialization arguments against the temporary directory through the native Git adapter.
        fn init(
            &mut self,
            dir: &Self::Scratch,
            args: &[&str],
            timeout: u64,
        ) -> Result<Vec<u8>, Self::Error> {
            self.client
                .git(Command::new("git").args(args).arg(&dir.0), timeout)
        }
        // verus-boundary 1d5ba05f7f21273f7a9bc38d2a471cf0c208788dff31e1a3c8e5b4368d2803dd Build the native Git command in the temporary directory.
        fn fetch(dir: &Self::Scratch, args: &[&str]) -> Self::Fetch {
            let mut c = Command::new("git");
            c.arg("-C").arg(&dir.0).args(args);
            c
        }
        // verus-boundary bb3b5a4ec98d51bff231b941cc2ab0a737dc0292d8e9677e04a1b9495bbed0d4 Append the supplied depth in Git decimal argument format.
        fn limit(c: &mut Self::Fetch, n: u64) {
            c.arg(format!("--depth={n}"));
        }
        // verus-boundary 1d06b9362ea62ddff5a35f1c2f00175fcd11d4c6ea6fb4b73475564e55f9f37f Append the original remote URL and tip and execute the supplied fetch with the bound timeout.
        fn obtain(
            &mut self,
            c: Self::Fetch,
            tip: &str,
            timeout: u64,
        ) -> Result<Vec<u8>, Self::Error> {
            let mut c = c;
            c.arg(format!(
                "{}/{}.git",
                self.client.server_url, self.client.repository
            ))
            .arg(tip);
            self.client.git(&mut c, timeout)
        }
        // verus-boundary 462f31d92e072f23b3401bdbac7110d8f952aad77801efa02406cc1207f5862a Run the original Git list command and return raw stdout.
        fn list(
            &mut self,
            dir: &Self::Scratch,
            args: &[&str],
            timeout: u64,
        ) -> Result<Vec<u8>, Self::Error> {
            self.client.git(
                Command::new("git").arg("-C").arg(&dir.0).args(args),
                timeout,
            )
        }
        // verus-boundary 19320555bcacc9572e4e364c250548894eaaa71b6f87dd38db04357802965304 Decode the whole Git response as UTF-8 before splitting Rust lines.
        fn lines(bytes: &[u8]) -> Result<Vec<&[u8]>, Self::Error> {
            Ok(std::str::from_utf8(bytes)?
                .lines()
                .map(str::as_bytes)
                .collect())
        }
        // verus-boundary a71236770561c0b8f73ab6e75f767bcddeaea208476f72cd5fdb821113864c94 Decode a single borrowed history row as an owned UTF-8 string.
        fn owned(row: &[u8]) -> Result<String, Self::Error> {
            Ok(std::str::from_utf8(row)?.to_owned())
        }
        // verus-boundary ed0177dec91aeb719a87bbf45fd4b0d646652e845320a4585e6f7f6f08539ab5 Render the protected history diagnostic with the branch fixed by the build.
        fn invalid(msg: &'static str) -> Self::Error {
            msg.replace("{branch}", crate::publication_policy::BRANCH).into()
        }
    }

    pub(crate) use super::Github;
    struct Session<'a> {
        client: &'a Github,
    }
    impl super::Quota for Session<'_> {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary f8e0754df6a3164eb0b11976b8af8bd7f9a9364449f13fbf721da4312c444ab5 Delegate the supplied gh arguments and timeout to the bound runner and expose exit success and stdout.
        fn rate(&mut self, p: &str, args: &[&str], seconds: u64) -> PinResult<(bool, Vec<u8>)> {
            let out = (self.client.run)(Command::new(p).args(args), seconds)?;
            Ok((out.status.success(), out.stdout))
        }
        // verus-boundary 3599c65ecaa103b0f0191139d1eb28bcbff377d77162410aee9ea78e416dc26d Use the original lossy UTF-8 decoding, trimming and native u64 parser.
        fn number(out: &[u8]) -> Option<u64> {
            String::from_utf8_lossy(out).trim().parse().ok()
        }
        // verus-boundary c9296787e4994167cb3d1bcc1749769568bac20fd9ef1cbdcc37f4a5e246c50b Write the specified lowercase field with a decimal integer to the native header map.
        fn set(h: &mut super::Headers, k: &str, n: u64) {
            h.insert(k.into(), n.to_string());
        }
    }

    // The plan reader needs the final HTTP status, not a substring from a
    // transport diagnostic or a JSON error. Keep the CLI diagnostic intact.
    #[derive(Debug)]
    struct HttpFailure {
        status: u16,
        message: String,
    }

    impl std::fmt::Display for HttpFailure {
        // verus-boundary 66077bbfcb69cde9208943eb397227e7d6bed353d91e3e410ee3d2c7fdb508f6 Format the original HTTP status and diagnostic for the caller's error stream.
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                f,
                "GitHub read failed (HTTP {}): {}",
                self.status, self.message
            )
        }
    }
    impl std::error::Error for HttpFailure {}

    // verus-boundary 505ac4af006522066816df4dbefa9d5daed45190f02738c49ed6a369b7c87eee Downcast an OS or HTTP error to expose only the typed HTTP status.
    pub(crate) fn http_status(error: &(dyn std::error::Error + 'static)) -> Option<u16> {
        error
            .downcast_ref::<HttpFailure>()
            .map(|failure| failure.status)
    }

    enum Read<'a> {
        Json { optional: bool },
        Asset,
        Download(&'a Path),
    }

    // gh api --include may spell the HTTP/2 version with a minor component.
    // verus-boundary 418a07c21b8ceb9746546d2ab617913e5463ea1e108c954c300b361d7c542912 Decode gh HTTP framing or the diagnostic status field, leaving the asset body opaque. The reply function handles retries and misses.
    fn response(
        mut stdout: Vec<u8>,
        message: &str,
        json: bool,
        success: bool,
    ) -> PinResult<Response> {
        if json && stdout.starts_with(b"HTTP/") {
            if stdout.starts_with(b"HTTP/2.0 ") {
                stdout.drain(6..8);
            }
            return parse(stdout);
        }
        if json && success {
            return Err("missing GitHub response headers".into());
        }
        let status = if success {
            0
        } else {
            message
                .split_once("HTTP ")
                .and_then(|(_, rest)| rest.split(|c: char| !c.is_ascii_digit()).next())
                .filter(|code| code.len() == 3)
                .and_then(|code| code.parse().ok())
                .unwrap_or_default()
        };
        Ok(Response {
            status,
            headers: BTreeMap::new(),
            body: stdout,
        })
    }

    impl Github {
        // verus-boundary 205f7a25ed78a28147cb8f65e4bd26d807c3f24f617c8b4975d38b506c3bdafe Bind the runner's repository, server URL and temporary directory to the OS clock, delay and subprocess adapters.
        pub(crate) fn new(repository: &str, server_url: &str, temp: &Path) -> Self {
            Self {
                repository: repository.to_owned(),
                server_url: server_url.to_owned(),
                temp: temp.to_owned(),
                run: Box::new(|command, seconds| {
                    output_until(command, Instant::now() + Duration::from_secs(seconds))
                }),
                sleep: std::thread::sleep,
            }
        }

        // verus-boundary a8671592e3be410172be15ac2f5ba56cd14a8964674045d34d431b7259df59d6 Read the Actions artifact ZIP from gh and return the raw bytes.
        pub(crate) fn artifact(&self, id: u64) -> PinResult<Vec<u8>> {
            let mut command = Command::new("gh");
            command.arg("api").arg(format!(
                "repos/{}/actions/artifacts/{id}/zip",
                self.repository
            ));
            Ok(self
                .gh(&mut command, Read::Asset)?
                .ok_or("missing compiler artifact")?
                .body)
        }

        // verus-boundary 4df56f939b0f952ec8d82a9d1a60ec4b5538d5d58e8a39c45748e20a9c27f4c4 Bind the original Json, Asset or Download mode and native command to the verified four-attempt reader.
        fn gh(&self, command: &mut Command, read: Read<'_>) -> PinResult<Option<Response>> {
            let (json, optional, dir) = match read {
                Read::Json { optional } => (true, optional, None),
                Read::Asset => (false, false, None),
                Read::Download(d) => (false, false, Some(d)),
            };
            super::gh(&mut Session { client: self }, command, dir, json, optional)
        }

        // verus-boundary 5b4297dce1e6cdb1992ae584952c3adfa6de44afd9849ad548982b56d04a9f8c Decode one gh response using serde_json and supply its Link header to has_next.
        fn json(&self, endpoint: &str, optional: bool) -> PinResult<Option<(Value, bool)>> {
            let mut command = Command::new("gh");
            command
                .args(["api", "--include"])
                .arg(format!("repos/{}/{endpoint}", self.repository));
            let Some(result) = self.gh(&mut command, Read::Json { optional })? else {
                return Ok(None);
            };
            let more = result
                .headers
                .get("link")
                .is_some_and(|s| has_next(s.as_bytes()));
            Ok(Some((serde_json::from_slice(&result.body)?, more)))
        }

        // verus-boundary 655c81303bc10a4531c801ad2a85848af07be1e007cc75a50fc80595340bd2ff Run Git outside inherited Git directories and return stdout or the failed command's diagnostic.
        fn git(&self, command: &mut Command, seconds: u64) -> PinResult<Vec<u8>> {
            let output = (self.run)(
                command.env_remove("GIT_DIR").env_remove("GIT_WORK_TREE"),
                seconds,
            )?;
            if !output.status.success() {
                return Err(format!(
                    "read protected {} history: {}",
                    crate::publication_policy::BRANCH,
                    String::from_utf8_lossy(&output.stderr).trim()
                )
                .into());
            }
            Ok(output.stdout)
        }
    }

    struct Listing<'a> {
        client: &'a Github,
        endpoint: &'a str,
    }

    impl super::PageReader for Listing<'_> {
        type Body = Value;
        type Error = Box<dyn std::error::Error>;

        // verus-boundary b0d3714fc2ddb665e7fd20d8efdd47614e692d67749cd0ceae76672fe2eddeb6 Format the supplied suffix on the original endpoint and issue exactly one required JSON observation.
        fn read(&mut self, suffix: super::Suffix) -> PinResult<Option<(Value, bool)>> {
            let url = suffix.map(|(sep, n)| format!("{}{sep}page={n}", self.endpoint));
            self.client.json(url.as_deref().unwrap_or(self.endpoint), false)
        }
    }

    impl Reads for Github {
        // verus-boundary 3038925b40002db1e25c268155f09cd9ef8b4001700e168fbc894679539bcfcf Supply the body of a required GitHub JSON response, returning an error for absent data.
        fn api(&self, endpoint: &str) -> PinResult<Value> {
            self.json(endpoint, false)?
                .map(|(body, _)| body)
                .ok_or_else(|| "missing GitHub response".into())
        }

        // verus-boundary d45b3e713705a3de5673b8b8f7314f3c8799cfd132520695259d0161276af42d Forward the optional GitHub JSON body without its pagination header.
        fn optional(&self, endpoint: &str) -> PinResult<Option<Value>> {
            Ok(self.json(endpoint, true)?.map(|(body, _)| body))
        }

        // verus-boundary bc483c9c3ab60c9496649c75ca98e96c3cbf7726a347d95a74fe9c5dd27e4f80 Supply the fixed endpoint, str::contains query flag and error conversion to collect_pages.
        fn pages(&self, endpoint: &str) -> PinResult<Vec<Value>> {
            let mut listing = Listing { client: self, endpoint };
            super::collect_pages(&mut listing, endpoint.contains('?'), |s| s.into())
        }

        // verus-boundary 3fe1162b4761e30109e25cc635f50ae4307c5880edc9c984562eaab1393e51b9 Request the specified Release asset as an octet stream for the digest and length checks.
        fn asset(&self, id: u64) -> PinResult<Vec<u8>> {
            let mut command = Command::new("gh");
            command
                .args(["api", "-H", "Accept: application/octet-stream"])
                .arg(format!("repos/{}/releases/assets/{id}", self.repository));
            Ok(self
                .gh(&mut command, Read::Asset)?
                .ok_or("missing Release asset")?
                .body)
        }

        // verus-boundary 02c4f617cc16b3384a0ac9e046fdf470379ebfdc925def729ede16257a66f1dd Pass the selected run, artifact name and destination to gh run download.
        fn download(&self, run: &str, name: &str, destination: &Path) -> PinResult<()> {
            let mut command = Command::new("gh");
            command
                .args([
                    "run",
                    "download",
                    run,
                    "-R",
                    &self.repository,
                    "-n",
                    name,
                    "--dir",
                ])
                .arg(destination);
            self.gh(&mut command, Read::Download(destination))?
                .ok_or("missing compiler pin")?;
            Ok(())
        }

        // verus-boundary fbbfd510a970399e5dccfe9ca1e67de24c76a29afec073005368aecf8cfd09ab Bind the current GitHub client and pass the original first-parent range into the verified reader.
        fn history(&self, tip: &str, marker: Option<&str>) -> PinResult<Vec<String>> {
            super::history(&mut Session { client: self }, tip, marker)
        }
    }

    #[cfg(test)]
    pub(crate) mod tests {
        use super::*;
        use serde_json::json;
        use std::{
            os::unix::{fs::symlink, process::ExitStatusExt},
            process::ExitStatus,
            sync::{Arc, Mutex},
        };

        const TIP: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const MID: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        const STOP: &str = "cccccccccccccccccccccccccccccccccccccccc";

        pub(crate) fn output(code: i32, body: impl AsRef<[u8]>, error: &str) -> Output {
            Output {
                status: ExitStatus::from_raw(code << 8),
                stdout: body.as_ref().to_vec(),
                stderr: error.as_bytes().to_vec(),
            }
        }

        pub(crate) fn mock(
            temp: &Path,
            execute: impl Fn(&str, Vec<&str>, u64) -> PinResult<Output> + Send + Sync + 'static,
        ) -> Github {
            let mut client = Github::new("owner/repo", "https://github.com", temp);
            client.run = Box::new(move |cmd, seconds| {
                execute(
                    cmd.get_program().to_str().unwrap(),
                    cmd.get_args().map(|v| v.to_str().unwrap()).collect(),
                    seconds,
                )
            });
            client.sleep = |_| panic!("unexpected retry");
            client
        }

        #[test]
        fn complete_pages_bind_the_original_endpoint_and_keep_binary_assets_opaque() -> PinResult<()>
        {
            let client = mock(Path::new("."), |name, args, timeout| {
                assert_eq!((name, timeout), ("gh", 120));
                Ok(match args.as_slice() {
                    [
                        "api",
                        "--include",
                        "repos/owner/repo/actions/runs/9/artifacts?per_page=100",
                    ] => output(
                        0,
                        "HTTP/2.0 200 OK\r\nLink: <https://elsewhere.invalid/>; rel=\"next\"\r\n\r\n{\"artifacts\":[]}",
                        "",
                    ),
                    [
                        "api",
                        "--include",
                        "repos/owner/repo/actions/runs/9/artifacts?per_page=100&page=2",
                    ] => output(
                        0,
                        "HTTP/2 200\nlink: <1>; rel=\"prev\"\n\n{\"artifacts\":[9]}",
                        "",
                    ),
                    [
                        "api",
                        "-H",
                        "Accept: application/octet-stream",
                        "repos/owner/repo/releases/assets/7",
                    ] => output(0, b"HTTP/2 404\n\n\x00\xff", ""),
                    _ => panic!("unexpected command {args:?}"),
                })
            });
            assert_eq!(
                client.pages("actions/runs/9/artifacts?per_page=100")?,
                [json!({"artifacts":[]}), json!({"artifacts":[9]})]
            );
            assert_eq!(client.asset(7)?, b"HTTP/2 404\n\n\x00\xff");
            Ok(())
        }

        #[test]
        fn listing_without_query_keeps_empty_middle_page_and_original_error() {
            for fail in [true, false] {
                let calls = Arc::new(Mutex::new(0));
                let observed = calls.clone();
                let client = mock(Path::new("."), move |program, args, seconds| {
                    assert_eq!((program, seconds), ("gh", 120));
                    let mut count = observed.lock().unwrap();
                    *count += 1;
                    let path = match *count {
                        1 => "repos/owner/repo/tags",
                        2 => "repos/owner/repo/tags?page=2",
                        3 => "repos/owner/repo/tags?page=3",
                        _ => panic!("unexpected request {args:?}"),
                    };
                    assert_eq!(args, ["api", "--include", path]);
                    let more = "HTTP/2 200\nLink: <other>; rel=\"next\"\n\n";
                    Ok(match *count {
                        1 => output(0, format!("{more}[1]"), ""),
                        2 => output(0, format!("{more}[]"), ""),
                        _ if fail => return Err("last page interrupted".into()),
                        _ => output(0, "HTTP/2 200\n\n[3]", ""),
                    })
                });
                let result = client.pages("tags");
                assert_eq!(*calls.lock().unwrap(), 3);
                if fail {
                    assert_eq!(result.unwrap_err().to_string(), "last page interrupted");
                } else {
                    assert_eq!(result.unwrap(), [json!([1]), json!([]), json!([3])]);
                }
            }
        }

        #[test]
        fn history_requires_a_consistent_terminal_http_failure() {
            for (exit, message, expected) in [
                (1, "gh: unavailable (HTTP 503)\n", Some(503)),
                (1, "HTTP 503 before disconnection", None),
                (1, "gh: forbidden (HTTP 403)", None),
                (2, "gh: unavailable (HTTP 503)", None),
            ] {
                let client = mock(Path::new("."), move |_, _, _| {
                    Ok(output(exit, "HTTP/2 503\n\n{}", message))
                });
                let err = client.pages("jobs").unwrap_err();
                assert_eq!(http_status(err.as_ref()), expected);
            }
        }

        #[test]
        fn missing_requires_an_optional_http_not_found_and_never_a_partial_listing() -> PinResult<()>
        {
            let client = mock(Path::new("."), |_, args, _| {
                Ok(match args[2] {
                    "repos/owner/repo/release" => output(
                        1,
                        "HTTP/1.1 404 Not Found\r\n\r\n{}",
                        "gh: Not Found (HTTP 404)\n",
                    ),
                    "repos/owner/repo/denied" => output(1, "HTTP/2 403\n\n{}", "denied"),
                    "repos/owner/repo/status" => output(1, "", "gh: Not Found (HTTP 404)\n"),
                    "repos/owner/repo/interrupted" => {
                        output(1, "", "expected HTTP 404 but connection reset")
                    }
                    "repos/owner/repo/eof" => {
                        output(1, "HTTP/2.0 404 Not Found\r\n\r\n", "unexpected EOF\n")
                    }
                    "repos/owner/repo/cancelled" => {
                        output(2, "HTTP/2 404\n\n", "gh: Not Found (HTTP 404)\n")
                    }
                    "repos/owner/repo/mismatch" => {
                        output(1, "HTTP/2 500\n\n{}", "gh: Not Found (HTTP 404)")
                    }
                    "repos/owner/repo/bad" => output(0, "HTTP/2 200\n\n[", ""),
                    "repos/owner/repo/tags?per_page=100" => {
                        output(0, "HTTP/2 200\nlink: rel=\"next\"\n\n[]", "")
                    }
                    "repos/owner/repo/tags?per_page=100&page=2" => {
                        return Err("deadline exhausted".into());
                    }
                    _ => panic!("unexpected command {args:?}"),
                })
            });
            assert_eq!(client.optional("release")?, None);
            assert_eq!(client.optional("status")?, None);
            assert!(client.optional("interrupted").is_err());
            assert!(client.optional("eof").is_err());
            assert!(client.optional("cancelled").is_err());
            assert!(client.optional("mismatch").is_err());
            assert!(client.api("release").is_err());
            assert!(client.optional("denied").is_err());
            assert!(client.optional("bad").is_err());
            assert!(client.pages("tags?per_page=100").is_err());
            Ok(())
        }

        #[test]
        fn rate_limit_recovery_and_per_read_budget() -> PinResult<()> {
            let count = Arc::new(Mutex::new(0));
            let observed = count.clone();
            let mut client = mock(Path::new("."), move |_, args, _| {
                let mut n = observed.lock().unwrap();
                *n += 1;
                Ok(match args[2] {
                    "repos/owner/repo/dev" if *n == 1 => {
                        output(1, "HTTP/2 403\nRetry-After: 2\n\n", "denied")
                    }
                    "repos/owner/repo/dev" => output(0, "HTTP/2 200\n\ntrue", ""),
                    "repos/owner/repo/long" => output(1, "HTTP/2 429\nRetry-After: 3901\n\n", ""),
                    "repos/owner/repo/busy" => output(1, "HTTP/2 429\n\n", ""),
                    _ => panic!("unexpected command {args:?}"),
                })
            });
            client.sleep = |wait| assert_eq!(wait.as_secs(), 2);
            assert_eq!(client.api("dev")?, true);
            assert!(client.api("long").is_err());
            client.sleep = |wait| assert!(matches!(wait.as_secs(), 60 | 120 | 240));
            assert!(client.api("busy").is_err());
            assert_eq!(*count.lock().unwrap(), 7);
            Ok(())
        }

        #[test]
        fn download_rechecks_an_empty_directory_and_queries_exhausted_quota() -> PinResult<()> {
            let dir = Scratch::named(&std::env::temp_dir(), "pin-download-test")?;
            let path = dir.0.join("pin");
            fs::create_dir(&path)?;
            let link = dir.0.join("alias");
            symlink(&path, &link)?;
            let target = path.clone();
            let count = Arc::new(Mutex::new(0));
            let observed = count.clone();
            let mut client = mock(&dir.0, move |program, args, seconds| {
                assert_eq!(program, "gh");
                let mut n = observed.lock().unwrap();
                *n += 1;
                if *n == 2 {
                    assert_eq!(seconds, 30);
                    assert_eq!(
                        args,
                        [
                            "api",
                            "rate_limit",
                            "--jq",
                            ".resources.core | select(.remaining == 0) | .reset"
                        ]
                    );
                    return Ok(output(0, "1\n", ""));
                }
                assert_eq!(seconds, 120);
                assert_eq!(
                    args,
                    [
                        "run",
                        "download",
                        "9",
                        "-R",
                        "owner/repo",
                        "-n",
                        "generation-pin-9",
                        "--dir",
                        target.to_str().unwrap()
                    ]
                );
                if *n == 1 {
                    return Ok(output(1, "", "gh: API rate limit exceeded (HTTP 403)"));
                }
                fs::write(target.join("source"), format!("{TIP}\n"))?;
                Ok(output(0, "", ""))
            });
            client.sleep = |wait| assert_eq!(wait.as_secs(), 60);
            let download = |p: &Path| client.download("9", "generation-pin-9", p);
            assert!(download(&link).is_err());
            download(&path)?;
            assert!(download(&path).is_err());
            assert_eq!(*count.lock().unwrap(), 3);
            assert_eq!(fs::read_to_string(path.join("source"))?, format!("{TIP}\n"));
            Ok(())
        }

        #[test]
        fn a_partial_download_cannot_be_reused_for_a_retry() -> PinResult<()> {
            let dir = Scratch::named(&std::env::temp_dir(), "pin-partial-test")?;
            let partial = dir.0.join("source");
            let mut client = mock(&dir.0, move |_, _, _| {
                assert!(!partial.exists());
                fs::write(&partial, b"incomplete")?;
                Ok(output(1, "", "gh: rate limit (HTTP 429)"))
            });
            client.sleep = |wait| assert_eq!(wait.as_secs(), 60);
            assert!(client.download("9", "generation-pin-9", &dir.0).is_err());
            assert_eq!(fs::read(dir.0.join("source"))?, b"incomplete");
            Ok(())
        }

        #[test]
        fn reject_invalid_comparisons_before_git() {
            for (base, ahead) in [
                (TIP, json!(3)),
                (STOP, json!(false)),
                (STOP, json!(0)),
                (STOP, json!(u64::MAX)),
            ] {
                let client = mock(Path::new("."), move |program, _, _| {
                    assert_eq!(program, "gh");
                    let body = json!({"ahead_by":ahead,"merge_base_commit":{"sha":base}});
                    Ok(output(0, format!("HTTP/2 200\n\n{body}"), ""))
                });
                assert!(client.history(TIP, Some(STOP)).is_err());
            }
        }

        #[test]
        fn require_exclusive_first_parent_range_even_with_a_valid_merge_base() -> PinResult<()> {
            let dir = Scratch::named(&std::env::temp_dir(), "pin-history-test")?;
            let history = dir
                .0
                .join(format!("compiler-pin-first-parents-{}", std::process::id()));
            let root = history.clone();
            let run = move |rows: &'static str, bounded: bool| {
                let path = root.clone();
                mock(root.parent().unwrap(), move |program, args, seconds| {
                    let folder = path.to_str().unwrap();
                    match (program, args.as_slice(), seconds) {
                        ("gh", ["api", "--include", url], 120) if bounded => {
                            assert_eq!(
                                *url,
                                format!("repos/owner/repo/compare/{STOP}...{TIP}?per_page=1")
                            );
                            Ok(output(
                                0,
                                format!(
                                    "HTTP/2 200\n\n{}",
                                    json!({"ahead_by":3,"merge_base_commit":{"sha":STOP}})
                                ),
                                "",
                            ))
                        }
                        ("git", ["init", "--bare", "--quiet", d], 30) if *d == folder => {
                            Ok(output(0, "", ""))
                        }
                        (
                            "git",
                            [
                                "-C",
                                d,
                                "fetch",
                                "--quiet",
                                "--no-tags",
                                "--filter=tree:0",
                                rest @ ..,
                            ],
                            300,
                        ) if *d == folder => {
                            let mut expected = vec!["https://github.com/owner/repo.git", TIP];
                            if bounded {
                                expected.insert(0, "--depth=4")
                            }
                            assert_eq!(rest, expected);
                            if rows == "fail-fetch" {
                                return Ok(output(1, "", "fetch failed"));
                            }
                            Ok(output(0, "", ""))
                        }
                        ("git", ["-C", d, "rev-list", "--first-parent", TIP], 60)
                            if *d == folder =>
                        {
                            Ok(output(
                                0,
                                rows.replace('T', TIP).replace('M', MID).replace('S', STOP),
                                "",
                            ))
                        }
                        _ => panic!("unexpected {program} {args:?} {seconds}"),
                    }
                })
            };
            let branch = option_env!("LEAN_CACHE_BRANCH").unwrap_or("dev");
            let missing = format!("missing tip or marker in protected {branch} first-parent history");
            assert_eq!(
                run("T\nM\n", true).history(TIP, Some(STOP)).unwrap_err().to_string(),
                missing
            );
            assert!(!history.exists());
            assert_eq!(
                run("M\nS\n", true).history(TIP, Some(STOP)).unwrap_err().to_string(),
                missing
            );
            assert_eq!(
                run("T\nbad\nS\n", true).history(TIP, Some(STOP)).unwrap_err().to_string(),
                format!("invalid protected {branch} first parent")
            );
            assert_eq!(
                run("fail-fetch", true).history(TIP, Some(STOP)).unwrap_err().to_string(),
                format!("read protected {branch} history: fetch failed")
            );
            assert!(!history.exists());
            assert_eq!(run("T\nM\nS\n", true).history(TIP, Some(STOP))?, [TIP, MID]);
            assert_eq!(run("T\nM\n", false).history(TIP, None)?, [TIP, MID]);
            assert!(run("", false).history(TIP, Some(TIP))?.is_empty());
            assert!(!history.exists());
            Ok(())
        }
        #[test]
        fn quota_only_replaces_two_headers_after_a_successful_numeric_reset() -> PinResult<()> {
            for (code, body, expected) in [
                (0, "  00042 \n", Some("42")),
                (0, "18446744073709551615", Some("18446744073709551615")),
                (0, "18446744073709551616", None),
                (0, "0\n1", None),
                (1, "42", None),
            ] {
                let client = mock(Path::new("."), move |program, args, seconds| {
                    assert_eq!((program, seconds), ("gh", 30));
                    assert_eq!(
                        args,
                        [
                            "api",
                            "rate_limit",
                            "--jq",
                            ".resources.core | select(.remaining == 0) | .reset"
                        ]
                    );
                    Ok(output(code, body, ""))
                });
                let mut headers = BTreeMap::from([
                    ("x-ratelimit-remaining".into(), "5".into()),
                    ("x-ratelimit-reset".into(), "7".into()),
                    ("retry-after".into(), "60".into()),
                ]);
                let mut wanted = headers.clone();
                if let Some(n) = expected {
                    wanted.insert("x-ratelimit-remaining".into(), "0".into());
                    wanted.insert("x-ratelimit-reset".into(), n.into());
                }
                super::super::quota(&mut Session { client: &client }, &mut headers)?;
                assert_eq!(headers, wanted);
            }
            Ok(())
        }
        #[test]
        fn download_quota_runner_failure_precedes_backoff() -> PinResult<()> {
            let dir = Scratch::named(&std::env::temp_dir(), "pin-quota-failure")?;
            let count = Arc::new(Mutex::new(0usize));
            let observed = count.clone();
            let client = mock(&dir.0, move |program, args, timeout| {
                assert_eq!(program, "gh");
                let mut n = observed.lock().unwrap();
                *n += 1;
                match *n {
                    1 => {
                        assert_eq!((args[0], timeout), ("run", 120));
                        Ok(output(1, "", "gh: API rate limit exceeded (HTTP 403)"))
                    }
                    2 => {
                        assert_eq!((args[1], timeout), ("rate_limit", 30));
                        Err("quota command failed".into())
                    }
                    _ => panic!("unexpected retry"),
                }
            });
            assert_eq!(
                client
                    .download("9", "generation-pin-9", &dir.0)
                    .unwrap_err()
                    .to_string(),
                "quota command failed"
            );
            assert_eq!(*count.lock().unwrap(), 2);
            Ok(())
        }
        #[test]
        fn typed_http_error_requires_the_matching_terminal_status_after_retry() {
            let observations = Arc::new(Mutex::new(0));
            let calls = observations.clone();
            let mut client = mock(Path::new("."), move |program, args, seconds| {
                assert_eq!((program, seconds), ("gh", 120));
                assert_eq!(args, ["api", "--include", "repos/owner/repo/dev"]);
                let mut n = calls.lock().unwrap();
                *n += 1;
                Ok(match *n {
                    1 => output(
                        1,
                        "HTTP/2 429\nRetry-After: 1\n\n",
                        "gh: HTTP 403 earlier (HTTP 429)",
                    ),
                    2 => output(1, "HTTP/2 503\n\n", "  gh: failure (HTTP 503)\r\n"),
                    _ => panic!("retried a terminal failure"),
                })
            });
            client.sleep = |wait| assert_eq!(wait.as_secs(), 1);
            let e = client.api("dev").unwrap_err();
            assert_eq!(http_status(e.as_ref()), Some(503));
            assert_eq!(
                e.to_string(),
                "GitHub read failed (HTTP 503): gh: failure (HTTP 503)"
            );
            assert_eq!(*observations.lock().unwrap(), 2);
        }
        #[test]
        fn fourth_throttle_ends_reads_without_another_delay_or_quota_request() {
            let calls = Arc::new(Mutex::new(vec![]));
            let log = calls.clone();
            let mut client = mock(Path::new("."), move |program, args, seconds| {
                assert_eq!(program, "gh");
                assert_eq!(args, ["api", "--include", "repos/owner/repo/jobs"]);
                log.lock().unwrap().push(seconds);
                Ok(output(
                    1,
                    "HTTP/2 429\nRetry-After: 3\n\n",
                    "gh: API rate limit exceeded (HTTP 429)",
                ))
            });
            client.sleep = |wait| assert_eq!(wait, Duration::from_secs(3));
            let e = client.optional("jobs").unwrap_err();
            assert_eq!(http_status(e.as_ref()), Some(429));
            assert_eq!(
                e.to_string(),
                "GitHub read failed (HTTP 429): gh: API rate limit exceeded (HTTP 429)"
            );
            assert_eq!(*calls.lock().unwrap(), vec![120; 4]);
        }
        #[test]
        fn retry_refusal_and_explicit_budget_keep_the_original_diagnostic() {
            for (body, message, want) in [
                (
                    "HTTP/2 403\n\n",
                    "  blocked  ",
                    "GitHub read refused (HTTP 403): blocked",
                ),
                (
                    "HTTP/2 429\nRetry-After: 3901\n\n",
                    "  quota  ",
                    "GitHub rate limit exceeds the pin retry budget: quota",
                ),
                (
                    "HTTP/2 429\nRetry-After: never\n\n",
                    "denied",
                    "invalid GitHub Retry-After header",
                ),
            ] {
                let client = mock(Path::new("."), move |_, _, _| Ok(output(1, body, message)));
                let e = client.api("dev").unwrap_err();
                assert_eq!(e.to_string(), want);
                assert_eq!(http_status(e.as_ref()), None);
            }
        }
        #[test]
        fn retried_command_propagates_the_first_runner_error_instead_of_reusing_a_response() {
            let calls = Arc::new(Mutex::new(0));
            let log = calls.clone();
            let mut client = mock(Path::new("."), move |program, args, seconds| {
                assert_eq!((program, seconds), ("gh", 120));
                assert_eq!(args, ["api", "--include", "repos/owner/repo/status"]);
                let mut n = log.lock().unwrap();
                *n += 1;
                match *n {
                    1 => Ok(output(1, "HTTP/2 403\nRetry-After: 1\n\n", "rate limit")),
                    2 => Err("runner interrupted".into()),
                    _ => panic!("continued after an I/O error"),
                }
            });
            client.sleep = |delay| assert_eq!(delay.as_secs(), 1);
            assert_eq!(
                client.optional("status").unwrap_err().to_string(),
                "runner interrupted"
            );
            assert_eq!(*calls.lock().unwrap(), 2);
        }
        #[test]
        fn history_refuses_bad_ids_before_any_read_and_reports_comparison_fields_in_order() {
            let branch = option_env!("LEAN_CACHE_BRANCH").unwrap_or("dev");
            let comparison = format!("invalid protected {branch} comparison");
            let client = mock(Path::new("."), |_, _, _| panic!("unexpected observation"));
            for (tip, marker) in [("bad", Some("bad")), (TIP, Some("bad")), ("bad", None)] {
                assert_eq!(
                    client.history(tip, marker).unwrap_err().to_string(),
                    format!("invalid protected {branch} revision")
                );
            }
            for (body, msg) in [
                (json!({}), "missing merge base"),
                (
                    json!({"merge_base_commit":{"sha":TIP}}),
                    "invalid comparison depth",
                ),
                (
                    json!({"merge_base_commit":{"sha":TIP},"ahead_by":2}),
                    comparison.as_str(),
                ),
            ] {
                let client = mock(Path::new("."), move |program, _, timeout| {
                    assert_eq!((program, timeout), ("gh", 120));
                    Ok(output(0, format!("HTTP/2 200\n\n{body}"), ""))
                });
                assert_eq!(
                    client.history(TIP, Some(STOP)).unwrap_err().to_string(),
                    msg
                );
            }
        }
        #[test]
        fn first_parent_validation_excludes_the_marker_and_later_rows() -> PinResult<()> {
            let dir = Scratch::named(&std::env::temp_dir(), "pin-exclude")?;
            let client = mock(&dir.0, |program, args, timeout| {
                Ok(match (program, args.as_slice(), timeout) {
                    ("gh", _, 120) => output(
                        0,
                        format!(
                            "HTTP/2 200\n\n{}",
                            json!({"merge_base_commit":{"sha":STOP},"ahead_by":1})
                        ),
                        "",
                    ),
                    ("git", ["init", ..], 30) => output(0, "", ""),
                    ("git", ["-C", _, "fetch", ..], 300) => {
                        assert!(args.contains(&"--depth=2"));
                        output(0, "", "")
                    }
                    ("git", ["-C", _, "rev-list", "--first-parent", TIP], 60) => {
                        output(0, format!("{TIP}\r\n{STOP}\nbad\n"), "")
                    }
                    _ => panic!("unexpected request {args:?}"),
                })
            });
            assert_eq!(client.history(TIP, Some(STOP))?, [TIP]);
            Ok(())
        }
    }
}
