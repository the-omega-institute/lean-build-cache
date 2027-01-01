//! Apache-2.0. Port of .github/scripts/compiler-release-coordinator.py at
//! 22368a348c494f2659568ee1ad264788e1609cbf. The reader, scheduler and verifier
//! come from the same installed compiler-cache package as this executable.
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "../checkpoint_binding.rs"]
mod checkpoint_binding;

// Batch output validation already established the exact assigned set and
// checked the receipt fields. Validate worker addresses only for v3 units.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires decode.requires(()), compute.requires(()),
        forall|msg:&str| #[trigger] error.requires((msg,)),
    ensures !context ==> out == Ok(()),
        context ==> exists|r:Result<(&str,&str),E>| #[trigger] decode.ensures((),r) &&
            match r {
                Err(e)=>out==Err(e),
                Ok((version,id))=> if version@!="actions-cache"@ {
                    out matches Err(e) && error.ensures(("invalid compiler worker cache address",),e)
                } else {
                    exists|c:Result<String,E>| #[trigger] compute.ensures((),c) &&
                        match c {
                            Err(e)=>out==Err(e),
                            Ok(s)=> if s@==id@ { out==Ok(()) } else {
                                out matches Err(e) && error.ensures(("compiler checkpoint differs from selected prerequisites",),e)
                            }
                        }
                }
            },
))]
fn confirm_worker<'a, E>(
    context: bool,
    decode: impl FnOnce() -> Result<(&'a str, &'a str), E>,
    compute: impl FnOnce() -> Result<String, E>,
    error: impl FnOnce(&'static str) -> E,
) -> Result<(), E> {
    if !context {
        return Ok(());
    }
    let r = decode();
    #[cfg(verus_keep_ghost)]
    proof! { assert(decode.ensures((),r)); }
    let (version, id) = r?;
    if version != "actions-cache" {
        return Err(error("invalid compiler worker cache address"));
    }
    let computed = compute();
    #[cfg(verus_keep_ghost)]
    proof! { assert(compute.ensures((),computed)); }
    if computed?.as_str() != id {
        return Err(error(
            "compiler checkpoint differs from selected prerequisites",
        ));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out == match batch { Some(v)=>Some(v), None=>inventory },
))]
fn parent_row<'a, T>(batch: Option<&'a T>, inventory: Option<&'a T>) -> Option<&'a T> {
    match batch {
        Some(value) => Some(value),
        None => inventory,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (plan && directory == prepare && pending != prepare)
))]
fn valid_inputs(plan: bool, prepare: bool, directory: bool, pending: bool) -> bool {
    plan && if prepare {
        directory && !pending
    } else {
        pending && !directory
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (n > 0)))]
fn positive(n: u64) -> bool {
    n >= 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!resume || pending)
))]
fn reader_options(pending: bool, resume: bool) -> bool {
    !resume || pending
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (expected == supplied)))]
fn complete_scopes(expected: usize, supplied: usize) -> bool {
    expected == supplied
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (known && distinct)))]
fn valid_scope(known: bool, distinct: bool) -> bool {
    known && distinct
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (needs_shard && prepared)))]
fn refresh_resume(needs_shard: bool, prepared: bool) -> bool {
    needs_shard && prepared
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (waiting > 0 || lanes > 0 || running > 0)))]
fn work_left(waiting: usize, lanes: usize, running: usize) -> bool {
    waiting != 0 || lanes != 0 || running != 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
  ok == (status == 429 || (status == 403 && (after || exhausted || message)))
))]
fn is_limited(status: u16, after: bool, exhausted: bool, message: bool) -> bool {
    status == 429 || status == 403 && (exhausted || after || message)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (attempt < 3 && (limited || (status==0 && interrupted) ||
        status==404 || status==408 || status==500 || status==502 || status==503 || status==504))
))]
fn retry_read(attempt: u8, status: u16, limited: bool, interrupted: bool) -> bool {
    attempt < 3
        && (limited
            || (status == 0 && interrupted)
            || status == 404
            || status == 408
            || status == 500
            || status == 502
            || status == 503
            || status == 504)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
   ok == (explicit_retry && attempt < 4 && seconds > 0)
))]
fn retry_post(explicit_retry: bool, attempt: u8, seconds: u64) -> bool {
    explicit_retry && attempt < 4 && seconds > 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
   ok == (status==200 && validator && size<=4194304)
))]
fn cache_page(status: u16, validator: bool, size: usize) -> bool {
    status == 200 && validator && size <= 4 * 1024 * 1024
}

#[cfg_attr(verus_keep_ghost,verus_spec(all => ensures all == (runs > 80)))]
fn all_pages(runs: usize) -> bool {
    runs > 80
}

#[cfg_attr(verus_keep_ghost,verus_spec(pause => ensures pause == (!completed && wait)))]
fn wave_pause(completed: bool, wait: bool) -> bool {
    !completed && wait
}

#[cfg_attr(verus_keep_ghost,verus_spec(valid => ensures valid == (count>0 && (matrix || count==1))))]
fn group_count(count: usize, matrix: bool) -> bool {
    count != 0 && (matrix || count == 1)
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn tag_prefix(bytes: Seq<u8>) -> int {
        if bytes.len() >= 2 && bytes[0]==87 && bytes[1]==47 { 2 } else { 0 }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(start => ensures
    start == tag_prefix(tag@),
    start <= tag@.len(),
))]
fn validator_start(tag: &[u8]) -> usize {
    if tag.len() >= 2 && tag[0] == 87 && tag[1] == 47 {
        2
    } else {
        0
    }
}

// The same bytes appear in If-None-Match. Only a quoted entity tag, optionally
// weak, may reach that header. A space, embedded quote or control byte is invalid.
#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == ({
        let start:int=tag_prefix(tag@);
        tag@.len()>=start+2 && tag@[start]==34 && tag@[tag@.len()-1]==34 &&
          (forall|i:int| start < i < tag@.len()-1 ==>
            (#[trigger] tag@[i]) == 33 || 35 <= tag@[i] <= 126)
    })
))]
fn validator(tag: &[u8]) -> bool {
    let start = validator_start(tag);
    if tag.len() - start < 2 || tag[start] != 34 || tag[tag.len() - 1] != 34 {
        return false;
    }
    let mut i = start + 1;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant start == tag_prefix(tag@), start < i < tag.len(),tag.len()>=start+2,
            tag@[start as int]==34, tag@[tag@.len()-1]==34,
            forall|j:int| start < j < i ==> (#[trigger] tag@[j])==33 || 35<=tag@[j]<=126,
        decreases tag.len()-i,
    ))]
    while i < tag.len() - 1 {
        let byte = tag[i];
        if byte != 33 && (byte < 35 || byte > 126) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(equal => ensures
    equal == ({
        let a:int=tag_prefix(saved@);
        let b:int=tag_prefix(next@);
        saved@.len()-a==next@.len()-b &&
        (forall|i:int|0<=i<saved@.len()-a ==> (#[trigger] saved@[a+i]) == next@[b+i])
    })
))]
fn same_validator(saved: &[u8], next: &[u8]) -> bool {
    let a = validator_start(saved);
    let b = validator_start(next);
    let length = saved.len() - a;
    if length != next.len() - b {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant a == tag_prefix(saved@), b == tag_prefix(next@), i<=length,length==saved.len()-a,length==next.len()-b,
          forall|j:int|0<=j<i ==> (#[trigger] saved@[a+j])==next@[b+j],
        decreases length-i,
    ))]
    while i < length {
        if saved[a + i] != next[b + i] {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out == if limited {
        if attempt==0 {60u64} else if attempt==1 {120u64} else {240u64}
    } else {
        if attempt==0 {1u64} else if attempt==1 {2u64} else {4u64}
    }
))]
fn read_backoff(attempt: u8, limited: bool) -> u64 {
    let seconds = if attempt == 0 {
        1
    } else if attempt == 1 {
        2
    } else {
        4
    };
    if limited { 60 * seconds } else { seconds }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok == (!conditional || !pages)))]
fn allow_conditional(pages: bool, conditional: bool) -> bool {
    !(pages && conditional)
}

#[cfg_attr(verus_keep_ghost,verus_spec(state => ensures
    (state == Some(true)) == (recognized && confirmed > 0),
    (state == Some(false)) == (!(recognized && confirmed > 0) && rejected),
    state.is_none() == (!(recognized && confirmed > 0) && !rejected)
))]
fn dispatch_decision(recognized: bool, confirmed: u64, rejected: bool) -> Option<bool> {
    if recognized && confirmed > 0 {
        Some(true)
    } else if rejected {
        Some(false)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn ends_header(bytes: Seq<u8>, i: int) -> bool {
        0 <= i && i+1 < bytes.len() && bytes[i] == 10 &&
            (bytes[i+1] == 10 ||
             (i+2 < bytes.len() && bytes[i+1] == 13 && bytes[i+2] == 10))
    }
}

// gh can emit LF or CRLF. Match the first empty line, including when the
// artifact itself contains a later CRLF separator. A trailing CR in the last
// header is removed by the same whitespace trimming as for the other lines.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match result {
        None => forall|j:int| 0 <= j < bytes@.len() ==> !ends_header(bytes@,j),
        Some((pos,body)) => ends_header(bytes@,pos as int)
            && (forall|j:int| 0 <= j < pos ==> !ends_header(bytes@,j))
            && pos < body <= bytes@.len()
            && ((bytes@[pos+1] == 10 && body == pos+2) ||
                (bytes@[pos+1] == 13 && body == pos+3)),
    }
))]
fn first_empty_line(bytes: &[u8]) -> Option<(usize, usize)> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i <= bytes.len(), forall|j:int| 0<=j<i ==> !ends_header(bytes@,j),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        if bytes[i] == 10 && bytes.len() - i >= 2 {
            if bytes[i + 1] == 10 {
                return Some((i, i + 2));
            }
            if bytes[i + 1] == 13 && bytes.len() - i >= 3 && bytes[i + 2] == 10 {
                return Some((i, i + 3));
            }
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (digits@.len() > 0 && (forall|i:int| 0<=i<digits@.len() ==> 48 <= (#[trigger] digits@[i]) <= 57))
))]
fn decimal_hint(digits: &[u8]) -> bool {
    if digits.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=digits.len(), digits.len()>0,
            forall|j:int|0<=j<i ==> 48 <= (#[trigger] digits@[j]) <= 57,
        decreases digits.len()-i,
    ))]
    while i < digits.len() {
        if digits[i] < 48 || digits[i] > 57 {
            return false;
        }
        i += 1;
    }
    true
}

// The transport observes one POST and its pinned classifier. Only the verified
// controller can issue a second request. The observation log is ghost state.
struct Observation {
    run: bool,
    id: u64,
    reject: bool,
    retry: bool,
    seconds: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
enum DispatchEvent {
    Sent(u8, Option<Observation>),
    Slept(u64),
}

trait DispatchPost {
    spec fn events(&self) -> Seq<DispatchEvent>;
    fn issue(&mut self, attempt:u8) -> (reply:Option<Observation>)
        ensures final(self).events() == old(self).events().push(DispatchEvent::Sent(attempt, reply));
    fn wait(&mut self, seconds:u64)
        ensures final(self).events() == old(self).events().push(DispatchEvent::Slept(seconds));
}

spec fn submission(log: Seq<DispatchEvent>, pos:int, attempt:int, out: Result<Option<u64>,()>) -> bool
    decreases 5-attempt
{
    1 <= attempt <= 4 && 0 <= pos < log.len() &&
    match log[pos] {
        DispatchEvent::Sent(i,obs) => i == attempt && match obs {
            None => pos+1 == log.len() && out == Err(()),
            Some(r) => if r.run && r.id > 0 {
                pos+1 == log.len() && out == Ok(Some(r.id))
            } else if r.reject {
                pos+1 == log.len() && out == Err(())
            } else if r.retry && r.seconds > 0 && attempt < 4 {
                pos+1 < log.len() && log[pos+1] == DispatchEvent::Slept(r.seconds) &&
                submission(log,pos+2,attempt+1,out)
            } else {
                pos+1 == log.len() && out == Ok(None)
            },
        },
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait DispatchPost {
    fn issue(&mut self, attempt: u8) -> Option<Observation>;
    fn wait(&mut self, seconds: u64);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires 1 <= attempt <= 4,
    ensures
        final(io).events().take(old(io).events().len() as int) == old(io).events(),
        old(io).events().len() < final(io).events().len() <= old(io).events().len()+2*(4-attempt)+1,
        submission(final(io).events(),old(io).events().len() as int,attempt as int,out),
    decreases 5-attempt,
))]
fn submit_attempt<T: DispatchPost>(io: &mut T, attempt: u8) -> Result<Option<u64>, ()> {
    let Some(r) = io.issue(attempt) else {
        return Err(());
    };
    match dispatch_decision(r.run, r.id, r.reject) {
        Some(true) => return Ok(Some(r.id)),
        Some(false) => return Err(()),
        None => {}
    }
    if !retry_post(r.retry, attempt, r.seconds) {
        return Ok(None);
    }
    io.wait(r.seconds);
    let result = submit_attempt(io, attempt + 1);
    #[cfg(verus_keep_ghost)]
    proof! {
        let before=io.events().take(old(io).events().len() as int+2);
        assert(io.events()[before.len()-1] == before[before.len()-1]);
        assert(io.events()[before.len()-2] == before[before.len()-2]);
        assert(submission(io.events(), before.len() as int,attempt+1,result));
        assert(submission(io.events(), before.len()-2, attempt as int, result));
    }
    result
}

// Only the external reader, serde_json decoder and two file destinations are
// trusted. Log both the bytes and any failure at the step where it occurred.
#[cfg(verus_keep_ghost)]
verus! {
enum ReadStep<E>{
    Read(bool,Result<Vec<u8>,E>),
    Decode(Vec<u8>,Result<(Vec<u8>,Vec<u8>),E>),
    Save(bool,Vec<u8>,Result<(),E>),
}
trait ReaderIo {
    type Error;
    spec fn steps(&self) -> Seq<ReadStep<Self::Error>>;
    fn load(&mut self, resume:bool) -> (r:Result<Vec<u8>,Self::Error>)
        ensures final(self).steps()==old(self).steps().push(ReadStep::Read(resume,r));
    fn decode(&mut self, bytes: Vec<u8>)->(r:Result<(Vec<u8>,Vec<u8>),Self::Error>)
        ensures final(self).steps()==old(self).steps().push(ReadStep::Decode(bytes,r));
    fn write(&mut self, plan:bool, bytes: Vec<u8>)->(r:Result<(),Self::Error>)
        ensures final(self).steps()==old(self).steps().push(ReadStep::Save(plan,bytes,r));
}

spec fn read_trace<E>(events:Seq<ReadStep<E>>,start:int,resume:bool,out:Result<(),E>)->bool{
    let n=events.len()-start;
    0<=start && n>=1 && match events[start] {
        ReadStep::Read(flag,result) => flag==resume && match result {
            Err(e)=> n==1 && out==Err(e),
            Ok(data)=> if !resume {
                n==2 && events[start+1]==ReadStep::Save(false,data,out)
            }else{
                n>=2 && match events[start+1] {
                    ReadStep::Decode(wire,pair)=>wire==data && match pair {
                        Err(e)=>n==2 && out==Err(e),
                        Ok((plan,pending))=>n>=3 && match events[start+2]{
                            ReadStep::Save(is_plan,bytes,saved)=> is_plan && bytes==plan && match saved {
                                Err(e)=>n==3 && out==Err(e),
                                Ok(())=> n==4 && events[start+3]==ReadStep::Save(false,pending,out),
                            },
                            _=>false,
                        },
                    },
                    _=>false,
                }
            },
        },
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ReaderIo {
    type Error;
    fn load(&mut self, resume: bool) -> Result<Vec<u8>, Self::Error>;
    fn decode(&mut self, bytes: Vec<u8>) -> Result<(Vec<u8>, Vec<u8>), Self::Error>;
    fn write(&mut self, plan: bool, bytes: Vec<u8>) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures read_trace(final(io).steps(),old(io).steps().len() as int,resume,out)
))]
fn persist_reader<R: ReaderIo>(io: &mut R, resume: bool) -> Result<(), R::Error> {
    let bytes = io.load(resume)?;
    if !resume {
        return io.write(false, bytes);
    }
    let (plan, pending) = io.decode(bytes)?;
    io.write(true, plan)?;
    io.write(false, pending)
}

// test-compiler-release-coordinator: only missing results can be retried.
// A ticket binds the selected id to the complete metadata observation used
// by compiler-result-artifact. An error is terminal at either step.
#[cfg(verus_keep_ghost)]
verus! {
enum ArtifactEvent<T,D,E> {
    List(Result<Option<T>,E>),
    Wait(u64),
    Read(T,Result<D,E>),
}
trait ArtifactIo {
    type Ticket;
    type Data;
    type Error;
    spec fn log(&self) -> Seq<ArtifactEvent<Self::Ticket,Self::Data,Self::Error>>;
    fn lookup(&mut self)->(r:Result<Option<Self::Ticket>,Self::Error>)
        ensures final(self).log()==old(self).log().push(ArtifactEvent::List(r));
    fn read(&mut self,ticket:Self::Ticket)->(r:Result<Self::Data,Self::Error>)
        ensures final(self).log()==old(self).log().push(ArtifactEvent::Read(ticket,r));
    fn delay(&mut self,seconds:u64)
        ensures final(self).log()==old(self).log().push(ArtifactEvent::Wait(seconds));
}
spec fn result_trace<T,D,E>(log:Seq<ArtifactEvent<T,D,E>>,start:int,attempt:int,out:Result<Option<D>,E>)->bool
    decreases 4-attempt
{
    0<=start<log.len() && 0<=attempt<=3 &&
    match log[start] {
        ArtifactEvent::List(Err(e))=>start+1==log.len() && out==Err(e),
        ArtifactEvent::List(Ok(Some(ticket)))=>start+2==log.len() && match log[start+1]{
            ArtifactEvent::Read(t,r)=>t==ticket && match r{
                Err(e)=>out==Err(e),
                Ok(data)=>out==Ok(Some(data)),
            },
            _=>false,
        },
        ArtifactEvent::List(Ok(None))=> if attempt==3{
            log.len()==start+1 && out==Ok(None)
        }else{
            start+1<log.len() && log[start+1]==ArtifactEvent::Wait(if attempt==0{2u64}else if attempt==1{4u64}else{8u64}) &&
            result_trace(log,start+2,attempt+1,out)
        },
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ArtifactIo {
    type Ticket;
    type Data;
    type Error;
    fn lookup(&mut self) -> Result<Option<Self::Ticket>, Self::Error>;
    fn read(&mut self, ticket: Self::Ticket) -> Result<Self::Data, Self::Error>;
    fn delay(&mut self, seconds: u64);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires attempt<=3,
    ensures
        final(io).log().take(old(io).log().len() as int)==old(io).log(),
        old(io).log().len()<final(io).log().len()<=old(io).log().len()+2*(4-attempt),
        result_trace(final(io).log(),old(io).log().len() as int,attempt as int,out),
    decreases 4-attempt,
))]
fn fetch_result<T: ArtifactIo>(io: &mut T, attempt: u8) -> Result<Option<T::Data>, T::Error> {
    if let Some(ticket) = io.lookup()? {
        return Ok(Some(io.read(ticket)?));
    }
    if attempt == 3 {
        return Ok(None);
    }
    io.delay(if attempt == 0 {
        2
    } else if attempt == 1 {
        4
    } else {
        8
    });
    let result = fetch_result(io, attempt + 1);
    #[cfg(verus_keep_ghost)]
    proof! {
        let before=io.log().take(old(io).log().len() as int+2);
        assert(io.log()[before.len()-1]==before[before.len()-1]);
        assert(io.log()[before.len()-2]==before[before.len()-2]);
        assert(result_trace(io.log(),before.len() as int,attempt+1,result));
        assert(result_trace(io.log(),before.len()-2,attempt as int,result));
    }
    result
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn quota_seconds(reset:Option<u64>, now:i64)->int {
        match reset {
            None=>0,
            Some(epoch)=> {
                let next = if epoch == u64::MAX {epoch as int} else {epoch+1};
                let current = if now < 0 {0int} else {now as int};
                if next > current {next-current}else{0int}
            },
        }
    }
    spec fn suggested_seconds(base:u64,hint:Option<u64>,date:Option<i64>,now:i64)->int {
        match hint {
            Some(n)=>if n==0 {1int} else {n as int},
            None=>match date {
                None=>base as int,
                Some(epoch)=>if epoch-now<=1 {1int}
                    else if epoch-now > i64::MAX {i64::MAX as int}else{epoch-now},
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(seconds => ensures
    !limited ==> seconds == base,
    limited ==> seconds == ({
        let wait=suggested_seconds(base,hint,date,now);
        let reset_delay=quota_seconds(reset,now);
        if wait>reset_delay { wait }else{ reset_delay }
    }),
))]
fn read_delay(
    base: u64,
    limited: bool,
    hint: Option<u64>,
    date: Option<i64>,
    reset: Option<u64>,
    now: i64,
) -> u64 {
    if !limited {
        return base;
    }
    let seconds = match hint {
        Some(n) => {
            if n == 0 {
                1
            } else {
                n
            }
        }
        None => match date {
            None => base,
            Some(epoch) => {
                let d = epoch as i128 - now as i128;
                if d < 1 {
                    1
                } else if d > i64::MAX as i128 {
                    i64::MAX as u64
                } else {
                    d as u64
                }
            }
        },
    };
    if let Some(epoch) = reset {
        let current = if now < 0 { 0 } else { now as u64 };
        let next = if epoch == u64::MAX { epoch } else { epoch + 1 };
        let remaining = if next > current { next - current } else { 0 };
        if remaining > seconds {
            return remaining;
        }
    }
    seconds
}

#[cfg_attr(verus_keep_ghost,verus_spec(parse => ensures
    parse == (!pages && bytes@.len()>=5 && bytes@[0]==72 && bytes@[1]==84 &&
        bytes@[2]==84 && bytes@[3]==80 && bytes@[4]==47)
))]
fn included_headers(bytes: &[u8], pages: bool) -> bool {
    !pages
        && bytes.len() >= 5
        && bytes[0] == b'H'
        && bytes[1] == b'T'
        && bytes[2] == b'T'
        && bytes[3] == b'P'
        && bytes[4] == b'/'
}
#[cfg_attr(verus_keep_ghost,verus_spec(time => ensures
    time.is_none() == (now < i64::MIN + 60),
    time matches Some(t) ==> t == now-60
))]
fn dispatch_window(now: i64) -> Option<i64> {
    if now < i64::MIN + 60 {
        None
    } else {
        Some(now - 60)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
    code.is_some() == (!before && !after && text@.len()==3 &&
        (forall|i:int| 0 <= i < 3 ==> 48 <= (#[trigger] text@[i]) <= 57)),
    code matches Some(n) ==> n == (text@[0]-48)*100+(text@[1]-48)*10+(text@[2]-48),
))]
fn http_digits(text: &[u8], before: bool, after: bool) -> Option<u16> {
    if before || after || text.len() != 3 || !decimal_hint(text) {
        return None;
    }
    Some(u16::from(text[0] - 48) * 100 + u16::from(text[1] - 48) * 10 + u16::from(text[2] - 48))
}

enum NumberingError {
    MissingScope,
    Overflow,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures
        out is Ok <==> (groups.len()==scopes.len() && serial+groups.len()<=u64::MAX),
        (out==Err(NumberingError::MissingScope)) == (groups.len()!=scopes.len()),
        (out==Err(NumberingError::Overflow)) == (groups.len()==scopes.len() && serial+groups.len()>u64::MAX),
        out matches Ok(rows) ==> rows.len()==groups.len()
            && forall|i:int| 0<=i<rows.len() ==>
                (#[trigger] rows@[i])==((serial+i+1) as u64,groups@[i].0,groups@[i].1,scopes@[i]),
))]
fn number_batches<P, V, S>(
    serial: u64,
    groups: Vec<(P, V)>,
    scopes: Vec<S>,
) -> Result<Vec<(u64, P, V, S)>, NumberingError> {
    if !complete_scopes(groups.len(), scopes.len()) {
        return Err(NumberingError::MissingScope);
    }
    if groups.len() as u64 > u64::MAX - serial {
        return Err(NumberingError::Overflow);
    }
    let mut g = groups;
    let mut s = scopes;
    let mut rows = Vec::with_capacity(g.len());
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            groups.len()==scopes.len(), serial+groups.len()<=u64::MAX,
            g.len()==s.len(), g.len()+rows.len()==groups.len(),
            g@==groups@.take(g.len() as int),s@==scopes@.take(s.len() as int),
            forall|i:int| 0<=i<rows.len() ==> {
                let j=groups.len()-1-i;
                (#[trigger] rows@[i])==((serial+j+1) as u64,groups@[j].0,groups@[j].1,scopes@[j])
            },
        decreases g.len(),
    ))]
    while !g.is_empty() {
        let batch = serial + g.len() as u64;
        let (phase, values) = g.pop().unwrap();
        let scope = s.pop().unwrap();
        rows.push((batch, phase, values, scope));
    }
    rows.reverse();
    Ok(rows)
}

#[cfg(verus_keep_ghost)]
verus! {
trait OutputWire: Sized {
    spec fn field(&self,name:Seq<char>)->Option<Self>;
    fn same(&self,other:&Self,name:&str)->(equal:bool)
        ensures equal==(self.field(name@)==other.field(name@));
}
spec fn compatible<T:OutputWire>(pair:(bool,&T,&T))->bool {
    let (context,a,b)=pair;
    a.field("sha256"@)==b.field("sha256"@) && a.field("bytes"@)==b.field("bytes"@) &&
    (!context || (a.field("cache_id"@)==b.field("cache_id"@) && a.field("version"@)==b.field("version"@)))
}
spec fn compatible_batch<T:OutputWire>(pairs:Seq<(bool,&T,&T)>)->bool {
    forall|i:int| 0<=i<pairs.len() ==> compatible(#[trigger] pairs[i])
}
enum BatchAction<E> {
    Validate(Seq<char>,Result<(),E>),
    Lanes(Result<(),E>),
    Bound(Result<(),E>),
    Units(Result<(),E>),
}
trait BatchIo {
    type Error;
    type Row:OutputWire;
    spec fn actions(&self) -> Seq<BatchAction<Self::Error>>;
    spec fn overlap(&self)->Seq<(bool,&Self::Row,&Self::Row)>;
    spec fn conflict_error()->Self::Error;
    fn conflict()->(e:Self::Error) ensures e==Self::conflict_error();
    fn overlaps(&self)->(v:Vec<(bool,&Self::Row,&Self::Row)>) ensures v@==self.overlap();
    fn validate(&mut self, phase:&str)->(r:Result<(),Self::Error>)
        ensures final(self).actions()==old(self).actions().push(BatchAction::Validate(phase@,r)),
            final(self).overlap()==old(self).overlap();
    fn record_lanes(&mut self)->(r:Result<(),Self::Error>)
        ensures final(self).actions()==old(self).actions().push(BatchAction::Lanes(r));
    fn bind_workers(&mut self)->(r:Result<(),Self::Error>)
        requires compatible_batch(old(self).overlap()),
        ensures final(self).actions()==old(self).actions().push(BatchAction::Bound(r)),
            final(self).overlap()==old(self).overlap();
    fn record_units(&mut self)->(r:Result<(),Self::Error>)
        requires compatible_batch(old(self).overlap()),
        ensures final(self).actions()==old(self).actions().push(BatchAction::Units(r));
}
}
#[cfg(not(verus_keep_ghost))]
trait OutputWire {
    fn same(&self, other: &Self, name: &str) -> bool;
}
#[cfg(not(verus_keep_ghost))]
trait BatchIo {
    type Error;
    type Row: OutputWire;
    fn conflict() -> Self::Error;
    fn overlaps(&self) -> Vec<(bool, &Self::Row, &Self::Row)>;
    fn validate(&mut self, phase: &str) -> Result<(), Self::Error>;
    fn record_lanes(&mut self) -> Result<(), Self::Error>;
    fn bind_workers(&mut self) -> Result<(), Self::Error>;
    fn record_units(&mut self) -> Result<(), Self::Error>;
}

// A refresh may already have supplied a still-running job's output to a child.
// Legacy units can move between parts. Contextual units bind the worker address,
// while physical shards may provide the same output at another location.
#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok==compatible_batch(pairs@)))]
fn compatible_outputs<T: OutputWire>(pairs: &[(bool, &T, &T)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=pairs.len(),
            forall|j:int| 0<=j<i ==> compatible(#[trigger] pairs@[j]),
        decreases pairs.len()-i,
    ))]
    while i < pairs.len() {
        let (context, previous, next) = pairs[i];
        if !previous.same(next, "sha256")
            || !previous.same(next, "bytes")
            || (context && (!previous.same(next, "cache_id") || !previous.same(next, "version")))
        {
            return false;
        }
        i += 1;
    }
    true
}

// Keep the publisher's original diagnostic first. Check every overlap before
// adding any new member of a late batch.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures ({
        let log=old(io).actions();
        let checked=log.push(BatchAction::Validate(phase@,Ok(())));
        (out is Err && final(io).actions()==log.push(BatchAction::Validate(phase@,out))) ||
        (if phase@=="shards"@ {final(io).actions()==checked.push(BatchAction::Lanes(out))}
         else if compatible_batch(old(io).overlap()) {
            (out is Err && final(io).actions()==checked.push(BatchAction::Bound(out))) ||
            final(io).actions()==checked.push(BatchAction::Bound(Ok(()))).push(BatchAction::Units(out))
         }
         else {out==Err::<(),T::Error>(T::conflict_error()) && final(io).actions()==checked})
    }),
))]
fn accept_batch<T: BatchIo>(io: &mut T, phase: &str) -> Result<(), T::Error> {
    io.validate(phase)?;
    if phase == "shards" {
        io.record_lanes()
    } else if !compatible_outputs(&io.overlaps()) {
        Err(T::conflict())
    } else {
        io.bind_workers()?;
        io.record_units()
    }
}

enum PageAction {
    Body(Vec<u8>),
    Clear,
    Reject,
    Failure,
}

#[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
    code == if status==0 { reported } else { status },
))]
fn response_code(status: u16, reported: u16) -> u16 {
    if status == 0 { reported } else { status }
}
enum GetReply<D, E> {
    Complete(D),
    Changed(E),
    Failure {
        status: u16,
        limited: bool,
        interrupted: bool,
        seconds: u64,
        error: E,
    },
}

#[cfg(verus_keep_ghost)]
verus! {
enum GetEvent<D,E> {
    Request(u8,Result<GetReply<D,E>,E>),
    Discard,
    Pause(u64,bool),
}
trait GetIo {
    type Data;
    type Error;
    spec fn trace(&self)->Seq<GetEvent<Self::Data,Self::Error>>;
    fn request(&mut self,n:u8)->(r:Result<GetReply<Self::Data,Self::Error>,Self::Error>)
        requires n<=3,
        ensures final(self).trace()==old(self).trace().push(GetEvent::Request(n,r));
    fn clear(&mut self)
        ensures final(self).trace()==old(self).trace().push(GetEvent::Discard);
    fn wait(&mut self,seconds:u64,limited:bool)
        ensures final(self).trace()==old(self).trace().push(GetEvent::Pause(seconds,limited));
}

// A changed validator spends the only reset. Otherwise only a rate rejection
// or transient read failure can advance the attempt number.
spec fn get_history<D,E>(log:Seq<GetEvent<D,E>>, i:int, n:int, saved:bool, out:Result<D,E>) -> bool
    decreases (if saved {8int} else {4int})-n
{
    0<=i<log.len() && 0<=n<=3 && match log[i] {
        GetEvent::Request(a,r) => a==n && match r {
            Err(e)=>i+1==log.len() && out==Err(e),
            Ok(GetReply::Complete(d))=>i+1==log.len() && out==Ok(d),
            Ok(GetReply::Changed(e))=>if saved {
                i+1<log.len() && log[i+1]==GetEvent::Discard && get_history(log,i+2,0,false,out)
            }else {i+1==log.len() && out==Err(e)},
            Ok(GetReply::Failure{status,limited,interrupted,seconds,error}) => {
                if n<3 && (limited || (status==0 && interrupted) || status==404 ||
                    status==408 || status==500 || status==502 || status==503 || status==504) {
                    i+1<log.len() && log[i+1]==GetEvent::Pause(seconds,limited) && get_history(log,i+2,n+1,saved,out)
                }else {i+1==log.len() && out==Err(error)}
            },
        },
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait GetIo {
    type Data;
    type Error;
    fn request(&mut self, n: u8) -> Result<GetReply<Self::Data, Self::Error>, Self::Error>;
    fn clear(&mut self);
    fn wait(&mut self, seconds: u64, limited: bool);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires attempt<=3,
    ensures
        final(io).trace().take(old(io).trace().len() as int)==old(io).trace(),
        old(io).trace().len()<final(io).trace().len()<=old(io).trace().len()+2*((if saved {8int}else{4int})-attempt)-1,
        get_history(final(io).trace(),old(io).trace().len() as int,attempt as int,saved,out),
    decreases (if saved {8int}else{4int})-attempt,
))]
fn get_attempt<T: GetIo>(io: &mut T, attempt: u8, saved: bool) -> Result<T::Data, T::Error> {
    let (next, keep) = match io.request(attempt)? {
        GetReply::Complete(data) => return Ok(data),
        GetReply::Changed(error) => {
            if !saved {
                return Err(error);
            }
            io.clear();
            (0, false)
        }
        GetReply::Failure {
            status,
            limited,
            interrupted,
            seconds,
            error,
        } => {
            if !retry_read(attempt, status, limited, interrupted) {
                return Err(error);
            }
            io.wait(seconds, limited);
            (attempt + 1, saved)
        }
    };
    let out = get_attempt(io, next, keep);
    #[cfg(verus_keep_ghost)]
    proof! {
        let i=old(io).trace().len() as int;
        let before=io.trace().take(i+2);
        assert(io.trace()[i]==before[i]);
        assert(io.trace()[i+1]==before[i+1]);
        assert(get_history(io.trace(),i+2,next as int,keep,out));
        assert(get_history(io.trace(),i,attempt as int,saved,out));
    }
    out
}

struct Saved {
    endpoint: String,
    etag: String,
    body: Vec<u8>,
}
pub struct Api<E> {
    pub exec: E,
    repo: String,
    page: Option<Saved>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E> Api<E> {
    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        out.repo==repo, out.exec==exec, out.page is None,
    ))]
    pub(crate) fn new(repo: String, exec: E) -> Self {
        Self {
            repo,
            exec,
            page: None,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
        ok == (conditional && self.page is Some && self.page->Some_0.endpoint@ == endpoint@),
    ))]
    fn has_validator(&self, endpoint: &str, conditional: bool) -> bool {
        match &self.page {
            Some(page) => conditional && page.endpoint.as_str() == endpoint,
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(
        ensures
            final(self).repo==old(self).repo,final(self).exec==old(self).exec,
            !conditional ==> final(self).page==old(self).page,
            conditional ==> (final(self).page is Some) ==
                (status==200 && valid && body.len()<=4194304),
            conditional && final(self).page is Some ==>
                final(self).page->Some_0.endpoint@==endpoint@ &&
                final(self).page->Some_0.etag@==etag@ &&
                final(self).page->Some_0.body@==body@,
    ))]
    fn remember(
        &mut self,
        conditional: bool,
        status: u16,
        valid: bool,
        endpoint: &str,
        etag: &str,
        body: &Vec<u8>,
    ) {
        if conditional {
            self.page = if cache_page(status, valid, body.len()) {
                Some(Saved {
                    endpoint: endpoint.to_string(),
                    etag: etag.to_string(),
                    body: body.clone(),
                })
            } else {
                None
            };
        }
    }

    // gh may return nonzero for a valid 304. Reuse belongs to the same
    // endpoint and page only. A mismatch must never release the stale body.
    #[cfg_attr(verus_keep_ghost,verus_spec(action => ensures
        final(self).repo==old(self).repo, final(self).exec==old(self).exec,
        status==304 || !success || !conditional ==> final(self).page==old(self).page,
        status!=304 && success && conditional ==> {
            (final(self).page is Some) == (status==200 && valid && body.len()<=4194304)
                && (final(self).page is Some ==> final(self).page->Some_0.endpoint@==endpoint@
                    && final(self).page->Some_0.etag@==etag@
                    && final(self).page->Some_0.body@==body@)
        },
        status!=304 && success ==> action==PageAction::Body(body),
        (action is Failure) == (status!=304 && !success),
        status==304 ==> {
            let hit=conditional && old(self).page is Some && old(self).page->Some_0.endpoint@==endpoint@;
            (action is Reject) == !hit &&
            (action is Clear) == (hit && etag@.len()!=0 && !same) &&
            (hit && (etag@.len()==0 || same) ==> (match action { PageAction::Body(d)=>d@==old(self).page->Some_0.body@,_=>false, }))
        },
    ))]
    fn select_page(
        &mut self,
        endpoint: &str,
        conditional: bool,
        status: u16,
        success: bool,
        etag: &str,
        valid: bool,
        same: bool,
        body: Vec<u8>,
    ) -> PageAction {
        if status == 304 {
            if !self.has_validator(endpoint, conditional) {
                return PageAction::Reject;
            }
            if !etag.is_empty() && !same {
                return PageAction::Clear;
            }
            return PageAction::Body(self.page.as_ref().unwrap().body.clone());
        }
        if !success {
            return PageAction::Failure;
        }
        self.remember(conditional, status, valid, endpoint, etag, &body);
        PageAction::Body(body)
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        ensures final(self).page is None, final(self).repo==old(self).repo,
                final(self).exec==old(self).exec,
    ))]
    fn invalidate(&mut self) {
        self.page = None;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait JobPages {
    type Row;
    type Error;
    spec fn history(&self)->Seq<(u64, Result<(Vec<Self::Row>,bool),Self::Error>)>;
    fn get(&mut self, page:u64)->(r:Result<(Vec<Self::Row>,bool),Self::Error>)
        requires page>0,
        ensures final(self).history()==old(self).history().push((page,r)),
                final(self).history().take(old(self).history().len() as int)==old(self).history();
    fn overflow(&self)->Self::Error;
}
spec fn listed<T,E>(s:Seq<(u64, Result<(Vec<T>,bool),E>)>,n:int)->Seq<T>
    decreases n
{
    if 0<n<=s.len() {
        listed(s,n-1) + match s[n-1].1 {Ok((v,_))=>v@, Err(_)=>Seq::empty()}
    }else {Seq::empty()}
}
spec fn continued<T,E>(s:Seq<(u64, Result<(Vec<T>,bool),E>)>,n:int)->bool {
    0<=n<=s.len() && forall|i:int|0<=i<n ==> {
        let row=#[trigger] s[i];
        row.0==i+1 && row.1 is Ok && row.1->Ok_0.1
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait JobPages {
    type Row;
    type Error;
    fn get(&mut self, page: u64) -> Result<(Vec<Self::Row>, bool), Self::Error>;
    fn overflow(&self) -> Self::Error;
}

// Page retries are inside Api::read. Never expose the prefix of a failed
// listing. In particular an empty 'jobs' array may still have a next link.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires old(io).history().len()==0,
    ensures ({
        let s=final(io).history();
        let i=s.len()-1;
        0<s.len()<=u64::MAX && continued(s,i) && s[i].0==s.len() &&
        match s[i].1 {
            Ok((_,true))=>s.len()==u64::MAX && out is Err,
            Ok((_,false))=>out is Ok && out->Ok_0@==listed(s,s.len() as int),
            Err(e)=>out==Err(e),
        }
    }),
))]
fn collect_jobs<T: JobPages>(io: &mut T) -> Result<Vec<T::Row>, T::Error> {
    let mut page = 1u64;
    let mut jobs = Vec::new();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            page>0, io.history().len()==page-1,
            continued(io.history(),page-1),
            jobs@==listed(io.history(),page-1),
        decreases u64::MAX-page,
    ))]
    loop {
        let reply = io.get(page);
        #[cfg(verus_keep_ghost)]
        proof! {
            let s=io.history();
            let before=s.take(page-1);
            assert(jobs@==listed(before,page-1));
            listed_prefix(before,s,page-1);
            assert(continued(s,page-1));
        }
        let (mut rows, more) = reply?;
        jobs.append(&mut rows);
        if !more {
            return Ok(jobs);
        }
        if page == u64::MAX {
            return Err(io.overflow());
        }
        page += 1;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn listed_prefix<T,E>(a:Seq<(u64,Result<(Vec<T>,bool),E>)>,b:Seq<(u64,Result<(Vec<T>,bool),E>)>,n:int)
    requires 0<=n<=a.len(), a.len()<=b.len(), a==b.take(a.len() as int),
    ensures listed(a,n)==listed(b,n),
    decreases n
{
    if n>0 {
        listed_prefix(a,b,n-1);
        assert(a[n-1]==b[n-1]);
    }
}
}

enum Resolution {
    Found(u64),
    Observe(u64, u64),
}

// The installed compiler_jobs::resolve accepts at most five observations.
// An unconfirmed response must never enter the submit path again.
#[cfg(verus_keep_ghost)]
verus! {
enum ResolutionEvent<E>{
    Post(Result<Option<u64>,E>),
    Decide(u64,Result<Resolution,E>),
    Read(u64,Result<(),E>),
}
trait ChildIo {
    type Error;
    spec fn log(&self)->Seq<ResolutionEvent<Self::Error>>;
    fn dispatch(&mut self)->(r:Result<Option<u64>,Self::Error>)
        ensures final(self).log()==old(self).log().push(ResolutionEvent::Post(r));
    fn resolve(&mut self,n:u64)->(r:Result<Resolution,Self::Error>)
        ensures final(self).log()==old(self).log().push(ResolutionEvent::Decide(n,r));
    fn observe(&mut self,seconds:u64)->(r:Result<(),Self::Error>)
        ensures final(self).log()==old(self).log().push(ResolutionEvent::Read(seconds,r));
    fn invalid(&self)->Self::Error;
}
spec fn lookup_trace<E>(log:Seq<ResolutionEvent<E>>,i:int,n:int,out:Result<u64,E>)->bool
    decreases 5-n
{
    0<=i<log.len() && 0<=n<=5 && match log[i] {
        ResolutionEvent::Decide(p,r)=>p==n && match r {
            Err(e)=>i+1==log.len() && out==Err(e),
            Ok(Resolution::Found(id))=> i+1==log.len() &&
                if n>0 && id>0 {out==Ok(id)}else{out is Err},
            Ok(Resolution::Observe(next,delay))=>
                if n==5 || next!=n+1 || delay==0 {i+1==log.len() && out is Err}
                else {
                    i+1<log.len() && match log[i+1]{
                        ResolutionEvent::Read(s,reply)=>s==delay && match reply {
                            Err(e)=>i+2==log.len() && out==Err(e),
                            Ok(())=>lookup_trace(log,i+2,n+1,out),
                        },
                        _=>false,
                    }
                },
        },
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ChildIo {
    type Error;
    fn dispatch(&mut self) -> Result<Option<u64>, Self::Error>;
    fn resolve(&mut self, n: u64) -> Result<Resolution, Self::Error>;
    fn observe(&mut self, seconds: u64) -> Result<(), Self::Error>;
    fn invalid(&self) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires n<=5,
    ensures
        out is Ok ==> out->Ok_0>0,
        final(io).log().take(old(io).log().len() as int)==old(io).log(),
        old(io).log().len()<final(io).log().len()<=old(io).log().len()+1+2*(5-n),
        lookup_trace(final(io).log(),old(io).log().len() as int,n as int,out),
    decreases 5-n,
))]
fn observe_child<T: ChildIo>(io: &mut T, n: u64) -> Result<u64, T::Error> {
    match io.resolve(n)? {
        Resolution::Found(id) => {
            if n == 0 || id == 0 {
                Err(io.invalid())
            } else {
                Ok(id)
            }
        }
        Resolution::Observe(next, delay) => {
            if n == 5 || next != n + 1 || delay == 0 {
                return Err(io.invalid());
            }
            io.observe(delay)?;
            let out = observe_child(io, next);
            #[cfg(verus_keep_ghost)]
            proof! {
                let i=old(io).log().len() as int;
                let before=io.log().take(i+2);
                assert(io.log()[i]==before[i]);
                assert(io.log()[i+1]==before[i+1]);
                assert(lookup_trace(io.log(),i+2,n+1,out));
                assert(lookup_trace(io.log(),i,n as int,out));
            }
            out
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures
        out is Ok ==> out->Ok_0>0,
        old(io).log().len()<final(io).log().len()<=old(io).log().len()+12,
        ({
            let i=old(io).log().len() as int;
            let log=final(io).log();
            match log[i] {
                ResolutionEvent::Post(Ok(Some(id)))=>i+1==log.len() && if id>0 {out==Ok(id)} else {out is Err},
                ResolutionEvent::Post(Ok(None))=>lookup_trace(log,i+1,0,out),
                ResolutionEvent::Post(Err(e))=>i+1==log.len() && out==Err(e),
                _=>false,
            }
        }),
))]
fn dispatch_child<T: ChildIo>(io: &mut T) -> Result<u64, T::Error> {
    if let Some(id) = io.dispatch()? {
        return if id == 0 { Err(io.invalid()) } else { Ok(id) };
    }
    let out = observe_child(io, 0);
    #[cfg(verus_keep_ghost)]
    proof! {
        let i=old(io).log().len() as int;
        assert(io.log()[i]==io.log().take(i+1)[i]);
    }
    out
}

struct Reply<T> {
    run: bool,
    jobs: bool,
    value: T,
}

#[cfg(verus_keep_ghost)]
verus! {
enum PollEvent<T,E>{
    Inspect(Result<Reply<T>, E>),
    Exact(Result<(), E>),
    Jobs(Result<(), E>),
}
trait JobIo {
    type Data;
    type Error;
    spec fn log(&self) -> Seq<PollEvent<Self::Data,Self::Error>>;
    fn inspect(&mut self) -> (r:Result<Reply<Self::Data>, Self::Error>)
        ensures final(self).log()==old(self).log().push(PollEvent::Inspect(r));
    fn exact(&mut self) -> (r:Result<(), Self::Error>)
        ensures final(self).log()==old(self).log().push(PollEvent::Exact(r));
    fn jobs(&mut self) -> (r:Result<(), Self::Error>)
        ensures final(self).log()==old(self).log().push(PollEvent::Jobs(r));
}
spec fn job_trace<T,E>(log:Seq<PollEvent<T,E>>,i:int,stage:int,out:Result<T,E>)->bool
    decreases 3-stage
{
    0<=i<log.len() && 0<=stage<=2 &&
    match log[i] {
        PollEvent::Inspect(Err(e)) => i+1==log.len() && out==Err(e),
        PollEvent::Inspect(Ok(r)) => {
            if stage==0 && r.run {
                i+1<log.len() && match log[i+1] {
                    PollEvent::Exact(Ok(())) => job_trace(log,i+2,1,out),
                    PollEvent::Exact(Err(e)) => i+2==log.len() && out==Err(e),
                    _=>false,
                }
            } else if stage<2 && r.jobs {
                i+1<log.len() && match log[i+1] {
                    PollEvent::Jobs(Ok(())) => job_trace(log,i+2,2,out),
                    PollEvent::Jobs(Err(e)) => i+2==log.len() && out==Err(e),
                    _=>false,
                }
            } else {i+1==log.len() && out==Ok(r.value)}
        },
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait JobIo {
    type Data;
    type Error;
    fn inspect(&mut self) -> Result<Reply<Self::Data>, Self::Error>;
    fn exact(&mut self) -> Result<(), Self::Error>;
    fn jobs(&mut self) -> Result<(), Self::Error>;
}

// compiler_results checks the listing first. Only the publisher can request an
// exact run, then a job listing. Each additional GET requires a fresh verdict.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures
        final(io).log().take(old(io).log().len() as int)==old(io).log(),
        old(io).log().len()<final(io).log().len()<=old(io).log().len()+5,
        job_trace(final(io).log(),old(io).log().len() as int,0,out),
))]
fn poll_results<T: JobIo>(io: &mut T) -> Result<T::Data, T::Error> {
    #[cfg(verus_keep_ghost)]
    proof! { reveal_with_fuel(job_trace, 3); }
    let mut reply = io.inspect()?;
    if reply.run {
        io.exact()?;
        reply = io.inspect()?;
    }
    if reply.jobs {
        io.jobs()?;
        reply = io.inspect()?;
    }
    Ok(reply.value)
}

// Keep the client state independent of the platform clock. The first POST
// records its own dispatch time and branch.
pub struct WorkflowClient<E, Clock> {
    pub api: Api<E>,
    parent: u64,
    attempt: u64,
    workflow_id: u64,
    branch: String,
    last_dispatch: Option<Clock>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<E, Clock> WorkflowClient<E, Clock> {
    #[cfg_attr(verus_keep_ghost,verus_spec(client => ensures
        client.api==api, client.parent==parent, client.attempt==attempt,
        client.workflow_id==workflow_id, client.branch@.len()==0,
        client.last_dispatch is None,
    ))]
    pub(crate) fn from_api(api: Api<E>, parent: u64, attempt: u64, workflow_id: u64) -> Self {
        Self {
            api,
            parent,
            attempt,
            workflow_id,
            branch: String::new(),
            last_dispatch: None,
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
trait RunsPage: Sized {
    type Row;
    type Error;
    spec fn decoded(&self) -> Result<Seq<Self::Row>, Self::Error>;
    fn take_rows(&mut self) -> (r:Result<Vec<Self::Row>, Self::Error>)
        ensures match r {
            Ok(rows)=>old(self).decoded()==Ok(rows@),
            Err(e)=>old(self).decoded()==Err(e),
        };
}

spec fn workflow_rows<P:RunsPage>(pages:Seq<P>, n:int)->Result<Seq<P::Row>, P::Error>
    decreases n
{
    if 0<n<=pages.len() {
        match workflow_rows(pages,n-1) {
            Err(e)=>Err(e),
            Ok(prefix)=> match pages[n-1].decoded() {
                Ok(rows)=>Ok(prefix+rows),
                Err(e)=>Err(e),
            }
        }
    }else { Ok(Seq::empty()) }
}
proof fn malformed_listing<P:RunsPage>(pages:Seq<P>, n:int, m:int, e:P::Error)
    requires 0<=n<=m<=pages.len(), workflow_rows(pages,n)==Err(e),
    ensures workflow_rows(pages,m)==Err(e),
    decreases m-n
{
    if n<m {malformed_listing(pages,n,m-1,e);}
}
}

#[cfg(not(verus_keep_ghost))]
trait RunsPage {
    type Row;
    type Error;
    fn take_rows(&mut self) -> Result<Vec<Self::Row>, Self::Error>;
}

// Resolve a dispatch against the full listing, including duplicates. Never
// return a partial list if a later page cannot be decoded.
#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    workflow_rows(original@,original@.len() as int)==match out {
        Ok(rows)=>Ok(rows@),
        Err(e)=>Err(e),
    },
))]
fn collect_runs<P: RunsPage>(original: Vec<P>) -> Result<Vec<P::Row>, P::Error> {
    let mut runs = Vec::new();
    let mut i = 0;
    let mut pages = original;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            i<=pages@.len(), pages@.len()==original@.len(),
            forall|k:int|i<=k<original@.len() ==> pages@[k]==original@[k],
            workflow_rows(original@,i as int)==Ok(runs@),
        decreases pages@.len()-i,
    ))]
    while i < pages.len() {
        match pages[i].take_rows() {
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! { malformed_listing(original@,i+1,original@.len() as int,e); }
                return Err(e);
            }
            Ok(mut rows) => runs.append(&mut rows),
        }
        i += 1;
    }
    Ok(runs)
}

#[cfg(verus_keep_ghost)]
verus! {
enum HandoffEvent<F,T,E>{
    Prepare(bool,Result<F,E>),
    Encode(F,u64,u64,Result<(T,Option<String>),E>),
    Upload(F,Seq<char>,Result<(),E>),
}
trait HandoffIo {
    type File;
    type Payload;
    type Error;
    spec fn history(&self)->Seq<HandoffEvent<Self::File,Self::Payload,Self::Error>>;
    fn matrix(&mut self)->(r:Result<Self::File,Self::Error>)
        ensures final(self).history()==old(self).history().push(HandoffEvent::Prepare(true,r));
    fn receipts(&mut self)->(r:Result<Self::File,Self::Error>)
        ensures final(self).history()==old(self).history().push(HandoffEvent::Prepare(false,r));
    fn encode(&mut self,f:&Self::File,inline:u64,limit:u64)->(r:Result<(Self::Payload,Option<String>),Self::Error>)
        ensures final(self).history()==old(self).history().push(HandoffEvent::Encode(*f,inline,limit,r));
    fn upload(&mut self,f:&Self::File,digest:&str)->(r:Result<(),Self::Error>)
        ensures final(self).history()==old(self).history().push(HandoffEvent::Upload(*f,digest@,r));
}
spec fn handoff_history<F,T,E>(log:Seq<HandoffEvent<F,T,E>>,i:int,matrix:bool,out:Result<T,E>)->bool {
    0<=i<log.len() && match log[i] {
        HandoffEvent::Prepare(m,Err(e))=>m==matrix && i+1==log.len() && out==Err(e),
        HandoffEvent::Prepare(m,Ok(file))=> m==matrix && i+1<log.len() && match log[i+1] {
            HandoffEvent::Encode(f,a,b,r)=> f==file && a==67108864 && b==65535 && match r {
                Err(e)=> i+2==log.len() && out==Err(e),
                Ok((p,None))=>i+2==log.len() && out==Ok(p),
                Ok((p,Some(d)))=>i+3==log.len() && match log[i+2] {
                    HandoffEvent::Upload(u,s,status)=>u==file && s==d@ && out==match status {
                        Ok(())=>Ok(p),Err(e)=>Err(e),
                    },
                    _=>false,
                }
            },
            _=>false,
        },
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait HandoffIo {
    type File;
    type Payload;
    type Error;
    fn matrix(&mut self) -> Result<Self::File, Self::Error>;
    fn receipts(&mut self) -> Result<Self::File, Self::Error>;
    fn encode(
        &mut self,
        file: &Self::File,
        inline: u64,
        limit: u64,
    ) -> Result<(Self::Payload, Option<String>), Self::Error>;
    fn upload(&mut self, file: &Self::File, digest: &str) -> Result<(), Self::Error>;
}

// An inline bundle goes straight to dispatch. A referenced bundle must be
// stored successfully under the digest returned for that same file.
#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    final(io).history().take(old(io).history().len() as int)==old(io).history(),
    handoff_history(final(io).history(),old(io).history().len() as int,matrix,out),
))]
fn handoff<H: HandoffIo>(io: &mut H, matrix: bool) -> Result<H::Payload, H::Error> {
    let file = if matrix { io.matrix()? } else { io.receipts()? };
    let (payload, digest) = io.encode(&file, 64 * 1024 * 1024, 65_535)?;
    if let Some(key) = digest {
        io.upload(&file, &key)?;
    }
    Ok(payload)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn absent<K>(s:Seq<(K,bool)>,n:int)->Seq<K>
    decreases n
{
    if 0<n<=s.len() {
        let prefix=absent(s,n-1);
        if s[n-1].1 { prefix } else { prefix.push(s[n-1].0) }
    } else { Seq::empty() }
}
}

// After check-compiler-schedule succeeds, waiting units are exactly the
// required keys missing receipts. Finished lanes are the complement of pending.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out@==absent(observed@,observed.len() as int),
        out.len()<=observed.len(),
        forall|key:K| #[trigger] out@.contains(key) <==> observed@.contains((key,false)),
))]
fn absent_keys<K: Copy>(observed: &[(K, bool)]) -> Vec<K> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            i<=observed.len(), out.len()<=i,
            out@==absent(observed@,i as int),
            forall|key:K| #[trigger] out@.contains(key) <==> observed@.take(i as int).contains((key,false)),
        decreases observed.len()-i,
    ))]
    while i < observed.len() {
        let (key, seen) = observed[i];
        #[cfg(verus_keep_ghost)]
        let previous: Ghost<Seq<K>> = verus_exec_expr!(Ghost(out@));
        if !seen {
            out.push(key);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(observed@.take(i+1)==observed@.take(i as int).push((key,seen)));
            observed@.take(i as int).lemma_push_to_set_commute((key,seen));
            previous@.lemma_push_to_set_commute(key);
            assert forall|k:K| #[trigger] out@.contains(k) <==> observed@.take(i+1).contains((k,false)) by {
                assert(previous@.contains(k)==observed@.take(i as int).contains((k,false)));
                assert(out@.contains(k)==out@.to_set().contains(k));
                assert(previous@.contains(k)==previous@.to_set().contains(k));
                assert(observed@.take(i+1).contains((k,false))==observed@.take(i+1).to_set().contains((k,false)));
                assert(observed@.take(i as int).contains((k,false))==observed@.take(i as int).to_set().contains((k,false)));
                assert(observed@.take(i+1).contains((k,false)) ==
                    (observed@.take(i as int).contains((k,false)) || (k==key && !seen)));
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(observed@.take(i as int)==observed@);}
    out
}

enum Selection<'a> {
    Lane(u64),
    Unit(&'a str),
}

#[cfg(verus_keep_ghost)]
verus! {
trait WireKey {
    spec fn number(&self)->Option<u64>;
    spec fn text(&self)->Option<Seq<char>>;
    fn lane_id(&self)->(r:Option<u64>) ensures r==self.number();
    fn unit_id(&self)->(r:Option<&str>) ensures match r {Some(s)=>self.text()==Some(s@),None=>self.text() is None};
}
spec fn selected<T:WireKey>(shards:bool, value:&T, item:&Selection)->bool {
    match item {
        Selection::Lane(n)=>shards && value.number()==Some(*n),
        Selection::Unit(s)=>!shards && value.text()==Some(s@),
    }
}
spec fn valid_items<T:WireKey>(shards:bool, values:Seq<T>, items:Seq<Selection>)->bool {
    items.len()==values.len() && forall|i:int| #![trigger items[i]] 0<=i<items.len() ==>
        selected(shards,&values[i],&items[i])
}
spec fn decode_fault<T:WireKey>(shards:bool,values:Seq<T>,why:Seq<char>)->bool {
    exists|j:int| 0<=j<values.len() && {
        let v=#[trigger] values[j];
        if shards {v.number() is None && why=="invalid compiler lane"@}
        else {v.text() is None && why=="invalid compiler unit"@}
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait WireKey {
    fn lane_id(&self) -> Option<u64>;
    fn unit_id(&self) -> Option<&str>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures match out {
        Ok(items)=>valid_items(phase@=="shards"@,values@,items@),
        Err(e)=>decode_fault(phase@=="shards"@,values@,e@),
    },
))]
fn batch_keys<'a, T: WireKey>(
    phase: &str,
    values: &'a [T],
) -> Result<Vec<Selection<'a>>, &'static str> {
    let shards = phase == "shards";
    let mut items = Vec::with_capacity(values.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=values.len(), items.len()==i, shards==(phase@=="shards"@),
            forall|k:int| #![trigger items@[k]] 0<=k<i ==> selected(shards,&values@[k],&items@[k]),
        decreases values.len()-i,
    ))]
    while i < values.len() {
        let value = &values[i];
        if shards {
            let Some(id) = value.lane_id() else {
                #[cfg(verus_keep_ghost)]
                proof! {assert(values@[i as int].number() is None);}
                return Err("invalid compiler lane");
            };
            items.push(Selection::Lane(id));
        } else {
            let Some(key) = value.unit_id() else {
                #[cfg(verus_keep_ghost)]
                proof! {assert(values@[i as int].text() is None);}
                return Err("invalid compiler unit");
            };
            items.push(Selection::Unit(key));
        }
        i += 1;
    }
    Ok(items)
}

// Only after every numbered group has decoded may any waiting entry be removed.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures match out {
        Ok(rows)=>rows.len()==groups.len() &&
            forall|j:int| 0<=j<groups.len()==>valid_items(groups@[j].1@=="shards"@,groups@[j].2@,(#[trigger] rows@[j])@),
        Err(e)=>exists|j:int|0<=j<groups.len() && decode_fault((#[trigger] groups@[j]).1@=="shards"@,groups@[j].2@,e@),
    },
))]
fn assignment_keys<T: WireKey>(
    groups: &[(u64, String, Vec<T>, T)],
) -> Result<Vec<Vec<Selection<'_>>>, &'static str> {
    let mut rows = Vec::with_capacity(groups.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=groups.len(),rows.len()==i,
            forall|j:int|0<=j<i==>valid_items(groups@[j].1@=="shards"@,groups@[j].2@,(#[trigger] rows@[j])@),
        decreases groups.len()-i,
    ))]
    while i < groups.len() {
        let (_, phase, values, _) = &groups[i];
        let keys = batch_keys(phase, values)?;
        rows.push(keys);
        i += 1;
    }
    Ok(rows)
}

#[cfg(verus_keep_ghost)]
verus! {
trait ScopeWire:WireKey+Sized {
    type Object;
    spec fn entries(map:&Self::Object)->Map<Seq<char>,Self>;
    spec fn items(&self)->Option<Seq<Self>>;
    spec fn encoded(map:Map<Seq<char>,Self>)->Self;

    fn list(&self)->(r:Option<&[Self]>)
        ensures match r { Some(v)=>self.items()==Some(v@), None=>self.items() is None };
    fn empty()->(m:Self::Object) ensures Self::entries(&m)==Map::empty();
    fn has(m:&Self::Object,k:&str)->(ok:bool) ensures ok==Self::entries(m).contains_key(k@);
    fn copy_one(dest:&mut Self::Object,source:&Self::Object,key:&str)
        requires Self::entries(source).contains_key(key@),
        ensures Self::entries(final(dest))==Self::entries(old(dest)).insert(key@,Self::entries(source)[key@]);
    fn object(m:Self::Object)->(r:Self) ensures r==Self::encoded(Self::entries(&m));
}

spec fn scope_prefix<T:ScopeWire>(stock:Map<Seq<char>,T>,keys:Seq<T>,n:int)->Option<Map<Seq<char>,T>>
    decreases n
{
    if 0<n<=keys.len() {
        match (scope_prefix(stock,keys,n-1),keys[n-1].text()) {
            (Some(m),Some(k))=>if stock.contains_key(k) && !m.contains_key(k) {
                Some(m.insert(k,stock[k]))
            }else {None},
            _=>None,
        }
    }else{Some(Map::empty())}
}
spec fn scope_value<T:ScopeWire>(stock:Map<Seq<char>,T>,keys:&T)->Option<T> {
    match keys.items() {
        None=>None,
        Some(v)=>match scope_prefix(stock,v,v.len() as int){
            Some(m)=>Some(T::encoded(m)), None=>None,
        },
    }
}
proof fn poisoned_scope<T:ScopeWire>(stock:Map<Seq<char>,T>,keys:Seq<T>,i:int,n:int)
    requires 0<=i<=n<=keys.len(),scope_prefix(stock,keys,i) is None,
    ensures scope_prefix(stock,keys,n) is None,
    decreases n-i,
{
    if i<n {poisoned_scope(stock,keys,i,n-1);}
}
}
#[cfg(not(verus_keep_ghost))]
trait ScopeWire: WireKey + Sized {
    type Object;
    fn list(&self) -> Option<&[Self]>;
    fn empty() -> Self::Object;
    fn has(map: &Self::Object, key: &str) -> bool;
    fn copy_one(dest: &mut Self::Object, source: &Self::Object, key: &str);
    fn object(m: Self::Object) -> Self;
}

// A scope is the exact projection of the original receipts, with no invented
// entries and no duplicate keys, even when a duplicate has the same value.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures out==scope_value(T::entries(stock),keys),
))]
fn one_scope<T: ScopeWire>(stock: &T::Object, keys: &T) -> Option<T> {
    let values = keys.list()?;
    let mut projected = T::empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=values.len(), keys.items()==Some(values@),
            scope_prefix(T::entries(stock),values@,i as int)==Some(T::entries(&projected)),
        decreases values.len()-i,
    ))]
    while i < values.len() {
        let Some(key) = values[i].unit_id() else {
            #[cfg(verus_keep_ghost)]
            proof! {poisoned_scope(T::entries(stock),values@,i+1,values.len() as int);}
            return None;
        };
        if !valid_scope(T::has(stock, key), !T::has(&projected, key)) {
            #[cfg(verus_keep_ghost)]
            proof! {poisoned_scope(T::entries(stock),values@,i+1,values.len() as int);}
            return None;
        }
        T::copy_one(&mut projected, stock, key);
        i += 1;
    }
    Some(T::object(projected))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures match wire.items() {
        None=>out==Err::<Vec<T>,&str>("incomplete compiler receipt scopes"),
        Some(v)=> if v.len()!=expected {out==Err::<Vec<T>,&str>("incomplete compiler receipt scopes")}
        else {match out {
            Ok(rows)=> rows.len()==expected && forall|j:int|0<=j<expected ==>
                scope_value(T::entries(stock),&v[j])==Some(#[trigger] rows@[j]),
            Err(e)=> e=="invalid compiler receipt scope" && exists|j:int| #![trigger v[j]] 0<=j<expected &&
                scope_value(T::entries(stock),&v[j]) is None,
        }},
    },
))]
fn project_chunk<T: ScopeWire>(
    stock: &T::Object,
    wire: &T,
    expected: usize,
) -> Result<Vec<T>, &'static str> {
    let Some(scopes) = wire.list() else {
        return Err("incomplete compiler receipt scopes");
    };
    if !complete_scopes(expected, scopes.len()) {
        return Err("incomplete compiler receipt scopes");
    }
    let mut projected = Vec::with_capacity(expected);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=expected,scopes.len()==expected,projected.len()==i,wire.items()==Some(scopes@),
            forall|j:int| 0<=j<i ==> scope_value(T::entries(stock),&scopes@[j])==Some(#[trigger] projected@[j]),
        decreases expected-i,
    ))]
    while i < expected {
        let Some(row) = one_scope(stock, &scopes[i]) else {
            return Err("invalid compiler receipt scope");
        };
        projected.push(row);
        i += 1;
    }
    Ok(projected)
}

#[cfg(verus_keep_ghost)]
verus! {
trait ScopeBatches {
    type Row;
    type Error;
    spec fn total(&self)->nat;
    spec fn result(&self)->Seq<Self::Row>;
    spec fn ranges(&self)->Seq<(usize,usize)>;
    fn read(&mut self,start:usize,end:usize)->(reply:Result<Vec<Self::Row>,Self::Error>)
        requires start<end<=old(self).total(), end-start<=256,
        ensures final(self).total()==old(self).total(),
            final(self).ranges()==old(self).ranges().push((start,end)),
            match reply {
                Err(_)=>final(self).result()==old(self).result(),
                Ok(v)=>v.len()==end-start && final(self).result()==old(self).result()+v@,
            };
}
spec fn ordered_scope_reads(trace:Seq<(usize,usize)>,len:int)->bool {
    forall|j:int| 0<=j<trace.len()==>{
        let r=#[trigger] trace[j];
        r.0==j*256 && r.0<r.1<=len && r.1==if len-r.0>256 {r.0+256} else {len}
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ScopeBatches {
    type Row;
    type Error;
    fn read(&mut self, start: usize, end: usize) -> Result<Vec<Self::Row>, Self::Error>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires old(io).ranges().len()==0,old(io).result().len()==0,old(io).total()==len,
    ensures ordered_scope_reads(final(io).ranges(),len as int),
        match out {
            Ok(rows)=> rows.len()==len && final(io).result()==rows@ &&
                final(io).ranges().len()==(len+255)/256,
            Err(_)=>final(io).ranges().len()>0 &&
                final(io).result().len()==(final(io).ranges().len()-1)*256,
        },
))]
fn collect_scopes<T: ScopeBatches>(io: &mut T, len: usize) -> Result<Vec<T::Row>, T::Error> {
    let mut rows = Vec::with_capacity(len);
    let mut start = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant start<=len, io.total()==len, rows.len()==start,io.result()==rows@,
            ordered_scope_reads(io.ranges(),len as int),
            start<len ==> start==io.ranges().len()*256,
            start==len ==> io.ranges().len()==(len+255)/256,
        decreases len-start,
    ))]
    while start < len {
        let end = if len - start > 256 { start + 256 } else { len };
        let part = io.read(start, end);
        #[cfg(verus_keep_ghost)]
        proof! {assert(ordered_scope_reads(io.ranges(),len as int));}
        rows.append(&mut part?);
        start = end;
    }
    Ok(rows)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn preferred<T:ScopeWire>(old:Map<Seq<char>,T>,fresh:Map<Seq<char>,T>)->Map<Seq<char>,T> {
    Map::new(old.dom()+fresh.dom(),
        |k|if fresh.contains_key(k){fresh[k]}else{old[k]})
}
}

// The publisher selects the keys. Recover exactly those entries from the
// refreshed inventory, falling back to previously validated siblings.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures match out {
        Ok(rows)=>scope_prefix(preferred(T::entries(stock),T::entries(fresh)),values@,values.len() as int)==Some(T::entries(&rows)),
        Err(_)=>scope_prefix(preferred(T::entries(stock),T::entries(fresh)),values@,values.len() as int) is None,
    },
))]
fn recovery_rows<T: ScopeWire>(
    stock: &T::Object,
    fresh: &T::Object,
    values: &[T],
) -> Result<T::Object, &'static str> {
    let mut rows = T::empty();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=values.len(),
            scope_prefix(preferred(T::entries(stock),T::entries(fresh)),values@,i as int)==Some(T::entries(&rows)),
        decreases values.len()-i,
    ))]
    while i < values.len() {
        let Some(key) = values[i].unit_id() else {
            #[cfg(verus_keep_ghost)]
            proof! {poisoned_scope(preferred(T::entries(stock),T::entries(fresh)),values@,i+1,values.len() as int);}
            return Err("invalid compiler unit");
        };
        let source = if T::has(fresh, key) { fresh } else { stock };
        if !valid_scope(T::has(source, key), !T::has(&rows, key)) {
            #[cfg(verus_keep_ghost)]
            proof! {poisoned_scope(preferred(T::entries(stock),T::entries(fresh)),values@,i+1,values.len() as int);}
            return Err("unknown or duplicate recovered receipt");
        }
        T::copy_one(&mut rows, source, key);
        i += 1;
    }
    Ok(rows)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures (out@=="shards"@ <==> exists|i:int| 0<=i<phases.len() && (#[trigger] phases@[i])@=="shards"@),
            out@=="units"@ || out@=="shards"@,
))]
fn recovery_phase(phases: &[&str]) -> &'static str {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=phases.len(),
            forall|j:int| 0<=j<i ==> (#[trigger] phases@[j])@!="shards"@,
        decreases phases.len()-i,
    ))]
    while i < phases.len() {
        if phases[i] == "shards" {
            return "shards";
        }
        i += 1;
    }
    "units"
}

// Carry forward the old output only while a retained worker needs the
// missing input. Its replacement must agree before it can be counted.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures ({
    let m=T::entries(&table);
    let before=preferred(T::entries(saved),T::entries(prior));
    let final_map=T::entries(&out);
    if T::entries(rows).contains_key(dep@) || m.contains_key(dep@) || !before.contains_key(dep@) {
        final_map==m
    } else { final_map==m.insert(dep@,before[dep@]) }
})))]
fn preserve_input<T: ScopeWire>(
    mut table: T::Object,
    dep: &str,
    rows: &T::Object,
    prior: &T::Object,
    saved: &T::Object,
) -> T::Object {
    if !T::has(rows, dep) && !T::has(&table, dep) {
        if T::has(prior, dep) {
            T::copy_one(&mut table, prior, dep);
        } else if T::has(saved, dep) {
            T::copy_one(&mut table, saved, dep);
        }
    }
    table
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires retain.requires((table,)),
    ensures if context && !fresh {retain.ensures((table,),out)} else {out==Ok(table)},
))]
fn retained_inputs<T, E>(
    context: bool,
    fresh: bool,
    table: T,
    retain: impl FnOnce(T) -> Result<T, E>,
) -> Result<T, E> {
    if context && !fresh {
        retain(table)
    } else {
        Ok(table)
    }
}

// Only a retained sibling can still refer to an evicted input. Never make
// the saved output visible to a new receipt or to the dispatch graph.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == if current is Some || fresh {current} else {previous},
))]
fn recovery_parent<'a, T>(
    fresh: bool,
    current: Option<&'a T>,
    previous: Option<&'a T>,
) -> Option<&'a T> {
    if fresh {
        current
    } else {
        parent_row(current, previous)
    }
}

// Decode and bind before installing any part of the snapshot. A valid
// retry-budget error still carries the last good snapshot and its obligations.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|a:&A, prior:&A, saved:&A| #[trigger] bind.requires((a,prior,saved)),
    ensures ({
        let unchanged = *final(receipts)==*old(receipts) && *final(waiting)==*old(waiting)
            && *final(lanes)==*old(lanes) && *final(finished)==*old(finished)
            && *final(evicted)==*old(evicted);
        match decoded {
            Err(e)=>out==Err::<R,E>(e) && unchanged,
            Ok((a,b,c,d,r))=> (out matches Err(e) && unchanged && bind.ensures((&a,old(receipts),old(evicted)),Err(e)))
                || (bind.ensures((&a,old(receipts),old(evicted)),Ok(*final(evicted))) && out==r && *final(receipts)==a &&
                    *final(waiting)==b && *final(lanes)==c && *final(finished)==d),
        }
    }),
))]
fn install_recovery<A, B, C, R, E>(
    receipts: &mut A,
    waiting: &mut B,
    lanes: &mut C,
    finished: &mut C,
    evicted: &mut A,
    decoded: Result<(A, B, C, C, Result<R, E>), E>,
    bind: impl FnOnce(&A, &A, &A) -> Result<A, E>,
) -> Result<R, E> {
    let (a, b, c, d, outcome) = decoded?;
    let saved = bind(&a, receipts, evicted);
    #[cfg(verus_keep_ghost)]
    proof! {assert(bind.ensures((&a,&*receipts,&*evicted),saved));}
    *evicted = saved?;
    *receipts = a;
    *waiting = b;
    *lanes = c;
    *finished = d;
    outcome
}

#[cfg(verus_keep_ghost)]
verus! {
enum RecoveryCall<S,R,E>{
    Check(Result<(),E>),
    Scopes(Result<S,E>),
    Select(Option<S>,Result<R,E>),
}
trait RecoveryIo {
    type Scopes;
    type Reply;
    type Error;
    spec fn trace(&self)->Seq<RecoveryCall<Self::Scopes,Self::Reply,Self::Error>>;
    fn validate(&mut self)->(r:Result<(),Self::Error>)
        ensures final(self).trace()==old(self).trace().push(RecoveryCall::Check(r));
    fn affected(&mut self)->(r:Result<Self::Scopes,Self::Error>)
        ensures final(self).trace()==old(self).trace().push(RecoveryCall::Scopes(r));
    fn select(&mut self,scope:Option<Self::Scopes>)->(r:Result<Self::Reply,Self::Error>)
        ensures final(self).trace()==old(self).trace().push(RecoveryCall::Select(scope,r));
}
spec fn checked_recovery<S,R,E>(log:Seq<RecoveryCall<S,R,E>>,i:int,matrix:bool,out:Result<R,E>)->bool{
    0<=i<log.len() && if matrix {
        match log[i] {
            RecoveryCall::Scopes(Err(e))=>i+1==log.len() && out==Err(e),
            RecoveryCall::Scopes(Ok(s))=>i+2==log.len() && log[i+1]==RecoveryCall::Select(Some(s),out),
            _=>false,
        }
    } else { i+1==log.len() && log[i]==RecoveryCall::Select(None,out) }
}
}
#[cfg(not(verus_keep_ghost))]
trait RecoveryIo {
    type Scopes;
    type Reply;
    type Error;
    fn validate(&mut self) -> Result<(), Self::Error>;
    fn affected(&mut self) -> Result<Self::Scopes, Self::Error>;
    fn select(&mut self, scope: Option<Self::Scopes>) -> Result<Self::Reply, Self::Error>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    ensures ({
        let log=final(io).trace();
        let i=old(io).trace().len() as int;
        log.take(i)==old(io).trace() && i<log.len() &&
        if nonempty {
            match log[i] {
                RecoveryCall::Check(Err(e))=>i+1==log.len() && out==Err(e),
                RecoveryCall::Check(Ok(()))=>checked_recovery(log,i+1,matrix,out),
                _=>false,
            }
        } else {checked_recovery(log,i,matrix,out)}
    }),
))]
fn request_recovery<T: RecoveryIo>(
    io: &mut T,
    nonempty: bool,
    matrix: bool,
) -> Result<T::Reply, T::Error> {
    if nonempty {
        io.validate()?;
    }
    let scope = if matrix { Some(io.affected()?) } else { None };
    io.select(scope)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(s@=="units"@)))]
fn unit_phase(s: &str) -> bool {
    s == "units"
}

#[derive(Clone, Copy)]
struct Limits {
    active: Option<u64>,
    units: u64,
    shards: u64,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.active is None, out.units==3,out.shards==1,
))]
fn initial_limits() -> Limits {
    Limits {
        active: None,
        units: 3,
        shards: 1,
    }
}

// Only a positive CLI number can override its own budget.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out is Some <==> n>0 && (flag@=="--max-active"@ || flag@=="--units-per-batch"@ || flag@=="--shards-per-batch"@),
    out is Some ==> ({
        let r=out->Some_0;
        r.active==(if flag@=="--max-active"@ {Some(n)}else{before.active}) &&
        r.units==(if flag@=="--units-per-batch"@ {n}else{before.units}) &&
        r.shards==(if flag@=="--shards-per-batch"@ {n}else{before.shards})
    }),
))]
fn override_limit(before: Limits, flag: &str, n: u64) -> Option<Limits> {
    if !positive(n) {
        return None;
    }
    if flag == "--max-active" {
        Some(Limits {
            active: Some(n),
            ..before
        })
    } else if flag == "--units-per-batch" {
        Some(Limits { units: n, ..before })
    } else if flag == "--shards-per-batch" {
        Some(Limits {
            shards: n,
            ..before
        })
    } else {
        None
    }
}

enum Destination<P> {
    Prepare(P),
    Dispatch(P),
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out is Ok <==> plan is Some && directory.is_some()==prepare && pending.is_some()!=prepare,
    match out {
        Ok((p,Destination::Prepare(d)))=> prepare && plan==Some(p) && directory==Some(d) && pending is None,
        Ok((p,Destination::Dispatch(q)))=> !prepare && plan==Some(p) && pending==Some(q) && directory is None,
        Err(e)=>e@==if plan is None {"expected --plan"@}else if prepare {"--prepare-only requires --directory"@}
            else {"dispatch requires --pending"@},
    }
))]
fn destination<P>(
    plan: Option<P>,
    prepare: bool,
    directory: Option<P>,
    pending: Option<P>,
) -> Result<(P, Destination<P>), &'static str> {
    if !valid_inputs(
        plan.is_some(),
        prepare,
        directory.is_some(),
        pending.is_some(),
    ) {
        return Err(if plan.is_none() {
            "expected --plan"
        } else if prepare {
            "--prepare-only requires --directory"
        } else {
            "dispatch requires --pending"
        });
    }
    Ok((
        plan.unwrap(),
        if prepare {
            Destination::Prepare(directory.unwrap())
        } else {
            Destination::Dispatch(pending.unwrap())
        },
    ))
}

enum ArgName {
    Plan,
    Directory,
    Pending,
    Limit,
    Unknown,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (out is Plan)==(s@=="--plan"@),
    (out is Directory)==(s@=="--directory"@),
    (out is Pending)==(s@=="--pending"@),
    (out is Limit)==(s@=="--max-active"@ || s@=="--units-per-batch"@ || s@=="--shards-per-batch"@),
))]
fn argument_name(s: &str) -> ArgName {
    if s == "--plan" {
        ArgName::Plan
    } else if s == "--directory" {
        ArgName::Directory
    } else if s == "--pending" {
        ArgName::Pending
    } else if s == "--max-active" || s == "--units-per-batch" || s == "--shards-per-batch" {
        ArgName::Limit
    } else {
        ArgName::Unknown
    }
}

enum Switch {
    Prepare,
    Matrix,
    Local,
    Other,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (out is Prepare)==(raw@=="--prepare-only"@),
    (out is Matrix)==(raw@=="--matrix"@),
    (out is Local)==(raw@=="--local"@),
))]
fn mode_option(raw: &str) -> Switch {
    if raw == "--prepare-only" {
        Switch::Prepare
    } else if raw == "--matrix" {
        Switch::Matrix
    } else if raw == "--local" {
        Switch::Local
    } else {
        Switch::Other
    }
}

// Only preparation creates a directory. A failed creation cannot start a
// publisher, and a dispatch invocation does not perform a preparation read.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires
        match directory {
            Some(path)=> create.requires((&path,)) && prepare.requires((opts,&path)),
            None=>dispatch.requires((opts,)),
        },
    ensures
        match directory {
            Some(path)=> (create.ensures((&path,),Ok(())) && prepare.ensures((opts,&path),out))
                || (out is Err && create.ensures((&path,),out)),
            None=>dispatch.ensures((opts,),out),
        },
))]
pub(crate) fn execute_mode<T, P, E, C, H, D>(
    opts: T,
    directory: Option<P>,
    create: C,
    prepare: H,
    dispatch: D,
) -> Result<(), E>
where
    C: FnOnce(&P) -> Result<(), E>,
    H: FnOnce(T, &P) -> Result<(), E>,
    D: FnOnce(T) -> Result<(), E>,
{
    if let Some(path) = directory {
        create(&path)?;
        prepare(opts, &path)
    } else {
        dispatch(opts)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(parent>0 && attempt>0)))]
pub(crate) fn valid_parent(parent: u64, attempt: u64) -> bool {
    positive(parent) && positive(attempt)
}

type Counts = [usize; 2];

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.0==if total==0 {1000int} else {done*1000/(total as int)},
    out.1<=20,
    out.1==if out.0>=1000 {20int} else {(out.0 as int)/50},
    out.2==total as int-done-flying,
))]
fn bar_values(total: usize, done: usize, flying: usize) -> (u128, usize, i128) {
    let fraction = if total == 0 {
        1000u128
    } else {
        (done as u128) * 1000 / (total as u128)
    };
    let filled = if fraction >= 1000 {
        20
    } else {
        (fraction / 50) as usize
    };
    (
        fraction,
        filled,
        total as i128 - done as i128 - flying as i128,
    )
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.0==seconds/3600, out.1==seconds/60%60,out.2==seconds%60,
    out.1<60,out.2<60,
))]
fn elapsed_hms(seconds: u64) -> (u64, u64, u64) {
    (seconds / 3600, seconds / 60 % 60, seconds % 60)
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes=>ensures
    yes==(previous[0]>next[0] || previous[1]>next[1]),
))]
fn regressed(previous: Counts, next: Counts) -> bool {
    next[0] < previous[0] || next[1] < previous[1]
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(changed||terminal)))]
fn recount(changed: bool, terminal: bool) -> bool {
    changed || terminal
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==(changed||terminal||!recent),
))]
fn emit_due(changed: bool, terminal: bool, recent: bool) -> bool {
    changed || terminal || !recent
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==match state{Some(name)=>name@=="failed"@,None=>false},
))]
fn stopped(state: Option<&str>) -> bool {
    match state {
        Some(name) => name == "failed",
        None => false,
    }
}

type Sample = (u128, Counts);
const SAMPLE_PERIOD: u128 = 30_000_000_000;
const MINUTE: u128 = 60_000_000_000;
const RECENT: u128 = 300_000_000_000;
const WINDOW: u128 = 600_000_000_000;

pub struct Snapshot {
    totals: Counts,
    recovered: Counts,
    counts: Counts,
    pub flying: Counts,
    runs: usize,
    units: usize,
    last: Option<u128>,
    samples: Vec<Sample>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl Snapshot {
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        out.totals==totals, out.recovered==recovered, out.counts==recovered,
        out.flying==[0usize,0usize],out.runs==0,out.units==units,
        out.last is None,out.samples.len()==0,
    ))]
    pub(crate) fn new(totals: Counts, recovered: Counts, units: usize) -> Self {
        Self {
            totals,
            recovered,
            counts: recovered,
            flying: [0, 0],
            runs: 0,
            units,
            last: None,
            samples: Vec::new(),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn keep_samples(log:Seq<Sample>,now:u128)->Seq<Sample>
    decreases log.len()
{
    if log.len()==0 || log[0].0 + WINDOW >= now {log}
    else {keep_samples(log.drop_first(),now)}
}
spec fn appended(log:Seq<Sample>,now:u128,counts:Counts)->Seq<Sample>{
    if log.len()==0 || log.last().0 + SAMPLE_PERIOD <= now {log.push((now,counts))}
    else{log}
}
spec fn sampled(log:Seq<Sample>,now:u128,counts:Counts)->Seq<Sample>{
    if log.len()>0 && (log.last().1[0]>counts[0] || log.last().1[1]>counts[1]) {
        seq![(now,counts)]
    } else {appended(keep_samples(log,now),now,counts)}
}
}

// At most 21 samples survive the original ten-minute window. Keep integer
// timestamps here so age boundaries are independent of display rounding.
#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(samples)@==sampled(old(samples)@,now,counts),
        final(samples).len()>0,final(samples)@[0].0 + WINDOW >= now,
))]
fn sample_progress(samples: &mut Vec<Sample>, now: u128, counts: Counts) {
    if !samples.is_empty() && regressed(samples[samples.len() - 1].1, counts) {
        samples.clear();
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            appended(keep_samples(samples@,now),now,counts)==sampled(old(samples)@,now,counts),
        decreases samples.len(),
    ))]
    while !samples.is_empty() && now.saturating_sub(samples[0].0) > WINDOW {
        samples.remove(0);
    }
    if samples.is_empty() || now.saturating_sub(samples[samples.len() - 1].0) >= SAMPLE_PERIOD {
        samples.push((now, counts));
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires axis<2,
    ensures out==(exists|j:int|0<=j<samples.len() &&
        (#[trigger] samples@[j]).0 + RECENT >= now && samples@[j].1[axis as int]<count),
))]
fn recent_progress(samples: &[Sample], now: u128, axis: usize, count: usize) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=samples.len(),axis<2,
            forall|j:int| 0<=j<i ==> (#[trigger] samples@[j]).0 + RECENT < now || samples@[j].1[axis as int]>=count,
        decreases samples.len()-i,
    ))]
    while i < samples.len() {
        if now.saturating_sub(samples[i].0) <= RECENT && samples[i].1[axis] < count {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires age<=WINDOW,
    ensures
        total==done ==> out==Some(0u128),
        total!=done ==> (out is Some)==(total>done && age>=MINUTE && done>base && recent),
        total>done && out is Some ==> {
            let denom=(done-base)*(MINUTE as int);
            let numer=(total-done)*(age as int);
            denom>0 && out->Some_0==(numer+denom-1)/denom
        },
))]
fn minutes(total: usize, done: usize, base: usize, age: u128, recent: bool) -> Option<u128> {
    if total == done {
        return Some(0);
    }
    if total < done || age < MINUTE || done <= base || !recent {
        return None;
    }
    let remaining = (total - done) as u128;
    let delta = (done - base) as u128;
    #[cfg(verus_keep_ghost)]
    proof! {
       assert(remaining*age<=18446744073709551615int * 600000000000int) by(nonlinear_arith)
         requires remaining<=18446744073709551615int,age<=600000000000int;
    }
    let denom = delta * MINUTE;
    let numer = remaining * age;
    Some((numer + denom - 1) / denom)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match (units,lanes){
        (Some(u),Some(l))=>out==Some(if u>=l{u}else{l}),
        _=> out is None,
    }
))]
fn slower(units: Option<u128>, lanes: Option<u128>) -> Option<u128> {
    let u = units?;
    let l = lanes?;
    Some(if u >= l { u } else { l })
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn predicted(log:Seq<Sample>,now:u128,axis:int,total:usize,done:usize)->Option<int>{
    let age=if now>=log[0].0 {now-log[0].0}else{0};
    let base=log[0].1[axis];
    let recent=exists|j:int|0<=j<log.len() && (#[trigger] log[j]).0 + RECENT>=now && log[j].1[axis]<done;
    if total==done {Some(0)}
    else if total<done || age<MINUTE || done<=base || !recent{None}
    else {
        let denominator=(done-base)*(MINUTE as int);
        Some(((total-done)*age+denominator-1)/denominator)
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires samples@.len()>0, samples@[0].0+WINDOW>=now, axis<2,
    ensures match out{
        Some(n)=>predicted(samples@,now,axis as int,total,count)==Some(n as int),
        None=>predicted(samples@,now,axis as int,total,count) is None,
    },
))]
fn axis_minutes(
    samples: &[Sample],
    now: u128,
    axis: usize,
    total: usize,
    count: usize,
) -> Option<u128> {
    let (start, base) = samples[0];
    minutes(
        total,
        count,
        base[axis],
        now.saturating_sub(start),
        recent_progress(samples, now, axis, count),
    )
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(samples)@==sampled(old(samples)@,now,counts),
    final(samples).len()>0,
    ({
        let a=predicted(final(samples)@,now,0,totals[0],counts[0]);
        let b=predicted(final(samples)@,now,1,totals[1],counts[1]);
        match (a,b){
            (Some(u),Some(l))=>out is Some && out->Some_0==if u>=l{u}else{l},
            _=>out is None,
        }
    })
))]
fn estimate_minutes(
    samples: &mut Vec<Sample>,
    now: u128,
    totals: Counts,
    counts: Counts,
) -> Option<u128> {
    sample_progress(samples, now, counts);
    let units = axis_minutes(samples, now, 0, totals[0], counts[0]);
    let lanes = axis_minutes(samples, now, 1, totals[1], counts[1]);
    slower(units, lanes)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==(changed || terminal || match *old(last) {Some(t)=>t+MINUTE<=now,None=>true}),
    *final(last)==if out{Some(now)}else{*old(last)},
))]
pub(crate) fn begin_report(
    last: &mut Option<u128>,
    now: u128,
    changed: bool,
    terminal: bool,
) -> bool {
    let recent = match *last {
        Some(t) => now.saturating_sub(t) < MINUTE,
        None => false,
    };
    if !emit_due(changed, terminal, recent) {
        return false;
    }
    *last = Some(now);
    true
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn matching(row:Seq<bool>,n:int,present:bool)->nat
    decreases n
{
    if 0<n<=row.len(){
        matching(row,n-1,present)+if row[n-1]==present{1nat}else{0nat}
    }else{0}
}
}

// Required inventory counts hits. Active assignments count only misses,
// because a refresh can have already confirmed a still-running sibling.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out<=row.len(),out==matching(row@,row.len() as int,present),
))]
pub(crate) fn count_matches(row: &[bool], present: bool) -> usize {
    let mut n = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant n<=i<=row.len(), n==matching(row@,i as int,present),
        decreases row.len()-i,
    ))]
    while i < row.len() {
        if row[i] == present {
            n += 1;
        }
        i += 1;
    }
    n
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(state).counts==next.unwrap_or(old(state).counts),
        final(state).flying==flying,final(state).runs==runs,
        final(state).totals==old(state).totals,final(state).units==old(state).units,
        final(state).last==old(state).last,final(state).recovered==old(state).recovered,
        final(state).samples@==if final(state).counts[0]<old(state).counts[0] ||
            final(state).counts[1]<old(state).counts[1]{Seq::empty()}else{old(state).samples@},
))]
fn update_counts(state: &mut Snapshot, next: Option<Counts>, flying: Counts, runs: usize) {
    if let Some(n) = next {
        if regressed(state.counts, n) {
            state.samples.clear();
        }
        state.counts = n;
    }
    state.flying = flying;
    state.runs = runs;
}

// Admission precedes any pending or receipt I/O. Prepared snapshots carry
// their own receipts, including the empty object. An unprepared shard retry
// refreshes both files, but a unit retry must never rebuild the lane graph.
#[cfg(verus_keep_ghost)]
verus! {
enum InventoryEvent<V,E>{
    Check(Result<(),E>),
    Pending(Result<(V,Option<V>),E>),
    Save(Result<(),E>),
    Read(Result<V,E>),
    Resume(Result<(V,V),E>),
    Lanes(Result<V,E>),
}
trait InventoryIo {
    type Row;
    type Error;
    spec fn log(&self)->Seq<InventoryEvent<Self::Row,Self::Error>>;
    fn check(&mut self)->(r:Result<(),Self::Error>)
        ensures final(self).log()==old(self).log().push(InventoryEvent::Check(r));
    fn pending(&mut self)->(r:Result<(Self::Row,Option<Self::Row>),Self::Error>)
        ensures final(self).log()==old(self).log().push(InventoryEvent::Pending(r));
    fn save_receipts(&mut self)->(r:Result<(),Self::Error>)
        ensures final(self).log()==old(self).log().push(InventoryEvent::Save(r));
    fn read_receipts(&mut self)->(r:Result<Self::Row,Self::Error>)
        ensures final(self).log()==old(self).log().push(InventoryEvent::Read(r));
    fn resumed(&mut self)->(r:Result<(Self::Row,Self::Row),Self::Error>)
        ensures final(self).log()==old(self).log().push(InventoryEvent::Resume(r));
    fn lanes(&mut self)->(r:Result<Self::Row,Self::Error>)
        ensures final(self).log()==old(self).log().push(InventoryEvent::Lanes(r));
}
spec fn initial_inventory<V,E>(log:Seq<InventoryEvent<V,E>>,i:int,out:Result<(V,V,bool),E>)->bool {
    0<=i<log.len() && match log[i] {
        InventoryEvent::Check(Err(e))=>i+1==log.len() && out==Err(e),
        InventoryEvent::Check(Ok(()))=> i+1<log.len() && match log[i+1] {
            InventoryEvent::Pending(Err(e))=>i+2==log.len() && out==Err(e),
            InventoryEvent::Pending(Ok((p,Some(r))))=>i+2==log.len() && out==Ok((p,r,true)),
            InventoryEvent::Pending(Ok((p,None)))=>i+2<log.len() && match log[i+2] {
                InventoryEvent::Save(Err(e))=>i+3==log.len() && out==Err(e),
                InventoryEvent::Save(Ok(()))=>i+4==log.len() && match log[i+3] {
                    InventoryEvent::Read(Err(e))=>out==Err(e),
                    InventoryEvent::Read(Ok(r))=>out==Ok((p,r,false)),
                    _=>false,
                },
                _=>false,
            },
            _=>false,
        },
        _=>false,
    }
}
spec fn final_read<V,E>(log:Seq<InventoryEvent<V,E>>,i:int,p:Option<V>,out:Result<(V,Option<V>),E>)->bool {
    0<=i && i+1==log.len() && match log[i] {
        InventoryEvent::Read(Err(e))=>out==Err(e),
        InventoryEvent::Read(Ok(r))=>out==Ok((r,p)),
        _=>false,
    }
}
spec fn refreshed_inventory<V,E>(log:Seq<InventoryEvent<V,E>>,i:int,phase:Seq<char>,prepared:bool,out:Result<(V,Option<V>),E>)->bool {
    0<=i<log.len() && if prepared && phase=="shards"@ {
        i+1==log.len() && match log[i] {
            InventoryEvent::Resume(Err(e))=>out==Err(e),
            InventoryEvent::Resume(Ok((r,p)))=>out==Ok((r,Some(p))),
            _=>false,
        }
    } else {
        match log[i] {
            InventoryEvent::Save(Err(e))=>i+1==log.len() && out==Err(e),
            InventoryEvent::Save(Ok(()))=>if phase=="units"@ {
                final_read(log,i+1,None,out)
            } else {
                i+1<log.len() && match log[i+1] {
                    InventoryEvent::Lanes(Err(e))=>i+2==log.len() && out==Err(e),
                    InventoryEvent::Lanes(Ok(p))=>final_read(log,i+2,Some(p),out),
                    _=>false,
                }
            },
            _=>false,
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait InventoryIo {
    type Row;
    type Error;
    fn check(&mut self) -> Result<(), Self::Error>;
    fn pending(&mut self) -> Result<(Self::Row, Option<Self::Row>), Self::Error>;
    fn save_receipts(&mut self) -> Result<(), Self::Error>;
    fn read_receipts(&mut self) -> Result<Self::Row, Self::Error>;
    fn resumed(&mut self) -> Result<(Self::Row, Self::Row), Self::Error>;
    fn lanes(&mut self) -> Result<Self::Row, Self::Error>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(io).log().take(old(io).log().len() as int)==old(io).log(),
    initial_inventory(final(io).log(),old(io).log().len() as int,out),
))]
pub(crate) fn dispatch_inputs<T: InventoryIo>(
    io: &mut T,
) -> Result<(T::Row, T::Row, bool), T::Error> {
    io.check()?;
    let (pending, embedded) = io.pending()?;
    if let Some(receipts) = embedded {
        return Ok((pending, receipts, true));
    }
    io.save_receipts()?;
    Ok((pending, io.read_receipts()?, false))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(io).log().take(old(io).log().len() as int)==old(io).log(),
    refreshed_inventory(final(io).log(),old(io).log().len() as int,phase@,prepared,out),
))]
pub(crate) fn refresh_inventory<T: InventoryIo>(
    io: &mut T,
    phase: &str,
    prepared: bool,
) -> Result<(T::Row, Option<T::Row>), T::Error> {
    if refresh_resume(phase == "shards", prepared) {
        let (receipts, snapshot) = io.resumed()?;
        return Ok((receipts, Some(snapshot)));
    }
    io.save_receipts()?;
    let pending = if unit_phase(phase) {
        None
    } else {
        Some(io.lanes()?)
    };
    Ok((io.read_receipts()?, pending))
}

// A successful start report owns exactly one ticker. Stop and join it
// even when assigning work fails. No ticker may print after the final row.
#[cfg(verus_keep_ghost)]
verus! {
enum SessionEvent<H,E>{
    Report(Option<Seq<char>>,Result<(),E>),
    Start(H),
    Dispatch(Result<(),E>),
    Join(H,Result<(),E>),
}
trait SessionIo {
    type Heartbeat;
    type Error;
    spec fn log(&self)->Seq<SessionEvent<Self::Heartbeat,Self::Error>>;
    fn report(&mut self, label:Option<&'static str>)->(r:Result<(),Self::Error>)
        ensures final(self).log()==old(self).log().push(SessionEvent::Report(
            match label {Some(t)=>Some(t@),None=>None},r));
    fn start(&mut self)->(h:Self::Heartbeat)
        ensures final(self).log()==old(self).log().push(SessionEvent::Start(h));
    fn assign(&mut self)->(r:Result<(),Self::Error>)
        ensures final(self).log()==old(self).log().push(SessionEvent::Dispatch(r));
    fn join(&mut self,h:Self::Heartbeat)->(r:Result<(),Self::Error>)
        ensures final(self).log()==old(self).log().push(SessionEvent::Join(h,r));
}
spec fn terminal_report<H,E>(log:Seq<SessionEvent<H,E>>,i:int,h:H,work:Result<(),E>,out:Result<(),E>)->bool{
    0<=i<log.len() && match log[i] {
        SessionEvent::Join(owned,Err(e))=>owned==h && i+1==log.len() && out==Err(e),
        SessionEvent::Join(owned,Ok(()))=>owned==h && i+2==log.len() && match log[i+1] {
            SessionEvent::Report(Some(t),r)=>t==if work is Ok {"complete"@}else{"failed"@}
                && out==if r is Ok {work}else{r},
            _=>false,
        },
        _=>false,
    }
}
spec fn session_trace<H,E>(log:Seq<SessionEvent<H,E>>,i:int,needed:bool,out:Result<(),E>)->bool{
    0<=i<log.len() && match log[i] {
        SessionEvent::Report(None,Err(e))=>i+1==log.len() && out==Err(e),
        SessionEvent::Report(None,Ok(()))=>i+1<log.len() && match log[i+1] {
            SessionEvent::Start(h)=> if needed {
                i+2<log.len() && match log[i+2] {
                    SessionEvent::Dispatch(work)=>terminal_report(log,i+3,h,work,out),
                    _=>false,
                }
            } else {terminal_report(log,i+2,h,Ok(()),out)},
            _=>false,
        },
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait SessionIo {
    type Heartbeat;
    type Error;
    fn report(&mut self, label: Option<&'static str>) -> Result<(), Self::Error>;
    fn start(&mut self) -> Self::Heartbeat;
    fn assign(&mut self) -> Result<(), Self::Error>;
    fn join(&mut self, h: Self::Heartbeat) -> Result<(), Self::Error>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(io).log().take(old(io).log().len() as int)==old(io).log(),
    session_trace(final(io).log(),old(io).log().len() as int,waiting>0 || lanes>0,out),
))]
pub(crate) fn run_session<T: SessionIo>(
    io: &mut T,
    waiting: usize,
    lanes: usize,
) -> Result<(), T::Error> {
    io.report(None)?;
    let heartbeat = io.start();
    let work = if work_left(waiting, lanes, 0) {
        io.assign()
    } else {
        Ok(())
    };
    io.join(heartbeat)?;
    let label = if work.is_ok() { "complete" } else { "failed" };
    io.report(Some(label))?;
    work
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum JobFault<E> {
    Unexpected,
    Unassigned,
    Artifact(E),
}

// The enclosing GitHub run must still own the batch. Only successful jobs
// can supply a result artifact. All other conclusions keep the full original
// assignment for the publisher's recovery request.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires
        owned ==> remove.requires(()),
        (owned && success) ==> fetch.requires(()),
        forall|a:A,row:R| remove.ensures((),Some(a)) && fetch.ensures((),Ok(row)) ==> accept.requires((a,row)),
    ensures
        if !owned {out==Err(JobFault::Unexpected)} else {
            (remove.ensures((),None) && out==Err(JobFault::Unassigned)) ||
            (exists|a:A| #[trigger] remove.ensures((),Some(a)) &&
                if !success {out==Ok(Some(a))}
                else {
                    (exists|e:E| #[trigger] fetch.ensures((),Err(e)) && out==Err(JobFault::Artifact(e))) ||
                    (exists|row:R,done:Result<(),E>|fetch.ensures((),Ok(row)) && accept.ensures((a,row),done)
                        && match done {Ok(())=>out==Ok(None),Err(e)=>out==Err(JobFault::Artifact(e))})
                })
        },
))]
pub(crate) fn process_job<A, R, E, Remove, Fetch, Accept>(
    owned: bool,
    success: bool,
    remove: Remove,
    fetch: Fetch,
    accept: Accept,
) -> Result<Option<A>, JobFault<E>>
where
    Remove: FnOnce() -> Option<A>,
    Fetch: FnOnce() -> Result<R, E>,
    Accept: FnOnce(A, R) -> Result<(), E>,
{
    if !owned {
        return Err(JobFault::Unexpected);
    }
    let Some(assignment) = remove() else {
        return Err(JobFault::Unassigned);
    };
    if !success {
        return Ok(Some(assignment));
    }
    let row = match fetch() {
        Ok(r) => r,
        Err(e) => return Err(JobFault::Artifact(e)),
    };
    if let Err(e) = accept(assignment, row) {
        return Err(JobFault::Artifact(e));
    }
    Ok(None)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(text@=="success"@)))]
pub(crate) fn job_success(text: &str) -> bool {
    text == "success"
}

// A wave may contain many jobs, but only one submission. Never attach a
// second set of jobs to an already active child, even after a lost reply.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum WaveFault<E> {
    NotSingle,
    Duplicate,
    Io(E),
}

#[cfg(verus_keep_ghost)]
verus! {
enum WaveEvent<G,S,A,E>{
    Project(Seq<G>,Result<S,E>),
    Assign(u64,Seq<G>,S,Result<A,E>),
    Submit(A,bool,Result<(u64,bool),E>),
    Remember(A,u64,Result<(u64,u64),E>),
}
trait WaveIo {
    type Group;
    type Scopes;
    type Jobs;
    type Error;
    spec fn log(&self)->Seq<WaveEvent<Self::Group,Self::Scopes,Self::Jobs,Self::Error>>;
    fn scopes(&mut self,g:&[Self::Group])->(r:Result<Self::Scopes,Self::Error>)
        ensures final(self).log()==old(self).log().push(WaveEvent::Project(g@,r));
    fn assign(&mut self,n:u64,g:Vec<Self::Group>,s:Self::Scopes)->(r:Result<Self::Jobs,Self::Error>)
        ensures final(self).log()==old(self).log().push(WaveEvent::Assign(n,g@,s,r));
    fn submit(&mut self,a:&Self::Jobs,m:bool)->(r:Result<(u64,bool),Self::Error>)
        ensures final(self).log()==old(self).log().push(WaveEvent::Submit(*a,m,r));
    fn remember(&mut self,a:Self::Jobs,id:u64)->(r:Result<(u64,u64),Self::Error>)
        ensures final(self).log()==old(self).log().push(WaveEvent::Remember(a,id,r));
}
spec fn sent_wave<G,S,A,E>(s:Seq<WaveEvent<G,S,A,E>>,i:int,a:A,m:bool,out:Result<Option<(u64,u64)>,WaveFault<E>>)->bool{
    0<=i<s.len() && match s[i] {
        WaveEvent::Submit(jobs,mode,r)=> jobs==a && mode==m && match r {
            Err(e)=>i+1==s.len() && out==Err(WaveFault::Io(e)),
            Ok((_,true))=>i+1==s.len() && out==Err(WaveFault::Duplicate),
            Ok((id,false))=>i+2==s.len() && match s[i+1] {
                WaveEvent::Remember(added,k,next)=>added==a && k==id &&
                    out==match next {Err(e)=>Err(WaveFault::Io(e)),Ok(p)=>Ok(Some(p))},
                _=>false,
            },
        },
        _=>false,
    }
}
spec fn wave_log<G,S,A,E>(s:Seq<WaveEvent<G,S,A,E>>,i:int,serial:u64,g:Seq<G>,m:bool,out:Result<Option<(u64,u64)>,WaveFault<E>>)->bool{
    0<=i<=s.len() && if g.len()==0 {s.len()==i && out==Ok(None)}
    else if !m && g.len()!=1 {s.len()==i && out==Err(WaveFault::NotSingle)}
    else {i<s.len() && match s[i] {
        WaveEvent::Project(groups,r)=>groups==g && match r {
            Err(e)=>i+1==s.len() && out==Err(WaveFault::Io(e)),
            Ok(scopes)=>i+1<s.len() && match s[i+1]{
                WaveEvent::Assign(n,items,used,jobs)=>n==serial && items==g && used==scopes && match jobs {
                    Err(e)=>i+2==s.len() && out==Err(WaveFault::Io(e)),
                    Ok(a)=>sent_wave(s,i+2,a,m,out),
                },
                _=>false,
            },
        },
        _=>false,
    }}
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait WaveIo {
    type Group;
    type Scopes;
    type Jobs;
    type Error;
    fn scopes(&mut self, g: &[Self::Group]) -> Result<Self::Scopes, Self::Error>;
    fn assign(
        &mut self,
        n: u64,
        g: Vec<Self::Group>,
        s: Self::Scopes,
    ) -> Result<Self::Jobs, Self::Error>;
    fn submit(&mut self, a: &Self::Jobs, m: bool) -> Result<(u64, bool), Self::Error>;
    fn remember(&mut self, a: Self::Jobs, id: u64) -> Result<(u64, u64), Self::Error>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(io).log().take(old(io).log().len() as int)==old(io).log(),
    wave_log(final(io).log(),old(io).log().len() as int,serial,groups@,matrix,out),
))]
pub(crate) fn send_wave<T: WaveIo>(
    io: &mut T,
    serial: u64,
    groups: Vec<T::Group>,
    matrix: bool,
) -> Result<Option<(u64, u64)>, WaveFault<T::Error>> {
    if groups.is_empty() {
        return Ok(None);
    }
    if !group_count(groups.len(), matrix) {
        return Err(WaveFault::NotSingle);
    }
    let scopes = match io.scopes(&groups) {
        Ok(s) => s,
        Err(e) => return Err(WaveFault::Io(e)),
    };
    let jobs = match io.assign(serial, groups, scopes) {
        Ok(a) => a,
        Err(e) => return Err(WaveFault::Io(e)),
    };
    let (id, duplicate) = match io.submit(&jobs, matrix) {
        Ok(r) => r,
        Err(e) => return Err(WaveFault::Io(e)),
    };
    if duplicate {
        return Err(WaveFault::Duplicate);
    }
    match io.remember(jobs, id) {
        Ok(p) => Ok(Some(p)),
        Err(e) => Err(WaveFault::Io(e)),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(sent>0 && serial==sent)))]
fn first_wave(sent: u64, serial: u64) -> bool {
    sent > 0 && serial == sent
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==if matrix {"matrix"@}else{phase@}))]
fn dispatch_phase(matrix: bool, phase: &str) -> &str {
    if matrix { "matrix" } else { phase }
}

// One iteration per publisher response. GitHub may take arbitrarily long
// to finish a job, so the host drives the loop. No time bound is assumed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cursor {
    Round(u64),
    Again(u64, u64),
}
pub(crate) type Planned = (Option<(u64, u64)>, bool, bool);

#[cfg(verus_keep_ghost)]
verus! {
enum RoundEvent<E>{
    Plan(u64,u64,Result<Planned,E>),
    Progress(bool,Result<(),E>),
    Poll(Result<(bool,bool),E>),
    Recover(Result<(),E>),
    Pause(u64),
}
trait RoundIo {
    type Error;
    spec fn events(&self)->Seq<RoundEvent<Self::Error>>;
    fn plan(&mut self,serial:u64,sent:u64)->(r:Result<Planned,Self::Error>)
        ensures final(self).events()==old(self).events().push(RoundEvent::Plan(serial,sent,r));
    fn progress(&mut self,changed:bool)->(r:Result<(),Self::Error>)
        ensures final(self).events()==old(self).events().push(RoundEvent::Progress(changed,r));
    fn poll(&mut self)->(r:Result<(bool,bool),Self::Error>)
        ensures final(self).events()==old(self).events().push(RoundEvent::Poll(r));
    fn recover(&mut self)->(r:Result<(),Self::Error>)
        ensures final(self).events()==old(self).events().push(RoundEvent::Recover(r));
    fn pause(&mut self,seconds:u64)
        ensures final(self).events()==old(self).events().push(RoundEvent::Pause(seconds));
}
spec fn after_results<E>(s:Seq<RoundEvent<E>>,i:int,serial:u64,completed:bool,wait:bool,out:Result<Option<Cursor>,E>)->bool{
    0<=i<s.len() && match s[i]{
        RoundEvent::Progress(c,Err(e))=>c==completed && i+1==s.len() && out==Err(e),
        RoundEvent::Progress(c,Ok(()))=>c==completed && out==Ok(Some(Cursor::Round(serial)))
            && if !completed && wait {i+2==s.len() && s[i+1]==RoundEvent::<E>::Pause(30)}
                else {i+1==s.len()},
        _=>false,
    }
}
spec fn poll_log<E>(s:Seq<RoundEvent<E>>,i:int,serial:u64,wait:bool,out:Result<Option<Cursor>,E>)->bool{
    0<=i<s.len() && match s[i]{
        RoundEvent::Poll(Err(e))=>i+1==s.len() && out==Err(e),
        RoundEvent::Poll(Ok((c,false)))=>after_results(s,i+1,serial,c,wait,out),
        RoundEvent::Poll(Ok((c,true)))=>i+1<s.len() && match s[i+1] {
            RoundEvent::Recover(Err(e))=>i+2==s.len() && out==Err(e),
            RoundEvent::Recover(Ok(()))=>after_results(s,i+2,serial,c,wait,out),
            _=>false,
        },
        _=>false,
    }
}
spec fn before_poll<E>(s:Seq<RoundEvent<E>>,i:int,serial:u64,sent:u64,wait:bool,out:Result<Option<Cursor>,E>)->bool{
    if sent>0 && serial==sent {
        0<=i<s.len() && match s[i] {
            RoundEvent::Progress(true,Err(e))=>i+1==s.len() && out==Err(e),
            RoundEvent::Progress(true,Ok(()))=>poll_log(s,i+1,serial,wait,out),
            _=>false,
        }
    }else{poll_log(s,i,serial,wait,out)}
}
spec fn dispatch_log<E>(s:Seq<RoundEvent<E>>,i:int,serial:u64,sent:u64,out:Result<Option<Cursor>,E>)->bool{
    0<=i<s.len() && match s[i] {
        RoundEvent::Plan(n,k,result)=>n==serial && k==sent && match result {
            Err(e)=>i+1==s.len() && out==Err(e),
            Ok((Some((a,b)),true,_))=>i+1==s.len() && out==Ok(Some(Cursor::Again(a,b))),
            Ok((Some((a,b)),false,wait))=>before_poll(s,i+1,a,b,wait,out),
            Ok((None,_,wait))=>before_poll(s,i+1,serial,sent,wait,out),
        },
        _=>false,
    }
}
}
#[cfg(not(verus_keep_ghost))]
pub(crate) trait RoundIo {
    type Error;
    fn plan(&mut self, serial: u64, sent: u64) -> Result<Planned, Self::Error>;
    fn progress(&mut self, changed: bool) -> Result<(), Self::Error>;
    fn poll(&mut self) -> Result<(bool, bool), Self::Error>;
    fn recover(&mut self) -> Result<(), Self::Error>;
    fn pause(&mut self, seconds: u64);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(io).events().take(old(io).events().len() as int)==old(io).events(),
    match cursor{
        Cursor::Round(n)=>if waiting==0 && lanes==0 && active==0 {
            final(io).events()==old(io).events() && out==Ok(None)
        }else{dispatch_log(final(io).events(),old(io).events().len() as int,n,0,out)},
        Cursor::Again(n,k)=>dispatch_log(final(io).events(),old(io).events().len() as int,n,k,out),
    },
))]
pub(crate) fn dispatch_step<T: RoundIo>(
    io: &mut T,
    cursor: Cursor,
    waiting: usize,
    lanes: usize,
    active: usize,
) -> Result<Option<Cursor>, T::Error> {
    let (serial, sent) = match cursor {
        Cursor::Round(n) => {
            if !work_left(waiting, lanes, active) {
                return Ok(None);
            }
            (n, 0)
        }
        Cursor::Again(n, k) => (n, k),
    };
    let (new, again, wait) = io.plan(serial, sent)?;
    let (serial, sent) = match new {
        Some((a, b)) => {
            if again {
                return Ok(Some(Cursor::Again(a, b)));
            }
            (a, b)
        }
        None => (serial, sent),
    };
    if first_wave(sent, serial) {
        io.progress(true)?;
    }
    let (completed, failed) = io.poll()?;
    if failed {
        io.recover()?;
    }
    io.progress(completed)?;
    if wave_pause(completed, wait) {
        io.pause(30);
    }
    Ok(Some(Cursor::Round(serial)))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==if matrix {Some("matrix")}else{phase},
))]
fn observed_phase(matrix: bool, phase: Option<&str>) -> Option<&str> {
    if matrix { Some("matrix") } else { phase }
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(failed)@==match retry {Some((phase,values))=>old(failed)@.push((id,batch,phase,values,conclusion)),None=>old(failed)@},
        *final(completed),
))]
pub(crate) fn record_outcome<P, V, C>(
    failed: &mut Vec<(u64, u64, P, V, C)>,
    completed: &mut bool,
    id: u64,
    batch: u64,
    conclusion: C,
    retry: Option<(P, V)>,
) {
    if let Some((phase, values)) = retry {
        failed.push((id, batch, phase, values, conclusion));
    }
    *completed = true;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==(batches!=0)))]
fn still_active(batches: usize) -> bool {
    batches != 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok == (!local || (!prepare && !matrix))))]
fn compatible_mode(local: bool, prepare: bool, matrix: bool) -> bool {
    !local || (!prepare && !matrix)
}

const LOCAL_GROUP_COUNT: &str = "expected one ready compiler batch";
const LOCAL_EMPTY_BATCH: &str = "empty compiler batch";
const LOCAL_NO_PROGRESS: &str = "local compiler batch did not advance the schedule";

#[cfg(verus_keep_ghost)]
verus! {
spec fn local_advanced(before: (usize, usize), after: (usize, usize)) -> bool {
    after.0 <= before.0 && after.1 <= before.1 && (after.0 < before.0 || after.1 < before.1)
}

enum LocalEvent<G,S,J,R,E> {
    Select(u64, u64, Result<Vec<G>,E>),
    Scopes(Seq<G>, Result<S,E>),
    Assign(u64, Seq<G>, S, Result<Option<J>,E>, (usize,usize), (usize,usize)),
    Execute(J, Result<R,E>),
    Accept(J, R, Result<(),E>),
    Report(u64, Result<(),E>),
}

type LocalLog<T> = Seq<LocalEvent<
    <T as LocalRounds>::Group, <T as LocalRounds>::Scopes, <T as LocalRounds>::Job,
    <T as LocalRounds>::Row, <T as LocalRounds>::Error
>>;

trait LocalRounds: Sized {
    type Group;
    type Scopes;
    type Job;
    type Row;
    type Error;
    spec fn remaining(&self) -> (usize, usize);
    spec fn events(&self) -> LocalLog<Self>;
    spec fn number(job: &Self::Job) -> u64;
    spec fn diagnostic(message: Seq<char>) -> Self::Error;

    fn pending_work(&self) -> (r: (usize, usize))
        ensures r == self.remaining();
    fn batch_number(job: &Self::Job) -> (n: u64)
        ensures n == Self::number(job);
    fn invalid(message: &'static str) -> (e: Self::Error)
        ensures e == Self::diagnostic(message@);

    fn select(&mut self, previous: u64, slots: u64) -> (r: Result<Vec<Self::Group>,Self::Error>)
        ensures final(self).events() == old(self).events().push(LocalEvent::Select(previous,slots,r)),
            final(self).remaining() == old(self).remaining();
    fn scopes(&mut self, groups: &[Self::Group]) -> (r: Result<Self::Scopes,Self::Error>)
        ensures final(self).events() == old(self).events().push(LocalEvent::Scopes(groups@,r)),
            final(self).remaining() == old(self).remaining();
    fn assign(&mut self, previous: u64, groups: Vec<Self::Group>, scopes: Self::Scopes)
        -> (r: Result<Option<Self::Job>,Self::Error>)
        ensures
            final(self).events() == old(self).events().push(
                LocalEvent::Assign(previous,groups@,scopes,r,old(self).remaining(),final(self).remaining())),
            r matches Ok(Some(job)) ==> (groups.len() == 1 ==> Self::number(&job) == previous + 1);
    fn execute(&mut self, job: &Self::Job) -> (r: Result<Self::Row,Self::Error>)
        ensures final(self).events() == old(self).events().push(LocalEvent::Execute(*job,r)),
            final(self).remaining() == old(self).remaining();
    fn accept(&mut self, job: &Self::Job, row: Self::Row) -> (r: Result<(),Self::Error>)
        ensures final(self).events() == old(self).events().push(LocalEvent::Accept(*job,row,r)),
            final(self).remaining() == old(self).remaining();
    fn report(&mut self, id: u64) -> (r: Result<(),Self::Error>)
        ensures final(self).events() == old(self).events().push(LocalEvent::Report(id,r)),
            final(self).remaining() == old(self).remaining();
}

spec fn local_worker_trace<T: LocalRounds>(
    log: LocalLog<T>, i: int, job: T::Job, out: Result<u64,T::Error>,
) -> bool {
    0 <= i < log.len() && match log[i] {
        LocalEvent::Execute(ran,result) => ran == job && match result {
            Err(e) => i+1 == log.len() && out == Err(e),
            Ok(row) => i+1 < log.len() && match log[i+1] {
                LocalEvent::Accept(accepted,input,verdict) => accepted == job && input == row && match verdict {
                    Err(e) => i+2 == log.len() && out == Err(e),
                    Ok(()) => i+3 == log.len() && match log[i+2] {
                        LocalEvent::Report(id,reported) => id == T::number(&job) &&
                            out == match reported { Err(e) => Err(e), Ok(()) => Ok(id) },
                        _ => false,
                    },
                },
                _ => false,
            },
        },
        _ => false,
    }
}

spec fn local_round_trace<T: LocalRounds>(
    log: LocalLog<T>, i: int, previous: u64, out: Result<u64,T::Error>,
) -> bool {
    0 <= i < log.len() && match log[i] {
        LocalEvent::Select(serial,slots,selection) => serial == previous && slots == 1 && match selection {
            Err(e) => i+1 == log.len() && out == Err(e),
            Ok(groups) => if groups.len() != 1 {
                i+1 == log.len() && out == Err(T::diagnostic(LOCAL_GROUP_COUNT@))
            } else {
                i+1 < log.len() && match log[i+1] {
                    LocalEvent::Scopes(selected,scoped) => selected == groups@ && match scoped {
                        Err(e) => i+2 == log.len() && out == Err(e),
                        Ok(scopes) => i+2 < log.len() && match log[i+2] {
                            LocalEvent::Assign(n,assigned,used,result,before,after) =>
                                n == previous && assigned == groups@ && used == scopes && match result {
                                    Err(e) => i+3 == log.len() && out == Err(e),
                                    Ok(None) => i+3 == log.len() && out == Err(T::diagnostic(LOCAL_EMPTY_BATCH@)),
                                    Ok(Some(job)) => if !local_advanced(before,after) {
                                        i+3 == log.len() && out == Err(T::diagnostic(LOCAL_NO_PROGRESS@))
                                    } else {
                                        local_worker_trace::<T>(log,i+3,job,out)
                                    },
                                },
                            _ => false,
                        },
                    },
                    _ => false,
                }
            },
        },
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait LocalRounds: Sized {
    type Group;
    type Scopes;
    type Job;
    type Row;
    type Error;
    fn pending_work(&self) -> (usize, usize);
    fn batch_number(job: &Self::Job) -> u64;
    fn invalid(message: &'static str) -> Self::Error;
    fn select(&mut self, previous: u64, slots: u64) -> Result<Vec<Self::Group>, Self::Error>;
    fn scopes(&mut self, groups: &[Self::Group]) -> Result<Self::Scopes, Self::Error>;
    fn assign(
        &mut self,
        previous: u64,
        groups: Vec<Self::Group>,
        scopes: Self::Scopes,
    ) -> Result<Option<Self::Job>, Self::Error>;
    fn execute(&mut self, job: &Self::Job) -> Result<Self::Row, Self::Error>;
    fn accept(&mut self, job: &Self::Job, row: Self::Row) -> Result<(), Self::Error>;
    fn report(&mut self, id: u64) -> Result<(), Self::Error>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==local_advanced(before,after)))]
fn local_progress(before: (usize, usize), after: (usize, usize)) -> bool {
    after.0 <= before.0 && after.1 <= before.1 && (after.0 < before.0 || after.1 < before.1)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(io).events().len() > old(io).events().len(),
    final(io).events().take(old(io).events().len() as int) == old(io).events(),
    local_round_trace::<T>(final(io).events(),old(io).events().len() as int,previous,out),
    out matches Ok(id) ==> id == previous + 1 && local_advanced(old(io).remaining(),final(io).remaining()),
))]
fn run_local_round<T: LocalRounds>(io: &mut T, previous: u64) -> Result<u64, T::Error> {
    let groups = io.select(previous, 1)?;
    if !group_count(groups.len(), false) {
        return Err(T::invalid(LOCAL_GROUP_COUNT));
    }
    let before = io.pending_work();
    let scopes = io.scopes(&groups)?;
    let Some(job) = io.assign(previous, groups, scopes)? else {
        return Err(T::invalid(LOCAL_EMPTY_BATCH));
    };
    if !local_progress(before, io.pending_work()) {
        return Err(T::invalid(LOCAL_NO_PROGRESS));
    }
    let row = io.execute(&job)?;
    io.accept(&job, row)?;
    let id = T::batch_number(&job);
    io.report(id)?;
    Ok(id)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn failed_local_round<I: LocalRounds>(log: LocalLog<I>, start: nat, e: I::Error) -> bool {
    exists|i:int, previous:u64| start <= i &&
        #[trigger] local_round_trace::<I>(log,i,previous,Err(e))
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(io).events().take(old(io).events().len() as int) == old(io).events(),
    out is Ok ==> final(io).remaining() == (0usize, 0usize),
    out matches Err(e) ==> failed_local_round::<I>(final(io).events(), old(io).events().len(), e),
))]
fn drive_local<I: LocalRounds>(io: &mut I) -> Result<(), I::Error> {
    let mut serial = 0u64;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant io.events().len() >= old(io).events().len(),
            io.events().take(old(io).events().len() as int) == old(io).events(),
        decreases io.remaining().0 as int + io.remaining().1,
    ))]
    loop {
        let (waiting, lanes) = io.pending_work();
        if !work_left(waiting, lanes, 0) {
            return Ok(());
        }
        #[cfg(verus_keep_ghost)]
        let before: Ghost<LocalLog<I>> = verus_exec_expr!(Ghost(io.events()));
        let next = run_local_round(io, serial);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(io.events().take(before@.len() as int) == before@);
            vstd::assert_seqs_equal!(
                io.events().take(old(io).events().len() as int),
                before@.take(old(io).events().len() as int)
            );
        }
        match next {
            Ok(id) => serial = id,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(old(io).events().len() <= before@.len());
                    assert(local_round_trace::<I>(io.events(),before@.len() as int,serial,Err(e)));
                    assert(failed_local_round::<I>(io.events(), old(io).events().len(), e));
                }
                return Err(e);
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde_json::{Value, json};
    use std::env;
    use std::fs;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitCode, Stdio};

    pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Debug)]
    pub struct Options {
        pub plan: PathBuf,
        pub prepare_only: bool,
        pub matrix: bool,
        pub local: bool,
        pub directory: Option<PathBuf>,
        pub pending: Option<PathBuf>,
        pub max_active: Option<u64>,
        pub units_per_batch: u64,
        pub shards_per_batch: u64,
    }

    // verus-boundary 38e73f5b483e8c0feb36a174bd5081c9d082df8a050fa95523a5e97a44f5bf5f Read CLI tokens, split attached or separate values and convert paths and unsigned numbers through std. Bind mode_option, argument_name, initial_limits, override_limit and destination to the coordinator options.
    pub fn parse(args: impl IntoIterator<Item = impl AsRef<str>>) -> Result<Options> {
        let mut args = args.into_iter();
        let (mut plan, mut directory, mut pending) = (None, None, None);
        let (mut prepare_only, mut matrix, mut local) = (false, false, false);
        let mut limits = initial_limits();
        while let Some(arg) = args.next() {
            let raw = arg.as_ref();
            match mode_option(raw) {
                Switch::Prepare => {
                    prepare_only = true;
                    continue;
                }
                Switch::Matrix => {
                    matrix = true;
                    continue;
                }
                Switch::Local => {
                    local = true;
                    continue;
                }
                Switch::Other => {}
            }
            let separate;
            let (flag, value) = if let Some(pair) = raw.split_once('=') {
                pair
            } else {
                separate = args
                    .next()
                    .ok_or_else(|| format!("missing value for {raw}"))?;
                let next = separate.as_ref();
                if next.starts_with("--") {
                    return Err(format!("missing value for {raw}").into());
                }
                (raw, next)
            };
            match argument_name(flag) {
                ArgName::Plan => plan = Some(PathBuf::from(value)),
                ArgName::Directory => directory = Some(PathBuf::from(value)),
                ArgName::Pending => pending = Some(PathBuf::from(value)),
                ArgName::Limit => {
                    let n = value.trim().parse::<u64>()?;
                    limits =
                        override_limit(limits, flag, n).ok_or("expected a positive integer")?;
                }
                ArgName::Unknown => return Err(format!("unrecognized argument {flag}").into()),
            }
        }
        if !compatible_mode(local, prepare_only, matrix) {
            return Err("--local cannot be combined with --prepare-only or --matrix".into());
        }
        let (plan, target) = destination(plan, prepare_only, directory, pending)?;
        let (directory, pending) = match target {
            Destination::Prepare(dir) => (Some(dir), None),
            Destination::Dispatch(file) => (None, Some(file)),
        };
        Ok(Options {
            plan,
            prepare_only,
            matrix,
            local,
            directory,
            pending,
            max_active: limits.active,
            units_per_batch: limits.units,
            shards_per_batch: limits.shards,
        })
    }

    struct Reader<'a, F> {
        command: Option<F>,
        operation: &'a str,
        input: &'a Path,
        output: &'a Path,
        plan: Option<&'a Path>,
    }
    impl<F: FnOnce(&str, &Path, &[&str]) -> Result<Vec<u8>>> ReaderIo for Reader<'_, F> {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary ae21fad350e0b04e7085c06040dcc3b0146aa0a5311914b9d523e523fec01558 Invoke the installed reader via its one-shot process adapter with the plan path and the resume flag chosen by persist_reader.
        fn load(&mut self, resume: bool) -> Result<Vec<u8>> {
            let run = self.command.take().ok_or("reader already called")?;
            run(
                self.operation,
                self.input,
                if resume { &["--resume"] } else { &[] },
            )
        }
        // verus-boundary 6da96cd1710d2158baf4832f4cd83282252ae2bdb1bf604aba00f2aec0b1b476 Decode both named values from the publisher's JSON response and serialize their file contents through serde_json before any write.
        fn decode(&mut self, bytes: Vec<u8>) -> Result<(Vec<u8>, Vec<u8>)> {
            let pair: Value = serde_json::from_slice(&bytes)?;
            let pending = pair.get("pending").ok_or("missing pending")?;
            let resumed = pair.get("resume_plan").ok_or("missing resume_plan")?;
            Ok((serde_json::to_vec(resumed)?, serde_json::to_vec(pending)?))
        }
        // verus-boundary 1c7e254fcb5fbd0596292ee30dea60d32b117949e903dd2388c93753ea3257ff Write the supplied bytes to the selected OS path and propagate creation or write errors.
        fn write(&mut self, plan: bool, bytes: Vec<u8>) -> Result<()> {
            let path = if plan {
                self.plan.ok_or("missing plan path")?
            } else {
                self.output
            };
            Ok(fs::write(path, bytes)?)
        }
    }

    // verus-boundary 14ecb659ced007e1cc7d95fe320714a95ca405a9c9dc3ff4d0b852a635d87fc3 Adapt the installed reader command and file paths to persist_reader after validating the compiler operation and resume flag in reader_options.
    pub fn cache(
        operation: &str,
        plan: &Path,
        output: &Path,
        resume: Option<&Path>,
        run: impl FnOnce(&str, &Path, &[&str]) -> Result<Vec<u8>>,
    ) -> Result<()> {
        if !reader_options(operation == "compiler-pending-shards", resume.is_some()) {
            return Err("unexpected compiler reader options".into());
        }
        let mut io = Reader {
            command: Some(run),
            operation,
            input: plan,
            output,
            plan: resume,
        };
        persist_reader(&mut io, resume.is_some())
    }

    // verus-boundary 38d00f14db685294f9ce2880e99d892c7655bf954a97255670c12984f00a4498 Locate the sibling compiler publisher through the operating system's current executable path.
    fn publication() -> Result<Command> {
        Ok(Command::new(
            env::current_exe()?.with_file_name("trureturing-compiler-publication"),
        ))
    }
    // verus-boundary 33e605cb1c23ee07d7018b36ca3f7c5facbb07da0e8f9b88df48d04d63aeed41 Capture the pinned publisher's stdout, propagate its process failure and inherit stderr for the original diagnostic.
    fn reader(operation: &str, plan: &Path, flags: &[&str]) -> Result<Vec<u8>> {
        let result = publication()?
            .arg(operation)
            .arg(plan)
            .args(flags)
            .stderr(Stdio::inherit())
            .output()?;
        if !result.status.success() {
            return Err(format!("{operation} failed: {}", result.status).into());
        }
        Ok(result.stdout)
    }

    // verus-boundary a39bf2e3c3a10d8c0cc94a6972f8d20e9a9b45e7272fb10c3b5e449995ad1c96 Supply the filesystem mkdir, installed reader and dispatcher closures to execute_mode and propagate the selected operation's error.
    fn execute(mut opts: Options) -> Result<()> {
        let directory = opts.directory.take();
        execute_mode(
            opts,
            directory,
            |directory| Ok(fs::create_dir_all(directory)?),
            |opts, directory| {
                cache(
                    "compiler-pending-shards",
                    &opts.plan,
                    &directory.join("pending.json"),
                    Some(&directory.join("module-plan.json")),
                    reader,
                )
            },
            dispatch,
        )
    }

    // verus-boundary 58a9d0ef8f924013d10f480cb0826605cd6dab5aecdc80feb970ea9b02906db3 Read the process arguments and emit the CLI error and exit status for the parser or executor.
    pub fn entry() -> ExitCode {
        let opts = match parse(env::args().skip(1)) {
            Ok(args) => args,
            Err(e) => {
                eprintln!("compiler-release-coordinator: {e}");
                return ExitCode::from(2);
            }
        };
        match execute(opts) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("compiler-release-coordinator: {e}");
                ExitCode::FAILURE
            }
        }
    }

    use serde_json::Map;
    use std::collections::{BTreeMap, BTreeSet};
    type Rows = Map<String, Value>;
    type Keys = BTreeSet<String>;
    type Lanes = BTreeSet<u64>;
    pub type Group = (String, Vec<Value>);
    type Assignment = (u64, String, Vec<Value>, Value);
    type Query<'a> = dyn FnMut(&str, &Value) -> Result<Value> + 'a;

    // verus-boundary 213b2fd02eecbfdc0115f6b30b82cb28947ff91728abbdd7856b7fbffbed49dc Decode an object borrowed from the publisher's serde_json value or return its wire type error.
    fn object(v: &Value) -> Result<&Rows> {
        v.as_object()
            .ok_or_else(|| "expected a compiler object".into())
    }
    // verus-boundary 6082c3f6a9fb0c5425cfe823915faed4e62097fd5507359c08007fb592d480a3 Decode a list borrowed from the publisher's serde_json value or return its wire type error.
    fn array(v: &Value) -> Result<&Vec<Value>> {
        v.as_array()
            .ok_or_else(|| "expected a compiler list".into())
    }
    // verus-boundary 83be63b8e90005f0ec133d038a5fa85ed5bb3065e9ec6dded5f5f0bed9280373 Decode the unit string in a serde_json message without assigning or accepting the unit.
    fn unit(v: &Value) -> Result<&str> {
        v.as_str().ok_or_else(|| "invalid compiler unit".into())
    }
    // verus-boundary 4e771f90443ad55254967e0fa95975d55500589f312dfa09fbc4bca31b38a4b6 Decode an unsigned JSON number from serde_json without deciding whether the lane is ready.
    fn lane(v: &Value) -> Result<u64> {
        v.as_u64().ok_or_else(|| "invalid compiler lane".into())
    }

    // verus-boundary b3c9d3b2e6939865096c36174aaf442482cb625ff0fdb883cdeadad04fcb7baa Send the plan's kind, version and source as a JSON request to the installed check-compiler-release command and propagate its result.
    pub fn admission(plan: &Value, query: &mut Query<'_>) -> Result<()> {
        query(
            "check-compiler-release",
            &json!({"kind":plan["kind"],"version":plan["version"],"source":plan["source"]}),
        )?;
        Ok(())
    }

    impl WireKey for Value {
        // verus-boundary cb179b8cf9665da090ce8d672fe5fb2279a9584431603f5a920dc749d2e835c3 Borrow the numeric lane from a serde_json scalar using as_u64.
        fn lane_id(&self) -> Option<u64> {
            self.as_u64()
        }
        // verus-boundary 430f9d6cea003879805a059be1cf23213844ff8df5aff7861f2b7b8d7ecf16cc Borrow the unit key from a serde_json string using as_str.
        fn unit_id(&self) -> Option<&str> {
            self.as_str()
        }
    }

    impl ScopeWire for Value {
        type Object = Rows;
        // verus-boundary b0f2d88aaea087f391640a97456b7a49a3541dc1c6fd4873654291c5affac17a Borrow a serde_json array as a slice for the verified scope decoder.
        fn list(&self) -> Option<&[Self]> {
            self.as_array().map(Vec::as_slice)
        }
        // verus-boundary 7b959f736bc7198eab577359aab60d3c144a3681a411e87ee67f972ea9799682 Allocate an empty serde_json object for the projected receipts.
        fn empty() -> Rows {
            Rows::new()
        }
        // verus-boundary 8d52d594f602e7a8ef1a3ad3686e36e859d3f458b9d4562f3454713200995161 Read exact string membership from a serde_json object.
        fn has(map: &Rows, key: &str) -> bool {
            map.contains_key(key)
        }
        // verus-boundary ec30551648966f7ff1d53753abd7ffdd3280eb10572022ee1e7b02ca39be69b9 Insert a clone of the existing JSON receipt under its original key after one_scope or recovery_rows checks membership and uniqueness.
        fn copy_one(dest: &mut Rows, source: &Rows, key: &str) {
            dest.insert(key.to_owned(), source[key].clone());
        }
        // verus-boundary faabdf1cc139771e48e070d08a09063f6315bcc37cb627a5dc792b09d5fcaa82 Wrap the ordered receipt map as a JSON object without changing its entries.
        fn object(m: Rows) -> Self {
            Value::Object(m)
        }
    }
    struct ScopeRequests<'a, 'q> {
        groups: &'a [Group],
        query: &'a mut Query<'q>,
        stock: &'a Rows,
        request: Value,
    }
    impl ScopeBatches for ScopeRequests<'_, '_> {
        type Row = Value;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary eb4791356a329e2638721994998d40a586b274c221903150afa164dcacc5a585 Send the selected range of groups to compiler-receipt-scopes. Bind its JSON reply and original inventory to project_chunk, preserving failure.
        fn read(&mut self, start: usize, end: usize) -> Result<Vec<Value>> {
            self.request["groups"] = json!(&self.groups[start..end]);
            let scopes = (self.query)("compiler-receipt-scopes", &self.request)?;
            Ok(project_chunk(self.stock, &scopes, end - start)?)
        }
    }
    pub struct Schedule<'a> {
        pub plan: &'a Value,
        units: &'a Rows,
        required: Keys,
        pub receipts: Rows,
        // Comparison only. These missing parents cannot count as received.
        evicted: Rows,
        pub waiting: Keys,
        pub lanes: Lanes,
        pub finished: Lanes,
        lane_units: Rows,
        graph: Rows,
    }

    // Match serde_json::Map's lexical field order. Borrow the inventory so a
    // 500-lane request doesn't create copies of millions of dependency ids.
    #[derive(serde::Serialize)]
    pub(crate) struct DispatchGraph<'a> {
        pub(crate) lanes: BTreeMap<String, &'a Value>,
        received: Vec<&'a String>,
        units: &'a Rows,
        waiting: &'a Keys,
    }

    #[derive(serde::Serialize)]
    pub(crate) struct DispatchRequest<'a> {
        active: usize,
        pub(crate) graph: DispatchGraph<'a>,
        matrix: bool,
        maximum: Option<u64>,
        sent: u64,
        serial: u64,
        shard_size: u64,
        unit_size: u64,
    }

    impl<'a> Schedule<'a> {
        // verus-boundary efb01dc828f893297ba9b6e6bd8c32405e6344885fb33aa7236f1a373b390a62 Bind the plan and owned inventory to the publisher schedule validator. Decode its accepted JSON, map unit metadata and set membership into absent_keys, then materialize the verified complements in ordered sets.
        pub fn new(
            plan: &'a Value,
            pending: Value,
            receipts: Value,
            query: &mut Query<'_>,
        ) -> Result<Self> {
            let units = object(&plan["compiler_dag"]["units"])?;
            let count = array(&plan["lanes"])?.len() as u64;
            // The lane inventory can exceed a gigabyte. Move it into the
            // request and take it back after validation, preserving the wire.
            let mut request = json!({"units":units, "lane_count":count});
            request["pending"] = pending;
            request["receipts"] = receipts;
            query("check-compiler-schedule", &request)?;
            let mut pending = request["pending"].take();
            let receipts = request["receipts"].take();
            drop(request);
            let required: Keys = serde_json::from_value(pending["units"].take())?;
            let lanes: Lanes = serde_json::from_value(pending["lanes"].take())?;
            let lane_units = match pending["lane_units"].take() {
                Value::Object(rows) => rows,
                v => serde_json::from_value(v)?,
            };
            let receipts: Rows = serde_json::from_value(receipts)?;
            let mut graph = Rows::new();
            let mut observed = Vec::with_capacity(required.len());
            for k in &required {
                let u = units.get(k).ok_or("unknown pending unit")?;
                graph.insert(k.clone(), json!({"rank":u["rank"],"deps":u["deps"]}));
                observed.push((k, receipts.contains_key(k)));
            }
            let waiting = absent_keys(&observed).into_iter().cloned().collect();
            let pending_lanes: Vec<_> = (0..count).map(|n| (n, lanes.contains(&n))).collect();
            let finished = absent_keys(&pending_lanes).into_iter().collect();
            Ok(Self {
                plan,
                units,
                required,
                receipts,
                evicted: Rows::new(),
                waiting,
                lanes,
                finished,
                lane_units,
                graph,
            })
        }

        // verus-boundary f4a2e06d3a9c55260c209837cac7939243466c086cd6e2743c17f99cca3639b4 Serialize a borrowed projection of the pending lane lists, directed graph, completion keys and original scheduling arguments in the publisher's wire order.
        pub(crate) fn request(
            &self,
            opts: &Options,
            active: usize,
            serial: u64,
            sent: u64,
        ) -> DispatchRequest<'_> {
            let lanes = self
                .lanes
                .iter()
                .map(u64::to_string)
                .map(|key| {
                    let values = &self.lane_units[&key];
                    (key, values)
                })
                .collect();
            DispatchRequest {
                active,
                graph: DispatchGraph {
                    lanes,
                    received: self.receipts.keys().collect(),
                    units: &self.graph,
                    waiting: &self.waiting,
                },
                matrix: opts.matrix,
                maximum: opts.max_active,
                sent,
                serial,
                shard_size: opts.shards_per_batch,
                unit_size: opts.units_per_batch,
            }
        }

        // verus-boundary b13125c314b9fc55258b0fea48ccbce9c2badd528ff54bb8f610becd8e805b51 Serialize the unit and optional shard metadata required by the publisher and bind its process callback to collect_scopes. Empty input makes no request.
        pub fn receipt_groups(
            &self,
            groups: &[Group],
            query: &mut Query<'_>,
        ) -> Result<Vec<Value>> {
            if groups.is_empty() {
                return Ok(Vec::new());
            }
            let units: Rows = self
                .units
                .iter()
                .map(|(k, u)| (k.clone(), json!({"deps":u["deps"],"members":u["members"]})))
                .collect();
            let mut request =
                json!({"units":units,"received":self.receipts.keys().collect::<Vec<_>>()});
            if groups.iter().any(|g| g.0 == "shards") {
                request["lanes"] = self.plan["lanes"].clone();
                request["shards"] = Value::Object(
                    object(&self.plan["shards"])?
                        .iter()
                        .map(|(k, s)| (k.clone(), json!({"members":s["members"]})))
                        .collect(),
                );
            }
            let mut io = ScopeRequests {
                groups,
                query,
                stock: &self.receipts,
                request,
            };
            collect_scopes(&mut io, groups.len())
        }

        // verus-boundary 1cb2ab4cfa21b1e0a3d67b68bd0cdd23f43021dc6ba3129e18fa3275e1676c42 Map the batch numbering diagnostics to CLI errors and apply each decoded key to its corresponding ordered set. The entire assignment_keys result is required before the first removal.
        pub fn assign(
            &mut self,
            serial: u64,
            groups: Vec<Group>,
            scopes: Vec<Value>,
        ) -> Result<Vec<Assignment>> {
            let assignments =
                number_batches(serial, groups, scopes).map_err(|error| match error {
                    NumberingError::MissingScope => "incomplete compiler receipt scopes",
                    NumberingError::Overflow => "batch id overflow",
                })?;
            for key in assignment_keys(&assignments)?.into_iter().flatten() {
                match key {
                    Selection::Lane(n) => {
                        self.lanes.remove(&n);
                    }
                    Selection::Unit(s) => {
                        self.waiting.remove(s);
                    }
                }
            }
            Ok(assignments)
        }

        // verus-boundary 071534514a1ee4424937ae7a76d71c23b86f09b53ecc6ad44852a6216392d903 Borrow the publisher callback, original plan rows, assignment and two destination collections for accept_batch. Its verified branch determines the only update after validation.
        pub fn accept(
            &mut self,
            phase: &str,
            assignment: &[Value],
            result: Value,
            query: &mut Query<'_>,
        ) -> Result<()> {
            let mut batch = Batch {
                units: self.units,
                finished: &mut self.finished,
                receipts: &mut self.receipts,
                evicted: &self.evicted,
                result,
                assignment,
                query,
            };
            accept_batch(&mut batch, phase)
        }
    }

    struct Batch<'a, 'q> {
        units: &'a Rows,
        finished: &'a mut Lanes,
        receipts: &'a mut Rows,
        evicted: &'a Rows,
        assignment: &'a [Value],
        result: Value,
        query: &'a mut Query<'q>,
    }

    impl OutputWire for Value {
        // verus-boundary a2b6fb2fbd8c1f73a8eb00b91934d83d3355d46f476fefc1a00e0efaf709dc07 Compare two optional serde fields by their exact JSON values, including absence.
        fn same(&self, other: &Self, name: &str) -> bool {
            self.get(name) == other.get(name)
        }
    }

    impl BatchIo for Batch<'_, '_> {
        type Error = Box<dyn std::error::Error>;
        type Row = Value;
        // verus-boundary f7ff9b18e6289be7dbefbaefb9025625da2f7cd67efe1b3daa24999e22a887cd Convert the late receipt conflict diagnostic to the coordinator's boxed error.
        fn conflict() -> Self::Error {
            "conflicting compiler unit receipt".into()
        }
        // verus-boundary be66d040f38dbf81ec1c584a37b1b135f34bb20d715cb0409d66d3e4e28af304 Borrow the intersection of the validated batch and live or evicted inputs by unit key, with the plan's context field presence.
        fn overlaps(&self) -> Vec<(bool, &Value, &Value)> {
            self.result
                .as_object()
                .into_iter()
                .flatten()
                .filter_map(|(key, row)| {
                    let previous = parent_row(self.receipts.get(key), self.evicted.get(key))?;
                    let context = self.units.get(key)?.get("context").is_some();
                    Some((context, previous, row))
                })
                .collect()
        }
        // verus-boundary 0d70f1134087e758ed89edff0a8f8bd0f5ff67713595c7bb6f4bb15a373a65a0 Encode the assigned unit rows and exact reply as JSON, then pass the original phase and assignment to the installed check-compiler-batch and propagate its verdict.
        fn validate(&mut self, phase: &str) -> Result<()> {
            let units: Rows = self
                .assignment
                .iter()
                .filter_map(Value::as_str)
                .filter_map(|k| self.units.get(k).map(|row| (k.to_owned(), row.clone())))
                .collect();
            (self.query)(
                "check-compiler-batch",
                &json!({"phase":phase,"assignment":self.assignment,"units":units,"receipts":self.result}),
            )?;
            Ok(())
        }
        // verus-boundary 7408eba24f7adef4d1b15a817f50e9f5069b3c2708bf7dc0b38de26cf53336fa Decode all assigned lane numbers from the publisher's JSON assignment before extending the completed lane set.
        fn record_lanes(&mut self) -> Result<()> {
            self.finished.extend(
                self.assignment
                    .iter()
                    .map(lane)
                    .collect::<Result<Vec<_>>>()?,
            );
            Ok(())
        }
        // verus-boundary be3ca1336eb89dfe10af26c604d25ca737e4685d9fff51c8d0d7f2908407ee21 Borrow validated serde keys and current rows for collect_inputs, bind_worker and parent_row. Evicted parents are never inputs of newly assigned work.
        fn bind_workers(&mut self) -> Result<()> {
            let batch = object(&self.result)?;
            let names: Vec<_> = batch.keys().map(String::as_str).collect();
            checkpoint_binding::collect_inputs(&names, (), |(), key| {
                let unit = self.units.get(key).ok_or("unknown compiler receipt")?;
                bind_worker(unit, key, &batch[key], |dep| {
                    parent_row(batch.get(dep), self.receipts.get(dep))
                })
            })
        }

        // verus-boundary a784e31b963873106f7f0cba824ae6c347b3e95a235ccc826783a64fd66e7531 Decode the publisher-validated receipts as a serde_json object and merge its key-value pairs into the live receipt inventory.
        fn record_units(&mut self) -> Result<()> {
            self.receipts.extend(object(&self.result)?.clone());
            Ok(())
        }
    }

    // verus-boundary 7530e694b46441269b5381b1f2e8b9116fc9e9c3b6a4d622bc1feb9026bc4d7b Borrow the validation fields and wire fingerprint function for confirm_worker and the shared checkpoint codec.
    fn bind_worker<'a>(
        unit: &Value,
        key: &str,
        row: &Value,
        parent: impl Fn(&str) -> Option<&'a Value>,
    ) -> Result<()> {
        use checkpoint_binding::runtime::{checkpoint, field};
        confirm_worker(
            unit.get("context").is_some(),
            || Ok((field(row, "version")?, field(row, "cache_id")?)),
            || {
                checkpoint(
                    unit,
                    key,
                    parent,
                    lean_build_cache::observer_io::fingerprint,
                )
            },
            |msg| msg.into(),
        )
    }

    // verus-boundary ecaa99ca8b62f7f242977136fff5b88150c730a4f74e75d03184d17b2d6ab319 Borrow selected JSON rows in key order for collect_inputs and bind_worker. Copy only missing direct inputs of retained workers into the separate retry inventory.
    fn bind_recovery(
        units: &Rows,
        rows: &Rows,
        fresh: &Rows,
        prior: &Rows,
        saved: &Rows,
    ) -> Result<Rows> {
        let names: Vec<_> = rows.keys().map(String::as_str).collect();
        checkpoint_binding::collect_inputs(&names, Rows::new(), |missing, key| {
            let unit = units.get(key).ok_or("unknown compiler receipt")?;
            let new = fresh.contains_key(key);
            let missing = retained_inputs(unit.get("context").is_some(), new, missing, |table| {
                let deps = checkpoint_binding::runtime::strings(&unit["deps"])?;
                checkpoint_binding::collect_inputs(&deps, table, |table, dep| -> Result<_> {
                    Ok(preserve_input::<Value>(table, dep, rows, prior, saved))
                })
            })?;
            bind_worker(unit, key, &rows[key], |dep| {
                recovery_parent(new, rows.get(dep), missing.get(dep))
            })?;
            Ok(missing)
        })
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn fixture() -> (Value, Value, Value, String, String) {
            let first = "1".repeat(64);
            let last = "2".repeat(64);
            let mut units = json!({});
            let mut rows = json!({});
            for key in [&first, &last] {
                let asset = format!("compiler-unit-{key}.tar.gz");
                let mut unit = json!({
                    "key":asset, "asset":asset, "fingerprint":key,
                    "members":[format!("M{key}")], "artifact_kind":"compiler"
                });
                rows[key] = unit.clone();
                rows[key]["version"] = json!("actions-cache");
                rows[key]["cache_id"] = json!(
                    lean_build_cache::observer_io::fingerprint(&json!([
                        "lean-compiler-checkpoint-v3",
                        key,
                        []
                    ]))
                    .unwrap()
                );
                rows[key]["sha256"] = json!("4".repeat(64));
                rows[key]["bytes"] = json!(16);
                unit["rank"] = json!(0);
                unit["deps"] = json!([]);
                unit["context"] = json!(false);
                units[key] = unit;
            }
            let plan = json!({"lanes":[],"compiler_dag":{"units":units}});
            let pending = json!({"units":[first,last],"lanes":[],"lane_units":{}});
            (plan, pending, rows, first, last)
        }

        fn recovery_pair() -> (Value, Value, Value, String, String) {
            use sha2::{Digest, Sha256};
            let (mut plan, mut pending, mut rows, child, parent) = fixture();
            plan["compiler_dag"]["units"][&child]["deps"] = json!([parent]);
            plan["lanes"] = json!([["P"], ["C"]]);
            plan["shards"] = json!({"P":{"members":[format!("M{parent}")]},
                "C":{"members":[format!("M{child}")]}});
            pending["lanes"] = json!([0, 1]);
            pending["lane_units"] = json!({"0":[parent],"1":[child,parent]});
            let triple = json!([parent, rows[&parent]["cache_id"], rows[&parent]["sha256"]]);
            let input = json!(["lean-compiler-checkpoint-v3", child, [triple]]);
            rows[&child]["cache_id"] = json!(format!(
                "{:x}",
                Sha256::digest(serde_json::to_vec(&input).unwrap())
            ));
            (plan, pending, rows, child, parent)
        }

        #[test]
        fn local_batches_credit_only_accepted_results_before_selecting_again() {
            use std::cell::RefCell;

            assert!(parse(["--plan", "p", "--pending", "q", "--local"]).unwrap().local);
            assert!(!parse(["--plan", "p", "--pending", "q"]).unwrap().local);
            assert!(parse(["--plan", "p", "--pending", "q", "--local", "--matrix"]).is_err());
            assert!(parse(["--plan", "p", "--prepare-only", "--directory", "d", "--local"]).is_err());
            let (plan, pending, rows, child, parent) = recovery_pair();
            let opts = parse(["--plan", "p", "--pending", "q", "--local", "--max-active", "4",
                "--units-per-batch", "1", "--shards-per-batch", "1"]).unwrap();
            let expected = [
                ("units", json!([parent]), json!([]), json!([])),
                ("shards", json!([0]), json!([parent]), json!([parent])),
                ("units", json!([child]), json!([parent]), json!([parent])),
                ("shards", json!([1]), json!([child, parent]), json!([child, parent])),
            ];
            for stop in ["ok", "worker", "judge", "binding", "multiple", "empty", "scope", "stalled", "report"] {
                let mut schedule = Schedule::new(&plan, pending.clone(), json!({}), &mut admit).unwrap();
                let trace = RefCell::new(Vec::new());
                let mut index = 0;
                let mut query = |cmd: &str, request: &Value| -> Result<Value> {
                    let (phase, keys, received, scoped) = &expected[index];
                    trace.borrow_mut().push(cmd.to_owned());
                    match cmd {
                        "plan-compiler-dispatch" => {
                            assert_eq!(request["graph"]["received"], *received);
                            assert_eq!(request["active"], 0);
                            assert_eq!(request["sent"], 0);
                            assert_eq!(request["serial"], index);
                            assert_eq!(request["matrix"], false);
                            assert_eq!(request["maximum"], 1);
                            let group = json!([phase, keys]);
                            let groups = match stop {
                                "multiple" => json!([group, group]),
                                "empty" => json!([]),
                                "stalled" => json!([["units", ["9".repeat(64)]]]),
                                _ => json!([group]),
                            };
                            Ok(json!({"groups":groups}))
                        }
                        "compiler-receipt-scopes" => {
                            if stop == "scope" { return Err("missing receipt scope".into()); }
                            if stop != "stalled" {
                                assert_eq!(request["groups"], json!([[phase, keys]]));
                            }
                            Ok(json!([scoped]))
                        }
                        "check-compiler-batch" => {
                            assert_eq!(request["assignment"], *keys);
                            assert_eq!(request["phase"], *phase);
                            index += 1;
                            if stop == "judge" { return Err("first receipt refusal".into()); }
                            Ok(Value::Null)
                        }
                        _ => panic!("unexpected command {cmd}"),
                    }
                };
                let result = serial_batches(&opts, &mut schedule, &mut query,
                    |(id, phase, keys, scope)| {
                        let (p, k, _, s) = &expected[*id as usize - 1];
                        assert_eq!((phase.as_str(), json!(keys)), (*p, k.clone()));
                        let expected_scope: Rows = s.as_array().unwrap().iter().map(|key| {
                            let key = key.as_str().unwrap();
                            (key.to_owned(), rows[key].clone())
                        }).collect();
                        assert_eq!(*scope, json!(expected_scope));
                        trace.borrow_mut().push("worker".into());
                        if stop == "worker" { return Err("first worker fault".into()); }
                        if phase == "shards" { return Ok(json!({"lanes":keys})); }
                        let key = keys[0].as_str().unwrap();
                        let mut receipt = json!({(key):rows[key]});
                        if stop == "binding" { receipt[key]["cache_id"] = json!("0".repeat(64)); }
                        Ok(receipt)
                    },
                    |_, id| {
                        assert!(id > 0);
                        trace.borrow_mut().push("accepted".into());
                        if stop == "report" { return Err("progress failed".into()); }
                        Ok(())
                    },
                );
                let success = [
                    "plan-compiler-dispatch", "compiler-receipt-scopes", "worker",
                    "check-compiler-batch", "accepted",
                ];
                if stop == "ok" {
                    result.unwrap();
                    assert_eq!(trace.into_inner(), success.repeat(4));
                    assert_eq!(json!(schedule.receipts), rows);
                    assert_eq!(schedule.finished, BTreeSet::from([0, 1]));
                    serial_batches(&opts, &mut schedule, &mut |_, _| panic!("warm query"),
                        |_| panic!("warm worker"), |_, _| panic!("warm report")).unwrap();
                } else {
                    let (message, events) = match stop {
                        "scope" => ("missing receipt scope", 2),
                        "stalled" => (LOCAL_NO_PROGRESS, 2),
                        "report" => ("progress failed", 5),
                        "worker" => ("first worker fault", 3),
                        "judge" => ("first receipt refusal", 4),
                        "binding" => ("compiler checkpoint differs from selected prerequisites", 4),
                        _ => ("expected one ready compiler batch", 1),
                    };
                    assert_eq!(result.unwrap_err().to_string(), message);
                    assert_eq!(trace.into_inner(), success[..events]);
                    if stop == "report" {
                        assert_eq!(json!(schedule.receipts), json!({(parent.clone()): rows[&parent]}));
                    } else {
                        assert!(schedule.receipts.is_empty());
                    }
                    assert!(schedule.finished.is_empty());
                }
            }
        }

        fn refresh_pair(
            s: &mut Schedule<'_>,
            fresh: Value,
            scope: Value,
            answer: Value,
        ) -> Result<Value> {
            let mut seen = Vec::new();
            let out = recover_dispatch(
                s,
                &[(41, 2, "shards".into(), vec![json!(0)], "failure".into())],
                &Active::new(),
                json!({}),
                true,
                &mut |phase| {
                    assert_eq!(phase, "shards");
                    Ok((fresh.clone(), Some(json!({"lanes":[0,1]}))))
                },
                &mut |cmd, req| {
                    seen.push(cmd.to_owned());
                    match cmd {
                        "check-compiler-results" => {
                            assert_eq!(req["receipts"], fresh);
                            Ok(Value::Null)
                        }
                        "compiler-receipt-scopes" => {
                            assert_eq!(req["groups"], json!([["shards", [0]]]));
                            Ok(json!([scope]))
                        }
                        "recover-compiler-dispatch" => {
                            assert_eq!(req["affected"], scope);
                            assert_eq!(req["pending"], json!([0, 1]));
                            Ok(answer.clone())
                        }
                        _ => panic!("{cmd}"),
                    }
                },
            );
            let all = [
                "check-compiler-results",
                "compiler-receipt-scopes",
                "recover-compiler-dispatch",
            ];
            assert_eq!(seen, all[usize::from(fresh == json!({}))..]);
            out
        }

        #[test]
        fn recovery_binds_the_combined_snapshot_before_any_progress() {
            let (plan, pending, rows, child, parent) = recovery_pair();
            let mut s = Schedule::new(&plan, pending, rows.clone(), &mut admit).unwrap();
            s.lanes.remove(&0);
            let prior = json!([s.receipts, s.waiting, s.lanes, s.finished]);
            let mut answer = json!({"attempts":{"shards/0":[41]},"counts":[1],"error":null,
                "received":[child,parent],"waiting":[],"lanes":[0,1],"finished":[]});
            let mut changed = json!({(&parent):rows[&parent]});
            changed[&parent]["sha256"] = json!("a".repeat(64));
            for (field, bad, reason) in [
                ("counts", json!([]), "missing compiler failure counts"),
                ("error", json!(false), "invalid compiler recovery error"),
                (
                    "error",
                    Value::Null,
                    "compiler checkpoint differs from selected prerequisites",
                ),
                (
                    "error",
                    json!("budget"),
                    "compiler checkpoint differs from selected prerequisites",
                ),
            ] {
                let mut reply = answer.clone();
                reply[field] = bad;
                let err =
                    refresh_pair(&mut s, changed.clone(), json!([parent]), reply).unwrap_err();
                assert_eq!(err.to_string(), reason);
                assert_eq!(json!([s.receipts, s.waiting, s.lanes, s.finished]), prior);
            }
            let mut bad = rows.clone();
            bad[&child]["cache_id"] = json!("b".repeat(64));
            assert_eq!(
                refresh_pair(&mut s, bad, json!([parent]), answer.clone())
                    .unwrap_err()
                    .to_string(),
                "compiler checkpoint differs from selected prerequisites"
            );
            assert_eq!(json!([s.receipts, s.waiting, s.lanes, s.finished]), prior);
            let mut new_parent = json!({(&parent):rows[&parent]});
            new_parent[&parent]["physical"] = json!([{"group":"other"}]);
            answer["error"] = json!("budget");
            let err =
                refresh_pair(&mut s, new_parent.clone(), json!([parent]), answer).unwrap_err();
            assert_eq!(err.to_string(), "budget");
            assert_eq!(s.receipts[&parent], new_parent[&parent]);
            assert_eq!(s.receipts[&child], rows[&child]);
            assert_eq!(s.lanes, [0, 1].into());
        }

        #[test]
        fn recovery_keeps_an_evicted_input_out_of_dispatch_until_the_same_output_returns() {
            let (plan, pending, rows, child, parent) = recovery_pair();
            let mut s = Schedule::new(&plan, pending, rows.clone(), &mut admit).unwrap();
            s.lanes.remove(&0);
            let mut answer = json!({"attempts":{"shards/0":[41]},"counts":[1],"error":null,
                "received":[child],"waiting":[parent],"lanes":[0,1],"finished":[]});
            refresh_pair(&mut s, json!({}), json!([parent]), answer.clone()).unwrap();
            assert_eq!(s.waiting, [parent.clone()].into());
            assert_eq!(json!(s.receipts), json!({(&child):rows[&child]}));
            refresh_pair(&mut s, json!({}), json!([]), answer.clone()).unwrap();
            let prior = json!([s.receipts, s.waiting, s.lanes, s.finished]);
            let mut new_parent = json!({(&parent):rows[&parent]});
            new_parent[&parent]["sha256"] = json!("b".repeat(64));
            let fresh_child = json!({(&child):rows[&child]});
            let err = refresh_pair(&mut s, fresh_child, json!([]), answer.clone()).unwrap_err();
            assert_eq!(err.to_string(), "missing compiler prerequisite receipt");
            answer["received"] = json!([child, parent]);
            answer["waiting"] = json!([]);
            let err = refresh_pair(&mut s, new_parent.clone(), json!([]), answer).unwrap_err();
            assert_eq!(
                err.to_string(),
                "compiler checkpoint differs from selected prerequisites"
            );
            let accept = |s: &mut Schedule<'_>, r| {
                s.accept("units", &[json!(parent)], r, &mut |cmd, _| {
                    assert_eq!(cmd, "check-compiler-batch");
                    Ok(Value::Null)
                })
            };
            assert_eq!(
                accept(&mut s, new_parent).unwrap_err().to_string(),
                "conflicting compiler unit receipt"
            );
            assert_eq!(json!([s.receipts, s.waiting, s.lanes, s.finished]), prior);
            accept(&mut s, json!({(&parent):rows[&parent]})).unwrap();
            assert_eq!(json!(s.receipts), rows);
            assert_eq!(s.receipts.len(), 2);
        }

        #[test]
        fn recovery_allows_consistent_replacements_and_legacy_addresses() {
            use sha2::{Digest, Sha256};
            for legacy in [false, true] {
                let (mut plan, pending, rows, child, parent) = recovery_pair();
                let mut replacements = rows.clone();
                replacements[&parent]["sha256"] = json!("a".repeat(64));
                if legacy {
                    for key in [&parent, &child] {
                        plan["compiler_dag"]["units"][key]
                            .as_object_mut()
                            .unwrap()
                            .remove("context");
                        replacements[key]
                            .as_object_mut()
                            .unwrap()
                            .remove("cache_id");
                    }
                } else {
                    let triple = json!([
                        parent,
                        rows[&parent]["cache_id"],
                        replacements[&parent]["sha256"]
                    ]);
                    let input = json!(["lean-compiler-checkpoint-v3", child, [triple]]);
                    replacements[&child]["cache_id"] = json!(format!(
                        "{:x}",
                        Sha256::digest(serde_json::to_vec(&input).unwrap())
                    ));
                    assert_ne!(replacements[&child]["cache_id"], rows[&child]["cache_id"]);
                }
                let mut s = Schedule::new(&plan, pending, rows, &mut admit).unwrap();
                s.lanes.remove(&0);
                let answer = json!({"attempts":{"shards/0":[41]},"counts":[1],"error":null,
                    "received":[child,parent],"waiting":[],"lanes":[0,1],"finished":[]});
                let result =
                    refresh_pair(&mut s, replacements.clone(), json!([parent]), answer).unwrap();
                assert_eq!(result, json!({"shards/0":[41]}));
                assert_eq!(json!(s.receipts), replacements);
            }
        }

        fn admit(cmd: &str, _: &Value) -> Result<Value> {
            assert_eq!(cmd, "check-compiler-schedule");
            Ok(Value::Null)
        }

        #[test]
        fn batch_requires_the_current_parent_before_committing_any_row() {
            use sha2::{Digest, Sha256};
            let hash = |v: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&v).unwrap()));
            let (mut plan, pending, mut rows, child, parent) = fixture();
            plan["compiler_dag"]["units"][&child]["deps"] = json!([parent]);
            plan["compiler_dag"]["units"][&child]["context"] = Value::Null;
            let id = hash(json!(["lean-compiler-checkpoint-v3", parent, []]));
            rows[&parent]["cache_id"] = json!(id);
            let child_id = hash(json!([
                "lean-compiler-checkpoint-v3",
                child,
                [[parent, id, rows[&parent]["sha256"]]]
            ]));
            rows[&child]["cache_id"] = json!(child_id);
            let mut saved = json!({(&parent):rows[&parent]});
            saved[&parent]["physical"] = json!([{"group":"G"}]);
            let next = json!({(&child):rows[&child]});
            let accept = |s: &mut Schedule<'_>, keys: &[Value], result: Value| {
                let mut calls = 0;
                let answer = s.accept("units", keys, result.clone(), &mut |cmd, req| {
                    calls += 1;
                    assert_eq!(cmd, "check-compiler-batch");
                    assert_eq!(req["receipts"], result);
                    assert_eq!(req["assignment"], json!(keys));
                    assert_eq!(req.as_object().unwrap().len(), 4);
                    Ok(Value::Null)
                });
                assert_eq!(calls, 1);
                answer.map_err(|e| e.to_string())
            };
            let single = [json!(child)];
            let both = [json!(parent), json!(child)];
            let schedule =
                |start| Schedule::new(&plan, pending.clone(), start, &mut admit).unwrap();
            let mut empty = schedule(json!({}));
            assert_eq!(
                accept(&mut empty, &single, next.clone()).unwrap_err(),
                "missing compiler prerequisite receipt"
            );
            assert!(empty.receipts.is_empty());
            for key in [&parent, &child] {
                for (field, bad, reason) in [
                    (
                        "cache_id",
                        json!("0".repeat(64)),
                        "compiler checkpoint differs from selected prerequisites",
                    ),
                    (
                        "version",
                        json!("moved"),
                        "invalid compiler worker cache address",
                    ),
                    ("cache_id", Value::Null, "invalid compiler cache_id"),
                ] {
                    let mut changed = rows.clone();
                    changed[key][field] = bad;
                    assert_eq!(accept(&mut empty, &both, changed).unwrap_err(), reason);
                    assert!(empty.receipts.is_empty());
                }
            }
            assert_eq!(accept(&mut empty, &both, rows.clone()), Ok(()));
            assert_eq!(json!(empty.receipts), rows);
            let mut pending = schedule(saved.clone());
            let mut late = saved.clone();
            late[&parent]["sha256"] = json!("5".repeat(64));
            let mut refreshed = schedule(late.clone());
            assert_eq!(
                accept(&mut refreshed, &single, next.clone()).unwrap_err(),
                "compiler checkpoint differs from selected prerequisites"
            );
            assert_eq!(json!(refreshed.receipts), late);
            for _ in 0..2 {
                assert_eq!(accept(&mut pending, &single, next.clone()), Ok(()));
                assert_eq!(pending.receipts.len(), 2);
                assert_eq!(pending.receipts[&parent], saved[&parent]);
            }
        }

        #[test]
        fn late_conflict_does_not_commit_a_partial_batch() {
            let (plan, pending, rows, first, last) = fixture();
            let assignment = [json!(first), json!(last)];
            for key in [&last, &first] {
                let saved = json!({(key):rows[key]});
                for (field, changed) in [
                    ("bytes", json!(17)),
                    ("sha256", json!("5".repeat(64))),
                    ("cache_id", json!("6".repeat(64))),
                    ("version", json!("other")),
                    ("cache_id", Value::Null),
                ] {
                    let mut s =
                        Schedule::new(&plan, pending.clone(), saved.clone(), &mut admit).unwrap();
                    let mut reply = rows.clone();
                    reply[key][field] = changed;
                    let mut calls = 0;
                    let error = s
                        .accept("units", &assignment, reply.clone(), &mut |cmd, req| {
                            calls += 1;
                            assert_eq!(cmd, "check-compiler-batch");
                            assert_eq!(req["assignment"], json!(assignment));
                            assert_eq!(req["receipts"], reply);
                            Ok(Value::Null)
                        })
                        .unwrap_err();
                    assert_eq!(calls, 1);
                    assert_eq!(error.to_string(), "conflicting compiler unit receipt");
                    assert_eq!(json!(s.receipts), saved);
                    assert!(s.finished.is_empty());
                }
            }
        }

        #[test]
        fn duplicate_receipts_allow_same_output_at_another_location() {
            let (mut plan, pending, mut rows, first, last) = fixture();
            for key in [&first, &last] {
                plan["compiler_dag"]["units"][key]
                    .as_object_mut()
                    .unwrap()
                    .remove("context");
                rows[key].as_object_mut().unwrap().remove("cache_id");
            }
            let mut previous = rows.clone();
            previous[&last]["version"] = json!(format!("lean-modules-{}-part-2", "a".repeat(40)));
            let mut s = Schedule::new(&plan, pending, previous, &mut admit).unwrap();
            let mut check = |cmd: &str, _: &Value| {
                assert_eq!(cmd, "check-compiler-batch");
                Ok(Value::Null)
            };
            for _ in 0..2 {
                s.accept(
                    "units",
                    &[json!(last), json!(first)],
                    rows.clone(),
                    &mut check,
                )
                .unwrap();
                assert_eq!(json!(s.receipts), rows);
                assert_eq!(s.receipts.len(), 2);
            }
            for (field, changed) in [("sha256", json!("d".repeat(64))), ("bytes", json!(32))] {
                let mut late = rows.clone();
                late[&last][field] = changed;
                let err = s
                    .accept("units", &[json!(last), json!(first)], late, &mut check)
                    .unwrap_err();
                assert_eq!(err.to_string(), "conflicting compiler unit receipt");
                assert_eq!(json!(s.receipts), rows);
            }
        }

        #[test]
        fn refreshed_output_keeps_publisher_error_first() {
            let (mut plan, pending, rows, first, last) = fixture();
            plan["compiler_dag"]["units"][&last]["context"] = Value::Null;
            let mut previous = json!({(&last):rows[&last]});
            previous[&last]["physical"] = json!([{"group":"G"}]);
            let mut s = Schedule::new(&plan, pending, previous.clone(), &mut admit).unwrap();
            let mut late = rows.clone();
            late[&last].as_object_mut().unwrap().remove("cache_id");
            let assignment = [json!(first), json!(last)];
            let err = s
                .accept("units", &assignment, late.clone(), &mut |_, _| {
                    Err("publisher rejected".into())
                })
                .unwrap_err();
            assert_eq!(err.to_string(), "publisher rejected");
            assert_eq!(json!(s.receipts), previous);
            let mut check = |_: &str, _: &Value| Ok(Value::Null);
            let err = s
                .accept("units", &assignment, late, &mut check)
                .unwrap_err();
            assert_eq!(err.to_string(), "conflicting compiler unit receipt");
            assert_eq!(json!(s.receipts), previous);
            s.accept("units", &assignment, rows.clone(), &mut check)
                .unwrap();
            assert_eq!(json!(s.receipts), rows);
        }
    }

    use process_control::{ChildExt, Control};
    use std::time::{Duration, Instant};
    use time::OffsetDateTime;

    pub struct Output {
        pub success: bool,
        pub stdout: Vec<u8>,
        pub stderr: Vec<u8>,
    }
    pub trait Exec {
        fn command(
            &mut self,
            program: &str,
            args: &[String],
            input: Option<&[u8]>,
            seconds: u64,
        ) -> Result<Option<Output>>;
        fn pause(&mut self, seconds: u64);
        fn now(&self) -> i64;
    }

    // The original process boundary captures both streams while enforcing the
    // timeout. A file on stdin also avoids blocking on a full pipe before wait().
    struct Process(PathBuf);
    impl Exec for Process {
        // verus-boundary 046b4c9063269e72572ae2874cdb208572da9b24844e8a9bcebbf8932e9be454 Feed the original command bytes through a private stdin file, capture both pipes and reap the OS child with process_control's timeout.
        fn command(
            &mut self,
            name: &str,
            args: &[String],
            input: Option<&[u8]>,
            seconds: u64,
        ) -> Result<Option<Output>> {
            let stdin = match input {
                Some(data) => {
                    let file = self.0.join("stdin.json");
                    fs::write(&file, data)?;
                    Stdio::from(fs::File::open(file)?)
                }
                None => Stdio::null(),
            };
            let out = Command::new(name)
                .args(args)
                .stdin(stdin)
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()?
                .controlled_with_output()
                .time_limit(Duration::from_secs(seconds))
                .terminate_for_timeout()
                .wait()?;
            Ok(out.map(|o| Output {
                success: o.status.success(),
                stdout: o.stdout,
                stderr: o.stderr,
            }))
        }
        // verus-boundary 877d4d6c3071f28b21b8088469bf262cb33148c10ebb35301a31b8eb51fd7446 Block on the host timer for the interval selected by the retry policy.
        fn pause(&mut self, seconds: u64) {
            std::thread::sleep(Duration::from_secs(seconds))
        }
        // verus-boundary cea88fc1382e307ecb2010f8baf8d5ff2245ce73656d3941ef5f7ed9a67314f1 Read UTC epoch seconds from the platform clock for GitHub retry and timestamp calculations.
        fn now(&self) -> i64 {
            OffsetDateTime::now_utc().unix_timestamp()
        }
    }

    type Headers = BTreeMap<String, String>;
    pub use super::Api;
    // verus-boundary e4249240996a43fbe05140ca98874bd64dd5d1a71cbc00f3927a235e9934b8ee Decode the gh wire status and response headers from its stdout using Rust's lossy UTF-8 and numeric codecs. included_headers and first_empty_line select the header and preserve the artifact body.
    fn parse_response(bytes: Vec<u8>, pages: bool) -> Result<(u16, Headers, Vec<u8>)> {
        let mut headers = Headers::new();
        if !included_headers(&bytes, pages) {
            return Ok((0, headers, bytes));
        }
        let (n, body) = first_empty_line(&bytes).ok_or("missing GitHub response body")?;
        let head = String::from_utf8_lossy(&bytes[..n]);
        let mut lines = head.lines();
        let status = lines
            .next()
            .and_then(|l| l.split_whitespace().nth(1))
            .ok_or("missing GitHub status")?
            .parse()?;
        for line in lines {
            if let Some((name, value)) = line.split_once(':') {
                headers.insert(name.to_ascii_lowercase(), value.trim().to_owned());
            }
        }
        Ok((status, headers, bytes[body..].to_vec()))
    }
    // verus-boundary 86db97a738a7c90707a0d74fcaf43af3571c4c5f5acf9e7433eb95f632f45b33 Format the HTTP status, request id, retry hint and original gh stderr for the process diagnostic.
    fn diagnostic(code: u16, headers: &Headers, message: &str) -> String {
        let mut parts = Vec::new();
        if code != 0 {
            parts.push(format!("HTTP {code}"));
        }
        for name in ["Retry-After", "X-GitHub-Request-Id"] {
            if let Some(value) = headers.get(&name.to_lowercase()).filter(|v| !v.is_empty()) {
                parts.push(format!("{name}: {value}"));
            }
        }
        [parts.join(", "), message.to_owned()]
            .into_iter()
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join(": ")
    }
    // verus-boundary 900d21a0ced1e844e23a0c2eecd2dabb114946bb24f0ececd60669411a53a4bd Read gh's paginated error text via Unicode string matching and alphanumeric classification. http_digits checks the status token and its word boundaries.
    fn status_in_message(m: &str) -> u16 {
        for (i, _) in m.match_indices("HTTP ") {
            let word = |c: char| c.is_alphanumeric() || c == '_';
            let rest = &m[i + 5..];
            let before = m[..i].chars().next_back().is_some_and(word);
            let after = rest.chars().nth(3).is_some_and(word);
            if let Some(code) =
                http_digits(rest.as_bytes().get(..3).unwrap_or_default(), before, after)
            {
                return code;
            }
        }
        0
    }

    // verus-boundary 75cc30070328f9775486bf41b4ecbc576ee6f85eaed3ab664b8a8c578b8de4d5 Decode quota header fields through the decimal and RFC 2822 timestamp parsers. read_backoff and read_delay decide how many seconds to wait.
    fn delay(headers: &Headers, attempt: u8, limited: bool, now: i64) -> u64 {
        use time::format_description::well_known::Rfc2822;
        let numeric = |s: &String| s.parse::<u64>().ok().filter(|_| decimal_hint(s.as_bytes()));
        let after = headers.get("retry-after");
        let hint = after.and_then(numeric);
        let date = after
            .and_then(|s| OffsetDateTime::parse(s, &Rfc2822).ok())
            .map(|d| d.unix_timestamp());
        let reset = headers
            .get("x-ratelimit-reset")
            .filter(|_| {
                headers
                    .get("x-ratelimit-remaining")
                    .is_some_and(|v| v == "0")
            })
            .and_then(numeric);
        read_delay(
            read_backoff(attempt, limited),
            limited,
            hint,
            date,
            reset,
            now,
        )
    }

    struct GetRequest<'a, E> {
        api: &'a mut Api<E>,
        endpoint: &'a str,
        pages: bool,
        conditional: bool,
        reason: String,
    }
    impl<E: Exec> GetIo for GetRequest<'_, E> {
        type Data = (Vec<u8>, Headers);
        type Error = Box<dyn std::error::Error>;
        // verus-boundary e115dcfddf0d957833bdfde1709d2dfa42aeb9d715db1e3509657c31600d788e Issue one gh GET with the endpoint's validator, then decode status, headers and stderr. The verified select_page, response_code, is_limited and read_delay supply the response and timing facts to get_attempt. This adapter performs no retry.
        fn request(&mut self, attempt: u8) -> Result<GetReply<Self::Data, Self::Error>> {
            let endpoint = self.endpoint;
            let pages = self.pages;
            let conditional = self.conditional;
            let saved = self
                .api
                .page
                .as_ref()
                .filter(|_| self.api.has_validator(endpoint, conditional));
            let mut args = vec!["api".into(), "--allow-escape-sequences".into()];
            if let Some(p) = saved {
                args.extend(["-H".into(), format!("If-None-Match: {}", p.etag)]);
            }
            if pages {
                args.extend(["--paginate".into(), "--slurp".into()]);
            } else {
                args.push("--include".into());
            }
            args.push(format!("repos/{}/{endpoint}", self.api.repo));

            let Some(output) = self.api.exec.command("gh", &args, None, 120)? else {
                return Ok(GetReply::Failure {
                    status: 0,
                    limited: false,
                    interrupted: true,
                    seconds: read_backoff(attempt, false),
                    error: format!("GitHub {endpoint} timed out").into(),
                });
            };
            let (status, headers, body) = parse_response(output.stdout, pages)?;
            let etag = headers.get("etag").map_or("", String::as_str);
            let same = saved.is_some_and(|p| same_validator(etag.as_bytes(), p.etag.as_bytes()));
            match self.api.select_page(
                endpoint,
                conditional,
                status,
                output.success,
                etag,
                validator(etag.as_bytes()),
                same,
                body,
            ) {
                PageAction::Body(data) => return Ok(GetReply::Complete((data, headers))),
                PageAction::Reject => {
                    return Err(format!("unexpected HTTP 304 for GitHub {endpoint}").into());
                }
                PageAction::Clear => {
                    return Ok(GetReply::Changed(
                        format!("unexpected HTTP 304 for GitHub {endpoint}").into(),
                    ));
                }
                PageAction::Failure => {}
            }
            let stderr = String::from_utf8_lossy(&output.stderr);
            let message = stderr.trim();
            let status = response_code(status, status_in_message(message));
            let lower = message.to_lowercase();
            let limited = is_limited(
                status,
                headers.contains_key("retry-after"),
                headers
                    .get("x-ratelimit-remaining")
                    .is_some_and(|v| v == "0"),
                lower.contains("rate limit"),
            );
            let interrupted = [
                "timed out",
                "i/o timeout",
                "connection reset",
                "unexpected eof",
                "tls handshake",
            ]
            .iter()
            .any(|s| lower.contains(s));

            self.reason = diagnostic(status, &headers, message);
            Ok(GetReply::Failure {
                status,
                limited,
                interrupted,
                seconds: if retry_read(attempt, status, limited, interrupted) {
                    delay(&headers, attempt, limited, self.api.exec.now())
                } else {
                    0
                },
                error: format!("GitHub {endpoint}: {}", self.reason).into(),
            })
        }
        // verus-boundary b9b80f1aaefba43e16c97c8883fde9b81ff2ce2593104005ca95ddc98b1e4456 Forward the verified discard event to Api::invalidate on the live client borrowed by this request.
        fn clear(&mut self) {
            self.api.invalidate();
        }
        // verus-boundary 795f95fcd2dc5bd58ffff29357dd5fdd2c4c1dbeb781e4421d18a8aecae74ea3 Print the upstream rate diagnostic to stderr if requested and invoke the host timer with the verified delay.
        fn wait(&mut self, seconds: u64, limited: bool) {
            if limited {
                eprintln!(
                    "GitHub rate limit for {}; retry in {seconds}s ({})",
                    self.endpoint, self.reason
                );
            }
            self.api.exec.pause(seconds);
        }
    }

    impl<E: Exec> Api<E> {
        // verus-boundary 78a57363a571d592ebbd83f0af7ab03619c674746137054ae8de4ed50cae41f0 Bind the gh process and endpoint to get_attempt, carrying the allow_conditional admission and the has_validator result. Errors and binary data cross the CLI boundary unchanged.
        pub fn read(
            &mut self,
            endpoint: &str,
            pages: bool,
            conditional: bool,
        ) -> Result<(Vec<u8>, Headers)> {
            if !allow_conditional(pages, conditional) {
                return Err("only single-page GETs can use conditional requests".into());
            }
            let saved = self.has_validator(endpoint, conditional);
            let mut request = GetRequest {
                api: self,
                endpoint,
                pages,
                conditional,
                reason: String::new(),
            };
            get_attempt(&mut request, 0, saved)
        }
        // verus-boundary 98e1320859113357fd7b04796e78a52d6a3665de138cd94f76afc107dd2428ba Deserialize the observed GitHub GET payload using serde_json, preserving empty bodies as JSON null and all response headers.
        pub fn get(
            &mut self,
            path: &str,
            pages: bool,
            conditional: bool,
        ) -> Result<(Value, Headers)> {
            let (raw, headers) = self.read(path, pages, conditional)?;
            Ok((
                if raw.trim_ascii().is_empty() {
                    Value::Null
                } else {
                    serde_json::from_slice(&raw)?
                },
                headers,
            ))
        }

        // Only a confirmed, rate-limited rejection is safe to resubmit. An
        // uncertain POST, including a lost classifier response, goes to resolve.
        // verus-boundary d48818ec08b27657f91548c65d745d0c27c283400a61d9548fc1d250c85ed297 Serialize a dispatch payload once for gh and present the verified submit_attempt result on the CLI diagnostic and API result channels.
        pub fn post(
            &mut self,
            endpoint: &str,
            payload: &Value,
            classifier: &str,
        ) -> Result<Option<u64>> {
            let args = [
                "api",
                "--allow-escape-sequences",
                "--include",
                "--method",
                "POST",
                "--input",
                "-",
                &format!("repos/{}/{endpoint}", self.repo),
            ]
            .map(str::to_owned);

            let data = serde_json::to_vec(payload)?;
            let mut post = PostRequest {
                exec: &mut self.exec,
                endpoint,
                classifier,
                args: &args,
                data: &data,
                diagnostic: String::new(),
            };
            match submit_attempt(&mut post, 1) {
                Ok(None) => {
                    eprintln!("unconfirmed GitHub {endpoint}: {}", post.diagnostic);
                    Ok(None)
                }
                Ok(id) => Ok(id),
                Err(()) => Err(format!("GitHub {endpoint}: {}", post.diagnostic).into()),
            }
        }
    }

    struct PostRequest<'a, E> {
        exec: &'a mut E,
        endpoint: &'a str,
        classifier: &'a str,
        args: &'a [String],
        data: &'a [u8],
        diagnostic: String,
    }

    impl<E: Exec> DispatchPost for PostRequest<'_, E> {
        // verus-boundary c8a2a14a0146a126ca8bea9a7cd28925a3684cebd9b70e117c3526c13f60ee80 Send one fixed POST, capture that process result, run the pinned chrono-ci classifier and decode its reply as an observation. No retries occur at this I/O boundary.
        fn issue(&mut self, attempt: u8) -> Option<Observation> {
            let unknown = Observation {
                run: false,
                id: 0,
                reject: false,
                retry: false,
                seconds: 0,
            };
            let out = match self.exec.command("gh", self.args, Some(self.data), 120) {
                Err(e) => {
                    self.diagnostic = e.to_string();
                    return None;
                }
                Ok(None) => {
                    self.diagnostic = "dispatch timed out".into();
                    return Some(unknown);
                }
                Ok(Some(out)) => out,
            };
            let stderr = String::from_utf8_lossy(&out.stderr);
            let observation = json!({"success":out.success,"attempt":attempt,"now":self.exec.now(),
                "stdout":String::from_utf8_lossy(&out.stdout),"stderr":stderr.trim()});
            let input = observation.to_string();
            let classified = self.exec.command(
                self.classifier,
                &["classify-workflow-dispatch".into()],
                Some(input.as_bytes()),
                30,
            );
            let reply = match classified {
                Ok(Some(r)) if r.success => serde_json::from_slice::<Value>(&r.stdout).ok(),
                _ => None,
            };
            let Some(reply) = reply.filter(Value::is_object) else {
                self.diagnostic = "classifier failure".into();
                return Some(unknown);
            };
            let action = &reply["action"];
            self.diagnostic = [
                reply["diagnostic"].as_str().unwrap_or_default(),
                stderr.trim(),
            ]
            .into_iter()
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join(": ");
            Some(Observation {
                run: action == "run",
                id: reply["id"].as_u64().unwrap_or(0),
                reject: action == "reject",
                retry: action == "retry",
                seconds: reply["seconds"].as_u64().unwrap_or(0),
            })
        }
        // verus-boundary 80052ce52b6875a8fcfb6388567fcc06d15a3fc3667448d544ada91f93074f76 Log the server's rate limit diagnostic and wait on the host timer for the positive delay selected by submit_attempt.
        fn wait(&mut self, seconds: u64) {
            eprintln!(
                "GitHub rate limit for {}; retry in {seconds}s ({})",
                self.endpoint, self.diagnostic
            );
            self.exec.pause(seconds);
        }
    }
    use std::os::unix::fs::DirBuilderExt;

    struct Scratch(PathBuf);
    impl Scratch {
        // verus-boundary c2fe4bd0c02163d93c09374843b9b3ea9e8c0a41d405932b63267143c06f9649 Create the private 0700 request directory under the operating system's temporary directory using the current process id.
        fn new() -> Result<Self> {
            let root = env::temp_dir().join(format!("compiler-coordinator-{}", std::process::id()));
            fs::DirBuilder::new().mode(0o700).create(&root)?;
            Ok(Self(root))
        }
    }
    impl Drop for Scratch {
        // verus-boundary 8ede8ba408cf094980ba81ce2d057f976efaf8f358db206dcf05bbf9c2cde44e Release this process's temporary request and response files through filesystem removal.
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    // verus-boundary fde0937d6ec31d3ce2b648809a11bfa45d86c720c4fd0be106ca337ea96fa9b8 Read a plan or pending file through the OS and deserialize the bytes with serde_json.
    fn read(path: &Path) -> Result<Value> {
        Ok(serde_json::from_reader(std::io::BufReader::new(
            fs::File::open(path)?,
        ))?)
    }

    // verus-boundary 7ce447290b2d6582f0a82044c4f8551f778683a2fa65bd86268e804a8cef8589 Stream the publisher request into a buffered OS file, finish all writes before invoking the sibling CLI, and decode its stdout or preserve stderr and status.
    fn publisher(
        cmd: &str,
        request: &impl serde::Serialize,
        data: Option<&Path>,
        root: &Path,
    ) -> Result<Value> {
        let path = root.join("request.json");
        {
            let mut file = std::io::BufWriter::with_capacity(128 * 1024, fs::File::create(&path)?);
            serde_json::to_writer(&mut file, request)?;
            file.flush()?;
        }
        let mut command = publication()?;
        command.arg(cmd).arg(path);
        if let Some(file) = data {
            command.arg(file);
        }
        let out = command.output()?;
        if !out.status.success() {
            let error = String::from_utf8_lossy(&out.stderr);
            if error.trim().is_empty() {
                return Err(format!("{cmd} rejected the request").into());
            }
            return Err(error.trim().to_string().into());
        }
        if out.stdout.is_empty() {
            return Ok(Value::Null);
        }
        Ok(serde_json::from_slice(&out.stdout)?)
    }
    // verus-boundary 9fe45350296c85e7665f2d8998f74ba7ab7660f99d46eb26bf6be101b0e7df92 Encode the UTC dispatch_window timestamp with the time crate for GitHub's created filter.
    fn since(now: i64) -> Result<String> {
        let time = OffsetDateTime::from_unix_timestamp(
            dispatch_window(now).ok_or("invalid dispatch timestamp")?,
        )?;
        Ok(format!(
            "{:04}-{:02}-{:02}T{:02}%3A{:02}%3A{:02}Z",
            time.year(),
            time.month() as u8,
            time.day(),
            time.hour(),
            time.minute(),
            time.second()
        ))
    }
    const WORKFLOW: &str = "actions/workflows/ci-lean-generation-compile.yml";
    pub type GitHub<E> = WorkflowClient<E, Instant>;
    impl RunsPage for Value {
        type Row = Value;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary d96e003c6e12f75f3d8d1bcc8defe5e05cdd75499dccd3620d66ac9475d08fe7 Decode the workflow_runs JSON array through serde_json and transfer ownership of its entries, preserving wire type errors.
        fn take_rows(&mut self) -> Result<Vec<Value>> {
            self.get_mut("workflow_runs")
                .and_then(Value::as_array_mut)
                .map(std::mem::take)
                .ok_or_else(|| "expected a compiler list".into())
        }
    }
    impl<E: Exec> GitHub<E> {
        // verus-boundary df4faf98f0434bf5a1a70035abea27f375852430e21e2b51425fd05ef2988085 Format the child run title required by the workflow_dispatch API and the installed compiler job matching command.
        fn title(&self, batch: u64, phase: &str) -> String {
            format!(
                "Compiler release {}/{}/{batch} {phase}",
                self.parent, self.attempt
            )
        }
        // verus-boundary 60d7f592b6a3992f0276e54b326a13abead01a8bf7c354e685e61f7175e02f23 Serialize the repository, workflow id and title in the request format of the publisher's child identity validator.
        fn identity(&self, title: &str) -> Value {
            json!({"repo":self.api.repo,"workflow_id":self.workflow_id,"title":title})
        }
        // verus-boundary 1ef54b7b41f5ed67a64577c8d3e1d9111bac170768ed8c328e8dc378e44d1e80 Bind the protected branch, created filter and pagination mode to the GitHub runs endpoint. Decode the gh single-page object or slurped JSON list and pass its pages to collect_runs.
        fn runs(&mut self, created: &str, pages: bool) -> Result<Vec<Value>> {
            let path = format!(
                "{WORKFLOW}/runs?event=workflow_dispatch&branch={}&per_page=100&created=%3E%3D{created}",
                self.branch
            );
            let (result, _) = self.api.get(&path, pages, !pages)?;
            let listing = match (pages, result) {
                (true, Value::Array(list)) => list,
                (true, _) => return Err("expected a compiler list".into()),
                (false, page) => vec![page],
            };
            collect_runs(listing)
        }
        // verus-boundary d30767eb6e5e8849bab9e0c8ef92a52f3c8e72f628c7797b2b7ea97c73dd25d9 Bind the child attempt-one GitHub endpoint to collect_jobs and return its complete result as a serde_json array.
        pub fn jobs(&mut self, id: u64) -> Result<Value> {
            let mut listing = JobListing {
                api: &mut self.api,
                path: format!("actions/runs/{id}/attempts/1/jobs?per_page=100"),
            };
            Ok(Value::Array(collect_jobs(&mut listing)?))
        }
        // verus-boundary eef39a263c2a66789f54ad2484bd8c0751b3d41c19227163724266d652f1884c Deserialize the protected branch, space dispatches on the monotonic OS timer and bind the observed start time, API and publisher to dispatch_child.
        pub fn submit(
            &mut self,
            payload: &Value,
            title: &str,
            classifier: &str,
            query: &mut Query<'_>,
        ) -> Result<u64> {
            self.branch = unit(&payload["ref"])?.to_owned();
            if let Some(last) = self.last_dispatch {
                std::thread::sleep(Duration::from_secs(1).saturating_sub(last.elapsed()));
            }
            self.last_dispatch = Some(Instant::now());
            let start = since(self.api.exec.now())?;
            let mut child = DispatchChild {
                github: self,
                start,
                payload,
                title,
                classifier,
                query,
                rows: Vec::new(),
            };
            dispatch_child(&mut child)
        }

        // verus-boundary 952a8f6f8da3ec6d1a9de39695825671a342bb98c69888651c8e9047fdde61f8 Bind the publisher and cache command callbacks, the first assignment and the source JSON to handoff, returning the empty-input error if there is no batch.
        pub(crate) fn encode<'p>(
            &self,
            source: &Value,
            assignments: &[Assignment],
            matrix: bool,
            root: &Path,
            publisher: &mut EncodePublisher<'p>,
            put: &mut PutReceipts<'p>,
        ) -> Result<Value> {
            let mut bundle = Bundle {
                parent: self.parent,
                attempt: self.attempt,
                source,
                first: assignments.first().ok_or("empty assignments")?,
                assignments,
                root,
                publisher,
                put,
            };
            handoff(&mut bundle, matrix)
        }

        // verus-boundary 5aa63e263c29dc0f625d662365a69a3d76fa2585851ed741553ed88d0d6df67a Encode this child's identity, batches and listing as the installed publisher's JSON request and decode poll_results output into batch and conclusion pairs.
        pub fn results(
            &mut self,
            id: u64,
            title: &str,
            batches: &BTreeSet<u64>,
            row: Option<&Value>,
            matrix: bool,
            query: &mut Query<'_>,
        ) -> Result<Vec<(u64, String)>> {
            let request = json!({"dispatch":self.identity(title),"identifier":id,"batches":batches,"row":row,"matrix":matrix});
            let mut poll = JobPoll {
                github: self,
                id,
                request,
                query,
            };
            Ok(serde_json::from_value(poll_results(&mut poll)?)?)
        }

        // verus-boundary a3ad74467d6f07541ef42d06aa9ea6e41460114515e9f8e5bb08cbe29bbaa927 Bind the concrete API, child id, batch, directory and publisher to fetch_result, mapping absence after exhaustion to the original CLI error.
        pub fn result(
            &mut self,
            id: u64,
            batch: u64,
            root: &Path,
            check: impl FnMut(&str, &Value, Option<&Path>, &Path) -> Result<Value>,
        ) -> Result<Value> {
            let mut task = ResultArtifact {
                github: self,
                id,
                batch,
                root,
                check,
            };
            fetch_result(&mut task, 0)?
                .ok_or_else(|| format!("child {id} has no unique live result artifact").into())
        }
    }

    type EncodePublisher<'a> = dyn FnMut(&str, &Value, Option<&Path>, &Path) -> Result<Value> + 'a;
    type PutReceipts<'a> = dyn FnMut(&str, &str, &Path) -> Result<()> + 'a;
    struct Bundle<'a, 'p> {
        parent: u64,
        attempt: u64,
        source: &'a Value,
        first: &'a Assignment,
        assignments: &'a [Assignment],
        root: &'a Path,
        publisher: &'a mut EncodePublisher<'p>,
        put: &'a mut PutReceipts<'p>,
    }

    impl HandoffIo for Bundle<'_, '_> {
        type File = (String, Value, PathBuf);
        type Payload = Value;
        type Error = Box<dyn std::error::Error>;

        // verus-boundary e75a769e57447af4ccfc233a23ef389b59fbf00c912f565724e22c0f96ec78f0 Pass the assignment JSON and matrix file path to the installed compose-compiler-matrix command and keep its returned job list.
        fn matrix(&mut self) -> Result<Self::File> {
            let path = self.root.join("compiler-matrix.json");
            let jobs = (self.publisher)(
                "compose-compiler-matrix",
                &json!(self.assignments),
                Some(&path),
                self.root,
            )?;
            Ok(("matrix".to_owned(), jobs, path))
        }
        // verus-boundary 17bc3b9d8a03f9cc91c6d841e302166500fa569cf92f128ee236424f21e4d539 Serialize the single assignment's receipt scope into the OS scratch directory and encode its value list as JSON.
        fn receipts(&mut self) -> Result<Self::File> {
            let path = self.root.join("receipts.json");
            let (_, phase, values, scope) = self.first;
            fs::write(&path, serde_json::to_vec(scope)?)?;
            Ok((phase.clone(), json!(values), path))
        }
        // verus-boundary f18f8f99074ccabd8db0bb1136d171a31f82804108c2e2f7d2c66625cd4631dc Use the installed encode-compiler-dispatch command with the source and parent identity. Decode both required wire fields, mapping the explicit JSON null digest to None.
        fn encode(
            &mut self,
            file: &Self::File,
            inline: u64,
            limit: u64,
        ) -> Result<(Value, Option<String>)> {
            let (phase, assignment, path) = file;
            let request = json!({"parent_run":self.parent.to_string(),"parent_attempt":self.attempt.to_string(),
                "source":self.source,"batch":self.first.0,"phase":phase,"assignment":assignment,
                "inline_limit":inline,"dispatch_limit":limit});
            let mut dispatch =
                (self.publisher)("encode-compiler-dispatch", &request, Some(path), self.root)?;
            let digest = match dispatch.get("digest").ok_or("missing dispatch digest")? {
                Value::Null => None,
                value => Some(unit(value)?.to_owned()),
            };
            let payload = dispatch
                .get_mut("payload")
                .ok_or("missing dispatch payload")?
                .take();
            Ok((payload, digest))
        }
        // verus-boundary 1d5b54606f07525da247e784ca3db35f41006cf46dd268ab60a40646a0498833 Bind the digest and file from handoff to the compiler-receipts-put command callback.
        fn upload(&mut self, file: &Self::File, digest: &str) -> Result<()> {
            (self.put)("compiler-receipts-put", digest, &file.2)
        }
    }

    // verus-boundary f7d57cb2c6a7f1a55e18d85bac9aba0a4036938a8b9167335de63820e9168c2c Launch the sibling publisher with the supplied operation, digest and file. Forward process errors or the unsuccessful exit status.
    fn put_dispatch(op: &str, digest: &str, file: &Path) -> Result<()> {
        let status = publication()?.arg(op).arg(digest).arg(file).status()?;
        if !status.success() {
            return Err(format!("compiler-receipts-put failed: {status}").into());
        }
        Ok(())
    }
    struct DispatchChild<'a, 'q, E> {
        github: &'a mut GitHub<E>,
        start: String,
        payload: &'a Value,
        title: &'a str,
        classifier: &'a str,
        query: &'a mut Query<'q>,
        rows: Vec<Value>,
    }
    impl<E: Exec> ChildIo for DispatchChild<'_, '_, E> {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 9da5996e29815f42ff83bba59580e3a884413c50a66bb22d74fdde33268a3a9d Forward a single dispatch operation to the existing HTTP classifier and submit_attempt with the installed classifier and original payload.
        fn dispatch(&mut self) -> Result<Option<u64>> {
            self.github.api.post(
                &format!("{WORKFLOW}/dispatches"),
                self.payload,
                self.classifier,
            )
        }
        // verus-boundary 3237b4b785b1b9eb66470568032ce74a6567774bb38d30f3b49722c857ff09b0 Send the pinned publisher the observation number, identity and listing and decode its child identifier, failure message or delayed lookup response.
        fn resolve(&mut self, n: u64) -> Result<Resolution> {
            if n == 0 {
                eprintln!(
                    "Recovering dispatch {} after an unconfirmed response",
                    self.title
                );
            }
            let request = json!({"dispatch":self.github.identity(self.title),"poll":n,"rows":std::mem::take(&mut self.rows)});
            let decision = (self.query)("resolve-compiler-dispatch", &request)?;
            if let Some(id) = decision["identifier"].as_u64() {
                return Ok(Resolution::Found(id));
            }
            if let Some(message) = decision["error"].as_str() {
                return Err(message.to_owned().into());
            }
            Ok(Resolution::Observe(
                lane(&decision["poll"])?,
                lane(&decision["delay"])?,
            ))
        }
        // verus-boundary 9533258ec4f4755c1935b7622dcc09dbdf51078fb5c146c7e6a8805fdb2a5c22 Use the host timer for the chosen delay and retrieve the paginated GitHub workflow listing from the original dispatch window.
        fn observe(&mut self, seconds: u64) -> Result<()> {
            self.github.api.exec.pause(seconds);
            self.rows = self.github.runs(&self.start, true)?;
            Ok(())
        }
        // verus-boundary ed0feba193530fb3416c4a2c6e8b30a28be23bc4e88d58c99a3badeb05022869 Construct the CLI error for an invalid observation returned by the external resolver.
        fn invalid(&self) -> Self::Error {
            "invalid compiler run observation".into()
        }
    }

    struct JobListing<'a, E> {
        api: &'a mut Api<E>,
        path: String,
    }
    impl<E: Exec> JobPages for JobListing<'_, E> {
        type Row = Value;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 12adad3170407ae9090ab1b455b9893301e28cd6b43289c01c97bc03c0df774e Format one GitHub jobs page request and decode its jobs array and Link header. collect_jobs supplies the page and decides whether to continue.
        fn get(&mut self, page: u64) -> Result<(Vec<Value>, bool)> {
            let target = if page == 1 {
                self.path.clone()
            } else {
                format!("{}&page={page}", self.path)
            };
            let (mut v, h) = self.api.get(&target, false, false)?;
            let Value::Array(rows) = v.get_mut("jobs").map(Value::take).unwrap_or(Value::Null)
            else {
                return Err("expected a compiler list".into());
            };
            Ok((
                rows,
                h.get("link").is_some_and(|s| s.contains("rel=\"next\"")),
            ))
        }
        // verus-boundary 94358d292c7163291900e56048cf9f39beea7ef8515ced242fc3b63145bef8ab Encode the exhausted page counter as the CLI's boxed error message.
        fn overflow(&self) -> Self::Error {
            "compiler job listing page overflow".into()
        }
    }

    struct JobPoll<'a, 'q, E> {
        github: &'a mut GitHub<E>,
        id: u64,
        request: Value,
        query: &'a mut Query<'q>,
    }
    impl<E: Exec> JobIo for JobPoll<'_, '_, E> {
        type Data = Value;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 828d9a4e80d2a33cdd154a8566029688a1e2fed03dfead1e027e91e986fa858f Call the installed compiler-job-results with this request and decode its fetch tag and results from the serde_json response. The verified poll_results chooses any subsequent reads.
        fn inspect(&mut self) -> Result<Reply<Value>> {
            let mut reply = (self.query)("compiler-job-results", &self.request)?;
            Ok(Reply {
                run: reply["fetch"] == "run",
                jobs: reply["fetch"] == "jobs",
                value: reply["results"].take(),
            })
        }
        // verus-boundary abec9b546a744268da1a2ba6cb4d0380bc8f71df4b3b36915b72c4dfc6435b07 GET this run from GitHub and write the exact row and API provenance flag into the compiler-job-results request.
        fn exact(&mut self) -> Result<()> {
            self.request["row"] = self
                .github
                .api
                .get(&format!("actions/runs/{}", self.id), false, false)?
                .0;
            self.request["exact"] = json!(true);
            Ok(())
        }
        // verus-boundary adb3df1dd6ebee7fd6509d32f581ed6fca4048c929af38b653303bd7964dd1e5 Populate the publisher request with the GitHub job list for this child attempt, preserving transport failures.
        fn jobs(&mut self) -> Result<()> {
            self.request["jobs"] = self.github.jobs(self.id)?;
            Ok(())
        }
    }

    struct ResultArtifact<'a, E, F> {
        github: &'a mut GitHub<E>,
        id: u64,
        batch: u64,
        root: &'a Path,
        check: F,
    }

    impl<E: Exec, F: FnMut(&str, &Value, Option<&Path>, &Path) -> Result<Value>> ArtifactIo
        for ResultArtifact<'_, E, F>
    {
        type Ticket = (u64, Value);
        type Data = Value;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 6b22817129d7e5998ab9a86aa4ec7700f52924979150f0f8f7eac8679bfe3242 Request this child's named artifacts from GitHub and pass the metadata to compiler-result-artifact. Decode its null or artifact id response and preserve the matching request.
        fn lookup(&mut self) -> Result<Option<Self::Ticket>> {
            let name = format!("compiler-result-{}-{}", self.github.attempt, self.batch);
            let path = format!("actions/runs/{}/artifacts?name={name}", self.id);
            let mut metadata = self.github.api.get(&path, false, false)?.0;
            let request = json!({"identifier":self.id,"attempt":self.github.attempt,"batch":self.batch,"artifacts":metadata["artifacts"].take()});
            let item = (self.check)("compiler-result-artifact", &request, None, self.root)?;
            if item.is_null() {
                return Ok(None);
            }
            Ok(Some((
                item.as_u64().ok_or("invalid compiler artifact id")?,
                request,
            )))
        }
        // verus-boundary 914af268462164bbf578d01990710a87fac2d897a7ee7e02aee6a58a894a8f10 Fetch the selected ZIP bytes into the private directory and pass the original request and archive to the installed digest and member validator.
        fn read(&mut self, (artifact, request): Self::Ticket) -> Result<Value> {
            let bytes = self
                .github
                .api
                .read(&format!("actions/artifacts/{artifact}/zip"), false, false)?
                .0;
            let archive = self.root.join("result.zip");
            fs::write(&archive, bytes)?;
            (self.check)(
                "compiler-result-artifact",
                &request,
                Some(&archive),
                self.root,
            )
        }
        // verus-boundary 6062fe05a11ce73185a9c718c9d53d257210fd121ae6e0ae8764be34f4ae5e87 Wait on the host timer for the missing-result interval selected by fetch_result.
        fn delay(&mut self, seconds: u64) {
            self.github.api.exec.pause(seconds);
        }
    }
    pub type Active = BTreeMap<u64, Group>;
    type Failed = (u64, u64, String, Vec<Value>, String);
    type Refresh<'a> = dyn FnMut(&str) -> Result<(Value, Option<Value>)> + 'a;

    #[derive(serde::Deserialize)]
    struct RecoveryReply {
        received: Vec<Value>,
        waiting: Keys,
        lanes: Lanes,
        finished: Lanes,
        counts: Vec<u64>,
        attempts: BTreeMap<String, Vec<u64>>,
        error: Value,
    }

    struct RecoveryRequest<'a, 'p, 'q> {
        schedule: &'a Schedule<'p>,
        failed: &'a [Failed],
        active: &'a Active,
        attempts: Value,
        fresh: &'a Rows,
        pending: Option<Value>,
        query: &'a mut Query<'q>,
    }

    impl RecoveryIo for RecoveryRequest<'_, '_, '_> {
        type Error = Box<dyn std::error::Error>;
        type Scopes = Keys;
        type Reply = Value;

        // verus-boundary ddee24b810043c1bdb16b872712289763cc305b1b153b4319e7f5f9ea48ca25e Project the JSON plan entries present in the refreshed inventory into the original check-compiler-results request, including all received keys for validation.
        fn validate(&mut self) -> Result<()> {
            let selected: Rows = self
                .fresh
                .keys()
                .filter_map(|k| self.schedule.units.get(k).map(|v| (k.clone(), v.clone())))
                .collect();
            (self.query)(
                "check-compiler-results",
                &json!({"units":selected,"receipts":self.fresh}),
            )?;
            Ok(())
        }
        // verus-boundary 75a0565e9e3f3804e0430088033c1e1d45c914cf95e32d0c71f2dd724ead66b8 Bind the failed assignments to the receipt scope callback and collect the union of keys in its projected JSON maps.
        fn affected(&mut self) -> Result<Keys> {
            let groups: Vec<_> = self
                .failed
                .iter()
                .map(|f| (f.2.clone(), f.3.clone()))
                .collect();
            let mut affected = Keys::new();
            for scope in self.schedule.receipt_groups(&groups, self.query)? {
                affected.extend(object(&scope)?.keys().cloned());
            }
            Ok(affected)
        }
        // verus-boundary b121a0c86bd1f55c86f025d2f95d18e0844aba2dd98046e0c2f4866786e85153 Serialize the ordered schedule, running unit keys, refreshed inventory and optional matrix scopes for recover-compiler-dispatch and return its wire reply.
        fn select(&mut self, scope: Option<Keys>) -> Result<Value> {
            let matrix = scope.is_some();
            let affected = scope.unwrap_or_default();
            let schedule = self.schedule;
            let running = self
                .active
                .values()
                .filter(|g| unit_phase(&g.0))
                .flat_map(|g| g.1.iter())
                .map(unit)
                .collect::<Result<BTreeSet<_>>>()?;
            (self.query)(
                "recover-compiler-dispatch",
                &json!({
                    "matrix":matrix,"required":schedule.required,"received":schedule.receipts.keys().collect::<Vec<_>>(),
                    "waiting":schedule.waiting,"running":running,"lanes":schedule.lanes,"finished":schedule.finished,"affected":affected,
                    "fresh":self.fresh.keys().collect::<Vec<_>>(),"pending":self.pending.as_ref().map(|p|&p["lanes"]),
                    "failed":self.failed,"attempts":self.attempts
                }),
            )
        }
    }
    // verus-boundary 36d0fd61ccd5aca6dec447ec7c2475c474947d001767aaebe328683386c8041c Bind refresh and publisher I/O to recovery_phase and request_recovery. Decode the JSON reply with recovery_rows and complete_scopes before install_recovery and bind_recovery, preserving publisher errors and emitting per-run diagnostics.
    pub fn recover_dispatch(
        schedule: &mut Schedule<'_>,
        failed: &[Failed],
        active: &Active,
        attempts: Value,
        matrix: bool,
        refresh: &mut Refresh<'_>,
        query: &mut Query<'_>,
    ) -> Result<Value> {
        let phases: Vec<_> = failed.iter().map(|f| f.2.as_str()).collect();
        let (receipts, pending) = refresh(recovery_phase(&phases))?;
        let fresh = object(&receipts)?;

        let state = request_recovery(
            &mut RecoveryRequest {
                schedule,
                failed,
                active,
                attempts,
                fresh,
                pending,
                query,
            },
            !fresh.is_empty(),
            matrix,
        )?;
        let decoded = (|| -> Result<_> {
            let state: RecoveryReply = serde_json::from_value(state)?;
            let rows = recovery_rows(&schedule.receipts, fresh, &state.received)?;
            if !complete_scopes(failed.len(), state.counts.len()) {
                return Err("missing compiler failure counts".into());
            }
            let outcome: Result<_> = match state.error {
                Value::Null => Ok((serde_json::to_value(state.attempts)?, state.counts)),
                Value::String(error) => Err(error.into()),
                _ => return Err("invalid compiler recovery error".into()),
            };
            Ok((rows, state.waiting, state.lanes, state.finished, outcome))
        })();
        let (attempts, counts) = install_recovery(
            &mut schedule.receipts,
            &mut schedule.waiting,
            &mut schedule.lanes,
            &mut schedule.finished,
            &mut schedule.evicted,
            decoded,
            |rows, prior, saved| bind_recovery(schedule.units, rows, fresh, prior, saved),
        )?;
        for ((id, _, _, values, conclusion), count) in failed.iter().zip(counts) {
            eprintln!(
                "Compiler run {id} ended {conclusion}; {count} of {} inputs remain",
                values.len()
            );
        }
        Ok(attempts)
    }

    struct Run {
        start: String,
        first: u64,
        batches: BTreeSet<u64>,
    }

    // verus-boundary 8bc2d25891a8709bc2d294d2e2e9c538e9345944c50e548efbfce7443234d2a6 Read GitHub identifiers and repository from the environment, check the parent using valid_parent, fetch the child workflow via the original API and decode its JSON id.
    fn github(root: &Path) -> Result<GitHub<Process>> {
        let parent = env::var("GITHUB_RUN_ID")?.parse::<u64>()?;
        let attempt = env::var("GITHUB_RUN_ATTEMPT")?.parse::<u64>()?;
        if !valid_parent(parent, attempt) {
            return Err("expected a positive integer".into());
        }
        let mut api = Api::new(env::var("GITHUB_REPOSITORY")?, Process(root.to_owned()));
        let workflow = api.get(WORKFLOW, false, false)?.0;
        Ok(GitHub::from_api(
            api,
            parent,
            attempt,
            lane(&workflow["id"])?,
        ))
    }

    struct Submission<'a, 'p, 'q> {
        schedule: &'a mut Schedule<'p>,
        query: &'a mut Query<'q>,
        client: &'a mut GitHub<Process>,
        root: &'a Path,
        classifier: &'a str,
        progress: &'a Progress,
        runs: &'a mut BTreeMap<u64, Run>,
        active: &'a mut Active,
        wave: &'a Value,
        start: String,
    }
    impl WaveIo for Submission<'_, '_, '_> {
        type Group = Group;
        type Scopes = Vec<Value>;
        type Jobs = Vec<Assignment>;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 603e6fcc74e880eb8833294c72b16b3d6765cb7a0614b84fee688663a80b4c60 Forward the publisher query and borrowed groups to receipt_groups without duplicating the DAG.
        fn scopes(&mut self, groups: &[Group]) -> Result<Vec<Value>> {
            self.schedule.receipt_groups(groups, self.query)
        }
        // verus-boundary 1413a552f34d53d9bd4e6c2c39f6683c26c20c8e36e800a01ad3c5a30b1b3767 Move the publisher groups and projected scopes into the checked batch numbering and assignment adapter.
        fn assign(&mut self, n: u64, g: Vec<Group>, s: Vec<Value>) -> Result<Vec<Assignment>> {
            self.schedule.assign(n, g, s)
        }
        // verus-boundary 0491103f2e51f8829deddab4040c4b81d6f33c7796fc93dfc88a739f30fe052c Sample the host clock, encode the title and assignment payload, submit through the installed classifier and look up the returned child ID in the active map.
        fn submit(&mut self, jobs: &Vec<Assignment>, matrix: bool) -> Result<(u64, bool)> {
            self.start = since(self.client.api.exec.now())?;
            let first = jobs.first().ok_or("empty assignments")?;
            let title = self.client.title(first.0, dispatch_phase(matrix, &first.1));
            let payload = self.client.encode(
                &self.schedule.plan["source"],
                jobs,
                matrix,
                self.root,
                &mut publisher,
                &mut put_dispatch,
            )?;
            let id = self
                .client
                .submit(&payload, &title, self.classifier, self.query)?;
            Ok((id, self.runs.contains_key(&id)))
        }
        // verus-boundary 62b6e540ea0a8ef4d04bb0c4ec452e0ab726182d4db40c4c2cb2d6cf014304d0 Store the child and batch bindings in the standard maps, decode the publisher counters and emit the initial progress and run message.
        fn remember(&mut self, jobs: Vec<Assignment>, id: u64) -> Result<(u64, u64)> {
            let first = jobs.first().ok_or("empty assignments")?.0;
            self.runs.insert(
                id,
                Run {
                    start: std::mem::take(&mut self.start),
                    first,
                    batches: jobs.iter().map(|a| a.0).collect(),
                },
            );
            for (batch, phase, values, _) in jobs {
                self.active.insert(batch, (phase, values));
            }
            let serial = lane(&self.wave["serial"])?;
            let sent = lane(&self.wave["sent"])?;
            self.progress
                .report(self.schedule, self.active, false, None)?;
            println!("Dispatched compiler batches {first}–{serial} in run {id}");
            Ok((serial, sent))
        }
    }

    struct Round<'a, 'p, 'q, 'r> {
        opts: &'a Options,
        root: &'a Path,
        schedule: &'a mut Schedule<'p>,
        active: &'a mut Active,
        query: &'a mut Query<'q>,
        refresh: &'a mut Refresh<'r>,
        progress: &'a Progress,
        client: GitHub<Process>,
        classifier: &'a str,
        runs: BTreeMap<u64, Run>,
        attempts: Value,
        failed: Vec<Failed>,
    }
    impl RoundIo for Round<'_, '_, '_, '_> {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary f7b63c3931955f6289bccff10f5c7faf9ce901680302120b732e14bffa0162a8 Serialize the dispatch graph for plan-compiler-dispatch, extract the wait and again fields through serde, bind send_wave to the submission adapter and translate its diagnostics.
        fn plan(&mut self, serial: u64, sent: u64) -> Result<Planned> {
            let mut wave = publisher(
                "plan-compiler-dispatch",
                &self
                    .schedule
                    .request(self.opts, self.active.len(), serial, sent),
                None,
                self.root,
            )?;
            let groups: Vec<Group> = serde_json::from_value(wave["groups"].take())?;
            let wait = wave["wait"].as_bool().ok_or("missing dispatch wait")?;
            let mut io = Submission {
                schedule: self.schedule,
                query: self.query,
                client: &mut self.client,
                root: self.root,
                classifier: self.classifier,
                progress: self.progress,
                runs: &mut self.runs,
                active: self.active,
                wave: &wave,
                start: String::new(),
            };
            let next = send_wave(&mut io, serial, groups, self.opts.matrix).map_err(
                |e| -> Self::Error {
                    match e {
                        WaveFault::NotSingle => "unexpected dispatch wave".into(),
                        WaveFault::Duplicate => {
                            "multiple assignments resolved to the same workflow run".into()
                        }
                        WaveFault::Io(err) => err,
                    }
                },
            )?;
            Ok((next, wave["again"] == true, wait))
        }
        // verus-boundary 48cbb61f964fb1140469cf31a904cf3c669cea5bd5c4f8fdc608f9be1b5fd9f7 Forward the verified change flag and live job bindings to the locked progress reporter.
        fn progress(&mut self, changed: bool) -> Result<()> {
            self.progress
                .report(self.schedule, self.active, changed, None)
        }
        // verus-boundary f37046bacd6a663187164f2038162d7c716cfa058a7c38fd9bc17e58af047697 Iterate the GitHub page and active BTreeMap, binding observed_phase, process_job and record_outcome to publisher results, artifact I/O and run membership. Retain only still_active batch sets and return the two observed change flags.
        fn poll(&mut self) -> Result<(bool, bool)> {
            let matrix = self.opts.matrix;
            let runs = &mut self.runs;
            let client = &mut self.client;
            let active = &mut *self.active;
            let query = &mut *self.query;
            let schedule = &mut *self.schedule;
            let root = self.root;
            let start = runs
                .values()
                .map(|r| r.start.as_str())
                .min()
                .ok_or("missing active compiler run")?;
            let mut recent = BTreeMap::new();
            for row in client.runs(start, all_pages(runs.len()))? {
                recent.insert(lane(&row["id"])?, row);
            }
            let mut failed = Vec::new();
            let mut completed = false;
            for (&id, run) in runs.iter_mut() {
                let phase = active.get(&run.first).map(|entry| entry.0.as_str());
                let title = client.title(
                    run.first,
                    observed_phase(matrix, phase).ok_or("missing active compiler job")?,
                );
                let results =
                    client.results(id, &title, &run.batches, recent.get(&id), matrix, query)?;
                for (batch, conclusion) in results {
                    let retry = process_job(
                        run.batches.remove(&batch),
                        job_success(&conclusion),
                        || active.remove(&batch),
                        || client.result(id, batch, root, publisher),
                        |(phase, values), row| schedule.accept(&phase, &values, row, query),
                    )
                    .map_err(|e| match e {
                        JobFault::Unexpected => "unexpected compiler result".into(),
                        JobFault::Unassigned => "unassigned batch".into(),
                        JobFault::Artifact(err) => err,
                    })?;
                    record_outcome(&mut failed, &mut completed, id, batch, conclusion, retry);
                }
            }
            runs.retain(|_, r| still_active(r.batches.len()));
            self.failed = failed;
            Ok((completed, !self.failed.is_empty()))
        }
        // verus-boundary c34bac1dd3060711ff0663719f45de4ad79dcece23e2171215a3bc6577cdfc54 Move the failed assignments and saved JSON attempt counters to recover_dispatch, retaining the returned counters for the next publisher query.
        fn recover(&mut self) -> Result<()> {
            let failed = std::mem::take(&mut self.failed);
            self.attempts = recover_dispatch(
                self.schedule,
                &failed,
                self.active,
                self.attempts.take(),
                self.opts.matrix,
                self.refresh,
                self.query,
            )?;
            Ok(())
        }
        // verus-boundary 6232f92083ede9897b91cefbfbf023f08aa8ba96e8db860f9431cf450c9d3a3c Forward the delay chosen by dispatch_step to the host clock.
        fn pause(&mut self, seconds: u64) {
            self.client.api.exec.pause(seconds)
        }
    }

    // verus-boundary 096b8b78e124d0b57059edeb5e9275ffd1390423a1c1d098d4b0588b3fdbc39f Join the local command to the same publisher executable and inherit the protected workflow and SDK environment.
    fn local_command() -> Result<Command> {
        let mut command = publication()?;
        command.arg("compiler-coordinate-batch");
        command.env("LEAN_MODULE_ACTIONS_CACHE", "1");
        Ok(command)
    }

    // verus-boundary 3d62d7eecf39f12bc75c7521f09f69830eec7562e2e75370844713a481693af9 Wait for the publisher process and retain its original output streams and termination status.
    fn local_status(command: &mut Command) -> Result<()> {
        let status = command.status()?;
        if !status.success() {
            return Err(format!("compiler-coordinate-batch failed: {status}").into());
        }
        Ok(())
    }

    // verus-boundary 2a08c4e7594531607812531ac9524d2786160fa16f47904549bfa3120f78f5c6 Save the assigned keys and scoped receipts in a new private batch directory, invoke the original worker with four paths, and decode only its successful result.
    fn local_result(
        plan: &Path,
        dir: &Path,
        (id, phase, values, scope): &Assignment,
    ) -> Result<Value> {
        let batch = dir.join(id.to_string());
        fs::DirBuilder::new().mode(0o700).create(&batch)?;
        let assignment = batch.join("assignment.json");
        let receipts = batch.join("receipts.json");
        let result = batch.join("result.json");
        fs::write(&assignment, serde_json::to_vec(values)?)?;
        fs::write(&receipts, serde_json::to_vec(scope)?)?;
        local_status(
            local_command()?
                .arg(phase)
                .args([plan, &assignment, &receipts, &result]),
        )?;
        read(&result)
    }

    struct Serial<'a, 'p, 'q, W, F> {
        opts: &'a Options,
        schedule: &'a mut Schedule<'p>,
        query: &'a mut Query<'q>,
        worker: W,
        report: F,
    }

    impl<'p, W, F> LocalRounds for Serial<'_, 'p, '_, W, F>
    where
        W: FnMut(&Assignment) -> Result<Value>,
        F: FnMut(&Schedule<'p>, u64) -> Result<()>,
    {
        type Group = Group;
        type Scopes = Vec<Value>;
        type Job = Assignment;
        type Row = Value;
        type Error = Box<dyn std::error::Error>;

        // verus-boundary 0b63bf7dd000a1898b0776359f02ac308c2e83ae41de2d70aa58fc5c86557a8f Read the two live waiting sets.
        fn pending_work(&self) -> (usize, usize) {
            (self.schedule.waiting.len(), self.schedule.lanes.len())
        }

        // verus-boundary b1f3da7f642ade0894e1268f5c8b32bc47651a0b206850a8ae60e6e40ee815fd Project the number assigned by the existing batch numbering logic.
        fn batch_number(job: &Assignment) -> u64 {
            job.0
        }

        // verus-boundary 41448c008f4332a2f51b83f62f47e4cd2d50fc2af173795a808e1848ccd2ebe5 Convert the round's selected static diagnostic to the original boxed error.
        fn invalid(message: &'static str) -> Self::Error {
            message.into()
        }

        // verus-boundary b53813f8f9e086b723ed0f1e110c2c8ffe68e3ef606ae7223033809ad45fa681 Serialize the single-wave selector request and decode its groups. There is no workflow submission or in-flight work.
        fn select(&mut self, serial: u64, slots: u64) -> Result<Vec<Group>> {
            let mut request = self.schedule.request(self.opts, 0, serial, 0);
            request.matrix = false;
            request.maximum = Some(slots);
            let mut wave = (self.query)("plan-compiler-dispatch", &serde_json::to_value(request)?)?;
            Ok(serde_json::from_value(wave["groups"].take())?)
        }

        // verus-boundary 603e6fcc74e880eb8833294c72b16b3d6765cb7a0614b84fee688663a80b4c60 Forward the selected groups to the original receipt-scope projection.
        fn scopes(&mut self, groups: &[Group]) -> Result<Vec<Value>> {
            self.schedule.receipt_groups(groups, self.query)
        }

        // verus-boundary 0720d23af64af37f379e9fee9358ee02e9a480e7efe7f4991a47920b70775970 Forward groups and scopes to the existing numbering and pending-set update, then extract the last assignment if supplied.
        fn assign(
            &mut self,
            previous: u64,
            groups: Vec<Group>,
            scopes: Vec<Value>,
        ) -> Result<Option<Assignment>> {
            Ok(self.schedule.assign(previous, groups, scopes)?.pop())
        }

        // verus-boundary 599ef44b4e6982f8dc4551777e0d96839b48aeb46167ce78150d113194db358d Call the same blocking worker adapter with the exact assignment.
        fn execute(&mut self, job: &Assignment) -> Result<Value> {
            (self.worker)(job)
        }

        // verus-boundary a3fb11f649b94ac223ed6df1c875e48b28ed2dae0c44d9fa7c8799f655b61f9f Pass the worker result and its assignment to the original batch verdict and inventory update.
        fn accept(&mut self, job: &Assignment, row: Value) -> Result<()> {
            self.schedule.accept(&job.1, &job.2, row, self.query)
        }

        // verus-boundary a66573c202257285a2c43f83c206fdc628e929eb69d87703b4ef0b4135ae8cbf Report the accepted batch through the existing progress adapter.
        fn report(&mut self, id: u64) -> Result<()> {
            (self.report)(self.schedule, id)
        }
    }

    // verus-boundary 876eb58fbc2b765c5ddf892b769b9f298f701961106a5ab8829b02c7addcf171 Supply the native schedule and callbacks to drive_local, retaining its result.
    fn serial_batches<'p>(
        opts: &Options,
        schedule: &mut Schedule<'p>,
        query: &mut Query<'_>,
        worker: impl FnMut(&Assignment) -> Result<Value>,
        report: impl FnMut(&Schedule<'p>, u64) -> Result<()>,
    ) -> Result<()> {
        drive_local(&mut Serial { opts, schedule, query, worker, report })
    }

    // verus-boundary c6ebcaa4ab791cb3df3d5321ffb270a14fb8512b233a53612b90ae9020ef0476 Create a private runner-owned receipt directory and supply the ordinary worker and progress callbacks to the local coordinator.
    fn local_ready(session: &mut Session<'_, '_, '_, '_, '_, '_>) -> Result<()> {
        let temp = env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?;
        let dir = PathBuf::from(temp).join(format!("compiler-local-batches-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        let opts = session.opts;
        let progress = session.progress;
        let active = &session.active;
        serial_batches(
            opts,
            session.schedule,
            session.query,
            |job| local_result(&opts.plan, &dir, job),
            |schedule, batch| {
                println!("Accepted local compiler batch {batch}");
                progress.report(schedule, active, true, None)
            },
        )
    }

    // verus-boundary db9bb817d830209d37b5bb7d422295f7001ddecba7777b00232b4d0344d77fd1 Open the GitHub process client and sibling classifier, then drive dispatch_step with live collection sizes until the verified cursor stops. The host controls external response time and loop liveness.
    fn dispatch_ready(
        opts: &Options,
        root: &Path,
        schedule: &mut Schedule<'_>,
        active: &mut Active,
        query: &mut Query<'_>,
        refresh: &mut Refresh<'_>,
        progress: &Progress,
    ) -> Result<()> {
        let client = github(root)?;
        // The workflow installs the same pinned chrono-ci classifier as the
        // original publisher-dispatch profile. Fail before the first POST.
        let classifier = env::current_exe()?.with_file_name("chrono-ci");
        if !classifier.is_file() {
            return Err("invalid workflow dispatch classifier".into());
        }
        let classifier = classifier.to_str().ok_or("invalid classifier path")?;
        let mut io = Round {
            opts,
            root,
            schedule,
            active,
            query,
            refresh,
            progress,
            client,
            classifier,
            runs: BTreeMap::new(),
            attempts: json!({}),
            failed: Vec::new(),
        };
        let mut cursor = Some(Cursor::Round(0));
        while let Some(step) = cursor {
            let counts = (
                io.schedule.waiting.len(),
                io.schedule.lanes.len(),
                io.active.len(),
            );
            cursor = dispatch_step(&mut io, step, counts.0, counts.1, counts.2)?;
        }
        Ok(())
    }

    struct Inventory<'a> {
        opts: &'a Options,
        plan: &'a Value,
        root: &'a Path,
    }
    impl InventoryIo for Inventory<'_> {
        type Row = Value;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 947981ad8131f02712d88dd3bc5cdee6f4bde465fe7e1c437ff9a38f08a5966a Send the installed publisher the plan identity through admission and propagate its process status.
        fn check(&mut self) -> Result<()> {
            admission(self.plan, &mut |cmd, request| {
                publisher(cmd, request, None, self.root)
            })
        }
        // verus-boundary 9f300f6665046cc2bce40c4e7fcf698061c0cbf0eec6786a687b5bef7ed75784 Read the selected pending path and remove the optional receipts field through serde_json without cloning the lane graph.
        fn pending(&mut self) -> Result<(Value, Option<Value>)> {
            let mut pending = read(
                self.opts
                    .pending
                    .as_deref()
                    .ok_or("dispatch requires --pending")?,
            )?;
            let receipts = pending
                .as_object_mut()
                .and_then(|obj| obj.remove("receipts"));
            Ok((pending, receipts))
        }
        // verus-boundary 5f1202c531aa51fae21d2856ae7e831bdd8996d9e7d73a802e4e53f37e1b5b2f Bind compiler-receipts to the plan file and scratch output path via the installed reader.
        fn save_receipts(&mut self) -> Result<()> {
            cache(
                "compiler-receipts",
                &self.opts.plan,
                &self.root.join("receipts.json"),
                None,
                reader,
            )
        }
        // verus-boundary 23494286eb437ab0347e2a8d172255edc063577adc23d20d2983e557c5041dfc Decode the JSON at the scratch receipts path.
        fn read_receipts(&mut self) -> Result<Value> {
            read(&self.root.join("receipts.json"))
        }
        // verus-boundary 4c0bf7acef6f2ee552b9eb9c3f0a598a646fba3534e8129e40aa1441f07f485b Run the installed pending reader with both output paths, extracting the mandatory receipts field from its JSON snapshot.
        fn resumed(&mut self) -> Result<(Value, Value)> {
            let path = self.root.join("pending.json");
            cache(
                "compiler-pending-shards",
                &self.opts.plan,
                &path,
                Some(&self.root.join("module-plan.json")),
                reader,
            )?;
            let mut snapshot = read(&path)?;
            let receipts = snapshot
                .as_object_mut()
                .and_then(|rows| rows.remove("receipts"))
                .ok_or("missing refreshed receipts")?;
            Ok((receipts, snapshot))
        }
        // verus-boundary f8bd75103596660412deda36cfbd1c114fa8707fb9997878bfaf66b6191a43da Read pending lanes through the non-resume compiler-pending-shards command and decode its output file.
        fn lanes(&mut self) -> Result<Value> {
            let path = self.root.join("pending.json");
            cache(
                "compiler-pending-shards",
                &self.opts.plan,
                &path,
                None,
                reader,
            )?;
            read(&path)
        }
    }
    // verus-boundary 648c359c4a458f5e0a618193ba82cb93290bfd0306078b8a40e43412181bee07 Bind prepared files and inventory to the installed publisher. Local mode checks parent admission before selecting work.
    fn dispatch(opts: Options) -> Result<()> {
        if opts.local {
            local_status(&mut local_command()?)?;
            let parent = env::var("GITHUB_RUN_ID")?.parse::<u64>()?;
            let attempt = env::var("GITHUB_RUN_ATTEMPT")?.parse::<u64>()?;
            if !valid_parent(parent, attempt) {
                return Err("expected a positive integer".into());
            }
        }
        let plan = read(&opts.plan)?;
        if opts.local && plan["compiler_dag"]["coherent"] != true {
            return Err("expected a coherent compiler plan for local coordination".into());
        }
        let dir = Scratch::new()?;
        let root = &dir.0;
        let mut io = Inventory {
            opts: &opts,
            plan: &plan,
            root,
        };
        let (pending, receipts, prepared) = dispatch_inputs(&mut io)?;
        let mut query = |cmd: &str, request: &Value| publisher(cmd, request, None, root);
        let mut schedule = Schedule::new(&plan, pending, receipts, &mut query)?;
        let mut refresh = |phase: &str| refresh_inventory(&mut io, phase, prepared);
        coordinate(&opts, root, &mut schedule, &mut query, &mut refresh)
    }

    pub use super::Snapshot;
    use std::io::Write;
    use std::sync::{Mutex, mpsc};
    impl Snapshot {
        // verus-boundary 5a29298e2d513adc54221ad5f4dfa817f17b2f9dd12a933e8c32654016746ce6 Convert the elapsed host clock to nanoseconds, then format the result of estimate_minutes as the original scheduling label.
        pub fn eta(&mut self, now: f64, counts: Counts) -> String {
            let now = Duration::from_secs_f64(now).as_nanos();
            match estimate_minutes(&mut self.samples, now, self.totals, counts) {
                None => "sampling".into(),
                Some(0) => "0m".into(),
                Some(m) => format!("~{m}m at recent unit/lane rates"),
            }
        }
        // verus-boundary 78f4dfd6140da0c87c04c9d406b6e9cf7b0c4eba9832ef95b843790cfff32278 Format the two original progress rows using stopped, elapsed_hms, bar_values and the sampled ETA, preserving unit and lane order.
        pub fn lines(&mut self, now: f64, final_state: Option<&str>) -> String {
            let eta = if stopped(final_state) {
                "stopped".to_owned()
            } else {
                self.eta(now, self.counts)
            };
            let (hours, minutes, seconds) = elapsed_hms(now as u64);
            let elapsed = format!("{hours}:{minutes:02}:{seconds:02}");
            let mut message = format!(
                "Compiler scheduling {} | elapsed {elapsed} | scheduling ETA {eta} | active batches {} | pinned DAG units {}",
                final_state.unwrap_or("progress"),
                self.runs,
                self.units
            );
            for (i, label) in ["Required units", "Physical lanes"].iter().enumerate() {
                let (total, done) = (self.totals[i], self.counts[i]);
                let (fraction, filled, waiting) = bar_values(total, done, self.flying[i]);
                let bar = format!("{}{}", "#".repeat(filled), "-".repeat(20 - filled));
                message.push_str(&format!("\n{label} [{bar}] {done}/{total} ({:.1}%) | recovered at start {} | in flight {} | waiting {}",
                    fraction as f64/10.,self.recovered[i],self.flying[i],waiting));
            }
            message
        }
        // verus-boundary 39847e345d16ec36771d0bb2e1847ba9ac16e9d3e79c53346a311ed6d86f7afc Bind the host clock and stdout to begin_report and append terminal output to the GitHub summary file if supplied.
        fn emit(&mut self, now: f64, changed: bool, final_state: Option<&str>) -> Result<()> {
            let stamp = Duration::from_secs_f64(now).as_nanos();
            if !begin_report(&mut self.last, stamp, changed, final_state.is_some()) {
                return Ok(());
            }
            let text = self.lines(now, final_state);
            println!("{text}");
            if final_state.is_some() {
                if let Some(path) = env::var_os("GITHUB_STEP_SUMMARY").filter(|p| !p.is_empty()) {
                    writeln!(
                        fs::OpenOptions::new()
                            .append(true)
                            .create(true)
                            .open(path)?,
                        "### Compiler scheduling\n\n```text\n{text}\n```"
                    )?;
                }
            }
            Ok(())
        }
    }

    // verus-boundary 82b4efd0337314042613b666588f61843bda49b00aaf9f1190ca1c2880511ae5 Project required membership from the publisher receipt map through count_matches and read the completed lane set cardinality.
    fn counts(schedule: &Schedule<'_>) -> Counts {
        let hits: Vec<_> = schedule
            .required
            .iter()
            .map(|k| schedule.receipts.contains_key(k))
            .collect();
        [count_matches(&hits, true), schedule.finished.len()]
    }
    struct Progress {
        start: Instant,
        snapshot: Mutex<Snapshot>,
    }
    impl Progress {
        // verus-boundary 86daa735e0bf9b755d0743b243235d69f15c307d5a34f841276d7a3c982de7d7 Read JSON unit and lane memberships for count_matches, lock the progress snapshot and apply update_counts before writing the observation.
        fn report(
            &self,
            schedule: &Schedule<'_>,
            active: &Active,
            changed: bool,
            status: Option<&str>,
        ) -> Result<()> {
            let mut observed = [Vec::new(), Vec::new()];
            for (phase, values) in active.values() {
                for v in values {
                    if unit_phase(phase) {
                        observed[0].push(schedule.receipts.contains_key(unit(v)?));
                    } else {
                        observed[1].push(schedule.finished.contains(&lane(v)?));
                    }
                }
            }
            let flying = [
                count_matches(&observed[0], false),
                count_matches(&observed[1], false),
            ];
            let next = recount(changed, status.is_some()).then(|| counts(schedule));
            let mut snapshot = self
                .snapshot
                .lock()
                .map_err(|_| "compiler progress unavailable")?;
            update_counts(&mut snapshot, next, flying, active.len());
            snapshot.emit(self.start.elapsed().as_secs_f64(), changed, status)
        }
    }

    struct Session<'s, 'env: 's, 'a, 'plan, 'q, 'r> {
        scope: &'s std::thread::Scope<'s, 'env>,
        progress: &'s Progress,
        opts: &'a Options,
        root: &'a Path,
        schedule: &'a mut Schedule<'plan>,
        active: Active,
        query: &'a mut Query<'q>,
        refresh: &'a mut Refresh<'r>,
    }
    impl<'s> SessionIo for Session<'s, '_, '_, '_, '_, '_> {
        type Heartbeat = (mpsc::Sender<()>, std::thread::ScopedJoinHandle<'s, ()>);
        type Error = Box<dyn std::error::Error>;
        // verus-boundary a0d42c1a603edc16b2153a39bf17c7837efdaaf1831a61748fbea225f70196ef Forward the label from run_session to the locked progress reporter with the current active jobs.
        fn report(&mut self, label: Option<&'static str>) -> Result<()> {
            self.progress
                .report(self.schedule, &self.active, false, label)
        }
        // verus-boundary 82ca21ec177d325510ee187ea06236b5e30813812fcb00d1a87d170f297d0b4c Spawn the scoped ticker using std channels, a monotonic timeout, mutex and diagnostic streams. It observes only locked snapshots and never changes assignment state.
        fn start(&mut self) -> Self::Heartbeat {
            let (stop, listener) = mpsc::channel::<()>();
            let observed = self.progress;
            let heartbeat = self.scope.spawn(move || {
                while let Err(mpsc::RecvTimeoutError::Timeout) =
                    listener.recv_timeout(Duration::from_secs(60))
                {
                    let Ok(mut s) = observed.snapshot.lock() else {
                        break;
                    };
                    if let Err(e) = s.emit(observed.start.elapsed().as_secs_f64(), false, None) {
                        eprintln!("compiler progress: {e}");
                    }
                }
            });
            (stop, heartbeat)
        }
        // verus-boundary 2c04c6861e940ea1ffe5e9a4d5eaa57cc2b22c74f4cc6e6dfcb4488e79a06f2a Run the selected native coordinator with its borrowed scheduling state.
        fn assign(&mut self) -> Result<()> {
            if self.opts.local {
                return local_ready(self);
            }
            dispatch_ready(
                self.opts,
                self.root,
                self.schedule,
                &mut self.active,
                self.query,
                self.refresh,
                self.progress,
            )
        }
        // verus-boundary 2d4b8534bf15a3ce24596d383dfaef64b04d6557bf363c0cb4569cbe6509293c Close the scoped ticker channel and translate a thread panic to the coordinator error.
        fn join(&mut self, (stop, heartbeat): Self::Heartbeat) -> Result<()> {
            drop(stop);
            heartbeat
                .join()
                .map_err(|_| "compiler heartbeat failed".into())
        }
    }
    // verus-boundary 3cff8c7faff3d31ee69552ec73bd850809ef243a83f5b8ef133a059e48d52bde Borrow the initial inventory cardinalities and wire the clock, snapshot mutex, scoped threads and process callbacks into run_session.
    fn coordinate(
        opts: &Options,
        root: &Path,
        schedule: &mut Schedule<'_>,
        query: &mut Query<'_>,
        refresh: &mut Refresh<'_>,
    ) -> Result<()> {
        let totals = [
            schedule.required.len(),
            array(&schedule.plan["lanes"])?.len(),
        ];
        let progress = Progress {
            start: Instant::now(),
            snapshot: Mutex::new(Snapshot::new(
                totals,
                counts(schedule),
                schedule.units.len(),
            )),
        };
        std::thread::scope(|scope| {
            let waiting = schedule.waiting.len();
            let lanes = schedule.lanes.len();
            let mut session = Session {
                scope,
                progress: &progress,
                opts,
                root,
                schedule,
                active: Active::new(),
                query,
                refresh,
            };
            run_session(&mut session, waiting, lanes)
        })
    }
}
#[cfg(not(verus_keep_ghost))]
// verus-boundary f03a289084db3fef577ba9ce03fd8ce7acd4fb118f967dc73ca595a4e9655a8f Forward the coordinator process exit status to the OS.
fn main() -> std::process::ExitCode {
    runtime::entry()
}
