// Trace model for one spawned command. The rank counts remaining external
// reads on a finite trace, including blocked reads and interruptions. The OS
// operations and callback must return. There is no runtime iteration limit
// and no liveness claim for unbounded output or an endless stream of signals.
enum Pipe {
    Out,
    Err,
}
type Io<P, T> = Result<T, <P as Process>::Error>;
type Turn<P> = Io<P, Option<bool>>;
type Capture<P> = Io<P, (<P as Process>::Status, Vec<u8>, Vec<u8>, bool)>;

#[cfg(verus_keep_ghost)]
verus! {
trait Process:Sized {
    type Time;
    type Error;
    type Status;
    spec fn reads(&self)->nat;
    spec fn started(self)->(Self,Io<Self,Self::Time>);
    spec fn configured(self,p:Pipe)->(Self,Io<Self,()>);
    spec fn chunk(self,p:Pipe)->(Self,Io<Self,Seq<u8>>);
    spec fn blocked(e:Self::Error)->bool;
    spec fn interrupted(e:Self::Error)->bool;
    spec fn observed(self)->(Self,Io<Self,bool>);
    spec fn signalled(e:Self::Error)->bool;
    spec fn requested(self,t:Self::Time,complete:bool)->(Self,bool);
    spec fn paused(self,millis:u64)->Self;
    spec fn closed(self)->Self;
    spec fn group_killed(self)->(Self,Io<Self,()>);
    spec fn child_killed(self)->(Self,Io<Self,()>);
    spec fn waited(self)->(Self,Io<Self,Self::Status>);

    fn spawn(&mut self)->(r:Io<Self,Self::Time>) ensures (*final(self),r)==old(self).started();
    fn nonblocking(&mut self,p:Pipe)->(r:Io<Self,()>) ensures (*final(self),r)==old(self).configured(p);
    fn read(&mut self,p:Pipe,buf:&mut [u8;32768])->(r:Io<Self,usize>)
        ensures old(self).chunk(p)==(*final(self),match r{
            Ok(n)=>Ok(final(buf)@.take(n as int)),Err(e)=>Err(e)}),
            r is Ok ==> r->Ok_0<=32768,
            (r is Ok || (r is Err && (Self::blocked(r->Err_0)||Self::interrupted(r->Err_0))))
                ==> final(self).reads()<old(self).reads();
    fn would_block(e:&Self::Error)->(ok:bool) ensures ok==Self::blocked(*e);
    fn interrupted_read(e:&Self::Error)->(ok:bool) ensures ok==Self::interrupted(*e);
    fn poll(&mut self)->(r:Io<Self,bool>) ensures (*final(self),r)==old(self).observed(),final(self).reads()<=old(self).reads();
    fn interrupted_wait(e:&Self::Error)->(ok:bool) ensures ok==Self::signalled(*e);
    fn callback(&mut self,t:&Self::Time,complete:bool)->(b:bool)
        ensures (*final(self),b)==old(self).requested(*t,complete),final(self).reads()<=old(self).reads();
    fn sleep(&mut self,millis:u64) ensures *final(self)==old(self).paused(millis),final(self).reads()<=old(self).reads();
    fn close(&mut self) ensures *final(self)==old(self).closed();
    fn kill_group(&mut self)->(r:Io<Self,()>) ensures (*final(self),r)==old(self).group_killed();
    fn kill_child(&mut self)->(r:Io<Self,()>) ensures (*final(self),r)==old(self).child_killed();
    fn wait(&mut self)->(r:Io<Self,Self::Status>) ensures (*final(self),r)==old(self).waited();
}

type Bytes=Seq<u8>;
type Streams<P,R>=(P,Bytes,Bytes,R);
type Outcome<P>=Streams<P,Io<P,bool>>;
spec fn appended<P:Process>(io:P,p:Pipe,b:Bytes)->(P,Bytes,Io<P,bool>){
    let (next,r)=io.chunk(p);
    match r {
        Ok(data)=>(next,b+data,Ok(data.len()==0)),
        Err(e) if P::blocked(e)||P::interrupted(e)=>(next,b,Ok(false)),
        Err(e)=>(next,b,Err(e)),
    }
}
spec fn checked<P:Process>(io:P,start:P::Time,both:bool,idle:bool)->(P,Turn<P>){
    let (polled,result)=if both{io.observed()}else{(io,Ok(false))};
    match result {
        Err(e) if P::signalled(e)=>(polled,Ok(None)),
        Err(e)=>(polled,Err(e)),
        Ok(complete)=>{
            let (asked,stop)=polled.requested(start,complete);
            if stop || complete {(asked,Ok(Some(stop)))}
            else {(if idle{asked.paused(1)}else{asked},Ok(None))}
        }
    }
}
spec fn round<P:Process>(io:P,start:P::Time,out:Bytes,err:Bytes)->Streams<P,Turn<P>>{
    let (a,x,r)=appended(io,Pipe::Out,out);
    match r {
        Err(e)=>(a,x,err,Err(e)),
        Ok(done)=>{
            let (b,y,s)=appended(a,Pipe::Err,err);
            match s {
                Err(e)=>(b,x,y,Err(e)),
                Ok(end)=>{
                    let (next,res)=checked(b,start,done && end,x.len()==out.len() && y.len()==err.len());
                    (next,x,y,res)
                }
            }
        }
    }
}
spec fn drained<P:Process>(io:P,start:P::Time,out:Bytes,err:Bytes)->Outcome<P>
    decreases io.reads()
{
    let (next,x,y,r)=round(io,start,out,err);
    match r {
        Err(e)=>(next,x,y,Err(e)),
        Ok(Some(stopped))=>(next,x,y,Ok(stopped)),
        Ok(None)=>if next.reads()<io.reads(){drained(next,start,x,y)}else{arbitrary()},
    }
}
spec fn watched<P:Process>(io:P,start:P::Time)->Outcome<P>{
    let (a,first)=io.configured(Pipe::Out);
    match first {
        Err(e)=>(a,Seq::empty(),Seq::empty(),Err(e)),
        Ok(())=>{
            let (b,second)=a.configured(Pipe::Err);
            match second {
                Err(e)=>(b,Seq::empty(),Seq::empty(),Err(e)),
                Ok(())=>drained(b,start,Seq::empty(),Seq::empty()),
            }
        }
    }
}
spec fn reaped<P:Process>(io:P,first:Io<P,bool>)->(P,Io<P,(P::Status,bool)>){
    let closed=io.closed();
    let ready=if first==Ok(false){closed}else{closed.group_killed().0.child_killed().0};
    let (end,wait)=ready.waited();
    (end,match wait {
        Err(e)=>Err(e),
        Ok(status)=>match first {Err(e)=>Err(e),Ok(stop)=>Ok((status,stop))},
    })
}
type Receipt<P>=Io<P,(<P as Process>::Status,Bytes,Bytes,bool)>;
spec fn receipt<P:Process>(r:Capture<P>)->Receipt<P>{
    match r {
        Err(e)=>Err(e),
        Ok((s,out,err,stop))=>Ok((s,out@,err@,stop)),
    }
}
spec fn captured<P:Process>(io:P)->(P,Receipt<P>){
    let (running,r)=io.started();
    match r{
        Err(e)=>(running,Err(e)),
        Ok(start)=>{
            let (done,x,y,first)=watched(running,start);
            let (end,last)=reaped(done,first);
            (end,match last{Err(e)=>Err(e),Ok((s,stop))=>Ok((s,x,y,stop))})
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Process: Sized {
    type Time;
    type Error;
    type Status;
    fn spawn(&mut self) -> Io<Self, Self::Time>;
    fn nonblocking(&mut self, p: Pipe) -> Io<Self, ()>;
    fn read(&mut self, p: Pipe, buf: &mut [u8; 32768]) -> Io<Self, usize>;
    fn would_block(e: &Self::Error) -> bool;
    fn interrupted_read(e: &Self::Error) -> bool;
    fn poll(&mut self) -> Io<Self, bool>;
    fn interrupted_wait(e: &Self::Error) -> bool;
    fn callback(&mut self, t: &Self::Time, complete: bool) -> bool;
    fn sleep(&mut self, millis: u64);
    fn close(&mut self);
    fn kill_group(&mut self) -> Io<Self, ()>;
    fn kill_child(&mut self) -> Io<Self, ()>;
    fn wait(&mut self) -> Io<Self, Self::Status>;
}

use std::cmp::Ordering;
const TIMEOUT: &str = "Release operation deadline exhausted";

#[cfg(verus_keep_ghost)]
verus! {
trait Clock:Sized{
    spec fn measured(self)->(Self,Ordering);
    fn compare(&mut self)->(r:Ordering) ensures (*final(self),r)==old(self).measured();
}
}
#[cfg(not(verus_keep_ghost))]
trait Clock: Sized {
    fn compare(&mut self) -> Ordering;
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),final(bytes)@,r)==appended(*old(io),p,old(bytes)@),
    r is Ok ==> final(io).reads()<old(io).reads(),
))]
fn read_once<P: Process>(
    io: &mut P,
    p: Pipe,
    buf: &mut [u8; 32768],
    bytes: &mut Vec<u8>,
) -> Io<P, bool> {
    match io.read(p, buf) {
        Ok(0) => return Ok(true),
        Ok(n) => bytes.extend_from_slice(&buf[..n]),
        Err(e) if P::would_block(&e) || P::interrupted_read(&e) => {}
        Err(e) => return Err(e),
    }
    Ok(false)
}

// Only both EOFs permit a non-reaping exit observation. EINTR restarts
// the whole turn without a callback. A caller may stop even on completion.
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),r)==checked(*old(io),*start,both,idle),
    final(io).reads()<=old(io).reads(),
))]
fn check<P: Process>(io: &mut P, start: &P::Time, both: bool, idle: bool) -> Turn<P> {
    let complete = both
        && match io.poll() {
            Ok(done) => done,
            Err(e) if P::interrupted_wait(&e) => return Ok(None),
            Err(e) => return Err(e),
        };
    if io.callback(start, complete) {
        return Ok(Some(true));
    }
    if complete {
        return Ok(Some(false));
    }
    if idle {
        io.sleep(1);
    }
    Ok(None)
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),final(out)@,final(err)@,r)==round(*old(io),*start,old(out)@,old(err)@),
    r==Ok(None) ==> final(io).reads()<old(io).reads(),
))]
fn turn<P: Process>(
    io: &mut P,
    start: &P::Time,
    buf: &mut [u8; 32768],
    out: &mut Vec<u8>,
    err: &mut Vec<u8>,
) -> Turn<P> {
    let sizes = (out.len(), err.len());
    let a = read_once(io, Pipe::Out, buf, out)?;
    let b = read_once(io, Pipe::Err, buf, err)?;
    check(io, start, a && b, sizes == (out.len(), err.len()))
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>requires old(out)@==Seq::<u8>::empty(),old(err)@==Seq::<u8>::empty(),
    ensures (*final(io),final(out)@,final(err)@,r)==watched(*old(io),*start),
))]
fn watch<P: Process>(
    io: &mut P,
    start: &P::Time,
    out: &mut Vec<u8>,
    err: &mut Vec<u8>,
) -> Io<P, bool> {
    io.nonblocking(Pipe::Out)?;
    io.nonblocking(Pipe::Err)?;
    let mut buf = [0; 32768];
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant watched(*old(io),*start)==drained(*io,*start,out@,err@),
        decreases io.reads(),
    ))]
    loop {
        if let Some(stopped) = turn(io, start, &mut buf, out, err)? {
            return Ok(stopped);
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),r)==reaped(*old(io),first),
))]
fn reap<P: Process>(io: &mut P, first: Io<P, bool>) -> Io<P, (P::Status, bool)> {
    io.close();
    if !matches!(first, Ok(false)) {
        let _ = io.kill_group();
        let _ = io.kill_child();
    }
    let status = io.wait()?;
    Ok((status, first?))
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (*final(io),receipt::<P>(r))==captured(*old(io)),
))]
fn supervise<P: Process>(io: &mut P) -> Capture<P> {
    let start = io.spawn()?;
    let mut out = Vec::new();
    let mut err = Vec::new();
    let first = watch(io, &start, &mut out, &mut err);
    let (status, stopped) = reap(io, first)?;
    Ok((status, out, err, stopped))
}

#[cfg_attr(verus_keep_ghost,verus_spec(stop=>ensures
    complete ==> !stop && *final(clock)==*old(clock),
    !complete ==> *final(clock)==old(clock).measured().0
        && stop==(old(clock).measured().1!=Ordering::Less),
))]
fn expired<C: Clock>(clock: &mut C, complete: bool) -> bool {
    !complete && !matches!(clock.compare(), Ordering::Less)
}

// A completed command retains its data and status, including nonzero exits.
// Only a refused launch or a forced stop maps to the deadline diagnostic.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires
    run.requires((clock.measured().0,)),fail.requires((TIMEOUT,)),
    ensures
    if clock.measured().1!=Ordering::Less{
        out is Err && fail.ensures((TIMEOUT,),out->Err_0)
    }else{
        match out{
            Ok(value)=>run.ensures((clock.measured().0,),Ok((value,false))),
            Err(e)=>run.ensures((clock.measured().0,),Err(e))
                || (fail.ensures((TIMEOUT,),e) && exists|v:O| #[trigger] run.ensures((clock.measured().0,),Ok((v,true)))),
        }
    },
))]
fn limited<C: Clock, O, E, F: FnOnce(C) -> Result<(O, bool), E>, D: FnOnce(&'static str) -> E>(
    mut clock: C,
    run: F,
    fail: D,
) -> Result<O, E> {
    if expired(&mut clock, false) {
        return Err(fail(TIMEOUT));
    }
    let (output, stopped) = run(clock)?;
    if stopped {
        return Err(fail(TIMEOUT));
    }
    Ok(output)
}

#[cfg(not(verus_keep_ghost))]
use rustix::process::{Pid, Signal, WaitId, WaitIdOptions, kill_process_group, waitid};
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{self, Read},
    process::{Child, Command, ExitStatus, Output, Stdio},
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
struct Native<'a> {
    command: &'a mut Command,
    stop: &'a mut dyn FnMut(Instant, bool) -> bool,
    running: Option<(Child, Pid)>,
}

#[cfg(not(verus_keep_ghost))]
impl Process for Native<'_> {
    type Time = Instant;
    type Error = io::Error;
    type Status = ExitStatus;
    // verus-boundary e3a9d67c103b9d748ebfcdf0d05086f5964eb620d77ae4028fd1b16bf2e773f3 Spawn one native process group with null input and piped output and retain the monotonic start and unreaped PID.
    fn spawn(&mut self) -> io::Result<Instant> {
        use std::os::unix::process::CommandExt;
        let child = self
            .command
            .process_group(0)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        let start = Instant::now();
        let pid = Pid::from_child(&child);
        self.running = Some((child, pid));
        Ok(start)
    }
    // verus-boundary f39964bde22b0e400662f032a198a5998f394d2621df96aae52df37cc7d2f1c2 Set NONBLOCK on the selected piped descriptor of the spawned child.
    fn nonblocking(&mut self, p: Pipe) -> io::Result<()> {
        use rustix::fs::{OFlags, fcntl_setfl};
        let child = &self.running.as_ref().unwrap().0;
        match p {
            Pipe::Out => fcntl_setfl(
                child.stdout.as_ref().expect("piped stdout"),
                OFlags::NONBLOCK,
            )?,
            Pipe::Err => fcntl_setfl(
                child.stderr.as_ref().expect("piped stderr"),
                OFlags::NONBLOCK,
            )?,
        }
        Ok(())
    }
    // verus-boundary 64570b135e455a806dcc84b3515b9246970d225be4dbf4c66b72efabe574f105 Read the selected native pipe once, exposing the original length or I/O error.
    fn read(&mut self, p: Pipe, buf: &mut [u8; 32768]) -> io::Result<usize> {
        let child = &mut self.running.as_mut().unwrap().0;
        match p {
            Pipe::Out => child.stdout.as_mut().expect("piped stdout").read(buf),
            Pipe::Err => child.stderr.as_mut().expect("piped stderr").read(buf),
        }
    }
    // verus-boundary e5c44b7366b3dc00762d35bf55219ec7f8d213d142a4ec1ad3cdbf8002a46346 Inspect the native error kind for WouldBlock.
    fn would_block(e: &io::Error) -> bool {
        e.kind() == io::ErrorKind::WouldBlock
    }
    // verus-boundary 1743159fcae8c6e5746aed99433733d94852a04b124c07c67757ee5a379c5977 Inspect the native error kind for Interrupted.
    fn interrupted_read(e: &io::Error) -> bool {
        e.kind() == io::ErrorKind::Interrupted
    }
    // verus-boundary 2202eade3c43b5e2e9e0ca5d1cb090fe7f93013a5bbc202927a25e1096c7f6cd Query only the unreaped group leader for an available exit status without blocking or reaping.
    fn poll(&mut self) -> io::Result<bool> {
        let pid = self.running.as_ref().unwrap().1;
        let options = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
        Ok(waitid(WaitId::Pid(pid), options)?.is_some())
    }
    // verus-boundary 3f52b4b7b3fafee86c9930403aad9e58185d6d942c33bc5f13714f9d57f5860e Compare the raw waitid errno to rustix INTR.
    fn interrupted_wait(e: &io::Error) -> bool {
        e.raw_os_error() == Some(rustix::io::Errno::INTR.raw_os_error())
    }
    // verus-boundary fd89c58f660bda6d29b221af3198c96f879953fcdcf6f697371cf6f60590c4ec Invoke the supplied native stop callback with the original start and the observed completion.
    fn callback(&mut self, start: &Instant, complete: bool) -> bool {
        (self.stop)(*start, complete)
    }
    // verus-boundary a234a2f9696ec7027b9768d8434b562416da3bc7df2a1bd42aeacf6ef516ce36 Suspend the current OS thread for the supplied milliseconds.
    fn sleep(&mut self, millis: u64) {
        std::thread::sleep(Duration::from_millis(millis))
    }
    // verus-boundary fd34a3a917a1e0ff6b41d877b23f94e35c49e8dae3cadf42e0b333ef0c470b4d Drop the child's two piped handles in their original release order before signalling or waiting.
    fn close(&mut self) {
        let child = &mut self.running.as_mut().unwrap().0;
        drop(child.stderr.take());
        drop(child.stdout.take());
    }
    // verus-boundary 1588a1d847b4e85197889b1d8e65f2ed9adc30325029228e1b4ee9e68fb2e83c Send best-effort SIGKILL to the retained process group.
    fn kill_group(&mut self) -> io::Result<()> {
        Ok(kill_process_group(
            self.running.as_ref().unwrap().1,
            Signal::KILL,
        )?)
    }
    // verus-boundary d41bbc14cd7f6150eebb8bb8c1c9ef403a3d797790b941fd74eb2ee8935542d0 Request best-effort termination of the retained child.
    fn kill_child(&mut self) -> io::Result<()> {
        self.running.as_mut().unwrap().0.kill()
    }
    // verus-boundary d5d7317219a943fa9a0f51a3c1cd923012698f94702739e00ad0022ed7a90def Reap the child once, retaining its native status or wait error.
    fn wait(&mut self) -> io::Result<ExitStatus> {
        self.running.as_mut().unwrap().0.wait()
    }
}

// A group leader can exit successfully while a helper still holds a pipe.
// Keep it unreaped until both EOFs, and report forced stops separately from
// the exit status. Only the caller decides which diagnostics may be exposed.
#[cfg(not(verus_keep_ghost))]
// verus-boundary d9be0450de821a052219a75a4d16ff1eae7a92885e4b99b332af44a62e6beac4 Bind the original command and callback to supervise and pack the successful native Output.
pub fn capture(
    command: &mut std::process::Command,
    mut stop: impl FnMut(std::time::Instant, bool) -> bool,
) -> std::io::Result<(std::process::Output, bool)> {
    let (status, stdout, stderr, stopped) = supervise(&mut Native {
        command,
        stop: &mut stop,
        running: None,
    })?;
    Ok((
        Output {
            status,
            stdout,
            stderr,
        },
        stopped,
    ))
}

#[cfg(not(verus_keep_ghost))]
impl Clock for Instant {
    // verus-boundary 72b16dfba6d7159381eb7ce015b3b13bd25abbc070030b0ad054fd7a132baae3 Compare the native monotonic clock with the supplied absolute deadline.
    fn compare(&mut self) -> Ordering {
        Instant::now().cmp(self)
    }
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a8174aa9101b8f70af4fb34bd2a8e8114c51dd3ce671dc1abd9fe397e3f65656 Bind the supplied deadline to limited and capture with the verified stop decision and box the original errors.
pub fn output_until(
    command: &mut std::process::Command,
    until: std::time::Instant,
) -> Result<std::process::Output, Box<dyn std::error::Error>> {
    limited(
        until,
        |mut deadline| {
            Ok(capture(command, |_, complete| {
                expired(&mut deadline, complete)
            })?)
        },
        |message| message.into(),
    )
}

// The binary asset streams straight to the caller's file. Only its launch
// is subject to the remaining budget. Do not replace stdout with a pipe.
#[cfg(not(verus_keep_ghost))]
// verus-boundary 18409194d1cdb1132044ec877d071c00745f31e0e4ee4e94fdf0cc5979ca1da8 Bind the monotonic launch check to the existing file-backed asset command, preserving status and stderr.
pub(crate) fn start_stream(
    command: &mut Command,
    until: Instant,
) -> Result<Output, Box<dyn std::error::Error>> {
    limited(
        until,
        |_| Ok((command.output()?, false)),
        |message| message.into(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::VecDeque;
    type Fault = &'static str;
    type Chunk = Result<&'static [u8], Fault>;
    #[derive(Default)]
    struct Script {
        events: Vec<&'static str>,
        failure: Option<Fault>,
        out: VecDeque<Chunk>,
        err: VecDeque<Chunk>,
        polls: VecDeque<Result<bool, Fault>>,
        stops: VecDeque<bool>,
        wait_error: bool,
    }
    impl Script {
        fn event(&mut self, name: &'static str) -> Result<(), Fault> {
            self.events.push(name);
            if self.failure == Some(name) {
                Err(name)
            } else {
                Ok(())
            }
        }
    }
    impl Process for Script {
        type Time = u32;
        type Error = Fault;
        type Status = i32;
        fn spawn(&mut self) -> Result<u32, Fault> {
            self.event("spawn")?;
            Ok(739)
        }
        fn nonblocking(&mut self, p: Pipe) -> Result<(), Fault> {
            self.event(match p {
                Pipe::Out => "out nb",
                Pipe::Err => "err nb",
            })
        }
        fn read(&mut self, p: Pipe, b: &mut [u8; 32768]) -> Result<usize, Fault> {
            let data = match p {
                Pipe::Out => {
                    self.event("stdout")?;
                    self.out.pop_front()
                }
                Pipe::Err => {
                    self.event("stderr")?;
                    self.err.pop_front()
                }
            }
            .unwrap_or(Ok(&[]))?;
            b[..data.len()].copy_from_slice(data);
            Ok(data.len())
        }
        fn would_block(e: &Fault) -> bool {
            *e == "blocked"
        }
        fn interrupted_read(e: &Fault) -> bool {
            *e == "interrupted"
        }
        fn poll(&mut self) -> Result<bool, Fault> {
            self.event("poll")?;
            self.polls.pop_front().unwrap_or(Ok(true))
        }
        fn interrupted_wait(e: &Fault) -> bool {
            *e == "EINTR"
        }
        fn callback(&mut self, t: &u32, complete: bool) -> bool {
            assert_eq!(*t, 739);
            self.events
                .push(if complete { "complete" } else { "pending" });
            self.stops.pop_front().unwrap_or(false)
        }
        fn sleep(&mut self, millis: u64) {
            assert_eq!(millis, 1);
            self.events.push("sleep");
        }
        fn close(&mut self) {
            self.events.push("close");
        }
        fn kill_group(&mut self) -> Result<(), Fault> {
            self.events.push("group");
            Err("group kill")
        }
        fn kill_child(&mut self) -> Result<(), Fault> {
            self.events.push("child");
            Err("child kill")
        }
        fn wait(&mut self) -> Result<i32, Fault> {
            self.events.push("wait");
            if self.wait_error { Err("wait") } else { Ok(23) }
        }
    }
    const START: [&str; 3] = ["spawn", "out nb", "err nb"];
    const STOP: [&str; 4] = ["close", "group", "child", "wait"];
    #[test]
    fn failed_spawn_never_touches_pipes_or_waits() {
        let mut io = Script {
            failure: Some("spawn"),
            wait_error: true,
            ..Script::default()
        };
        assert_eq!(supervise(&mut io), Err("spawn"));
        assert_eq!(io.events, ["spawn"]);
    }
    #[test]
    fn each_setup_read_or_poll_error_stops_immediately_then_closes_kills_and_waits() {
        let sequence = ["spawn", "out nb", "err nb", "stdout", "stderr", "poll"];
        for (i, e) in sequence.iter().enumerate().skip(1) {
            let mut io = Script {
                failure: Some(*e),
                ..Script::default()
            };
            assert_eq!(supervise(&mut io), Err(*e));
            assert_eq!(io.events, [&sequence[..=i], &STOP].concat());
        }
    }
    #[test]
    fn reaping_error_precedes_setup_io_poll_stop_and_success() {
        for failure in [
            Some("out nb"),
            Some("err nb"),
            Some("stdout"),
            Some("stderr"),
            Some("poll"),
            None,
        ] {
            for stop in [false, true] {
                let mut io = Script {
                    failure,
                    stops: [stop].into(),
                    wait_error: true,
                    ..Script::default()
                };
                assert_eq!(supervise(&mut io), Err("wait"));
                if failure.is_some() || stop {
                    assert!(io.events.ends_with(&STOP));
                } else {
                    assert!(io.events.ends_with(&["complete", "close", "wait"]));
                }
            }
        }
    }
    #[test]
    fn one_chunk_per_pipe_per_turn_preserves_binary_output_and_nonzero_status() {
        static FULL: [u8; 32768] = [0xee; 32768];
        let mut io = Script::default();
        io.out.extend([&FULL[..], b"\x00x"].map(Ok));
        io.err.extend([b"\xff\x00".as_slice(), b"y"].map(Ok));
        assert_eq!(
            supervise(&mut io),
            Ok((
                23,
                [&FULL[..], b"\x00x"].concat(),
                b"\xff\x00y".to_vec(),
                false
            ))
        );
        assert_eq!(
            io.events,
            [
                &START[..],
                &[
                    "stdout", "stderr", "pending", "stdout", "stderr", "pending", "stdout",
                    "stderr", "poll", "complete", "close", "wait"
                ]
            ]
            .concat()
        );
    }
    #[test]
    fn a_helper_holding_either_pipe_prevents_waitid_and_can_be_stopped() {
        for stdout in [true, false] {
            let mut io = Script::default();
            let stream = if stdout { &mut io.out } else { &mut io.err };
            stream.push_back(Err("blocked"));
            io.stops.push_back(true);
            assert_eq!(supervise(&mut io), Ok((23, vec![], vec![], true)));
            assert_eq!(
                io.events,
                [&START[..], &["stdout", "stderr", "pending"], &STOP].concat()
            );
        }
    }
    #[test]
    fn blocked_and_interrupted_reads_are_pending_and_sleep_only_without_progress() {
        for retry in ["blocked", "interrupted"] {
            let mut io = Script::default();
            io.out.extend([Err(retry), Ok(b"x".as_slice()), Err(retry)]);
            io.err.extend([Err(retry), Err(retry), Ok(b"y".as_slice())]);
            assert_eq!(
                supervise(&mut io),
                Ok((23, b"x".to_vec(), b"y".to_vec(), false))
            );
            assert_eq!(
                io.events,
                [
                    &START[..],
                    &[
                        "stdout", "stderr", "pending", "sleep", "stdout", "stderr", "pending",
                        "stdout", "stderr", "pending", "stdout", "stderr", "poll", "complete",
                        "close", "wait"
                    ]
                ]
                .concat()
            );
        }
    }
    #[test]
    fn interrupted_waitid_restarts_both_reads_without_sleep_or_callback() {
        let mut io = Script::default();
        io.polls
            .extend([Err("EINTR"), Err("EINTR"), Ok(false), Ok(true)]);
        assert_eq!(supervise(&mut io), Ok((23, vec![], vec![], false)));
        assert_eq!(
            io.events,
            [
                &START[..],
                &[
                    "stdout", "stderr", "poll", "stdout", "stderr", "poll", "stdout", "stderr",
                    "poll", "pending", "sleep", "stdout", "stderr", "poll", "complete", "close",
                    "wait"
                ]
            ]
            .concat()
        );
    }
    #[test]
    fn stop_can_win_even_with_both_eofs_and_a_ready_exit() {
        let mut io = Script::default();
        io.stops.push_back(true);
        assert_eq!(supervise(&mut io), Ok((23, vec![], vec![], true)));
        assert_eq!(
            io.events,
            [&START[..], &["stdout", "stderr", "poll", "complete"], &STOP].concat()
        );
    }
    #[test]
    fn stop_retains_partial_bytes_without_another_read_or_a_pause() {
        let mut io = Script::default();
        io.out.push_back(Ok(b"first"));
        io.out.push_back(Err("must not read"));
        io.err.push_back(Ok(b"last"));
        io.stops.push_back(true);
        assert_eq!(
            supervise(&mut io),
            Ok((23, b"first".to_vec(), b"last".to_vec(), true))
        );
        assert_eq!(
            io.events,
            [&START[..], &["stdout", "stderr", "pending"], &STOP].concat()
        );
        assert_eq!(io.out.len(), 1);
    }
    #[test]
    fn native_errors_distinguish_pipe_interrupts_from_a_raw_waitid_signal() {
        let intr = io::Error::from_raw_os_error(rustix::io::Errno::INTR.raw_os_error());
        let tagged = io::Error::from(io::ErrorKind::Interrupted);
        let blocked = io::Error::from(io::ErrorKind::WouldBlock);
        for (error, read, wait, block) in [
            (&intr, true, true, false),
            (&tagged, true, false, false),
            (&blocked, false, false, true),
            (&io::Error::other("other"), false, false, false),
        ] {
            assert_eq!(Native::interrupted_read(error), read);
            assert_eq!(Native::interrupted_wait(error), wait);
            assert_eq!(Native::would_block(error), block);
        }
    }

    struct Ticks(VecDeque<Ordering>);
    impl Clock for Ticks {
        fn compare(&mut self) -> Ordering {
            self.0.pop_front().expect("unexpected clock read")
        }
    }
    fn timeout(message: &'static str) -> Fault {
        assert_eq!(message, "Release operation deadline exhausted");
        message
    }
    #[test]
    fn expired_or_equal_deadline_refuses_launch() {
        for order in [Ordering::Equal, Ordering::Greater] {
            let result: Result<(), _> =
                limited(Ticks([order].into()), |_| panic!("launched"), timeout);
            assert_eq!(result, Err("Release operation deadline exhausted"));
        }
    }
    #[test]
    fn completed_callback_never_checks_time_even_on_nonzero_exit() {
        let value = (23, b"\x00bytes".to_vec(), b"\xff".to_vec());
        let result = limited(
            Ticks([Ordering::Less].into()),
            |mut clock| Ok((value.clone(), expired(&mut clock, true))),
            timeout,
        );
        assert_eq!(result, Ok(value));
    }
    #[test]
    fn only_an_incomplete_command_at_or_after_deadline_is_stopped() {
        for (order, stop) in [
            (Ordering::Less, false),
            (Ordering::Equal, true),
            (Ordering::Greater, true),
        ] {
            let mut clock = Ticks([order].into());
            assert_eq!(expired(&mut clock, false), stop);
            assert!(clock.0.is_empty());
        }
    }
    #[test]
    fn stopped_capture_maps_to_deadline_despite_success_status() {
        let result = limited(
            Ticks([Ordering::Less, Ordering::Less, Ordering::Equal].into()),
            |mut clock| {
                assert!(!expired(&mut clock, false));
                Ok((0, expired(&mut clock, false)))
            },
            timeout,
        );
        assert_eq!(result, Err("Release operation deadline exhausted"));
    }
    #[test]
    fn capture_error_after_a_stop_is_not_replaced_by_timeout() {
        let result: Result<(), Fault> = limited(
            Ticks([Ordering::Less, Ordering::Greater].into()),
            |mut clock| {
                assert!(expired(&mut clock, false));
                Err("wait")
            },
            |_| panic!("replaced wait error"),
        );
        assert_eq!(result, Err("wait"));
    }
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn timeout_prefix(bytes: Seq<u8>, count: nat) -> Option<int>
        decreases count,
    {
        if count == 0 {
            Some(0)
        } else {
            let digit = bytes[count as int - 1] as int - 48;
            match timeout_prefix(bytes, (count - 1) as nat) {
                Some(previous) if 0 <= digit <= 9 && previous * 10 + digit <= 21600 =>
                    Some(previous * 10 + digit),
                _ => None,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result is Some ==> 1 <= result->Some_0 <= 21600,
    match raw {
        None => result == Some(1800u32),
        Some(bytes) => match timeout_prefix(bytes@, bytes.len() as nat) {
            Some(seconds) if seconds > 0 =>
                result is Some && result->Some_0 as int == seconds,
            _ => result is None,
        },
    },
))]
pub fn operation_timeout(raw: Option<&[u8]>) -> Option<u32> {
    let Some(bytes) = raw else {
        return Some(1800);
    };
    let mut i = 0;
    let mut parsed = Some(0u32);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(),
            parsed is Some ==> parsed->Some_0 <= 21600,
            (parsed is Some) == (timeout_prefix(bytes@, i as nat) is Some),
            parsed is Some ==> parsed->Some_0 as int == timeout_prefix(bytes@, i as nat)->Some_0,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let digit = bytes[i];
        parsed = match parsed {
            Some(previous) if 48 <= digit && digit <= 57 => {
                let seconds = previous * 10 + (digit - 48) as u32;
                if seconds <= 21600 {
                    Some(seconds)
                } else {
                    None
                }
            }
            _ => None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(timeout_prefix, 2);
            assert((i + 1) - 1 == i);
        }
        i += 1;
    }
    match parsed {
        Some(0) => None,
        _ => parsed,
    }
}
