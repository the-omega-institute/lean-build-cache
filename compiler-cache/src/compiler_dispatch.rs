//! Plan a compiler dispatch wave, route its payload and reconcile failed children.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n <= requested, n <= cap, requested <= cap ==> n == requested,
    requested > cap ==> n == cap
))]
fn bounded(requested: usize, cap: usize) -> usize {
    if requested <= cap { requested } else { cap }
}

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    active >= maximum ==> n == 0,
    active < maximum ==> n + active == maximum
))]
fn free_slots(maximum: usize, active: usize) -> usize {
    if active < maximum {
        maximum - active
    } else {
        0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(again => ensures
    again == (slots > count && (if matrix { count == 256 } else { count == 1 && sent < 19 }))
))]
fn continue_wave(matrix: bool, sent: usize, count: usize, slots: usize) -> bool {
    count < slots
        && if matrix {
            count == 256
        } else {
            count == 1 && sent < 19
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (fresh || (matrix && previous && !affected))
))]
fn keep_receipt(matrix: bool, previous: bool, affected: bool, fresh: bool) -> bool {
    fresh || (previous && matrix && !affected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    retry == (!received && !running)
))]
fn needs_unit(received: bool, running: bool) -> bool {
    !received && !running
}

#[cfg_attr(verus_keep_ghost, verus_spec(stop => ensures stop == (attempts >= 3)))]
fn exhausted(attempts: usize) -> bool {
    attempts >= 3
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (bytes + spaces <= limit && bytes + spaces <= 65535)
))]
fn fits(bytes: usize, spaces: usize, limit: usize) -> bool {
    let ceiling = bounded(limit, 65_535);
    bytes <= ceiling && spaces <= ceiling - bytes
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (kind && version && source@.len() == 40 &&
         forall|i:int| 0 <= i < source@.len() ==>
           (('0' as u8) <= (#[trigger] source@[i]) <= ('9' as u8) || ('a' as u8) <= source@[i] <= ('f' as u8)))
))]
fn release(kind: bool, version: bool, source: &[u8]) -> bool {
    kind && version && crate::publication_policy::lowercase_hex(source, 40)
}

// Account for the HTTP client's spaces in the outer object and its
// inputs map. No valid envelope can fit more than this many fields.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==(bytes + 4 + 2*fields <= limit && bytes + 4 + 2*fields <= 65535),
))]
fn wire_size(bytes: usize, fields: usize, limit: usize) -> bool {
    fields <= (65_535 - 4) / 2 && fits(bytes, 4 + 2 * fields, limit)
}

#[derive(Debug, PartialEq, Eq)]
struct Limits {
    unit_size: usize,
    shard_size: usize,
    slots: usize,
    limit: usize,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (out is Some) == (graph && sent<=serial && (matrix||sent<20)),
    match out {
        Some(window)=>window.unit_size==(if units<940{units}else{940})
            && window.shard_size==(if shards<4000{shards}else{4000})
            && window.slots==(if active>=maximum{0int}else{maximum-active})
            && window.limit==(if matrix{256usize}else{1usize}),
        None=>true,
    },
))]
fn limits(
    graph: bool,
    matrix: bool,
    sent: usize,
    serial: usize,
    active: usize,
    maximum: usize,
    units: usize,
    shards: usize,
) -> Option<Limits> {
    if sent > serial || (!matrix && sent >= 20) || !graph {
        return None;
    }
    Some(Limits {
        unit_size: bounded(units, 940),
        shard_size: bounded(shards, 4000),
        slots: free_slots(maximum, active),
        limit: if matrix { 256 } else { 1 },
    })
}

#[derive(Debug, PartialEq, Eq)]
struct Counters {
    serial: usize,
    sent: usize,
    wait: bool,
    again: bool,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires sent<=serial,
    ensures match out {
        Ok(c)=> (count>0||active>0) && c.serial==serial+count && c.sent==sent+count
            && c.sent<=c.serial && c.wait==(matrix||sent+count<20)
            && c.again==(slots>count && (if matrix{count==256}else{count==1 && sent<19})),
        Err(e)=> if count==0 && active==0 {e@=="compiler dependencies do not admit a ready batch"@}
            else{serial+count>usize::MAX && e@=="batch id overflow"@},
    },
))]
fn counters(
    matrix: bool,
    slots: usize,
    active: usize,
    serial: usize,
    sent: usize,
    count: usize,
) -> Result<Counters, &'static str> {
    if count == 0 && active == 0 {
        return Err("compiler dependencies do not admit a ready batch");
    }
    let Some(next) = serial.checked_add(count) else {
        return Err("batch id overflow");
    };
    Ok(Counters {
        serial: next,
        sent: sent + count,
        wait: matrix || sent + count < 20,
        again: continue_wave(matrix, sent, count, slots),
    })
}

#[derive(Debug, PartialEq, Eq)]
enum WaveError<E> {
    Invalid,
    Ready(E),
    Progress(&'static str),
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|window:Limits| ready.requires((window,)),
    ensures match out{
        Err(WaveError::Invalid)=> !graph || sent>serial || (!matrix && sent>=20),
        Err(WaveError::Ready(e))=> graph && sent<=serial && (matrix || sent<20) && active<maximum
            && (exists|window:Limits| #![auto] window.slots+active==maximum && ready.ensures((window,),Err(e))),
        Err(WaveError::Progress(e))=> graph && sent<=serial && (matrix||sent<20) &&
            (e@=="compiler dependencies do not admit a ready batch"@ && active==0 || e@=="batch id overflow"@),
        Ok((rows,c))=>graph && sent<=serial && (matrix || sent<20)
            && (active>=maximum ==> rows.len()==0)
            && (active<maximum ==> exists|window:Limits| #![auto] ready.ensures((window,),Ok(rows)) && window.slots+active==maximum
                && window.unit_size==(if units<940{units}else{940})
                && window.shard_size==(if shards<4000{shards}else{4000})
                && window.limit==(if matrix{256usize}else{1usize}))
            && (active>0 || rows.len()>0) && c.serial==serial+rows.len() && c.sent==sent+rows.len()
            && c.wait==(matrix||c.sent<20) && c.again==(maximum>active+rows.len() &&
                (if matrix{rows.len()==256}else{rows.len()==1 && sent<19})),
    },
))]
fn plan_wave<T, E, F: FnOnce(Limits) -> Result<Vec<T>, E>>(
    graph: bool,
    matrix: bool,
    sent: usize,
    serial: usize,
    active: usize,
    maximum: usize,
    units: usize,
    shards: usize,
    ready: F,
) -> Result<(Vec<T>, Counters), WaveError<E>> {
    let Some(window) = limits(graph, matrix, sent, serial, active, maximum, units, shards) else {
        return Err(WaveError::Invalid);
    };
    let slots = window.slots;
    let groups = if slots == 0 {
        Vec::new()
    } else {
        match ready(window) {
            Ok(g) => g,
            Err(e) => return Err(WaveError::Ready(e)),
        }
    };
    match counters(matrix, slots, active, serial, sent, groups.len()) {
        Ok(c) => Ok((groups, c)),
        Err(e) => Err(WaveError::Progress(e)),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires run.requires(()), attempt.requires(()),
    ensures
        !valid ==> out==Ok(false),
        valid ==> (match out {
            Ok(true) => exists |r:u64,a:u64| r>0 && a>0 && #[trigger] run.ensures((),Ok(r)) && #[trigger] attempt.ensures((),Ok(a)),
            Ok(false) => run.ensures((), Ok(0)) || (exists |r:u64| r>0 && #[trigger] run.ensures((),Ok(r)) && attempt.ensures((),Ok(0))),
            Err(e) => run.ensures((), Err(e)) || (exists |r:u64| r>0 && #[trigger] run.ensures((),Ok(r)) && attempt.ensures((),Err(e))),
        }),
))]
fn dispatch_identity<E, F: FnOnce() -> Result<u64, E>, G: FnOnce() -> Result<u64, E>>(
    valid: bool,
    run: F,
    attempt: G,
) -> Result<bool, E> {
    Ok(valid && run()? != 0 && attempt()? != 0)
}

#[cfg(verus_keep_ghost)]
verus! {
enum WireEvent<E> {
    Pack(bool,Result<usize,E>),
    Inline(bool,usize,Result<bool,E>),
    Rewind(Result<(),E>),
    Digest(bool,usize,Result<bool,E>),
}
trait WireIo {
    type Error;
    spec fn history(&self)->Seq<WireEvent<Self::Error>>;
    fn pack(&mut self,matrix:bool)->(out:Result<usize, Self::Error>)
        ensures final(self).history()==old(self).history().push(WireEvent::Pack(matrix,out));
    fn inline(&mut self,matrix:bool,limit:usize)->(out:Result<bool, Self::Error>)
        ensures final(self).history()==old(self).history().push(WireEvent::Inline(matrix,limit,out));
    fn rewind(&mut self)->(out:Result<(),Self::Error>)
        ensures final(self).history()==old(self).history().push(WireEvent::Rewind(out));
    fn address(&mut self,matrix:bool,limit:usize)->(out:Result<bool,Self::Error>)
        ensures final(self).history()==old(self).history().push(WireEvent::Digest(matrix,limit,out));
}

spec fn addressed<E>(s:Seq<WireEvent<E>>,i:int,matrix:bool,limit:usize,out:Result<(),WireError<E>>)->bool {
    0<=i && i+1==s.len() && match s[i] {
        WireEvent::Digest(m,n,r)=> m==matrix && n==limit && out==match r{
            Err(e)=>Err(WireError::Io(e)),
            Ok(true)=>Ok(()),
            Ok(false)=>Err(WireError::TooLarge(matrix)),
        },
        _=>false,
    }
}
spec fn retry_by_digest<E>(s:Seq<WireEvent<E>>,i:int,matrix:bool,limit:usize,out:Result<(),WireError<E>>)->bool {
    0<=i<s.len() && match s[i] {
        WireEvent::Rewind(Err(e))=> i+1==s.len() && out==Err(WireError::Io(e)),
        WireEvent::Rewind(Ok(()))=> addressed(s,i+1,matrix,limit,out),
        _=>false
    }
}
spec fn packed_route<E>(s:Seq<WireEvent<E>>,i:int,matrix:bool,limit:usize,out:Result<(),WireError<E>>)->bool {
    0<=i<s.len() && match s[i] {
        WireEvent::Pack(m,r)=>m==matrix && match r {
            Err(e)=> i+1==s.len() && out==Err(WireError::Io(e)),
            Ok(len)=> if len>65535 { retry_by_digest(s,i+1,matrix,limit,out) } else {
                i+1<s.len() && match s[i+1] {
                    WireEvent::Inline(b,n,v)=>b==matrix && n==limit && match v {
                        Err(e)=>i+2==s.len() && out==Err(WireError::Io(e)),
                        Ok(true)=>i+2==s.len() && out==Ok(()),
                        Ok(false)=>retry_by_digest(s,i+2,matrix,limit,out),
                    },
                    _=>false
                }
            },
        },
        _=>false
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait WireIo {
    type Error;
    fn pack(&mut self, matrix: bool) -> Result<usize, Self::Error>;
    fn inline(&mut self, matrix: bool, limit: usize) -> Result<bool, Self::Error>;
    fn rewind(&mut self) -> Result<(), Self::Error>;
    fn address(&mut self, matrix: bool, limit: usize) -> Result<bool, Self::Error>;
}

#[derive(Debug, PartialEq, Eq)]
enum WireError<E> {
    Io(E),
    TooLarge(bool),
}

// The wire limit applies twice: to the inline attempt and again after
// replacing its field with the address of the original, uncompressed file.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final(io).history().take(old(io).history().len() as int)==old(io).history(),
    if bytes<=inline && bytes<=67108864 {
        packed_route(final(io).history(),old(io).history().len() as int,matrix,limit,out)
    }else{
        addressed(final(io).history(),old(io).history().len() as int,matrix,limit,out)
    },
))]
fn route_wire<W: WireIo>(
    io: &mut W,
    matrix: bool,
    bytes: u64,
    inline: usize,
    limit: usize,
) -> Result<(), WireError<W::Error>> {
    if bytes <= bounded(inline, 64 * 1024 * 1024) as u64 {
        let packed = match io.pack(matrix) {
            Ok(n) => n,
            Err(e) => return Err(WireError::Io(e)),
        };
        if packed <= 65535 {
            match io.inline(matrix, limit) {
                Ok(true) => return Ok(()),
                Ok(false) => {}
                Err(e) => return Err(WireError::Io(e)),
            }
        }
        if let Err(e) = io.rewind() {
            return Err(WireError::Io(e));
        }
    }
    match io.address(matrix, limit) {
        Ok(true) => Ok(()),
        Ok(false) => Err(WireError::TooLarge(matrix)),
        Err(e) => Err(WireError::Io(e)),
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Operation {
    Check,
    Plan,
    Encode,
    Recover,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (out==Some(Operation::Check)) == (cmd@=="check-compiler-release"@),
    (out==Some(Operation::Plan)) == (cmd@=="plan-compiler-dispatch"@),
    (out==Some(Operation::Encode)) == (cmd@=="encode-compiler-dispatch"@),
    (out==Some(Operation::Recover)) == (cmd@=="recover-compiler-dispatch"@),
))]
fn operation(cmd: &str) -> Option<Operation> {
    if cmd == "check-compiler-release" {
        Some(Operation::Check)
    } else if cmd == "plan-compiler-dispatch" {
        Some(Operation::Plan)
    } else if cmd == "encode-compiler-dispatch" {
        Some(Operation::Encode)
    } else if cmd == "recover-compiler-dispatch" {
        Some(Operation::Recover)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires
        forall|v:T| success.requires((v,)),
        forall|e:E| failure.requires((e,)),
    ensures match reply {
        Ok(v)=>success.ensures((v,),out),
        Err(e)=>failure.ensures((e,),out),
    },
))]
fn emit<T, E, X, S: FnOnce(T) -> X, F: FnOnce(E) -> X>(
    reply: Result<T, E>,
    success: S,
    failure: F,
) -> X {
    match reply {
        Ok(v) => success(v),
        Err(e) => failure(e),
    }
}

use std::collections::{BTreeMap, BTreeSet};
type Keys = BTreeSet<String>;
type Lanes = BTreeSet<usize>;

enum Select<'a> {
    Siblings(bool, &'a Keys),
    Waiting(&'a Keys, &'a Keys),
}

#[cfg(verus_keep_ghost)]
verus! {
type Name=Seq<char>;

spec fn names(xs:Seq<&String>) -> Set<Name> decreases xs.len() {
    if xs.len()==0 {Set::empty()} else {names(xs.drop_first()).insert(xs[0]@)}
}

spec fn include(sel:&Select, k:Name) -> bool {
    match sel {
        Select::Siblings(matrix,affected)=>*matrix && !affected.deep_view().contains(k),
        Select::Waiting(received,running)=> !received.deep_view().contains(k) && !running.deep_view().contains(k),
    }
}

trait Tables {

    fn separated(left:&Keys,right:&Keys)->(out:bool) ensures out==left.deep_view().disjoint(right.deep_view());
    fn apart(left:&Lanes,right:&Lanes)->(out:bool) ensures out==left.deep_view().disjoint(right.deep_view());
    fn batches()->(out:BTreeSet<u64>) ensures out.deep_view()==Set::<u64>::empty();
    fn mark(ids:&mut BTreeSet<u64>,batch:u64)->(out:bool) ensures out==!old(ids).deep_view().contains(batch),final(ids).deep_view()==old(ids).deep_view().insert(batch);
    spec fn order(items:Set<Address>)->Seq<Address>;
    spec fn label(item:Address)->Name;
    spec fn details(child:&Failed,items:Set<Address>,runs:Seq<u64>)->Name;
    fn ordered<'a>(items:&Remaining<'a>)->(out:Vec<&'a Input>) ensures out.len()==Self::order(Self::content(items)).len(),
    out.len()==Self::content(items).len(),Self::order(Self::content(items)).to_set()==Self::content(items),Self::order(Self::content(items)).no_duplicates(),
    forall|n:int| 0<=n<out.len() ==> address(#[trigger] out@[n])==Self::order(Self::content(items))[n];
    fn key(item:&Input)->(out:String) ensures out@==Self::label(address(item));
    fn append(log:&mut Attempts,key:&String,run:u64)->(out:usize) ensures final(log).deep_view()==old(log).deep_view().insert(key@,prior(old(log).deep_view(),key@).push(run)),
    out==prior(old(log).deep_view(),key@).len()+1;
    fn describe(child:&Failed,items:&Remaining,log:&Attempts,key:&String)->(out:String) requires log.deep_view().contains_key(key@), ensures out@==Self::details(child,Self::content(items),log.deep_view()[key@]);
    spec fn content(items:&Remaining)->Set<Address>;
    fn has_lane(keys:&Lanes,id:usize)->(out:bool) ensures out==keys.deep_view().contains(id);
    fn insert_lane(keys:&mut Lanes,id:usize)->(out:()) ensures final(keys).deep_view()==old(keys).deep_view().insert(id);
    fn items<'a>()->(out:Remaining<'a>) ensures Self::content(&out)==Set::empty();
    fn record<'a>(items:&mut Remaining<'a>,input:&'a Input)->(out:()) ensures Self::content(final(items))==Self::content(old(items)).insert(address(input));
    fn iter(keys:&Keys)->(it:std::collections::btree_set::Iter<'_,String>)
        ensures names(it.remaining())==keys.deep_view();
    fn has(keys:&Keys,key:&String)->(out:bool)
        ensures out==keys.deep_view().contains(key@);
    fn add(keys:&mut Keys,key:&String)
        ensures final(keys).deep_view()==old(keys).deep_view().insert(key@);
    fn empty()->(out:Keys)
        ensures out.deep_view()==Set::<Name>::empty();
}
}

#[cfg(not(verus_keep_ghost))]
trait Tables {
    fn separated(left: &Keys, right: &Keys) -> bool;
    fn apart(left: &Lanes, right: &Lanes) -> bool;
    fn batches() -> BTreeSet<u64>;
    fn mark(ids: &mut BTreeSet<u64>, batch: u64) -> bool;
    fn ordered<'a>(items: &Remaining<'a>) -> Vec<&'a Input>;
    fn key(item: &Input) -> String;
    fn append(log: &mut Attempts, key: &String, run: u64) -> usize;
    fn describe(child: &Failed, items: &Remaining, log: &Attempts, key: &String) -> String;
    fn has_lane(keys: &Lanes, id: usize) -> bool;
    fn insert_lane(keys: &mut Lanes, id: usize) -> ();
    fn items<'a>() -> Remaining<'a>;
    fn record<'a>(items: &mut Remaining<'a>, input: &'a Input) -> ();
    fn iter(keys: &Keys) -> std::collections::btree_set::Iter<'_, String>;
    fn has(keys: &Keys, key: &String) -> bool;
    fn add(keys: &mut Keys, key: &String);
    fn empty() -> Keys;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    forall|k:Name| #[trigger] out.deep_view().contains(k) ==
        (base.deep_view().contains(k) || (candidates.deep_view().contains(k) && include(&sel,k))),
))]
fn select_keys<T: Tables>(base: Keys, candidates: &Keys, sel: Select<'_>) -> Keys {
    let mut out = base;
    let mut it = T::iter(candidates);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant names(it.remaining()).subset_of(candidates.deep_view()),
            base.deep_view().subset_of(out.deep_view()),
            forall|k:Name| #[trigger] out.deep_view().contains(k) ==>
                base.deep_view().contains(k) || (candidates.deep_view().contains(k) && include(&sel,k)),
            forall|k:Name| #[trigger] out.deep_view().contains(k) ||
                !(base.deep_view().contains(k) || (candidates.deep_view().contains(k) && include(&sel,k))) ||
                names(it.remaining()).contains(k),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
        let Some(key) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {assert(names(prev@)==Set::<Name>::empty());}
            return out;
        };
        #[cfg(verus_keep_ghost)]
        proof! {assert(names(prev@)==names(it.remaining()).insert(key@));}
        let keep = match &sel {
            Select::Siblings(matrix, affected) => {
                keep_receipt(*matrix, true, T::has(affected, key), false)
            }
            Select::Waiting(received, running) => {
                needs_unit(T::has(received, key), T::has(running, key))
            }
        };
        if keep {
            T::add(&mut out, key);
        }
    }
}

// Fresh entries are authoritative. In a matrix the listing can lag siblings
// outside the failed assignments' receipt scopes. A missing listing changes nothing.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures match fresh {
    None=>out.0.deep_view()==received.deep_view() && out.1.deep_view()==waiting.deep_view(),
    Some(list)=> (forall|k:Name| #[trigger] out.0.deep_view().contains(k)==
         (list.deep_view().contains(k)||(matrix && received.deep_view().contains(k)&& !affected.deep_view().contains(k))))
        && (forall|k:Name| #[trigger] out.1.deep_view().contains(k)==
         (required.deep_view().contains(k)&& !out.0.deep_view().contains(k)&& !running.deep_view().contains(k))),
}))]
fn refresh<T: Tables>(
    matrix: bool,
    received: Keys,
    waiting: Keys,
    affected: &Keys,
    fresh: Option<Keys>,
    required: &Keys,
    running: &Keys,
) -> (Keys, Keys) {
    let Some(list) = fresh else {
        return (received, waiting);
    };
    let accepted = select_keys::<T>(list, &received, Select::Siblings(matrix, affected));
    let queued = select_keys::<T>(T::empty(), required, Select::Waiting(&accepted, running));
    (accepted, queued)
}

#[cfg_attr(
    not(verus_keep_ghost),
    derive(serde::Deserialize, serde::Serialize, PartialEq, Eq, PartialOrd, Ord)
)]
#[cfg_attr(not(verus_keep_ghost), serde(untagged))]
enum Input {
    Unit(String),
    Lane(usize),
}

type Remaining<'a> = BTreeSet<&'a Input>;
struct Queue {
    waiting: Keys,
    lanes: Lanes,
    finished: Lanes,
}

#[cfg(verus_keep_ghost)]
verus! {
enum Address {
    Unit(Name),
    Lane(usize),
}
spec fn address(input:&Input)->Address{
    match input{
        Input::Unit(key)=>Address::Unit(key@),
        Input::Lane(id)=>Address::Lane(*id),
    }
}
struct Work {
    waiting:Set<Name>,
    lanes:Set<usize>,
    finished:Set<usize>,
    items:Set<Address>,
}

spec fn work(q:&Queue, items:Set<Address>)->Work {
    Work {waiting:q.waiting.deep_view(),lanes:q.lanes.deep_view(),finished:q.finished.deep_view(),items}
}

spec fn enqueue(xs:Seq<Input>,phase:Name,received:Set<Name>,running:Set<Name>,pending:&Option<Lanes>,q:Work)->Option<Work>
    decreases xs.len()
{
    if xs.len()==0 {Some(q)}
    else {
        let item=address(&xs[0]);
        match item {
            Address::Unit(k)=> if phase!="units"@ {None} else {
                let next=if received.contains(k)||running.contains(k) {q} else {
                    Work{waiting:q.waiting.insert(k),items:q.items.insert(item),..q}
                };
                enqueue(xs.drop_first(),phase,received,running,pending,next)
            },
            Address::Lane(id)=>if phase!="shards"@ {None} else {
                let next=if match pending {Some(set)=>set.deep_view().contains(id),None=>true} {
                    Work{lanes:q.lanes.insert(id),items:q.items.insert(item),..q}
                } else {
                    Work{finished:q.finished.insert(id),..q}
                };
                enqueue(xs.drop_first(),phase,received,running,pending,next)
            },
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    enqueue(inputs@,phase@,received.deep_view(),running.deep_view(),pending,work(&queue,Set::empty()))==
        match out {Some((q,items))=>Some(work(&q,T::content(&items))),None=>None},
))]
fn requeue<'a, T: Tables>(
    queue: Queue,
    phase: &str,
    inputs: &'a [Input],
    received: &Keys,
    running: &Keys,
    pending: &Option<Lanes>,
) -> Option<(Queue, Remaining<'a>)> {
    let mut q = queue;
    let mut items = T::items();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(inputs@.skip(0)==inputs@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
       invariant i<=inputs.len(),
           enqueue(inputs@.skip(i as int),phase@,received.deep_view(),running.deep_view(),pending,work(&q,T::content(&items)))==
           enqueue(inputs@,phase@,received.deep_view(),running.deep_view(),pending,work(&queue,Set::empty())),
       decreases inputs.len()-i,
    ))]
    while i < inputs.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(inputs@.skip(i as int)[0]==inputs@[i as int]);
            assert(inputs@.skip(i as int).drop_first()==inputs@.skip(i+1));
        }
        let input = &inputs[i];
        match input {
            Input::Unit(key) => {
                if phase != "units" {
                    return None;
                }
                if needs_unit(T::has(received, key), T::has(running, key)) {
                    T::add(&mut q.waiting, key);
                    T::record(&mut items, input);
                }
            }
            Input::Lane(id) => {
                if phase != "shards" {
                    return None;
                }
                if match pending {
                    Some(set) => T::has_lane(set, *id),
                    None => true,
                } {
                    T::insert_lane(&mut q.lanes, *id);
                    T::record(&mut items, input);
                } else {
                    T::insert_lane(&mut q.finished, *id);
                }
            }
        }
        i += 1;
    }
    Some((q, items))
}

type Attempts = BTreeMap<String, Vec<u64>>;
type Failed = (u64, u64, String, Vec<Input>, String);

struct History {
    attempts: Attempts,
    error: Option<String>,
}

#[cfg(verus_keep_ghost)]
verus! {
type Runs=Map<Name,Seq<u64>>;
struct Journal {
    attempts:Runs,
    error:Option<Name>,
}

spec fn journal(h:&History)->Journal {
    Journal {attempts:h.attempts.deep_view(),error:match &h.error {Some(s)=>Some(s@),None=>None}}
}

spec fn prior(m:Runs,k:Name)->Seq<u64> {
    if m.contains_key(k) {m[k]} else {Seq::empty()}
}

spec fn account<T:Tables>(child:&Failed,items:Set<Address>,entries:Seq<Address>,j:Journal)->Journal
    decreases entries.len()
{
    if entries.len()==0 {j}
    else {
        let key=T::label(entries[0]);
        let runs=prior(j.attempts,key).push(child.0);
        let error=if runs.len()>=3 && j.error.is_none() {
            Some(T::details(child,items,runs))
        } else {j.error};
        account::<T>(child,items,entries.drop_first(),Journal{attempts:j.attempts.insert(key,runs),error})
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    journal(&out.0)==account::<T>(child,T::content(items),T::order(T::content(items)),journal(&before)),
    out.1==T::content(items).len(),
))]
fn tally<T: Tables>(before: History, child: &Failed, items: &Remaining<'_>) -> (History, usize) {
    let entries = T::ordered(items);
    let mut h = before;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(T::order(T::content(items)).skip(0)==T::order(T::content(items)));}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=entries.len(),entries.len()==T::content(items).len(),
            entries.len()==T::order(T::content(items)).len(),
            forall |n:int| 0<=n<entries.len() ==> address(#[trigger] entries@[n])==T::order(T::content(items))[n],
            account::<T>(child,T::content(items),T::order(T::content(items)).skip(i as int),journal(&h))==
            account::<T>(child,T::content(items),T::order(T::content(items)),journal(&before)),
        decreases entries.len()-i,
    ))]
    while i < entries.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let xs=T::order(T::content(items));
            assert(xs.skip(i as int)[0]==xs[i as int]);
            assert(xs.skip(i as int).drop_first()==xs.skip(i+1));
        }
        let key = T::key(entries[i]);
        let count = T::append(&mut h.attempts, &key, child.0);
        if exhausted(count) && h.error.is_none() {
            h.error = Some(T::describe(child, items, &h.attempts, &key));
        }
        i += 1;
    }
    (h, i)
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Recovery {
    matrix: bool,
    required: Keys,
    received: Keys,
    running: Keys,
    waiting: Keys,
    lanes: Lanes,
    finished: Lanes,
    affected: Keys,
    fresh: Option<Keys>,
    pending: Option<Lanes>,
    attempts: Attempts,
    failed: Vec<Failed>,
}

struct Outcome {
    received: Keys,
    queue: Queue,
    history: History,
    counts: Vec<usize>,
}

#[cfg(verus_keep_ghost)]
verus! {
struct Answer {
    received:Set<Name>, queue:Work, log:Journal, counts:Seq<usize>,
}

spec fn result(r:&Outcome)->Answer {
    Answer{received:r.received.deep_view(),queue:work(&r.queue,Set::empty()),log:journal(&r.history),counts:r.counts@}
}

spec fn apply_failures<T:Tables>(xs:Seq<Failed>,seen:Set<u64>,running:Set<Name>,pending:&Option<Lanes>,
    a:Answer)->Result<Answer,Seq<char>>
    decreases xs.len()
{
    if xs.len()==0 {Ok(a)}
    else {
        let child=xs[0];
        if child.0==0 || child.1==0 || seen.contains(child.1) || child.3.len()==0 {
            Err("invalid failed compiler child"@)
        } else {
            match enqueue(child.3@,child.2@,a.received,running,pending,a.queue) {
                None=>Err("invalid failed compiler assignment"@),
                Some(q)=>apply_failures::<T>(xs.drop_first(),seen.insert(child.1),running,pending,Answer{
                    received:a.received,queue:Work{items:Set::empty(),..q},
                    log:account::<T>(&child,q.items,T::order(q.items),a.log),
                    counts:a.counts.push(q.items.len() as usize),
                }),
            }
        }
    }
}

spec fn expected<T:Tables>(r:&Recovery)->Result<Answer,Seq<char>> {
    let running=r.running.deep_view();
    if r.failed.len()==0 || !running.disjoint(r.waiting.deep_view())
        || !r.finished.deep_view().disjoint(r.lanes.deep_view()) {
        Err("invalid compiler recovery state"@)
    } else {
        let received=match &r.fresh {
            None=>r.received.deep_view(),
            Some(list)=>list.deep_view().union(r.received.deep_view().filter(|k:Name|r.matrix && !r.affected.deep_view().contains(k))),
        };
        let waiting=match &r.fresh {
            None=>r.waiting.deep_view(),
            Some(_)=>r.required.deep_view().filter(|k:Name|!received.contains(k) && !running.contains(k)),
        };
        apply_failures::<T>(r.failed@,Set::empty(),running,&r.pending,Answer {
            received, queue:Work{waiting,lanes:r.lanes.deep_view(),finished:r.finished.deep_view(),items:Set::empty()},
            log:Journal{attempts:r.attempts.deep_view(),error:None},counts:Seq::empty(),
        })
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    expected::<T>(&r)==match out {Ok(answer)=>Ok(result(&answer)),Err(msg)=>Err(msg@)},
    match out {Ok(answer)=>answer.counts.len()==r.failed.len(),Err(_)=>true},
))]
fn reconcile<T: Tables>(r: Recovery) -> Result<Outcome, &'static str> {
    if r.failed.is_empty()
        || !T::separated(&r.running, &r.waiting)
        || !T::apart(&r.finished, &r.lanes)
    {
        return Err("invalid compiler recovery state");
    }
    #[cfg(verus_keep_ghost)]
    let start: Ghost<Recovery> = verus_exec_expr!(Ghost(r));
    let (received, waiting) = refresh::<T>(
        r.matrix,
        r.received,
        r.waiting,
        &r.affected,
        r.fresh,
        &r.required,
        &r.running,
    );
    let mut answer = Outcome {
        received,
        queue: Queue {
            waiting,
            lanes: r.lanes,
            finished: r.finished,
        },
        history: History {
            attempts: r.attempts,
            error: None,
        },
        counts: Vec::new(),
    };
    let mut batches = T::batches();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(r.failed@.skip(0)==r.failed@);
        if let Some(list)=&start@.fresh {
            let got=list.deep_view().union(r.received.deep_view().filter(|k:Name|r.matrix && !r.affected.deep_view().contains(k)));
            assert(received.deep_view()==got);
            assert(waiting.deep_view() == r.required.deep_view().filter(|k:Name|!got.contains(k) && !r.running.deep_view().contains(k)));
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=r.failed.len(),answer.counts.len()==i,
            apply_failures::<T>(r.failed@.skip(i as int),batches.deep_view(),r.running.deep_view(),&r.pending,result(&answer))==expected::<T>(&r),
        decreases r.failed.len()-i,
    ))]
    while i < r.failed.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(r.failed@.skip(i as int)[0]==r.failed@[i as int]);
            assert(r.failed@.skip(i as int).drop_first()==r.failed@.skip(i+1));
        }
        let child = &r.failed[i];
        let (run, batch, phase, inputs, _) = child;
        if *run == 0 || *batch == 0 || !T::mark(&mut batches, *batch) || inputs.is_empty() {
            return Err("invalid failed compiler child");
        }
        let Some((queue, remaining)) = requeue::<T>(
            answer.queue,
            phase,
            inputs,
            &answer.received,
            &r.running,
            &r.pending,
        ) else {
            return Err("invalid failed compiler assignment");
        };
        let (history, count) = tally::<T>(answer.history, child, &remaining);
        answer.queue = queue;
        answer.history = history;
        answer.counts.push(count);
        i += 1;
    }
    Ok(answer)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use base64::{Engine, engine::general_purpose::STANDARD};
    use flate2::{Compression, write::GzEncoder};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        error::Error,
        ffi::OsString,
        fs::{self, File},
        io,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    impl Tables for Value {
        // verus-boundary 8700ed3d25c81eac601b41acdf1c3081e0f65aa511d8c25878b690b41c1eb6e4 Observe disjointness of standard ordered String sets.
        fn separated(left: &Keys, right: &Keys) -> bool {
            left.is_disjoint(right)
        }
        // verus-boundary 4b203d13f0df9333654afe732d332478f92c24b762bf66c89d6375543fb58e60 Observe disjointness of the standard lane sets.
        fn apart(left: &Lanes, right: &Lanes) -> bool {
            left.is_disjoint(right)
        }
        // verus-boundary 743f1446139b015957d5a4a0594cdb89cb9169152766156f8379abe28f397af8 Use the empty standard set of batch IDs.
        fn batches() -> BTreeSet<u64> {
            BTreeSet::new()
        }
        // verus-boundary 21c5c5244ec68e749675caee4fa15ba907d1add1ae5750ce7fabb38c66014791 Insert a batch ID and observe standard set novelty.
        fn mark(ids: &mut BTreeSet<u64>, batch: u64) -> bool {
            ids.insert(batch)
        }
        // verus-boundary 3a32aedadf79e04fcd814cf5c4ada472f55104868f01507a497444664a2a9f68 Observe the derived order of distinct inputs and the standard set cardinality.
        fn ordered<'a>(items: &Remaining<'a>) -> Vec<&'a Input> {
            items.iter().copied().collect()
        }
        // verus-boundary a863602b4229aec1d3af6b738354a6c0e3f5777336a6a0646d2b1bcacd99812e Format the original unit or decimal shard attempt key.
        fn key(item: &Input) -> String {
            match item {
                Input::Unit(key) => format!("units/{key}"),
                Input::Lane(lane) => format!("shards/{lane}"),
            }
        }
        // verus-boundary 2827cc52c5d79ce1c032afbb121c0cbf6b859182f6fb22c1e7d8f9d267a2eff9 Use the standard map entry API to append one run and observe the resulting vector length.
        fn append(log: &mut Attempts, key: &String, run: u64) -> usize {
            let attempts = log.entry(key.clone()).or_default();
            attempts.push(run);
            attempts.len()
        }
        // verus-boundary 445ebd93f0ee3296376b7e0a5d9909d89f5d214ad11777b4201759985a0a9558 Serialize the sorted set of remaining inputs and format the original diagnostic for the specified attempt history.
        fn describe(child: &Failed, items: &Remaining, log: &Attempts, key: &String) -> String {
            let (_, batch, phase, _, conclusion) = child;
            let attempts = &log[key];
            format!(
                "compiler {phase} batch {batch} ended {conclusion}; child runs {attempts:?}; remaining inputs {}",
                json!(items)
            )
        }
        // verus-boundary a3adf6e861737814b7189734604641abe1642bdb74826676b35154b06adfeae6 Read a lane number from the standard ordered set.
        fn has_lane(keys: &Lanes, id: usize) -> bool {
            keys.contains(&id)
        }
        // verus-boundary 783db48788adcbf8788a552ae8fe22ef71f8fb0ad5f352345defa221dcb10bf1 Insert one physical lane into the standard set.
        fn insert_lane(keys: &mut Lanes, id: usize) -> () {
            keys.insert(id);
        }
        // verus-boundary 4b553bcf6e995aca3bfeb35ffe2cb77750ebd5252f562f314e54d54e1f759d81 Create an empty set of borrowed input references.
        fn items<'a>() -> Remaining<'a> {
            BTreeSet::new()
        }
        // verus-boundary 8609de846d8fa46be3ce099fde989153c495dccf4af4bd1adc6579e5e76a3ef6 Insert by derived order of unit names and lane IDs into the standard set.
        fn record<'a>(items: &mut Remaining<'a>, input: &'a Input) -> () {
            items.insert(input);
        }
        // verus-boundary 5f5b92a2c20efc0f837a72a15d72ad5b6b97c111af8902ff05435f4fa3fbac11 Observe the keys yielded by the standard BTreeSet iterator.
        fn iter(keys: &Keys) -> std::collections::btree_set::Iter<'_, String> {
            keys.iter()
        }
        // verus-boundary 46cc51b2bbdb703e7a711f0d5b6be4572cfd92596c670ccc479adbb65d900604 Read membership of a String by value in the standard BTreeSet.
        fn has(keys: &Keys, key: &String) -> bool {
            keys.contains(key)
        }
        // verus-boundary 711ffd8945c8caf67e216aa10f30010a6ebc1947d5a5e999999eb62d8f25d0b7 Copy one key into the standard set, preserving its other members.
        fn add(keys: &mut Keys, key: &String) {
            keys.insert(key.clone());
        }
        // verus-boundary 83b7c7253c94bf3a61858bd88eb0536a5715f5779ed7964cb9ef4c6b375863ed Construct the standard empty BTreeSet.
        fn empty() -> Keys {
            Keys::new()
        }
    }

    // verus-boundary 27761cc20e0e2d5165fbcbcc7cf08b74c1cd2d183bb397df1290d0bb3f9b4ffa Read the serde fields and compare the wire tag with the selected workspace address before verified release admission.
    fn check(data: Value) -> Result<Value> {
        let source = data["source"].as_str().ok_or("missing compiler source")?;
        if !release(
            data["kind"] == "compiler",
            data["version"] == crate::publication_policy::configured_compiler_version(source)?,
            source.as_bytes(),
        ) {
            return Err("invalid pinned compiler release".into());
        }
        Ok(json!(source))
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Wave {
        matrix: bool,
        active: usize,
        maximum: Option<usize>,
        unit_size: usize,
        shard_size: usize,
        sent: usize,
        serial: usize,
        graph: Value,
    }

    // verus-boundary 42ebcc2070a4ea577ecea3e06415ee0c4a992a156e75ea864e6a71b017f68ada Decode graph values and serialize the response. The verified plan_wave controls admission, group selection via compiler_ready dispatch, and progress.
    fn plan(w: Wave) -> Result<Value> {
        let mut graph = w.graph;
        let (groups, counts) = match plan_wave(
            graph.is_object(),
            w.matrix,
            w.sent,
            w.serial,
            w.active,
            w.maximum.unwrap_or(usize::MAX),
            w.unit_size,
            w.shard_size,
            |window| {
                graph["mode"] = json!("dispatch");
                graph["unit_size"] = json!(window.unit_size);
                graph["shard_size"] = json!(window.shard_size);
                graph["slots"] = json!(window.slots);
                graph["limit"] = json!(window.limit);
                crate::compiler_ready::runtime::dispatch(graph)
            },
        ) {
            Ok(result) => result,
            Err(WaveError::Invalid) => return Err("invalid dispatch wave".into()),
            Err(WaveError::Ready(error)) => return Err(error),
            Err(WaveError::Progress(message)) => return Err(message.into()),
        };
        Ok(
            json!({"groups":groups,"serial":counts.serial,"sent":counts.sent,
            "wait":counts.wait,"again":counts.again}),
        )
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Dispatch {
        parent_run: String,
        parent_attempt: String,
        source: String,
        batch: u64,
        phase: String,
        assignment: Vec<Value>,
        #[serde(default)]
        dispatch_limit: Option<usize>,
        #[serde(default)]
        inline_limit: Option<usize>,
    }

    // verus-boundary 20fb8b51beb45ce5ef4ee29619db0b8479666919d1313a4d266eefb23754988a Obtain the input count and compact byte length from serde_json. The verified wire_size accounts for separators and both limits.
    fn envelope_fits(payload: &Value, limit: usize) -> Result<bool> {
        // The HTTP client uses json.dumps defaults. Both objects have ASCII scalar
        // fields, so add one space for each colon and comma outside the strings.
        let n = payload["inputs"]
            .as_object()
            .ok_or("missing dispatch inputs")?
            .len();
        Ok(wire_size(serde_json::to_vec(payload)?.len(), n, limit))
    }

    struct Wire {
        file: File,
        payload: Value,
        packed: Vec<u8>,
        digest: Option<String>,
    }

    impl WireIo for Wire {
        type Error = Box<dyn Error>;
        // verus-boundary b5054f2fa506145ad4db01815eb26e56fb35d32687957ce8e81df73c56135c6b Read the source file into the protocol gzip encoder and expose the compressed length.
        fn pack(&mut self, matrix: bool) -> Result<usize> {
            let mut gzip = GzEncoder::new(
                Vec::new(),
                if matrix {
                    Compression::fast()
                } else {
                    Compression::default()
                },
            );
            io::copy(&mut self.file, &mut gzip)?;
            self.packed = gzip.finish()?;
            Ok(self.packed.len())
        }

        // verus-boundary 9880d5551dfa8a17a82f1a506c2ee004596c42ec74765c73541c29016e98b668 Base64-encode the gzip bytes into the selected JSON field, then measure the envelope.
        fn inline(&mut self, matrix: bool, limit: usize) -> Result<bool> {
            let key = if matrix { "bundle" } else { "receipts" };
            self.payload["inputs"][key] = json!(STANDARD.encode(&self.packed));
            envelope_fits(&self.payload, limit)
        }

        // verus-boundary 16ac47d03ede7d9c84a9f5afd928f2c21ab0a776c6e622a293030bab1eaf92ca Seek the same open file back to byte zero before hashing the original bytes.
        fn rewind(&mut self) -> Result<()> {
            io::Seek::rewind(&mut self.file)?;
            Ok(())
        }

        // verus-boundary 94133a3ca88835291482a65c4e925e62a3e7c48d2378b95118cd1eb4bb30d75c Hash the original file using SHA-256 and serialize its reference instead of the inline field. Reuse the wire size check.
        fn address(&mut self, matrix: bool, limit: usize) -> Result<bool> {
            let mut sha = Sha256::new();
            io::copy(&mut self.file, &mut sha)?;
            let digest = format!("{:x}", sha.finalize());
            if matrix {
                self.payload["inputs"]["bundle"] = json!(format!("sha256:{digest}"));
            } else {
                self.payload["inputs"]
                    .as_object_mut()
                    .ok_or("missing dispatch inputs")?
                    .remove("receipts");
                self.payload["inputs"]["receipt_digest"] = json!(digest);
            }
            self.digest = Some(digest);
            envelope_fits(&self.payload, limit)
        }
    }

    // verus-boundary 341527fc146f3e23d5b2dcee4baa9be41ff5237dc65439670899d597319882e9 Read JSON identifiers through the ordered dispatch_identity check, forward assignments to compiler_matrix, open the file and serialize the verified route_wire outcome.
    fn encode(request: Dispatch, path: &OsString) -> Result<Value> {
        let Dispatch {
            parent_run,
            parent_attempt,
            source,
            batch,
            phase,
            assignment,
            dispatch_limit,
            inline_limit,
        } = request;
        let matrix = phase == "matrix";
        if !dispatch_identity(
            crate::publication_policy::lowercase_hex(source.as_bytes(), 40),
            || parent_run.parse::<u64>(),
            || parent_attempt.parse::<u64>(),
        )? {
            return Err("invalid compiler dispatch identity".into());
        }
        crate::compiler_matrix::runtime::validate_dispatch(batch, &phase, &assignment)?;
        let assignment = serde_json::to_string(&assignment)?;
        if !assignment.is_ascii() {
            return Err("invalid dispatch encoding".into());
        }
        let payload = json!({"ref":crate::publication_policy::BRANCH,"return_run_details":true,
            "inputs":{"parent_run":parent_run,"parent_attempt":parent_attempt,"source":source,
            "batch":batch.to_string(),"phase":phase,"assignment":assignment}});
        let limit = dispatch_limit.unwrap_or(65_535);
        let file = File::open(path)?;
        let bytes = file.metadata()?.len();
        let mut wire = Wire {
            file,
            payload,
            packed: Vec::new(),
            digest: None,
        };
        match route_wire(
            &mut wire,
            matrix,
            bytes,
            inline_limit.unwrap_or(usize::MAX),
            limit,
        ) {
            Ok(()) => Ok(json!({"payload":wire.payload,"digest":wire.digest})),
            Err(WireError::Io(e)) => Err(e),
            Err(WireError::TooLarge(true)) => {
                Err("compiler matrix exceeds the workflow dispatch limit".into())
            }
            Err(WireError::TooLarge(false)) => {
                Err("compiler assignment exceeds the workflow dispatch limit".into())
            }
        }
    }

    // verus-boundary 52c2f5684d13a83e0d528371526ef65b942319fca3068592970fbab4779850b8 Pass the decoded request to reconcile and serialize its exact outcome to the original JSON fields.
    fn recover(r: Recovery) -> Result<Value> {
        let x = super::reconcile::<Value>(r)?;
        Ok(
            json!({"received":x.received,"waiting":x.queue.waiting,"lanes":x.queue.lanes,
           "finished":x.queue.finished,"attempts":x.history.attempts,"counts":x.counts,"error":x.history.error}),
        )
    }

    // verus-boundary f2a15180f6adb7c13a1f69ca41b8935cd5ba2b47015e90a6016cf2a2d519a532 Read the request at the arity checked by the binary, decode serde input, and forward the operation selected by the exact command mapping.
    fn execute(args: &[OsString]) -> Result<Value> {
        let input = fs::read(&args[1])?;
        match args[0].to_str().and_then(operation) {
            Some(Operation::Check) => check(serde_json::from_slice(&input)?),
            Some(Operation::Plan) => plan(serde_json::from_slice(&input)?),
            Some(Operation::Encode) => encode(serde_json::from_slice(&input)?, &args[2]),
            Some(Operation::Recover) => recover(serde_json::from_slice(&input)?),
            None => Err("unknown compiler dispatch operation".into()),
        }
    }

    // verus-boundary dfdd9d49ce07b8dc018b4ce80fec376fabbca65b3ca4ac6bc13e7e332ed46a8b Print to the stream corresponding to the verified emit branch and return the platform ExitCode.
    pub fn run(args: &[OsString]) -> ExitCode {
        emit(
            execute(args),
            |value| {
                println!("{value}");
                ExitCode::SUCCESS
            },
            |error| {
                eprintln!("{error}");
                ExitCode::FAILURE
            },
        )
    }
    #[cfg(test)]
    mod tests {
        use super::*;

        fn failed_wave() -> Value {
            json!({
                "matrix":true, "required":["old","fresh","busy","sibling","missing"],
                "received":["old","sibling"], "running":["busy"], "waiting":["obsolete"],
                "lanes":[7], "finished":[8], "affected":["old","fresh"], "fresh":["fresh"],
                "pending":[4,5], "attempts":{"units/old":[5,6],"shards/4":[3,4]},
                "failed":[
                    [9, 12,"units",["sibling","fresh","busy","old","old"],"failure"],
                    [20,13,"shards",[5,4,3,4],"cancelled"],
                    [20,14,"units",["busy","fresh"],"failure"]
                ]
            })
        }

        fn reconcile(data: Value) -> Result<Value> {
            recover(serde_json::from_value(data)?)
        }

        #[test]
        fn refresh_only_invalidates_affected_matrix_receipts_and_counts_distinct_inputs() {
            let mut req = failed_wave();
            assert_eq!(
                reconcile(req.clone()).unwrap(),
                json!({
                    "received":["fresh","sibling"],"waiting":["missing","old"],
                    "finished":[3,8],"lanes":[4,5,7],"counts":[1,2,0],
                    "attempts":{"units/old":[5,6,9],"shards/4":[3,4,20],"shards/5":[20]},
                    "error":r#"compiler units batch 12 ended failure; child runs [5, 6, 9]; remaining inputs ["old"]"#
                })
            );
            req["matrix"] = json!(false);
            let serial = reconcile(req).unwrap();
            assert_eq!(serial["received"], json!(["fresh"]));
            assert_eq!(serial["waiting"], json!(["missing", "old", "sibling"]));
            assert_eq!(serial["counts"], json!([2, 2, 0]));
            assert_eq!(serial["attempts"]["units/sibling"], json!([9]));
        }

        #[test]
        fn absent_listing_preserves_prior_state_and_retry_history_is_per_input() {
            let mut req = failed_wave();
            req["fresh"] = Value::Null;
            req["pending"] = Value::Null;
            let absent = reconcile(req.clone()).unwrap();
            assert_eq!(absent["received"], json!(["old", "sibling"]));
            assert_eq!(absent["waiting"], json!(["fresh", "obsolete"]));
            assert_eq!(absent["lanes"], json!([3, 4, 5, 7]));
            assert_eq!(absent["finished"], json!([8]));
            assert_eq!(absent["counts"], json!([1, 3, 1]));
            assert_eq!(absent["attempts"]["units/fresh"], json!([9, 20]));
            assert_eq!(
                absent["error"],
                "compiler shards batch 13 ended cancelled; child runs [3, 4, 20]; remaining inputs [3,4,5]"
            );
            req["attempts"] = json!({});
            req["pending"] = json!([]);
            let complete = reconcile(req).unwrap();
            assert_eq!(complete["error"], Value::Null);
            assert_eq!(complete["counts"], json!([1, 0, 1]));
            assert_eq!(complete["lanes"], json!([7]));
            assert_eq!(complete["finished"], json!([3, 4, 5, 8]));
        }

        #[test]
        fn invalid_state_precedes_failed_child_then_assignment_checks() {
            for (key, value) in [
                ("failed", json!([])),
                ("waiting", json!(["busy"])),
                ("finished", json!([7])),
            ] {
                let mut req = failed_wave();
                req[key] = value;
                assert_eq!(
                    reconcile(req).unwrap_err().to_string(),
                    "invalid compiler recovery state"
                );
            }
            for (field, value) in [(0, json!(0)), (1, json!(0)), (1, json!(12)), (3, json!([]))] {
                let mut req = failed_wave();
                req["failed"][1][field] = value;
                assert_eq!(
                    reconcile(req).unwrap_err().to_string(),
                    "invalid failed compiler child"
                );
            }
            for (field, value) in [
                (2, json!("other")),
                (2, json!("shards")),
                (3, json!(["x", 1])),
            ] {
                let mut req = failed_wave();
                req["failed"][0][field] = value;
                assert_eq!(
                    reconcile(req).unwrap_err().to_string(),
                    "invalid failed compiler assignment"
                );
            }
        }

        #[test]
        fn pin_requires_the_exact_kind_and_source_version() {
            for (source, kind, version, ok) in [
                ("abc123ef".repeat(5), "compiler", true, true),
                ("abc123ef".repeat(5), "report", true, false),
                ("a".repeat(40), "compiler", false, false),
                ("f".repeat(39), "compiler", true, false),
                ("a".repeat(41), "compiler", true, false),
                ("A".repeat(40), "compiler", true, false),
                ("g".repeat(40), "compiler", true, false),
            ] {
                let tag = if version {
                    format!("lean-modules-{source}")
                } else {
                    source.clone()
                };
                let value = check(json!({"source":source,"kind":kind,"version":tag}));
                if ok {
                    assert_eq!(value.unwrap(), source);
                } else {
                    assert_eq!(
                        value.unwrap_err().to_string(),
                        "invalid pinned compiler release"
                    );
                }
            }
            assert_eq!(
                check(json!({})).unwrap_err().to_string(),
                "missing compiler source"
            );
        }

        #[test]
        fn identity_fails_in_wire_order() {
            assert_eq!(
                dispatch_identity::<(), _, _>(false, || panic!(), || panic!()),
                Ok(false)
            );
            assert_eq!(
                dispatch_identity::<(), _, _>(true, || Ok(0), || panic!()),
                Ok(false)
            );
            assert_eq!(
                dispatch_identity(true, || Err("run"), || panic!()),
                Err("run")
            );
            assert_eq!(
                dispatch_identity(true, || Ok(1), || Err("attempt")),
                Err("attempt")
            );
            assert_eq!(
                dispatch_identity::<(), _, _>(true, || Ok(1), || Ok(0)),
                Ok(false)
            );
            assert_eq!(
                dispatch_identity::<(), _, _>(true, || Ok(u64::MAX), || Ok(1)),
                Ok(true)
            );
        }

        #[derive(Default)]
        struct Probe {
            log: String,
            packed: usize,
            fits: bool,
            fail: char,
            matrix: bool,
        }

        impl Probe {
            fn observe(&mut self, event: char) -> std::result::Result<(), char> {
                self.log.push(event);
                if self.fail == event {
                    Err(event)
                } else {
                    Ok(())
                }
            }
        }

        impl WireIo for Probe {
            type Error = char;
            fn pack(&mut self, matrix: bool) -> std::result::Result<usize, char> {
                assert_eq!(matrix, self.matrix);
                self.observe('p')?;
                Ok(self.packed)
            }
            fn inline(&mut self, matrix: bool, limit: usize) -> std::result::Result<bool, char> {
                assert_eq!((matrix, limit), (self.matrix, 802));
                self.observe('i')?;
                Ok(self.fits)
            }
            fn rewind(&mut self) -> std::result::Result<(), char> {
                self.observe('r')
            }
            fn address(&mut self, matrix: bool, limit: usize) -> std::result::Result<bool, char> {
                assert_eq!((matrix, limit), (self.matrix, 802));
                self.observe('a')?;
                Ok(self.fits)
            }
        }

        #[test]
        fn inline_rewind_and_addressed_retry_respect_both_limits() {
            for matrix in [true, false] {
                for (bytes, inline, packed, fits, events) in [
                    (67108864, usize::MAX, 65535, true, "pi"),
                    (67108865, usize::MAX, 0, true, "a"),
                    (101, 100, 0, true, "a"),
                    (100, 100, 65536, true, "pra"),
                    (100, 100, 65535, false, "pira"),
                ] {
                    let mut io = Probe {
                        matrix,
                        packed,
                        fits,
                        ..Probe::default()
                    };
                    let result = route_wire(&mut io, matrix, bytes, inline, 802);
                    assert_eq!(io.log, events);
                    assert_eq!(
                        result,
                        if fits {
                            Ok(())
                        } else {
                            Err(WireError::TooLarge(matrix))
                        }
                    );
                }
            }
        }

        #[test]
        fn first_compression_rewind_or_wire_error_stops_the_attempt() {
            for (fail, log) in [('p', "p"), ('i', "pi"), ('r', "pir"), ('a', "pira")] {
                let mut io = Probe {
                    fail,
                    ..Probe::default()
                };
                assert_eq!(
                    route_wire(&mut io, false, 2, 2, 802),
                    Err(WireError::Io(fail))
                );
                assert_eq!(io.log, log);
            }
        }

        #[test]
        fn rejected_inline_is_replaced_by_the_uncompressed_file_digest() {
            let file = std::env::temp_dir().join(format!("wire-{}", uuid::Uuid::new_v4()));
            let bytes: Vec<_> = (0u64..64)
                .flat_map(|x| Sha256::digest(x.to_le_bytes()))
                .collect();
            let digest = format!("{:x}", Sha256::digest(&bytes));
            fs::write(&file, &bytes).unwrap();
            for matrix in [false, true] {
                let req = Dispatch {
                    parent_run: "1".into(),
                    parent_attempt: "2".into(),
                    source: "a".repeat(40),
                    batch: 5,
                    phase: if matrix { "matrix" } else { "units" }.into(),
                    assignment: if matrix {
                        vec![json!({"batch":5,"phase":"units"})]
                    } else {
                        vec![json!("a".repeat(64))]
                    },
                    dispatch_limit: Some(600),
                    inline_limit: None,
                };
                let r = encode(req, &file.clone().into_os_string()).unwrap();
                assert_eq!(r["digest"], digest);
                let input = &r["payload"]["inputs"];
                assert!(input.get("receipts").is_none());
                if matrix {
                    assert_eq!(input["bundle"], format!("sha256:{digest}"));
                    assert!(input.get("receipt_digest").is_none());
                } else {
                    assert_eq!(input["receipt_digest"], digest);
                    assert!(input.get("bundle").is_none());
                }
            }
            fs::remove_file(&file).unwrap();
        }

        #[test]
        fn routes_only_exact_commands_and_emits_one_channel() {
            for (name, kind) in [
                ("check-compiler-release", Operation::Check),
                ("plan-compiler-dispatch", Operation::Plan),
                ("encode-compiler-dispatch", Operation::Encode),
                ("recover-compiler-dispatch", Operation::Recover),
            ] {
                assert_eq!(operation(name), Some(kind));
                assert_eq!(operation(&format!("{name} ")), None);
                assert_eq!(operation(&name[1..]), None);
            }
            assert_eq!(emit(Ok::<u8, u8>(4), |v| v, |_| panic!()), 4);
            assert_eq!(emit(Err::<u8, u8>(9), |_| panic!(), |e| e), 9);
        }

        #[test]
        fn missing_request_precedes_malformed_data_and_unknown_command() {
            let path = std::env::temp_dir().join(format!("dispatch-{}", uuid::Uuid::new_v4()));
            let mut args = [OsString::from("other"), path.clone().into_os_string()];
            let err = execute(&args).unwrap_err();
            assert_eq!(
                err.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::NotFound
            );
            fs::write(&path, b"broken").unwrap();
            let unknown = execute(&args).unwrap_err();
            assert_eq!(unknown.to_string(), "unknown compiler dispatch operation");
            args[0] = "plan-compiler-dispatch".into();
            let bad = execute(&args).unwrap_err();
            assert!(bad.downcast_ref::<serde_json::Error>().is_some());
            fs::remove_file(path).unwrap();
        }

        #[test]
        fn matrix_capacity_and_reentry() {
            let wave = |active| {
                plan_wave(
                    true,
                    true,
                    30,
                    31,
                    active,
                    300,
                    usize::MAX,
                    usize::MAX,
                    |window| {
                        assert_eq!(
                            window,
                            Limits {
                                unit_size: 940,
                                shard_size: 4000,
                                slots: 300 - active,
                                limit: 256
                            }
                        );
                        Ok::<_, ()>((0..256).collect())
                    },
                )
                .unwrap()
            };
            let (rows, c) = wave(43);
            assert_eq!(rows, (0..256).collect::<Vec<_>>());
            assert_eq!(
                c,
                Counters {
                    serial: 287,
                    sent: 286,
                    wait: true,
                    again: true
                }
            );
            assert!(!wave(44).1.again);
        }

        #[test]
        fn serial_budget_and_invalid_inputs_precede_ready() {
            for (sent, wait, again) in [(18, true, true), (19, false, false)] {
                let (_, c) = plan_wave(true, false, sent, 35, 1, 3, 8, 4, |window| {
                    assert_eq!(
                        window,
                        Limits {
                            unit_size: 8,
                            shard_size: 4,
                            slots: 2,
                            limit: 1
                        }
                    );
                    Ok::<_, ()>(vec![0])
                })
                .unwrap();
                assert_eq!(
                    c,
                    Counters {
                        serial: 36,
                        sent: sent + 1,
                        wait,
                        again
                    }
                );
            }
            for (graph, matrix, sent, serial) in [
                (true, false, 20, 20),
                (true, true, 9, 8),
                (false, true, 0, 0),
            ] {
                assert_eq!(
                    plan_wave(
                        graph,
                        matrix,
                        sent,
                        serial,
                        0,
                        1,
                        8,
                        4,
                        |_| -> std::result::Result<Vec<()>, ()> { panic!("unexpected graph call") }
                    ),
                    Err(WaveError::Invalid)
                );
            }
        }

        #[test]
        fn zero_slots_empty_graph_and_overflow_are_distinct() {
            let wave = |active, maximum| {
                plan_wave(
                    true,
                    true,
                    0,
                    0,
                    active,
                    maximum,
                    8,
                    4,
                    |_| -> std::result::Result<Vec<u8>, ()> { panic!("no free slots") },
                )
            };
            assert_eq!(
                wave(2, 1).unwrap(),
                (
                    vec![],
                    Counters {
                        serial: 0,
                        sent: 0,
                        wait: true,
                        again: false
                    }
                )
            );
            assert_eq!(
                wave(0, 0),
                Err(WaveError::Progress(
                    "compiler dependencies do not admit a ready batch"
                ))
            );
            assert_eq!(
                plan_wave(true, true, 0, 0, 0, 1, 8, 4, |_| Err::<Vec<u8>, _>(
                    "bad graph"
                )),
                Err(WaveError::Ready("bad graph"))
            );
            assert_eq!(
                plan_wave(true, true, usize::MAX, usize::MAX, 0, 1, 8, 4, |_| Ok::<
                    _,
                    (),
                >(
                    vec![
                    1
                ]
                )),
                Err(WaveError::Progress("batch id overflow"))
            );
        }

        #[test]
        fn envelope_exact_boundary_accounts_for_separators() {
            let payload = json!({"ref":"main","return_run_details":true,"inputs":{"phase":"matrix","bundle":"a,b:c"}});
            let on_wire = r#"{"ref": "main", "return_run_details": true, "inputs": {"phase": "matrix", "bundle": "a,b:c"}}"#;
            assert!(envelope_fits(&payload, on_wire.len()).unwrap());
            assert!(!envelope_fits(&payload, on_wire.len() - 1).unwrap());
            assert!(envelope_fits(&json!({"inputs":[]}), usize::MAX).is_err());
            assert!(wire_size(65517, 7, usize::MAX));
            assert!(!wire_size(65518, 7, usize::MAX));
            assert!(!wire_size(0, usize::MAX, usize::MAX));
        }
    }
}
