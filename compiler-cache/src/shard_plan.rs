//! Pure shard planning shared by report and compiler publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(split => ensures
    split == (count > 1 && size > capacity)
))]
pub(crate) fn split_required(count: usize, size: u64, capacity: u64) -> bool {
    count > 1 && size > capacity
}

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    limit <= capacity,
    total > 0 ==> limit < total,
    total > capacity ==> limit == capacity,
    total > 0 && total <= capacity ==> limit == total - 1
))]
fn measured_limit(capacity: u64, total: u64) -> u64 {
    if total == 0 {
        0
    } else if total <= capacity {
        total - 1
    } else {
        capacity
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (child > 0 && child < parent)
))]
fn smaller_group(child: usize, parent: usize) -> bool {
    child > 0 && child < parent
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (length <= 512 && !duplicate && !empty)
))]
fn valid_group(length: usize, duplicate: bool, empty: bool) -> bool {
    length <= 512 && !duplicate && !empty
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (compiler && version && source@ == checkout@ && mathlib@ == revision@)
))]
fn same_compiler(
    compiler: bool,
    version: bool,
    source: &[u8],
    checkout: &[u8],
    mathlib: &[u8],
    revision: &[u8],
) -> bool {
    use crate::publication_policy::equal_bytes;
    compiler && version && equal_bytes(source, checkout) && equal_bytes(mathlib, revision)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (input@.len() > 0 && input@ == published@ && group@ == owner@)
))]
fn report_member(input: &[u8], published: &[u8], group: &[u8], owner: &[u8]) -> bool {
    use crate::publication_policy::equal_bytes;
    !input.is_empty() && equal_bytes(input, published) && equal_bytes(group, owner)
}

#[cfg_attr(verus_keep_ghost, verus_spec(best => requires loads@.len() > 0,
    ensures best < loads@.len(),
        forall|i: int| 0 <= i < loads@.len() ==> loads@[best as int] <= #[trigger] loads@[i],
        forall|i: int| 0 <= i < best ==> loads@[best as int] < #[trigger] loads@[i]
))]
fn lightest(loads: &[u64]) -> usize {
    let mut best = 0;
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant best < i, i <= loads@.len(),
            forall|j:int| 0 <= j < i ==> loads@[best as int] <= #[trigger] loads@[j],
            forall|j:int| 0 <= j < best ==> loads@[best as int] < #[trigger] loads@[j],
        decreases loads@.len() - i
    ))]
    while i < loads.len() {
        if loads[i] < loads[best] {
            best = i;
        }
        i += 1;
    }
    best
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg(verus_keep_ghost)]
verus! {
spec fn module_char(b:u8)->bool{
    48<=b<=57 || 65<=b<=90 || 97<=b<=122 || b==95 || b==45
}
spec fn good_position(s:Seq<u8>,i:int)->bool{
    module_char(s[i]) || (s[i]==46 && i>0 && i+1<s.len() && s[i-1]!=46)
}
pub(crate) closed spec fn module_name(s:Seq<u8>)->bool{
    s.len()>0 && forall|i:int|0<=i<s.len() ==> #[trigger] good_position(s,i)
}
}

// The planner and the assigned worker accept the same nonempty, dot-separated
// ASCII segments. Digits, hyphens and underscores may also start a segment.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==module_name(name.spec_bytes())))]
pub(crate) fn valid_name(name: &str) -> bool {
    let bytes = name.as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(),bytes@==name.spec_bytes(),
            forall|k:int|0<=k<i ==> #[trigger] good_position(bytes@,k),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        let ok = if b == b'.' {
            i > 0 && i + 1 < bytes.len() && bytes[i - 1] != b'.'
        } else {
            (b'0' <= b && b <= b'9')
                || (b'A' <= b && b <= b'Z')
                || (b'a' <= b && b <= b'z')
                || b == b'_'
                || b == b'-'
        };
        if !ok {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!good_position(bytes@,i as int));
                assert(!module_name(bytes@)) by {
                    if module_name(bytes@) { assert(good_position(bytes@,i as int)); }
                }
            }
            return false;
        }
        i += 1;
    }
    !bytes.is_empty()
}

#[cfg(test)]
#[test]
fn planned_and_assigned_names_keep_nonempty_ascii_segments() {
    for name in ["A", "A_b.Z-1", "2.0._.-", "3Foo.Bar", "A.-abc._1"] {
        assert!(valid_name(name), "{name}");
    }
    for name in [
        "", ".", ".A", "A.", "A..B", "A.B..C", "A B", "A/B", "A:B", "A\\B", "A\0B", "a.β", "A'",
        "B+2",
    ] {
        assert!(!valid_name(name), "{name:?}");
    }
    for byte in 0..=127u8 {
        let ch = char::from(byte);
        let name = format!("A{ch}B");
        assert_eq!(
            valid_name(&name),
            byte.is_ascii_alphanumeric() || matches!(ch, '-' | '_' | '.'),
            "{byte}"
        );
    }
}

use std::collections::BTreeMap;

type Sizes = BTreeMap<String, u64>;
type Check<T> = Result<T, &'static str>;
type Assignments = Vec<Vec<String>>;

#[cfg(verus_keep_ghost)]
verus! {
type Name = Seq<char>;
type Job = (u64,Name);
type Schedule = Seq<Seq<Name>>;

spec fn alphabetic(a:Name,b:Name)->bool {
    (a.len()<=b.len() && a==b.take(a.len() as int)) ||
    exists|k:int| 0<=k<a.len() && k<b.len() && #[trigger] a.take(k)==b.take(k) && (a[k] as int)<(b[k] as int)
}
spec fn precedes(a:Job,b:Job)->bool {
    a.0>b.0 || (a.0==b.0 && alphabetic(a.1,b.1))
}

trait Planner {
    type Work;
    type Queue;
    spec fn items(input:&Self::Work)->Seq<Job>;
    spec fn sorted(work:Seq<Job>)->Seq<Job>;
    spec fn rest(q:&Self::Queue)->Seq<Job>;
    fn sort(input:Self::Work)->(q:Self::Queue)
        ensures Self::rest(&q)==Self::sorted(Self::items(&input)),
            Self::rest(&q).len()==Self::items(&input).len()<=usize::MAX,
            Self::rest(&q).to_multiset()==Self::items(&input).to_multiset(),
            forall|i:int|0<i<Self::rest(&q).len() ==>
                precedes(Self::rest(&q)[i-1],#[trigger] Self::rest(&q)[i]);
    fn next(q:&mut Self::Queue)->(r:Option<(u64,String)>)
        ensures match r {
            None=>Self::rest(old(q)).len()==0,
            Some((n,k))=>Self::rest(old(q)).len()>0 && Self::rest(old(q))[0]==(n,k@)
                && Self::rest(final(q))==Self::rest(old(q)).drop_first(),
        };
    fn size(q:&Self::Queue)->(r:usize) ensures r==Self::rest(q).len();
    fn lookup(sizes:&Sizes,name:&String)->(r:Option<u64>)
        ensures r==if sizes.deep_view().contains_key(name@) {Some(sizes.deep_view()[name@])} else {None};
}

spec fn total_size(sizes:Map<Name,u64>,names:Seq<Name>,total:u64)->Check<u64>
    decreases names.len()
{
    if names.len()==0 {Ok(total)}
    else if !sizes.contains_key(names[0]) {Err("unknown module")}
    else if total+sizes[names[0]]>u64::MAX {Err("shard size overflow")}
    else {total_size(sizes,names.drop_first(),(total+sizes[names[0]]) as u64)}
}

spec fn first_minimum(loads:Seq<u64>,i:int)->bool {
    &&& 0<=i<loads.len()
    &&& forall|j:int|0<=j<loads.len() ==> loads[i] <= #[trigger] loads[j]
    &&& forall|j:int|0<=j<i ==> loads[i] < #[trigger] loads[j]
}
spec fn pick(loads:Seq<u64>)->int {
    choose|i:int|first_minimum(loads,i)
}
proof fn unique_minimum(loads:Seq<u64>,i:int)
    requires first_minimum(loads,i)
    ensures pick(loads)==i
{
    assert(exists|k:int|first_minimum(loads,k));
    let j=pick(loads);
    assert(first_minimum(loads,j));
    if i<j {assert(loads[j]<loads[i]);}
    if j<i {assert(loads[i]<loads[j]);}
}

spec fn allocated(todo:Seq<Job>,loads:Seq<u64>,lanes:Schedule)->Check<Schedule>
    decreases todo.len()
{
    if todo.len()==0 {Ok(lanes)}
    else {
        let i=pick(loads);
        let sum=loads[i]+todo[0].0;
        if sum>u64::MAX {Err("worker load overflow")}
        else {allocated(todo.drop_first(),loads.update(i,sum as u64),lanes.update(i,lanes[i].push(todo[0].1)))}
    }
}
spec fn distribution<T:Planner>(work:Seq<Job>,workers:usize)->Check<Schedule> {
    let n=if workers<work.len(){workers as nat}else{work.len()};
    if workers==0 {Err("missing workers")}
    else {allocated(T::sorted(work),Seq::new(n,|_|0u64),Seq::new(n,|_|Seq::empty()))}
}
}

#[cfg(not(verus_keep_ghost))]
trait Planner {
    type Work;
    type Queue;
    fn sort(input: Self::Work) -> Self::Queue;
    fn next(q: &mut Self::Queue) -> Option<(u64, String)>;
    fn size(q: &Self::Queue) -> usize;
    fn lookup(sizes: &Sizes, name: &String) -> Option<u64>;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
    out==total_size(sizes.deep_view(),names.deep_view(),0),
))]
fn weight<T: Planner>(sizes: &Sizes, names: &[String]) -> Check<u64> {
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(names.deep_view().skip(0),names.deep_view()); }
    let mut total = 0u64;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=names.len(),
            total_size(sizes.deep_view(),names.deep_view().skip(i as int),total)
                ==total_size(sizes.deep_view(),names.deep_view(),0),
        decreases names.len()-i,
    ))]
    while i < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let tail=names.deep_view().skip(i as int);
            assert(tail[0]==names@[i as int]@);
            assert(tail.drop_first()==names.deep_view().skip(i+1));
        }
        let Some(bytes) = T::lookup(sizes, &names[i]) else {
            return Err("unknown module");
        };
        let Some(sum) = total.checked_add(bytes) else {
            return Err("shard size overflow");
        };
        total = sum;
        i += 1;
    }
    Ok(total)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out=>ensures
    distribution::<T>(T::items(&missing),workers)==match out {
        Ok(lanes)=>Ok(lanes.deep_view()), Err(e)=>Err(e),
    },
    out matches Ok(lanes) ==> lanes.len()==if workers<T::items(&missing).len(){workers as nat}else{T::items(&missing).len()},
))]
fn distribute<T: Planner>(missing: T::Work, workers: usize) -> Check<Assignments> {
    if workers == 0 {
        return Err("missing workers");
    }
    let mut jobs = T::sort(missing);
    let count = T::size(&jobs);
    let width = if workers < count { workers } else { count };
    let mut loads = Vec::with_capacity(width);
    let mut lanes = Vec::with_capacity(width);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant loads.len()==lanes.len()<=width,
            forall|i:int|0<=i<loads.len() ==> #[trigger] loads@[i]==0,
            forall|i:int|0<=i<lanes.len() ==> #[trigger] lanes@[i].len()==0,
        decreases width-loads.len(),
    ))]
    while loads.len() < width {
        loads.push(0u64);
        lanes.push(Vec::<String>::new());
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(loads@,Seq::new(width as nat,|_|0u64));
        assert forall|i:int|0<=i<width implies #[trigger] lanes.deep_view()[i]==Seq::<Name>::empty() by {
            assert(lanes@[i].len()==0);
            vstd::assert_seqs_equal!(lanes@[i].deep_view(),Seq::<Name>::empty());
        }
        vstd::assert_seqs_equal!(lanes.deep_view(),Seq::new(width as nat,|_|Seq::<Name>::empty()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant loads.len()==lanes.len()==width, T::rest(&jobs).len()<=count,
            count==T::items(&missing).len(),workers>0,
            width==if workers<count {workers}else{count},
            allocated(T::rest(&jobs),loads@,lanes.deep_view())==distribution::<T>(T::items(&missing),workers),
        decreases T::rest(&jobs).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<(Seq<Job>,Seq<u64>,Schedule)> =
            verus_exec_expr!(Ghost((T::rest(&jobs),loads@,lanes.deep_view())));
        let Some((size, name)) = T::next(&mut jobs) else {
            return Ok(lanes);
        };
        let lane = lightest(&loads);
        #[cfg(verus_keep_ghost)]
        proof! { unique_minimum(loads@,lane as int); }
        let Some(sum) = loads[lane].checked_add(size) else {
            return Err("worker load overflow");
        };
        loads[lane] = sum;
        #[cfg(verus_keep_ghost)]
        let old_lanes: Ghost<Seq<Vec<String>>> = verus_exec_expr!(Ghost(lanes@));
        lanes[lane].push(name);
        #[cfg(verus_keep_ghost)]
        proof! {
            let j=lane as int;
            assert(lanes@[j]@==old_lanes@[j]@.push(name));
            vstd::assert_seqs_equal!(lanes@[j].deep_view(),before@.2[j].push(name@));
            assert forall|i:int|0<=i<width && i!=j implies #[trigger] lanes.deep_view()[i]==before@.2[i] by {
                assert(lanes@[i]==old_lanes@[i]);
            }
            vstd::assert_seqs_equal!(lanes.deep_view(),before@.2.update(j,before@.2[j].push(name@)));
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::staged_compiler::runtime::fingerprint;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        cmp::Reverse,
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Groups = BTreeMap<String, Vec<String>>;
    struct Native;

    impl Planner for Native {
        type Work = Vec<(Reverse<u64>, String)>;
        type Queue = std::vec::IntoIter<(Reverse<u64>, String)>;

        // verus-boundary 8ccdd5abde41a5cb51e3c11e5cd342b36d24fdfdb6fbbccbf507f3bc618a9c7d Use native tuple sort on (Reverse<u64>, String) to yield every item by descending load then ascending key.
        fn sort(mut input: Self::Work) -> Self::Queue {
            input.sort_unstable();
            input.into_iter()
        }

        // verus-boundary 2f388fa3d7f9d3be478a9ec0c0cac7d9a4052efef6d88848aa12c2bbf7b50e96 Consume one native IntoIter item and unwrap its Reverse weight without changing the string.
        fn next(q: &mut Self::Queue) -> Option<(u64, String)> {
            q.next().map(|(Reverse(n), name)| (n, name))
        }

        // verus-boundary e6a2b471236611f2ea6facdcf8c3ca8733f4a03f49db0d1247949f9260ed811c Read the exact remaining length from the native vector iterator.
        fn size(q: &Self::Queue) -> usize {
            q.len()
        }

        // verus-boundary cb60b43714e1705173ce0b11d89a02a112c8cbba6a5c2df6ff6c619acccb9291 Copy the optional byte count from the native ordered map with the original string key.
        fn lookup(sizes: &Sizes, name: &String) -> Option<u64> {
            sizes.get(name).copied()
        }
    }

    #[derive(Deserialize)]
    struct Previous {
        members: Vec<String>,
        bytes: u64,
        #[serde(default)]
        module_sizes: Sizes,
    }

    #[derive(Deserialize)]
    struct Target {
        key: String,
        compiler_input: Option<String>,
    }

    #[derive(Deserialize)]
    struct CompilerTarget {
        shard: String,
        key: String,
        compiler_input: Option<String>,
    }

    #[derive(Deserialize)]
    struct CompilerShard {
        key: String,
        members: Vec<String>,
    }

    #[derive(Deserialize)]
    struct CompilerIndex {
        schema: String,
        kind: Option<String>,
        version: String,
        source: String,
        mathlib: String,
        targets: BTreeMap<String, CompilerTarget>,
        shards: BTreeMap<String, CompilerShard>,
    }

    #[derive(Deserialize)]
    struct ReportRequest {
        source: String,
        compiler_index: CompilerIndex,
        #[serde(flatten)]
        request: Request,
    }

    #[derive(Deserialize)]
    struct Measured {
        bytes: u64,
    }

    #[derive(Deserialize)]
    struct Legacy {
        targets: BTreeMap<String, Measured>,
    }

    #[derive(Deserialize)]
    struct Request {
        kind: String,
        capacity: u64,
        workers: usize,
        mathlib: String,
        mathlib_version: String,
        targets: BTreeMap<String, Target>,
        #[serde(default)]
        previous: BTreeMap<String, Previous>,
        legacy: Option<Legacy>,
        groups: Option<Groups>,
        #[serde(default)]
        compiler_keys: BTreeMap<String, String>,
        #[serde(default)]
        confirmed: BTreeSet<String>,
    }

    pub(crate) use super::valid_name;

    #[test]
    fn weights_follow_member_order_and_stop_at_the_first_fault() {
        let sizes = Sizes::from([("A".into(), u64::MAX), ("B".into(), 1), ("C".into(), 0)]);
        let sum = |names: &[&str]| {
            weight::<Native>(&sizes, &names.iter().map(|s| s.to_string()).collect::<Vec<_>>())
        };
        assert_eq!(sum(&[]), Ok(0));
        assert_eq!(sum(&["B", "C", "B"]), Ok(2));
        assert_eq!(sum(&["C", "A"]), Ok(u64::MAX));
        assert_eq!(sum(&["A", "X", "B"]), Err("unknown module"));
        assert_eq!(sum(&["A", "B", "X"]), Err("shard size overflow"));
    }

    #[test]
    fn distribution_orders_heaviest_first_breaking_both_ties_deterministically() -> Result<()> {
        let jobs = [(1, "z"), (2, "b"), (3, "a"), (5, "B"), (5, "A"), (1, "y")];
        for offset in 0..jobs.len() {
            let mut input = jobs.map(|(n, k)| (Reverse(n), k.to_owned()));
            input.rotate_left(offset);
            let lanes = distribute(Vec::from(input), 2)?;
            assert_eq!(lanes, [["A", "a", "z"], ["B", "b", "y"]]);
        }
        Ok(())
    }

    #[test]
    fn distribution_respects_idle_workers_zero_sizes_and_the_worker_limit() -> Result<()> {
        assert_eq!(distribute(Vec::new(), 0).unwrap_err().to_string(), "missing workers");
        assert_eq!(distribute(vec![(Reverse(1), "A".into())], 0).unwrap_err().to_string(), "missing workers");
        assert!(distribute(Vec::new(), usize::MAX)?.is_empty());
        let jobs = [(0, "Z"), (0, "A"), (0, "A")].map(|(n, k)| (Reverse(n), k.to_owned()));
        let lanes = distribute(Vec::from(jobs), usize::MAX)?;
        assert_eq!(lanes.len(), 3);
        assert_eq!(lanes[0], ["A", "A", "Z"]);
        assert!(lanes[1].is_empty() && lanes[2].is_empty());
        Ok(())
    }

    #[test]
    fn distribution_accepts_full_workers_but_rejects_the_first_excess_byte() -> Result<()> {
        let input = [(u64::MAX, "B"), (u64::MAX, "A")].map(|(n, k)| (Reverse(n), k.to_owned()));
        assert_eq!(distribute(Vec::from(input.clone()), 2)?, [["A"], ["B"]]);
        let mut more = Vec::from(input);
        more.push((Reverse(1), "C".into()));
        assert_eq!(distribute(more, 2).unwrap_err().to_string(), "worker load overflow");
        Ok(())
    }

    fn estimates(req: &Request) -> Result<Sizes> {
        let mut sizes = Sizes::new();
        for name in req.targets.keys() {
            if !valid_name(name) {
                return Err("invalid module name".into());
            }
            let measurement = req.legacy.as_ref().and_then(|l| l.targets.get(name));
            sizes.insert(name.clone(), measurement.map_or(712650, |row| row.bytes));
        }
        let mut seen = BTreeSet::new();
        for row in req.previous.values() {
            let average = row
                .bytes
                .checked_div(row.members.len() as u64)
                .ok_or("empty prior shard")?
                .max(1);
            for member in &row.members {
                if let Some(value) = sizes.get_mut(member) {
                    if !seen.insert(member) {
                        return Err("overlapping prior shards".into());
                    }
                    *value = row.module_sizes.get(member).copied().unwrap_or(average);
                }
            }
        }
        Ok(sizes)
    }

    fn partition(sizes: &Sizes, capacity: u64, previous: impl Fn(&str) -> bool) -> Result<Groups> {
        let mut initial = Groups::new();
        for name in sizes.keys() {
            let mut prefix = name.as_str();
            while !previous(prefix) {
                let Some((parent, _)) = prefix.rsplit_once('.') else {
                    break;
                };
                prefix = parent;
            }
            initial
                .entry(prefix.to_owned())
                .or_default()
                .push(name.clone());
        }
        // Separate the heaviest children until the remainder fits its old prefix.
        let mut pending: Vec<_> = initial.into_iter().collect();
        let mut groups = Groups::new();
        while let Some((prefix, names)) = pending.pop() {
            let mut bytes = weight::<Native>(sizes, &names)?;
            let (key, mut retained) = if split_required(names.len(), bytes, capacity) {
                let mut branches = Groups::new();
                let mut keep = Vec::new();
                for name in names {
                    if name == prefix {
                        keep.push(name);
                        continue;
                    }
                    let rest = &name[prefix.len() + 1..];
                    let child = rest.split_once('.').map_or(rest, |(part, _)| part);
                    branches
                        .entry(format!("{prefix}.{child}"))
                        .or_default()
                        .push(name);
                }
                let mut ranked = Vec::new();
                for (child, branch) in branches {
                    ranked.push((Reverse(weight::<Native>(sizes, &branch)?), child, branch));
                }
                ranked.sort_unstable();
                for (Reverse(size), child, branch) in ranked {
                    if bytes > capacity {
                        pending.push((child, branch));
                        bytes -= size;
                    } else {
                        keep.extend(branch);
                    }
                }
                (prefix, keep)
            } else if bytes > capacity {
                (names[0].clone(), names)
            } else {
                (prefix, names)
            };
            if !retained.is_empty() {
                retained.sort_unstable();
                if groups.insert(key, retained).is_some() {
                    return Err("colliding namespace groups".into());
                }
            }
        }
        Ok(groups)
    }

    pub(crate) fn measured_children(
        parent: &str,
        mut sizes: Sizes,
        capacity: u64,
    ) -> Result<Groups> {
        let mut total = 0u64;
        for bytes in sizes.values_mut() {
            *bytes = (*bytes).max(1);
            total = total.checked_add(*bytes).ok_or("measured size overflow")?;
        }
        // The archive header can be the sole reason a shard exceeds capacity.
        let groups = partition(&sizes, measured_limit(capacity, total), |prefix| {
            prefix == parent
        })?;
        let count = sizes.len();
        for members in groups.values() {
            if !smaller_group(members.len(), count)
                || members.iter().any(|name| sizes.remove(name).is_none())
            {
                return Err("invalid measured compiler partition".into());
            }
        }
        if !sizes.is_empty() || groups.is_empty() {
            return Err("incomplete measured compiler partition".into());
        }
        Ok(groups)
    }

    #[test]
    fn measured_header_forces_progress() {
        let sizes = Sizes::from([("A".into(), 0), ("A.B".into(), 0), ("A.C".into(), 2)]);
        let children = measured_children("A", sizes, 1024).unwrap();
        assert_eq!(children["A"], ["A", "A.B"]);
        assert_eq!(children["A.C"], ["A.C"]);
        let overflow = Sizes::from([("A".into(), u64::MAX), ("A.B".into(), 0)]);
        assert!(measured_children("A", overflow, u64::MAX).is_err());
    }

    fn plan(mut req: Request) -> Result<Value> {
        let report = match req.kind.as_str() {
            "compiler" => false,
            "report" => true,
            _ => return Err("invalid publication kind".into()),
        };
        if req.capacity == 0 || req.workers == 0 {
            return Err("invalid planning limits".into());
        }
        let sizes = estimates(&req)?;
        let groups = match req.groups.take() {
            Some(g) => g,
            None if report => return Err("missing compiler groups".into()),
            None => partition(&sizes, req.capacity, |prefix| {
                req.previous.contains_key(prefix)
            })?,
        };
        if !req.confirmed.iter().all(|g| groups.contains_key(g)) {
            return Err("unknown confirmed group".into());
        }
        let mut covered = BTreeSet::new();
        let mut shards = BTreeMap::new();
        let mut missing = Vec::new();
        for (name, mut members) in groups {
            members.sort_unstable();
            let key = if report {
                format!(
                    "{}-report",
                    req.compiler_keys.get(&name).ok_or("missing compiler key")?
                )
            } else {
                format!("{}-{name}.tar.gz", req.mathlib_version)
            };
            let duplicate = members.iter().any(|m| !covered.insert(m.clone()));
            if !valid_name(&name)
                || !valid_group(key.chars().count(), duplicate, members.is_empty())
            {
                return Err("invalid shard group".into());
            }
            let size = weight::<Native>(&sizes, &members)?;
            let inputs: Vec<_> = members
                .iter()
                .map(|m| json!([m, req.targets[m].key]))
                .collect();
            let digest = fingerprint(&json!([
                ["lean-module-shards-v1", req.kind],
                req.mathlib,
                inputs
            ]))?;
            if !req.confirmed.contains(&name) {
                missing.push((Reverse(size), name.clone()));
            }
            shards.insert(name,json!({"key":key,"asset":key,"members":members,"fingerprint":digest,"artifact_kind":req.kind}));
        }
        if covered.len() != sizes.len() {
            return Err("incomplete shard layout".into());
        }
        let lanes = distribute(missing, req.workers)?;
        Ok(json!({"sizes":sizes,"shards":shards,"lanes":lanes}))
    }

    // verus-boundary b655f6924c298fbbb9e25fc0374500b10b5956590bc100a9d92c7fbed3e90bcb Forward weighted groups and the original worker count to the checked allocator and box its static error.
    pub(crate) fn distribute(
        missing: Vec<(Reverse<u64>, String)>,
        workers: usize,
    ) -> Result<Vec<Vec<String>>> {
        Ok(super::distribute::<Native>(missing, workers)?)
    }

    pub(crate) fn compiler_groups(request: Value) -> Result<Value> {
        plan(serde_json::from_value(request)?)
    }

    pub(crate) fn cold_groups(owner: &str, members: &[Value], capacity: u64) -> Result<Value> {
        let mut sizes = Sizes::new();
        for member in members {
            let name = member.as_str().ok_or("invalid cold member")?;
            if sizes.insert(name.to_string(), 1).is_some() {
                return Err("duplicate cold member".into());
            }
        }
        Ok(json!(partition(&sizes, capacity, |prefix| prefix == owner)?))
    }

    pub(crate) fn bind_report(request: Value) -> Result<Value> {
        report_plan(serde_json::from_value(request)?)
    }

    fn report_plan(input: ReportRequest) -> Result<Value> {
        use crate::publication_policy::addressed_tag;
        let ReportRequest {
            source,
            compiler_index: index,
            request: mut req,
        } = input;
        if req.kind != "report"
            || !req.compiler_keys.is_empty()
            || index.schema != "lean-module-shards-v1"
            || !same_compiler(
                index.kind.as_deref().unwrap_or("compiler") == "compiler",
                addressed_tag(index.version.as_bytes(), source.as_bytes(), false),
                index.source.as_bytes(),
                source.as_bytes(),
                index.mathlib.as_bytes(),
                req.mathlib.as_bytes(),
            )
        {
            return Err("report requires the compiler publication for this checkout".into());
        }
        let mut ownership = BTreeMap::new();
        for (name, shard) in &index.shards {
            for member in &shard.members {
                if req.targets.contains_key(member) && ownership.insert(member, name).is_some() {
                    return Err("ambiguous compiler shard membership".into());
                }
            }
        }
        let mut groups = Groups::new();
        for (name, row) in &req.targets {
            let published = index.targets.get(name).ok_or("missing compiler target")?;
            let owner = *ownership.get(name).ok_or("missing compiler shard member")?;
            if !report_member(
                row.compiler_input
                    .as_deref()
                    .ok_or("missing compiler input")?
                    .as_bytes(),
                published
                    .compiler_input
                    .as_ref()
                    .unwrap_or(&published.key)
                    .as_bytes(),
                published.shard.as_bytes(),
                owner.as_bytes(),
            ) {
                return Err(
                    format!("compiler publication differs from report target {name}").into(),
                );
            }
            groups.entry(owner.clone()).or_default().push(name.clone());
        }
        if req.groups.as_ref().is_some_and(|saved| saved != &groups) {
            return Err("saved report layout differs from compiler groups".into());
        }
        for name in groups.keys() {
            let key = &index.shards[name].key;
            if key.is_empty() {
                return Err("missing compiler shard key".into());
            }
            req.compiler_keys.insert(name.clone(), key.clone());
        }
        req.groups = Some(groups);
        let mut value = plan(req)?;
        value["compiler_version"] = Value::String(index.version);
        Ok(value)
    }

    pub fn run(file: &OsStr, bind_report: bool) -> ExitCode {
        match fs::read(file).map_err(Into::into).and_then(|data| {
            if bind_report {
                report_plan(serde_json::from_slice(&data)?)
            } else {
                plan(serde_json::from_slice(&data)?)
            }
        }) {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
}
