//! Build one shared compiler dispatch and project it onto each worker's inputs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (id > 0 && id <= 9007199254740991 && (units || shards) && !(units && shards))
))]
fn valid_job(id: u64, units: bool, shards: bool) -> bool {
    id > 0 && id <= 9_007_199_254_740_991 && units != shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!known || same)
))]
fn compatible_receipt(known: bool, same: bool) -> bool {
    !known || same
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (jobs > 0 && jobs <= 256 && jobs == distinct)
))]
fn manifest(jobs: usize, distinct: usize) -> bool {
    jobs > 0 && jobs <= 256 && jobs == distinct
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (jobs > 0 && jobs <= 256 && jobs == distinct && jobs == bundled && selected && exclusive)
))]
fn dispatch(jobs: usize, distinct: usize, bundled: usize, selected: bool, exclusive: bool) -> bool {
    manifest(jobs, distinct) && jobs == bundled && selected && exclusive
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (source && phase && count > 0 && count == distinct && count == known)
))]
fn assignment(source: bool, phase: bool, count: usize, distinct: usize, known: usize) -> bool {
    source && phase && count > 0 && count == distinct && count == known
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (requested == found && requested == unique)
))]
fn scoped_receipts(requested: usize, found: usize, unique: usize) -> bool {
    requested == found && requested == unique
}

// Keep serde_json's string, unsigned-integer and serialized-key projections
// at the protocol boundary. Both the direct and matrix routes check these.
#[cfg(verus_keep_ghost)]
verus! {
pub(crate) trait MatrixValue: Sized {
    spec fn text(&self) -> Option<Seq<u8>>;
    spec fn number(&self) -> Option<u64>;
    spec fn key(&self) -> Seq<char>;
    fn contains_batch(batches: &std::collections::BTreeMap<String, Self>, id: u64) -> (found: bool)
        ensures found == has_id(batches,id);
    spec fn batch(&self) -> Option<u64>;
    spec fn phase(&self) -> Option<Seq<char>>;
    fn batch_id(&self) -> (id: Option<u64>)
        ensures id == self.batch();
    fn job_phase(&self) -> (name: Option<&str>)
        ensures self.phase() == match name { Some(s) => Some(s@), None => None };
    fn as_text(&self) -> (s: Option<&[u8]>)
        ensures self.text() == match s { Some(bytes) => Some(bytes@), None => None };
    fn as_number(&self) -> (n: Option<u64>)
        ensures n == self.number();
    // The protocol adapter serializes the JSON value exactly once. The
    // external std::collections insertion reports whether that wire key is new.
    fn insert_json_key(&self, seen: &mut std::collections::BTreeSet<String>) -> (fresh: bool)
        ensures
            final(seen).deep_view() == old(seen).deep_view().insert(self.key()),
            fresh == !old(seen).deep_view().contains(self.key());
}

pub(crate) open spec fn valid_value<T: MatrixValue>(units: bool, value: T) -> bool {
    if units {
        match value.text() {
            Some(bytes) => bytes.len() == 64 && forall|j:int| 0 <= j < 64 ==>
                (48 <= (#[trigger] bytes[j]) <= 57 || 97 <= bytes[j] <= 102),
            None => false,
        }
    } else {
        value.number() is Some && value.number()->Some_0 <= 9007199254740991
    }
}

pub(crate) open spec fn prefix_valid<T: MatrixValue>(units: bool, values: Seq<T>, n: int) -> bool {
    forall|i:int| 0 <= i < n ==> (
        valid_value(units, #[trigger] values[i]) &&
        forall|j:int| 0 <= j < i ==> (#[trigger] values[j]).key() != values[i].key()
    )
}

pub(crate) open spec fn valid_values<T: MatrixValue>(units: bool, values: Seq<T>) -> bool {
    values.len() > 0 && prefix_valid(units,values,values.len() as int)
}
}

#[cfg(not(verus_keep_ghost))]
pub(crate) trait MatrixValue: Sized {
    fn contains_batch(batches: &std::collections::BTreeMap<String, Self>, id: u64) -> bool;
    fn batch_id(&self) -> Option<u64>;
    fn job_phase(&self) -> Option<&str>;
    fn as_text(&self) -> Option<&[u8]>;
    fn as_number(&self) -> Option<u64>;
    fn insert_json_key(&self, seen: &mut std::collections::BTreeSet<String>) -> bool;
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == valid_value(units,*value),
))]
fn valid<T: MatrixValue>(units: bool, value: &T) -> bool {
    if units {
        match value.as_text() {
            Some(s) => crate::publication_policy::lowercase_hex(s, 64),
            None => false,
        }
    } else {
        match value.as_number() {
            Some(n) => n <= 9_007_199_254_740_991,
            None => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_ok() == valid_values(phase@ == "units"@,values@),
    values.len() == 0 ==> result == Err::<(),&str>("empty compiler matrix assignment"),
    values.len() > 0 && result.is_err() ==> result == Err::<(),&str>("invalid compiler matrix assignment"),
))]
pub(crate) fn validate_values<T: MatrixValue>(
    phase: &str,
    values: &[T],
) -> Result<(), &'static str> {
    let mut seen = std::collections::BTreeSet::<String>::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= values.len(),
            prefix_valid(phase@ == "units"@,values@,i as int),
            forall|s: Seq<char>| #[trigger] seen.deep_view().contains(s) == (exists|j:int| 0 <= j < i && (#[trigger] values@[j]).key() == s),
        decreases values.len() - i,
    ))]
    while i < values.len() {
        let value = &values[i];
        if !valid(phase == "units", value) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!valid_value(phase@ == "units"@,values@[i as int])); }
            return Err("invalid compiler matrix assignment");
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(seen.deep_view().contains(value.key()) ==
                (exists|j:int| 0 <= j < i && (#[trigger] values@[j]).key() == value.key()));
        }
        if !value.insert_json_key(&mut seen) {
            #[cfg(verus_keep_ghost)]
            proof! {
                let j = choose|j:int| 0 <= j < i && (#[trigger] values@[j]).key() == value.key();
                assert(values@[j].key() == values@[i as int].key());
            }
            return Err("invalid compiler matrix assignment");
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(forall|j:int| 0 <= j < i ==> (#[trigger] values@[j]).key() != values@[i as int].key());
        }
        i += 1;
    }
    if values.is_empty() {
        return Err("empty compiler matrix assignment");
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
// Model the original id.to_string() lookup in the JSON batch table.
pub(crate) open spec fn decimal(id: u64) -> Seq<char>
    decreases id,
{
    let prefix = if id < 10 { Seq::empty() } else { decimal(id / 10) };
    prefix.push(((48 + id % 10) as u8) as char)
}

// As in vstd's BTreeMap deep view, compare keys by content. Keep
// the original JSON value at each key for the output serializer.
spec fn indexed<T>(rows: &Table<T>) -> Map<Seq<char>,T> {
    Map::new(rows@.dom().map(|k:String| k@), |name:Seq<char>| {
        let key = choose|k:String| rows@.contains_key(k) && #[trigger] k@ == name;
        rows@[key]
    })
}

spec fn borrowed<T>(rows: &Scope<T>) -> Map<Seq<char>,T> {
    Map::new(rows@.dom().map(|k:&str| k@), |name:Seq<char>| {
        let key = choose|k:&str| rows@.contains_key(k) && #[trigger] k@ == name;
        *rows@[key]
    })
}

pub(crate) open spec fn has_id<T>(batches: &std::collections::BTreeMap<String, T>, id: u64) -> bool {
    exists|s:String| #[trigger] batches@.contains_key(s) && s@ == decimal(id)
}

pub(crate) open spec fn permitted(id: u64, phase: Seq<char>) -> bool {
    0 < id <= 9007199254740991 && (phase == "units"@ || phase == "shards"@)
}

pub(crate) open spec fn jobs_valid<T: MatrixValue>(jobs: Seq<T>, n: int) -> bool {
    forall|j:int| 0 <= j < n ==> (
        (#[trigger] jobs[j]).batch() is Some &&
        jobs[j].phase() is Some &&
        permitted(jobs[j].batch()->Some_0, jobs[j].phase()->Some_0)
    )
}

pub(crate) open spec fn batch_ids<T: MatrixValue>(jobs: Seq<T>, n: int) -> Set<u64>
    decreases n,
{
    if n <= 0 { Set::empty() }
    else { batch_ids(jobs,n-1).insert(jobs[n-1].batch()->Some_0) }
}

pub(crate) open spec fn matrix_valid<T: MatrixValue>(batch: u64, jobs: Seq<T>) -> bool {
    &&& jobs_valid(jobs,jobs.len() as int)
    &&& 0 < jobs.len() <= 256
    &&& batch_ids(jobs,jobs.len() as int).len() == jobs.len()
    &&& jobs[0].batch() == Some(batch)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_ok() == (if phase@ == "matrix"@ {
        matrix_valid(batch,assignment@)
    } else {
        permitted(batch,phase@) && valid_values(phase@ == "units"@,assignment@)
    }),
    phase@ == "matrix"@ && jobs_valid(assignment@,assignment.len() as int) && result.is_err()
        ==> result == Err::<(),&str>("invalid compiler dispatch matrix"),
    phase@ == "matrix"@ && !jobs_valid(assignment@,assignment.len() as int)
        ==> exists|j:int| 0 <= j < assignment.len() && jobs_valid(assignment@,j)
            && !jobs_valid(assignment@,j+1)
            && result == Err::<(),&str>(if (#[trigger] assignment@[j]).batch() is None {
                "missing compiler batch"
            } else {
                "invalid compiler matrix job"
            }),
    phase@ != "matrix"@ && !permitted(batch,phase@)
        ==> result == Err::<(),&str>("invalid compiler dispatch batch"),
    phase@ != "matrix"@ && permitted(batch,phase@) && result.is_err()
        ==> result == Err::<(),&str>(if assignment.len() == 0 {
            "empty compiler matrix assignment"
        } else {
            "invalid compiler matrix assignment"
        }),
))]
pub(crate) fn validate_dispatch<T: MatrixValue>(
    batch: u64,
    phase: &str,
    assignment: &[T],
) -> Result<(), &'static str> {
    if phase == "matrix" {
        let mut ids = std::collections::BTreeSet::<u64>::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant phase@ == "matrix"@, i <= assignment.len(),
                jobs_valid(assignment@,i as int),
                vstd::std_specs::btree::btree_set_inv(&ids),
                ids@ == batch_ids(assignment@,i as int),
            decreases assignment.len() - i,
        ))]
        while i < assignment.len() {
            let job = &assignment[i];
            let Some(id) = job.batch_id() else {
                return Err("missing compiler batch");
            };
            let Some(name) = job.job_phase() else {
                return Err("invalid compiler matrix job");
            };
            if !valid_job(id, name == "units", name == "shards") {
                return Err("invalid compiler matrix job");
            }
            ids.insert(id);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(ids@ == batch_ids(assignment@,i+1));
            }
            i += 1;
        }
        if !manifest(assignment.len(), ids.len())
            || !matches!(assignment[0].batch_id(), Some(id) if id == batch)
        {
            return Err("invalid compiler dispatch matrix");
        }
    } else {
        if !valid_job(batch, phase == "units", phase == "shards") {
            return Err("invalid compiler dispatch batch");
        }
        return validate_values(phase, assignment);
    }
    Ok(())
}

// The first two checks in compose must precede any receipt access.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_ok() == (permitted(id,phase@) && !has_id(batches,id)
        && valid_values(phase@ == "units"@,values@)),
    (!permitted(id,phase@) || has_id(batches,id))
        ==> result == Err::<(),&str>("invalid compiler matrix batch numbers or phase"),
    permitted(id,phase@) && !has_id(batches,id) && result.is_err()
        ==> result == Err::<(),&str>(if values.len() == 0 {
            "empty compiler matrix assignment"
        } else {
            "invalid compiler matrix assignment"
        }),
))]
fn validate_group<T: MatrixValue>(
    id: u64,
    phase: &str,
    values: &[T],
    batches: &std::collections::BTreeMap<String, T>,
) -> Result<(), &'static str> {
    if !valid_job(id, phase == "units", phase == "shards") || T::contains_batch(batches, id) {
        return Err("invalid compiler matrix batch numbers or phase");
    }
    validate_values(phase, values)
}

#[cfg(verus_keep_ghost)]
verus! {
trait Wire: MatrixValue {
    type Error;
    type Entries;
    fn stdout(&self);
    fn stderr(error: &Self::Error);
    spec fn pending(iter: &Self::Entries) -> Seq<(String,Self)>;
    spec fn entries(rows: &Table<Self>) -> Seq<(String,Self)>;
    spec fn is_object_json(&self) -> bool;
    spec fn serde_equal(&self, other: Self) -> bool;
    spec fn job_json(id: u64, phase: Seq<char>) -> Self;
    spec fn batch_json(phase: Seq<char>, values: Seq<Self>, keys: Seq<Seq<char>>) -> Self;
    spec fn diagnostic(message: Seq<char>) -> Self::Error;
    spec fn conflicting(key: Seq<char>) -> Self::Error;
    spec fn string(&self) -> Option<Seq<char>>;
    spec fn field(&self, name: Seq<char>) -> Option<Seq<char>>;
    spec fn array(&self, name: Seq<char>) -> Option<Seq<Self>>;
    spec fn units(&self) -> Set<Seq<char>>;
    spec fn bundle_bytes(batches: Map<Seq<char>,Self>, shared: Map<Seq<char>,Self>) -> Result<String,Self::Error>;
    spec fn receipt_bytes(rows: Map<Seq<char>,Self>) -> Result<Vec<u8>,Self::Error>;
    spec fn jobs_json(jobs: Seq<Self>) -> Self;
    spec fn selected_json(phase:Seq<char>, values: Seq<Self>) -> Self;
    spec fn assignment_input() -> Result<Vec<Job>,Self::Error>;
    spec fn env_string(name:Seq<char>) -> Result<String,Self::Error>;
    spec fn env_len(name:Seq<char>) -> Option<usize>;
    fn index_len(rows: &Table<Self>) -> (r: usize)
        ensures r == indexed(rows).len();
    fn lookup<'a>(rows: &'a Table<Self>, key: &str) -> (r: Option<&'a Self>)
        ensures match r { Some(v) => indexed(rows).contains_key(key@) && *v == indexed(rows)[key@], None => !indexed(rows).contains_key(key@) };
    fn ordered(rows: Table<Self>) -> (r: Self::Entries)
        ensures Self::pending(&r) == Self::entries(&rows);
    fn next_entry(it: &mut Self::Entries) -> (r: Option<(String,Self)>)
        ensures match r {
            Some(pair) => Self::pending(old(it)).len() > 0 && pair == Self::pending(old(it))[0] &&
                Self::pending(final(it)) == Self::pending(old(it)).drop_first(),
            None => Self::pending(old(it)).len() == 0,
        };
    fn object(&self) -> (r: bool)
        ensures r == self.is_object_json();
    fn equal(&self, other: &Self) -> (r: bool)
        ensures r == self.serde_equal(*other);
    fn retain_row(rows: &mut Table<Self>, key: String, row: Self) -> (r: ())
        ensures indexed(final(rows)) == if indexed(old(rows)).contains_key(key@) {
            indexed(old(rows))
        } else { indexed(old(rows)).insert(key@,row) };
    fn job(id: u64, phase: &str) -> (r: Self)
        ensures r == Self::job_json(id,phase@);
    fn record(batches: &mut Table<Self>, id: u64, phase: String, values: Vec<Self>, keys: Vec<String>) -> (r: ())
        ensures indexed(final(batches)) == indexed(old(batches)).insert(decimal(id),Self::batch_json(phase@,values@,keys.deep_view()));
    fn invalid(message: &'static str) -> (r: Self::Error)
        ensures r == Self::diagnostic(message@);
    fn conflict(key: &str) -> (r: Self::Error)
        ensures r == Self::conflicting(key@);
    fn decimal_key(id: u64) -> (r: String)
        ensures r@ == decimal(id);
    fn add_name(keys: &mut Keys, key: String) -> (r: ())
        ensures final(keys).deep_view() == old(keys).deep_view().insert(key@);
    fn name_count(keys: &Keys) -> (r: usize)
        ensures r == keys.deep_view().len();
    fn same_keys(keys: &Keys, rows: &Table<Self>) -> (r: bool)
        ensures r == (keys.deep_view() == indexed(rows).dom());
    fn string_value(&self) -> (r: Option<&str>)
        ensures self.string() == match r { Some(s) => Some(s@), None => None };
    fn string_field(&self, name: &str) -> (r: Option<&str>)
        ensures self.field(name@) == match r { Some(s) => Some(s@), None => None };
    fn elements(&self, name: &str) -> (r: Option<&[Self]>)
        ensures self.array(name@) == match r { Some(s) => Some(s@), None => None };
    fn unit(&self, key: &str) -> (r: Option<&Self>)
        ensures r.is_some() == self.units().contains(key@);
    fn scope_insert<'a>(rows: &mut Scope<'a,Self>, key: &'a str, row: &'a Self) -> (r: ())
        ensures borrowed(final(rows)) == borrowed(old(rows)).insert(key@,*row);
    fn scope_len(rows: &Scope<Self>) -> (r: usize)
        ensures r == borrowed(rows).len();
    fn wire_bundle(batches:Table<Self>, shared:Table<Self>) -> (r: Result<String,Self::Error>)
        ensures r == Self::bundle_bytes(indexed(&batches),indexed(&shared));
    fn wire_rows(rows: &Scope<Self>) -> (r: Result<Vec<u8>,Self::Error>)
        ensures r == Self::receipt_bytes(borrowed(rows));
    fn jobs_value(jobs: Vec<Self>) -> (r: Self)
        ensures r == Self::jobs_json(jobs@);
    fn selected_value(phase: &str, values: &[Self]) -> (r: Self)
        ensures r == Self::selected_json(phase@,values@);
    fn read_jobs() -> (r: Result<Vec<Job>,Self::Error>)
        ensures r == Self::assignment_input();
    fn variable(name: &str) -> (r: Result<String,Self::Error>)
        ensures r == Self::env_string(name@);
    fn os_length(name: &str) -> (r: Option<usize>)
        ensures r == Self::env_len(name@);
}
}

#[cfg(not(verus_keep_ghost))]
trait Wire: MatrixValue {
    type Error;
    type Entries;
    fn stdout(&self);
    fn stderr(error: &Self::Error);
    fn index_len(rows: &Table<Self>) -> usize;
    fn lookup<'a>(rows: &'a Table<Self>, key: &str) -> Option<&'a Self>;
    fn ordered(rows: Table<Self>) -> Self::Entries;
    fn next_entry(it: &mut Self::Entries) -> Option<(String, Self)>;
    fn object(&self) -> bool;
    fn equal(&self, other: &Self) -> bool;
    fn retain_row(rows: &mut Table<Self>, key: String, row: Self);
    fn job(id: u64, phase: &str) -> Self;
    fn record(
        batches: &mut Table<Self>,
        id: u64,
        phase: String,
        values: Vec<Self>,
        keys: Vec<String>,
    );
    fn invalid(message: &'static str) -> Self::Error;
    fn conflict(key: &str) -> Self::Error;
    fn decimal_key(id: u64) -> String;
    fn add_name(keys: &mut Keys, key: String);
    fn name_count(keys: &Keys) -> usize;
    fn same_keys(keys: &Keys, rows: &Table<Self>) -> bool;
    fn string_value(&self) -> Option<&str>;
    fn string_field(&self, name: &str) -> Option<&str>;
    fn elements(&self, name: &str) -> Option<&[Self]>;
    fn unit(&self, key: &str) -> Option<&Self>;
    fn scope_insert<'a>(rows: &mut Scope<'a, Self>, key: &'a str, row: &'a Self);
    fn scope_len(rows: &Scope<Self>) -> usize;
    fn wire_bundle(batches: Table<Self>, shared: Table<Self>) -> Result<String, Self::Error>;
    fn wire_rows(rows: &Scope<Self>) -> Result<Vec<u8>, Self::Error>;
    fn jobs_value(jobs: Vec<Self>) -> Self;
    fn selected_value(phase: &str, values: &[Self]) -> Self;
    fn read_jobs() -> Result<Vec<Job>, Self::Error>;
    fn variable(name: &str) -> Result<String, Self::Error>;
    fn os_length(name: &str) -> Option<usize>;
}

type Table<T> = std::collections::BTreeMap<String, T>;
type Group<T> = (u64, String, Vec<T>, Table<T>);
type Manifest<T> = (Vec<T>, Table<T>, Table<T>);

#[cfg(verus_keep_ghost)]
use vstd::{
    map::assert_maps_equal_internal, std_specs::iter::IteratorSpec,
    string::StringSliceAdditionalSpecFns,
};

#[cfg(verus_keep_ghost)]
verus! {
spec fn hex(s: Seq<u8>, width: int) -> bool {
    s.len() == width && forall|i:int| 0 <= i < s.len() ==>
        (48 <= (#[trigger] s[i]) <= 57 || 97 <= s[i] <= 102)
}

// Each step either keeps the first row under this hash or rejects a conflict.
spec fn merged<T: Wire>(input: Seq<(String,T)>, n: int, initial: Map<Seq<char>,T>)
    -> Result<Map<Seq<char>,T>,T::Error>
    decreases n,
{
    if n <= 0 { Ok(initial) } else {
        let (key,row) = input[n-1];
        match merged(input,n-1,initial) {
            Err(e) => Err(e),
            Ok(m) => if !hex(vstd::utf8::encode_utf8(key@),64) || !row.is_object_json() {
                Err(T::diagnostic("invalid matrix prerequisite receipts"@))
            } else if m.contains_key(key@) {
                if m[key@].serde_equal(row) { Ok(m) } else { Err(T::conflicting(key@)) }
            } else { Ok(m.insert(key@,row)) },
        }
    }
}

proof fn rejected_row<T: Wire>(input: Seq<(String,T)>, n:int, initial: Map<Seq<char>,T>)
    requires 0 <= n <= input.len(), merged(input,n,initial) is Err,
    ensures merged(input,input.len() as int,initial) == merged(input,n,initial),
    decreases input.len() - n,
{
    if n < input.len() { rejected_row(input,n+1,initial); }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures ({
    let input = T::entries(&receipts);
    let result = merged(input,input.len() as int,indexed(old(shared)));
    &&& out.is_ok() == result.is_ok()
    &&& out.is_err() ==> out->Err_0 == result->Err_0
    &&& out.is_ok() ==> indexed(final(shared)) == result->Ok_0
    &&& out.is_ok() ==> out->Ok_0.deep_view() == input.map_values(|p:(String,T)| p.0@)
})))]
fn merge_receipts<T: Wire>(
    receipts: Table<T>,
    shared: &mut Table<T>,
) -> Result<Vec<String>, T::Error> {
    let mut entries = T::ordered(receipts);
    let mut keys = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            keys.len() <= T::entries(&receipts).len(),
            T::pending(&entries) == T::entries(&receipts).skip(keys.len() as int),
            keys.deep_view() == T::entries(&receipts).take(keys.len() as int).map_values(|p:(String,T)| p.0@),
            merged(T::entries(&receipts),keys.len() as int,indexed(old(shared))) == Ok(indexed(shared)),
        decreases T::pending(&entries).len(),
    ))]
    loop {
        let Some((key, row)) = T::next_entry(&mut entries) else {
            return Ok(keys);
        };
        if !crate::publication_policy::lowercase_hex(key.as_str().as_bytes(), 64) || !row.object() {
            #[cfg(verus_keep_ghost)]
            proof! { rejected_row(T::entries(&receipts),keys.len()+1,indexed(old(shared))); }
            return Err(T::invalid("invalid matrix prerequisite receipts"));
        }
        let previous = T::lookup(shared, key.as_str());
        let same = match previous {
            Some(prior) => prior.equal(&row),
            None => false,
        };
        if !compatible_receipt(previous.is_some(), same) {
            #[cfg(verus_keep_ghost)]
            proof! { rejected_row(T::entries(&receipts),keys.len()+1,indexed(old(shared))); }
            return Err(T::conflict(key.as_str()));
        }
        keys.push(key.clone());
        T::retain_row(shared, key, row);
        #[cfg(verus_keep_ghost)]
        proof! {
            let pairs = T::entries(&receipts);
            let n = keys.len() as int;
            assert(keys@[n-1]@ == pairs[n-1].0@);
            assert forall|i:int| 0 <= i < n implies #[trigger] keys@[i]@ == pairs[i].0@ by {
                if i < n-1 {
                    assert(pairs.take(n-1).map_values(|p:(String,T)| p.0@)[i] == pairs[i].0@);
                }
            }
            vstd::assert_seqs_equal!(keys.deep_view(),pairs.take(n).map_values(|p:(String,T)| p.0@));
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Draft<T> = (Seq<T>, Map<Seq<char>,T>, Map<Seq<char>,T>);

spec fn assembled<T: Wire>(groups: Seq<Group<T>>, n: int) -> Result<Draft<T>,T::Error>
    decreases n,
{
    if n <= 0 { Ok((Seq::empty(),Map::empty(),Map::empty())) } else {
        let (id,phase,values,receipts) = groups[n-1];
        match assembled(groups,n-1) {
            Err(e) => Err(e),
            Ok((jobs,batches,shared)) => {
                let rows = T::entries(&receipts);
                if !permitted(id,phase@) || batches.contains_key(decimal(id)) {
                    Err(T::diagnostic("invalid compiler matrix batch numbers or phase"@))
                } else if values.len() == 0 {
                    Err(T::diagnostic("empty compiler matrix assignment"@))
                } else if !valid_values(phase@ == "units"@,values@) {
                    Err(T::diagnostic("invalid compiler matrix assignment"@))
                } else {
                    match merged(rows,rows.len() as int,shared) {
                        Err(e) => Err(e),
                        Ok(all) => Ok((jobs.push(T::job_json(id,phase@)),
                            batches.insert(decimal(id),T::batch_json(phase@,values@,rows.map_values(|p:(String,T)| p.0@))),
                            all)),
                    }
                }
            }
        }
    }
}
proof fn rejected_group<T: Wire>(groups:Seq<Group<T>>, n:int)
    requires 0 <= n <= groups.len(), assembled(groups,n) is Err,
    ensures assembled(groups,groups.len() as int) == assembled(groups,n),
    decreases groups.len()-n,
{
    if n < groups.len() { rejected_group(groups,n+1); }
}

spec fn ready<T: Wire>(groups:Seq<Group<T>>) -> Result<Draft<T>,T::Error> {
    let result = assembled(groups,groups.len() as int);
    match result {
        Ok((jobs,batches,_)) => if 0 < jobs.len() <= 256 && jobs.len() == batches.len() { result }
            else { Err(T::diagnostic("a compiler matrix requires 1 to 256 distinct batches"@)) },
        Err(_) => result,
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.is_ok() == ready(groups@).is_ok(),
    out.is_err() ==> out->Err_0 == ready(groups@)->Err_0,
    out.is_ok() ==> 0 < groups.len() <= 256,
    out.is_ok() ==> out->Ok_0.0.len() == groups.len() == indexed(&out->Ok_0.1).len(),
    out.is_ok() ==> ready(groups@) == Ok((out->Ok_0.0@,indexed(&out->Ok_0.1),indexed(&out->Ok_0.2))),
))]
fn assemble<T: Wire>(groups: Vec<Group<T>>) -> Result<Manifest<T>, T::Error> {
    let mut jobs = Vec::new();
    let mut batches = Table::<T>::new();
    let mut shared = Table::<T>::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_maps_equal!(indexed(&batches),Map::<Seq<char>,T>::empty());
        vstd::assert_maps_equal!(indexed(&shared),Map::<Seq<char>,T>::empty());
    }
    let mut iter = groups.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            jobs.len() <= groups.len(),
            iter.remaining() == groups@.skip(jobs.len() as int),
            assembled(groups@,jobs.len() as int) == Ok((jobs@,indexed(&batches),indexed(&shared))),
        decreases iter.remaining().len(),
    ))]
    loop {
        let Some((id, phase, values, receipts)) = iter.next() else {
            if !manifest(jobs.len(), T::index_len(&batches)) {
                return Err(T::invalid(
                    "a compiler matrix requires 1 to 256 distinct batches",
                ));
            }
            return Ok((jobs, batches, shared));
        };
        if let Err(error) = validate_group(id, phase.as_str(), values.as_slice(), &batches) {
            #[cfg(verus_keep_ghost)]
            proof! { rejected_group(groups@,jobs.len()+1); }
            return Err(T::invalid(error));
        }
        let keys = match merge_receipts(receipts, &mut shared) {
            Err(error) => {
                #[cfg(verus_keep_ghost)]
                proof! { rejected_group(groups@,jobs.len()+1); }
                return Err(error);
            }
            Ok(keys) => keys,
        };
        jobs.push(T::job(id, phase.as_str()));
        T::record(&mut batches, id, phase, values, keys);
    }
}

type Keys = std::collections::BTreeSet<String>;
type Scope<'a, T> = std::collections::BTreeMap<&'a str, &'a T>;

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Job {
    batch: u64,
    phase: String,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Bundle<T> {
    batches: Table<T>,
    receipts: Table<T>,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn jobs_ok(jobs: Seq<Job>, n:int) -> bool {
    forall|j:int| 0 <= j < n ==> permitted((#[trigger] jobs[j]).batch,jobs[j].phase@)
}
spec fn names(jobs: Seq<Job>, n:int) -> Set<Seq<char>>
    decreases n,
{
    if n <= 0 { Set::empty() }
    else { names(jobs,n-1).insert(decimal(jobs[n-1].batch)) }
}
spec fn requested(jobs: Seq<Job>, id: Seq<char>, phase:Seq<char>, n:int) -> bool {
    exists|j:int| 0 <= j < n && decimal((#[trigger] jobs[j]).batch) == id && jobs[j].phase@ == phase
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.is_ok() == jobs_ok(jobs@,jobs.len() as int),
    out.is_err() ==> out == Err::<(Keys,bool),&str>("invalid compiler matrix dispatch"),
    out.is_ok() ==> out->Ok_0.0.deep_view() == names(jobs@,jobs.len() as int),
    out.is_ok() ==> out->Ok_0.1 == requested(jobs@,id@,phase@,jobs.len() as int),
    out.is_ok() && out->Ok_0.1 ==> out->Ok_0.0.deep_view().contains(id@) && (phase@ == "units"@ || phase@ == "shards"@),
))]
fn job_keys<T: Wire>(jobs: &[Job], id: &str, phase: &str) -> Result<(Keys, bool), &'static str> {
    let mut ids = Keys::new();
    let mut selected = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= jobs.len(), jobs_ok(jobs@,i as int),
            ids.deep_view() == names(jobs@,i as int),
            selected == requested(jobs@,id@,phase@,i as int),
            selected ==> ids.deep_view().contains(id@) && (phase@ == "units"@ || phase@ == "shards"@),
        decreases jobs.len()-i,
    ))]
    while i < jobs.len() {
        let job = &jobs[i];
        if !valid_job(
            job.batch,
            job.phase.as_str() == "units",
            job.phase.as_str() == "shards",
        ) {
            return Err("invalid compiler matrix dispatch");
        }
        let key = T::decimal_key(job.batch);
        selected |= key.as_str() == id && job.phase.as_str() == phase;
        T::add_name(&mut ids, key);
        i += 1;
    }
    Ok((ids, selected))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn row_key<T:Wire>(value:T) -> bool {
    value.string() is Some && hex(vstd::utf8::encode_utf8(value.string()->Some_0),64)
}

spec fn scoped<T:Wire>(required: Seq<T>, n:int, all: Map<Seq<char>,T>) -> Option<Map<Seq<char>,T>>
    decreases n,
{
    if n <= 0 { Some(Map::empty()) }
    else {
        let item = required[n-1];
        let name = item.string()->Some_0;
        match scoped(required,n-1,all) {
            None => None,
            Some(rows) => if !row_key(item) || !all.contains_key(name) || rows.contains_key(name) { None }
                else { Some(rows.insert(name,all[name])) },
        }
    }
}

proof fn invalid_scope<T:Wire>(required:Seq<T>, n:int, all:Map<Seq<char>,T>)
    requires 0 <= n <= required.len(), scoped(required,n,all) is None,
    ensures scoped(required,required.len() as int,all) is None,
    decreases required.len()-n,
{
    if n < required.len() { invalid_scope(required,n+1,all); }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out.is_ok() == scoped(required@,required.len() as int,indexed(all)).is_some(),
    out.is_ok() ==> Some(borrowed(&out->Ok_0)) == scoped(required@,required.len() as int,indexed(all)),
    out.is_err() ==> out == Err::<Scope<T>,&str>("invalid matrix prerequisite receipts"),
))]
fn project<'a, T: Wire>(
    required: &'a [T],
    all: &'a Table<T>,
) -> Result<Scope<'a, T>, &'static str> {
    let mut rows = Scope::<T>::new();
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_maps_equal!(borrowed(&rows),Map::<Seq<char>,T>::empty()); }
    let mut found = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            i <= required.len(), found <= i, borrowed(&rows).len() <= found,
            (found == i && borrowed(&rows).len() == i) == scoped(required@,i as int,indexed(all)).is_some(),
            found == i && borrowed(&rows).len() == i ==> scoped(required@,i as int,indexed(all)) == Some(borrowed(&rows)),
        decreases required.len()-i,
    ))]
    while i < required.len() {
        let Some(key) = required[i].string_value() else {
            #[cfg(verus_keep_ghost)]
            proof! { invalid_scope(required@,i+1,indexed(all)); }
            return Err("invalid matrix prerequisite receipts");
        };
        if !crate::publication_policy::lowercase_hex(key.as_bytes(), 64) {
            #[cfg(verus_keep_ghost)]
            proof! { invalid_scope(required@,i+1,indexed(all)); }
            return Err("invalid matrix prerequisite receipts");
        }
        if let Some(row) = T::lookup(all, key) {
            T::scope_insert(&mut rows, key, row);
            found += 1;
        }
        i += 1;
    }
    if !scoped_receipts(required.len(), found, T::scope_len(&rows)) {
        return Err("invalid matrix prerequisite receipts");
    }
    Ok(rows)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn planned<T: Wire>(plan:T, units:bool, item:T) -> Option<Seq<char>> {
    if units {
        if row_key(item) && plan.units().contains(item.string()->Some_0) { item.string() }
        else { None }
    } else {
        let lanes = plan.array("lanes"@);
        if item.number() is Some && lanes is Some && item.number()->Some_0 < lanes->Some_0.len() {
            Some(decimal(item.number()->Some_0))
        } else { None }
    }
}

// A job can use each known unit or lane only once.
spec fn checked<T:Wire>(plan:T,units:bool,values:Seq<T>,n:int) -> Option<Set<Seq<char>>>
    decreases n,
{
    if n <= 0 { Some(Set::empty()) }
    else {
        match (checked(plan,units,values,n-1),planned(plan,units,values[n-1])) {
            (Some(keys),Some(k)) => if keys.contains(k) { None } else { Some(keys.insert(k)) },
            _ => None,
        }
    }
}

spec fn pinned<T:Wire>(plan:T,source:Seq<char>,batch:T,phase:Seq<char>,values:Seq<T>) -> bool {
    &&& plan.field("kind"@) == Some("compiler"@)
    &&& hex(vstd::utf8::encode_utf8(source),40)
    &&& plan.field("source"@) == Some(source)
    &&& batch.phase() == Some(phase)
    &&& values.len() > 0
    &&& checked(plan,phase == "units"@,values,values.len() as int) is Some
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == pinned(*plan,source@,*batch,phase@,values@),
))]
fn matches_plan<T: Wire>(plan: &T, source: &str, batch: &T, phase: &str, values: &[T]) -> bool {
    let mut distinct = Keys::new();
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_sets_equal!(distinct.deep_view(), Set::<Seq<char>>::empty()); }
    let mut known = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= values.len(), known <= i, distinct.deep_view().len() <= i,
            (known == i && distinct.deep_view().len() == i) == checked(*plan,phase@ == "units"@,values@,i as int).is_some(),
            known == i && distinct.deep_view().len() == i ==> checked(*plan,phase@ == "units"@,values@,i as int) == Some(distinct.deep_view()),
        decreases values.len()-i,
    ))]
    while i < values.len() {
        let value = &values[i];
        if phase == "units" {
            if let Some(key) = value.string_value() {
                if crate::publication_policy::lowercase_hex(key.as_bytes(), 64) {
                    T::add_name(&mut distinct, key.to_owned());
                    if plan.unit(key).is_some() {
                        known += 1;
                    }
                }
            }
        } else if let Some(lane) = value.as_number() {
            T::add_name(&mut distinct, T::decimal_key(lane));
            if let Some(lanes) = plan.elements("lanes") {
                if lane < lanes.len() as u64 {
                    known += 1;
                }
            }
        }
        i += 1;
    }
    assignment(
        matches!(plan.string_field("kind"),Some(kind) if kind == "compiler")
            && crate::publication_policy::lowercase_hex(source.as_bytes(), 40)
            && matches!(plan.string_field("source"),Some(s) if s == source),
        matches!(batch.job_phase(),Some(p) if p == phase),
        values.len(),
        T::name_count(&distinct),
        known,
    )
}

// A read models one observation at the original call site. The write log
// records attempts, including failures. fs::write is not assumed atomic.
#[cfg(verus_keep_ghost)]
verus! {
trait MatrixFile<T: Wire> {

    spec fn groups(&self) -> Result<Vec<Group<T>>,T::Error>;
    spec fn bundle(&self) -> Result<Bundle<T>,T::Error>;
    spec fn plan(&self) -> Result<T,T::Error>;
    spec fn writes(&self) -> Seq<(Seq<u8>,Result<(),T::Error>)>;
    fn read_groups(&self) -> (r: Result<Vec<Group<T>>,T::Error>)
        ensures r == self.groups();
    fn read_bundle(&self) -> (r: Result<Bundle<T>,T::Error>)
        ensures r == self.bundle();
    fn read_plan(&self) -> (r: Result<T,T::Error>)
        ensures r == self.plan();
    fn write(&mut self, bytes:&[u8]) -> (r: Result<(),T::Error>)
        ensures final(self).writes() == old(self).writes().push((bytes@,r));
}
}

#[cfg(not(verus_keep_ghost))]
trait MatrixFile<T: Wire> {
    fn read_groups(&self) -> Result<Vec<Group<T>>, T::Error>;
    fn read_bundle(&self) -> Result<Bundle<T>, T::Error>;
    fn read_plan(&self) -> Result<T, T::Error>;
    fn write(&mut self, bytes: &[u8]) -> Result<(), T::Error>;
}

#[cfg(verus_keep_ghost)]
verus! {
type Output<E> = Seq<(Seq<u8>,Result<(),E>)>;

// Rejected inputs never reach fs::write. A failed write propagates its
// original error. Only a successful write makes the JSON result available.
spec fn written<T:Wire>(before: Output<T::Error>, after: Output<T::Error>,
    bytes:Seq<u8>, value:T, result:Result<T,T::Error>) -> bool {
    match result {
        Ok(actual) => actual == value && after == before.push((bytes,Ok(()))),
        Err(e) => after == before.push((bytes,Err(e))),
    }
}

spec fn composed<T:Wire>(input:Result<Vec<Group<T>>,T::Error>, before: Output<T::Error>,
    after:Output<T::Error>, result:Result<T,T::Error>) -> bool {
    match input {
        Err(e) => result == Err::<T,T::Error>(e) && after == before,
        Ok(groups) => if ready(groups@) is Err { result == Err::<T,T::Error>(ready(groups@)->Err_0) && after == before }
        else {
            let (jobs,batches,shared) = ready(groups@)->Ok_0;
            match T::bundle_bytes(batches,shared) {
                Err(e) => result == Err::<T,T::Error>(e) && after == before,
                Ok(data) => written(before,after,vstd::utf8::encode_utf8(data@),T::jobs_json(jobs),result),
            }
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(result => ensures
    composed(input.groups(),old(output).writes(),final(output).writes(),result),
))]
fn compose<T: Wire, F: MatrixFile<T>>(input: &F, output: &mut F) -> Result<T, T::Error> {
    let groups = input.read_groups()?;
    let (jobs, batches, shared) = assemble(groups)?;
    let data = T::wire_bundle(batches, shared)?;
    output.write(data.as_str().as_bytes())?;
    Ok(T::jobs_value(jobs))
}

#[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
    code == (if result.is_ok() { 0u8 } else { 1u8 }),
))]
fn print_result<T: Wire>(result: Result<T, T::Error>) -> u8 {
    match result {
        Ok(result) => {
            result.stdout();
            0
        }
        Err(error) => {
            T::stderr(&error);
            1
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn idle(len: Option<usize>) -> bool {
    len == None::<usize> || len == Some(0usize)
}

// Job syntax precedes bundle I/O. Cardinality, exclusivity, key equality
// and the requested (decimal batch, phase) all precede plan I/O.
spec fn dispatch_input<T: Wire>(input:Result<Bundle<T>,T::Error>) -> Result<(Bundle<T>,String,String),T::Error> {
    let jobs = T::assignment_input();
    let id = T::env_string("COMPILER_BATCH"@);
    let phase = T::env_string("COMPILER_BATCH_PHASE"@);
    let error = T::diagnostic("invalid compiler matrix dispatch"@);
    if jobs is Err { Err(jobs->Err_0) }
    else if id is Err { Err(id->Err_0) }
    else if phase is Err { Err(phase->Err_0) }
    else {
        let jobs = jobs->Ok_0@;
        let n = jobs.len() as int;
        let keys = names(jobs,n);
        let id = id->Ok_0;
        let phase = phase->Ok_0;
        if !jobs_ok(jobs,n) { Err(error) }
        else if input is Err { Err(input->Err_0) }
        else if 0 < n <= 256 && keys.len() == n && requested(jobs,id@,phase@,n)
            && idle(T::env_len("COMPILER_RECEIPTS"@)) && idle(T::env_len("COMPILER_RECEIPT_DIGEST"@))
            && keys == indexed(&input->Ok_0.batches).dom() {
            Ok((input->Ok_0,id,phase))
        } else { Err(error) }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok == idle(len)))]
fn unused(len: Option<usize>) -> bool {
    match len {
        None => true,
        Some(n) => n == 0,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
    out == dispatch_input(file.bundle()),
    out.is_ok() ==> indexed(&out->Ok_0.0.batches).contains_key(out->Ok_0.1@)
        && (out->Ok_0.2@ == "units"@ || out->Ok_0.2@ == "shards"@),
))]
fn select_bundle<T: Wire, F: MatrixFile<T>>(
    file: &F,
) -> Result<(Bundle<T>, String, String), T::Error> {
    let jobs = T::read_jobs()?;
    let id = T::variable("COMPILER_BATCH")?;
    let phase = T::variable("COMPILER_BATCH_PHASE")?;
    let exclusive = unused(T::os_length("COMPILER_RECEIPTS"))
        && unused(T::os_length("COMPILER_RECEIPT_DIGEST"));
    let (ids, selected) = match job_keys::<T>(jobs.as_slice(), id.as_str(), phase.as_str()) {
        Ok(keys) => keys,
        Err(error) => return Err(T::invalid(error)),
    };
    let bundle = file.read_bundle()?;
    if !dispatch(
        jobs.len(),
        T::name_count(&ids),
        T::index_len(&bundle.batches),
        selected,
        exclusive,
    ) || !T::same_keys(&ids, &bundle.batches)
    {
        return Err(T::invalid("invalid compiler matrix dispatch"));
    }
    Ok((bundle, id, phase))
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn projection<T:Wire>(plan:Result<T,T::Error>, input:Result<Bundle<T>,T::Error>)
    -> Result<(T,Vec<u8>),T::Error> {
    let dispatch = dispatch_input(input);
    let source = T::env_string("COMPILER_SOURCE"@);
    if dispatch is Err { Err(dispatch->Err_0) }
    else if plan is Err { Err(plan->Err_0) }
    else if source is Err { Err(source->Err_0) }
    else {
        let (bundle,id,phase) = dispatch->Ok_0;
        let batch = indexed(&bundle.batches)[id@];
        let values = batch.array("assignment"@);
        let keys = batch.array("receipts"@);
        let invalid = T::diagnostic("invalid matrix prerequisite receipts"@);
        if values is None { Err(T::diagnostic("missing matrix assignment"@)) }
        else if !pinned(plan->Ok_0,source->Ok_0@,batch,phase@,values->Some_0) {
            Err(T::diagnostic("compiler matrix assignment differs from pinned plan"@))
        } else if keys is None { Err(invalid) }
        else {
            match scoped(keys->Some_0,keys->Some_0.len() as int,indexed(&bundle.receipts)) {
                None => Err(invalid),
                Some(rows) => match T::receipt_bytes(rows) {
                    Err(e) => Err(e),
                    Ok(data) => Ok((T::selected_json(phase@,values->Some_0),data)),
                },
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(result => ensures
    match projection(plan.plan(),bundle.bundle()) {
        Err(e) => result == Err::<T,T::Error>(e) && final(receipts).writes() == old(receipts).writes(),
        Ok((value,data)) => written(old(receipts).writes(),final(receipts).writes(),data@,value,result),
    },
))]
fn select<T: Wire, F: MatrixFile<T>>(
    plan: &F,
    bundle: &F,
    receipts: &mut F,
) -> Result<T, T::Error> {
    let (bundle, id, phase) = select_bundle::<T, F>(bundle)?;
    let batch = T::lookup(&bundle.batches, id.as_str()).unwrap();
    let plan = plan.read_plan()?;
    let source = T::variable("COMPILER_SOURCE")?;
    let Some(values) = batch.elements("assignment") else {
        return Err(T::invalid("missing matrix assignment"));
    };
    if !matches_plan(&plan, source.as_str(), batch, phase.as_str(), values) {
        return Err(T::invalid(
            "compiler matrix assignment differs from pinned plan",
        ));
    }
    let Some(required) = batch.elements("receipts") else {
        return Err(T::invalid("invalid matrix prerequisite receipts"));
    };
    let rows = match project(required, &bundle.receipts) {
        Ok(rows) => rows,
        Err(error) => return Err(T::invalid(error)),
    };
    let data = T::wire_rows(&rows)?;
    receipts.write(data.as_slice())?;
    Ok(T::selected_value(phase.as_str(), values))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    pub(crate) use super::validate_dispatch;
    use super::*;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    impl Wire for Value {
        type Error = Box<dyn std::error::Error>;
        type Entries = std::collections::btree_map::IntoIter<String, Value>;
        // verus-boundary 9927e31696ecf96c809850c5b319469754062f18f2b1fdcdb0a6c8e96726345b Use staged_compiler::wire_json for the shared bundle encoding.
        fn wire_bundle(batches: Table<Self>, shared: Table<Self>) -> Result<String> {
            crate::staged_compiler::runtime::wire_json(
                &json!({"batches":batches,"receipts":shared}),
            )
        }
        // verus-boundary b383254f2c0ecdd34e03b18bf3cc928a402f890dd6db5c78037330cb3f2fa7ce Use serde_json::to_vec on the projected receipt map.
        fn wire_rows(rows: &Scope<Self>) -> Result<Vec<u8>> {
            Ok(serde_json::to_vec(rows)?)
        }
        // verus-boundary bfe517a1ae8149830245ee157c769fbf00867cceeb76eafc2df5ccd2965d03e7 Wrap ordered job values as a serde_json array.
        fn jobs_value(jobs: Vec<Self>) -> Self {
            Value::Array(jobs)
        }
        // verus-boundary 9d8cea57323595b02fdabc9cdf9c03be6ef712f761be7b82d8e46012d9211ab4 Encode the selected phase and assignment as serde_json.
        fn selected_value(phase: &str, values: &[Self]) -> Self {
            json!({"phase":phase,"assignment":values})
        }
        // verus-boundary 58094adba6a1a860f98db29bf932d1f13832b791bde891609d9bb9106832abc6 Read COMPILER_ASSIGNMENT and deserialize the original Job array.
        fn read_jobs() -> Result<Vec<Job>> {
            Ok(serde_json::from_str(&env::var("COMPILER_ASSIGNMENT")?)?)
        }
        // verus-boundary 60ea7221c51948af1694b05c88ea5e31216cecf04899465a13cd6187083efe66 Observe one UTF-8 environment variable or its OS error.
        fn variable(name: &str) -> Result<String> {
            Ok(env::var(name)?)
        }
        // verus-boundary 5a2ff1e06f10991de5bd84efda5885ad015f58905b73b7e41cf2d030cea948b1 Observe raw OS string length without a UTF-8 conversion.
        fn os_length(name: &str) -> Option<usize> {
            env::var_os(name).map(|v| v.len())
        }
        // verus-boundary 98649d6d819f0654b122730d445962f8ab03d8253fb1b9e56d7dff62f8fa5cd5 Print the successful serde_json value to standard output.
        fn stdout(&self) {
            println!("{self}");
        }
        // verus-boundary 3db32b36da981c9f8f16af2e8a2968c6b4de0081882757956fbd046f9a805d90 Print the matrix error to standard error.
        fn stderr(error: &Self::Error) {
            eprintln!("compiler matrix: {error}");
        }
        // verus-boundary eab1fc83910513d866177829fb13b947b57f21882fcab72b0b2389b8c27640c1 Assume u64::to_string uses decimal digits without padding.
        fn decimal_key(id: u64) -> String {
            id.to_string()
        }
        // verus-boundary c8c2eb529da3541ae9f6e6592fefdef321d13c5aff919852bd5b00317ee730c2 Assume std BTreeSet inserts by String content.
        fn add_name(keys: &mut Keys, key: String) {
            keys.insert(key);
        }
        // verus-boundary 1cb02e5267b1cdacc904f147941de962e696f24a84b0d4dab640c3b31ddb86ca Observe std BTreeSet cardinality by String content.
        fn name_count(keys: &Keys) -> usize {
            keys.len()
        }
        // verus-boundary db1af44363ec0a84e9eeee7dc91a88548f75ff1773b39cf596570878d1a43d2c Assume std ordered iterators compare String keys by content.
        fn same_keys(keys: &Keys, rows: &Table<Self>) -> bool {
            keys.iter().eq(rows.keys())
        }
        // verus-boundary 1abb0786385651d975063ede9e19d6f655a72608552261abdd1ebea15a1ef18c Borrow the serde_json string projection.
        fn string_value(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary a3126995a6214b35fd65a6580fcc651d5f54f710aa4792f1c5d8d8305a6a513d Project a named serde_json field as a string.
        fn string_field(&self, name: &str) -> Option<&str> {
            self[name].as_str()
        }
        // verus-boundary b6ec08fb7530a29a53fd15378222ab6cb2c908511edfe0c45aef3db88374f2a6 Borrow an array field from serde_json in wire order.
        fn elements(&self, name: &str) -> Option<&[Self]> {
            self[name].as_array().map(Vec::as_slice)
        }
        // verus-boundary 96ccc618400d15ad4d1d080be7bb9001ada0d00bbef75b941ee6703d5c298873 Observe serde_json lookup in compiler_dag.units.
        fn unit(&self, key: &str) -> Option<&Self> {
            self["compiler_dag"]["units"].get(key)
        }
        // verus-boundary a3ac994e9af2897e93ce71443391d7cee6617d6f5b5bb44dd06e08005340b45c Assume std map insertion uses borrowed string content.
        fn scope_insert<'a>(rows: &mut Scope<'a, Self>, key: &'a str, row: &'a Self) {
            rows.insert(key, row);
        }
        // verus-boundary 3b538f95a02ac007b957282cccb38fc2d5401cd64cde33e03076aa280a3f06c5 Read std map cardinality after borrowed key insertion.
        fn scope_len(rows: &Scope<Self>) -> usize {
            rows.len()
        }

        // verus-boundary ecb3d5697dd46864fa38a6ff2dc0606c0d2c3077ad6d3e21dbb5776ab18aa6c9 Observe std map cardinality by String content.
        fn index_len(rows: &Table<Self>) -> usize {
            rows.len()
        }
        // verus-boundary 091da49ab8a024249f96776c78a090080660f2b8cb609834f175e8632fe73a86 Assume std map lookup borrows str by content.
        fn lookup<'a>(rows: &'a Table<Self>, key: &str) -> Option<&'a Self> {
            rows.get(key)
        }
        // verus-boundary 73ea22ca58069c10340f1a230e5d6e102c37498c4e6cbe356d1e3ecc8a8b762c Observe std map iteration in sorted String key order.
        fn ordered(rows: Table<Self>) -> Self::Entries {
            rows.into_iter()
        }
        // verus-boundary 8c60089505c28f42dda57f4d17c1480bb00797ec50530c38595bb773ef19157d Consume one std map iterator entry or observe exhaustion.
        fn next_entry(it: &mut Self::Entries) -> Option<(String, Self)> {
            it.next()
        }
        // verus-boundary 9b103649b18fe67c7ab23afdb2e6a2aef08d6a574d11105498070553c300188f Observe serde_json object type.
        fn object(&self) -> bool {
            self.is_object()
        }
        // verus-boundary 6a9400ee85146b41c7c89b0dc30db076360cfaf8d854b112ad4eccdb3b9cce4f Assume serde_json equality on parsed receipt values.
        fn equal(&self, other: &Self) -> bool {
            self == other
        }
        // verus-boundary 005b9a9c4edd1d11b191f1dfed1dd95bff7b996617a963fa3b0e39b3b4b86adb Use std entry insertion after verified row agreement.
        fn retain_row(rows: &mut Table<Self>, key: String, row: Self) {
            rows.entry(key).or_insert(row);
        }
        // verus-boundary 7d48a0addc4d336d3501e2e691a697dc3bc70f9314bd79719e30a35e6e52a984 Encode the batch and phase as a serde_json job.
        fn job(id: u64, phase: &str) -> Self {
            json!({"batch":id,"phase":phase})
        }
        // verus-boundary d414ab3637dd8226bb16edc6ce7a256f391110d3a2291d5860e9a9a9c5b97093 Store the serde_json batch under its decimal std map key.
        fn record(
            batches: &mut Table<Self>,
            id: u64,
            phase: String,
            values: Vec<Self>,
            keys: Vec<String>,
        ) {
            batches.insert(
                id.to_string(),
                json!({"phase":phase,"assignment":values,"receipts":keys}),
            );
        }
        // verus-boundary 301debdbc2b3b37bfb037a8a402305515ab0dde2956f99efc64bf27c16fefcfd Box the verified diagnostic as a std error.
        fn invalid(message: &'static str) -> Self::Error {
            message.into()
        }
        // verus-boundary 5e7e4043bc86d4279d2f175ccb77231c25fbd096ae6cf5ad0b8ef5e9dc5c963b Format the conflicting receipt key as a std error.
        fn conflict(key: &str) -> Self::Error {
            format!("conflicting compiler receipts for {key}").into()
        }
    }

    impl MatrixValue for Value {
        // verus-boundary e21a1eeba0e973b8f08c8000788427fced5bd9a94f0811b22ef8428832a25534 Observe std BTreeMap membership by the decimal String from u64::to_string. Assume content equality. The verified caller rejects a duplicate.
        fn contains_batch(batches: &BTreeMap<String, Self>, id: u64) -> bool {
            batches.contains_key(&id.to_string())
        }
        // verus-boundary 55756103ac1cba220e921411891cc9d50122b44afb0af953aed88e2765603e5e Read the unsigned integer projection of serde_json's batch field. The caller checks presence, bounds and identity.
        fn batch_id(&self) -> Option<u64> {
            self["batch"].as_u64()
        }
        // verus-boundary 01e4b66cb7f12538f7100cd3624afecd22e2d60ec5f9c83252fa375a0eb884b8 Borrow the string projection of serde_json's phase field. The caller checks the two supported phases.
        fn job_phase(&self) -> Option<&str> {
            self["phase"].as_str()
        }
        // verus-boundary c60b3fb3d70491d387eae4d9fc9480540d06b9a042d78334f328c37f663e404a Borrow the UTF-8 bytes of a serde_json string if present. The caller checks its length and alphabet.
        fn as_text(&self) -> Option<&[u8]> {
            self.as_str().map(str::as_bytes)
        }
        // verus-boundary d394c39d41dd50e2e6adf9ba29761813ec96c00908f6a60e74016fbaa1f13eba Read serde_json's unsigned integer projection. The caller checks the safe integer limit.
        fn as_number(&self) -> Option<u64> {
            self.as_u64()
        }
        // verus-boundary f2d266d84566f004c02f4b7e87a55e4002f35bdd7599f40dd380d017ef6d36b8 Observe std BTreeSet::insert on the original serde_json serialized String. Assume insertion reports freshness by string content. The caller rejects duplicates.
        fn insert_json_key(&self, seen: &mut BTreeSet<String>) -> bool {
            seen.insert(self.to_string())
        }
    }

    #[cfg(test)]
    #[test]
    fn validate_dispatch_preserves_job_and_manifest_error_order() {
        let check = |batch, phase: &str, rows: &[Value]| {
            validate_dispatch(batch, phase, rows).map_err(|error| error.to_string())
        };
        let invalid = "invalid compiler dispatch matrix";
        let mut jobs: Vec<_> = (1..=256)
            .map(|batch| json!({"phase":"units","batch":batch}))
            .collect();
        assert_eq!(check(1, "matrix", &jobs), Ok(()));
        assert_eq!(check(2, "matrix", &jobs), Err(invalid.into()));
        assert_eq!(check(1, "matrix", &[]), Err(invalid.into()));
        jobs.push(json!({"phase":"shards","batch":257}));
        assert_eq!(check(1, "matrix", &jobs), Err(invalid.into()));
        let duplicate = [
            json!({"phase":"units","batch":3}),
            json!({"phase":"shards","batch":3}),
        ];
        assert_eq!(check(3, "matrix", &duplicate), Err(invalid.into()));
        for (job, error) in [
            (json!({"batch":3.0}), "missing compiler batch"),
            (
                json!({"batch":0,"phase":"units"}),
                "invalid compiler matrix job",
            ),
            (
                json!({"batch":9_007_199_254_740_992_u64,"phase":"shards"}),
                "invalid compiler matrix job",
            ),
            (
                json!({"batch":3,"phase":"matrix"}),
                "invalid compiler matrix job",
            ),
        ] {
            let mut rows = duplicate.to_vec();
            rows.push(job);
            assert_eq!(check(3, "matrix", &rows), Err(error.into()));
        }
        assert_eq!(
            check(0, "units", &[]),
            Err("invalid compiler dispatch batch".into())
        );
        assert_eq!(
            check(1, "other", &[]),
            Err("invalid compiler dispatch batch".into())
        );
        assert_eq!(
            check(1, "shards", &[]),
            Err("empty compiler matrix assignment".into())
        );
        assert_eq!(check(1, "units", &[json!("a".repeat(64))]), Ok(()));
        assert_eq!(check(9_007_199_254_740_991, "shards", &[json!(0)]), Ok(()));
        assert_eq!(
            check(1, "shards", &[json!(1), json!(1)]),
            Err("invalid compiler matrix assignment".into())
        );
    }

    #[cfg(test)]
    #[test]
    fn compose_checks_the_decimal_batch_key_before_its_assignment() {
        let mut batches = BTreeMap::from([("03".to_owned(), Value::Null)]);
        let invalid = Err("invalid compiler matrix batch numbers or phase");
        assert_eq!(validate_group(0, "units", &[], &batches), invalid);
        assert_eq!(
            validate_group(3, "units", &[], &batches),
            Err("empty compiler matrix assignment")
        );
        assert_eq!(validate_group(3, "shards", &[json!(0)], &batches), Ok(()));
        batches.insert("3".to_owned(), Value::Null);
        assert_eq!(validate_group(3, "shards", &[], &batches), invalid);
        assert_eq!(validate_group(3, "units", &[json!(0)], &batches), invalid);
    }

    #[cfg(test)]
    #[test]
    fn receipts_precede_the_manifest_limit_and_rejections_preserve_output() {
        let path = env::temp_dir().join(format!("matrix-check-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let input = path.join("groups");
        let output = path.join("bundle");
        fs::write(&output, b"earlier").unwrap();
        let key = "a".repeat(64);
        let mut rows: Vec<_> = (1..=257).map(|n| json!([n, "shards", [0], {}])).collect();
        rows[0][3] = json!({&key:{"id":1}});
        let reject = |rows: &[Value], expected: &str| {
            fs::write(&input, serde_json::to_vec(rows).unwrap()).unwrap();
            let error =
                compose::<Value, _>(&File(input.as_os_str()), &mut File(output.as_os_str()))
                    .unwrap_err();
            assert_eq!(error.to_string(), expected);
            assert_eq!(fs::read(&output).unwrap(), b"earlier");
        };
        rows[256][3] = json!({&key:{"id":2}});
        reject(&rows, &format!("conflicting compiler receipts for {key}"));
        rows[256][3] = json!({&key:null});
        reject(&rows, "invalid matrix prerequisite receipts");
        rows[256][3] = rows[0][3].clone();
        reject(
            &rows,
            "a compiler matrix requires 1 to 256 distinct batches",
        );
        rows[256][0] = json!(1);
        rows[256][2] = json!([]);
        reject(&rows, "invalid compiler matrix batch numbers or phase");
        fs::write(&input, b"[[1,\"shards\",[0],{}]]").unwrap();
        let err =
            compose::<Value, _>(&File(input.as_os_str()), &mut File(path.as_os_str())).unwrap_err();
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::IsADirectory
        );
        fs::remove_dir_all(path).unwrap();
    }

    #[cfg(test)]
    #[test]
    fn equal_receipts_keep_the_first_serialized_row() {
        let key = "e".repeat(64);
        // serde_json compares signed zeros equal. Their wire bytes differ.
        for (first, second) in [(-0.0, 0.0), (0.0, -0.0)] {
            let row = json!({"x":first});
            let other = json!({"x":second});
            assert_eq!(row, other);
            assert_ne!(row.to_string(), other.to_string());
            let groups = json!([[1,"shards",[0],{&key:row}],[2,"shards",[1],{&key:other}]]);
            let (_, batches, shared) =
                assemble::<Value>(serde_json::from_value(groups).unwrap()).unwrap();
            let data = Value::wire_bundle(batches, shared).unwrap();
            let bundle: Value = serde_json::from_str(&data).unwrap();
            assert_eq!(bundle["receipts"][&key].to_string(), row.to_string());
        }
    }

    // Run the test itself with isolated environment variables. This avoids
    // mutating process-wide state while other tests are reading it.
    #[cfg(test)]
    #[test]
    fn select_reports_the_first_failure_and_preserves_prior_receipts() {
        let source = "a".repeat(40);
        if env::var_os("TEST_MATRIX_SELECTION").is_none() {
            let child = std::process::Command::new(env::current_exe().unwrap())
                .env_clear()
                .env("TMPDIR", env::temp_dir())
                .env("TEST_MATRIX_SELECTION", "1")
                .env("COMPILER_BATCH", "5")
                .env("COMPILER_BATCH_PHASE", "shards")
                .env("COMPILER_SOURCE", &source)
                .env("COMPILER_ASSIGNMENT", r#"[{"batch":5,"phase":"shards"}]"#)
                .args([
                    "--exact",
                    "compiler_matrix::runtime::select_reports_the_first_failure_and_preserves_prior_receipts",
                    "--nocapture",
                ])
                .output()
                .unwrap();
            assert!(child.status.success(), "{child:?}");
            assert!(
                String::from_utf8_lossy(&child.stdout).contains("1 passed"),
                "{child:?}"
            );
            return;
        }
        let dir = env::temp_dir().join(format!("matrix-select-{}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        let bundle = dir.join("bundle");
        let plan = dir.join("plan");
        let out = dir.join("receipts");
        fs::write(&out, b"previous").unwrap();
        let reject = |batches: Value, expected: &str| {
            fs::write(
                &bundle,
                serde_json::to_vec(&json!({"batches":batches,"receipts":{}})).unwrap(),
            )
            .unwrap();
            let err = select::<Value, _>(
                &File(plan.as_os_str()),
                &File(bundle.as_os_str()),
                &mut File(out.as_os_str()),
            )
            .unwrap_err();
            assert_eq!(err.to_string(), expected);
            assert_eq!(fs::read(&out).unwrap(), b"previous");
        };
        // A different key with the right cardinality must fail before opening the plan.
        reject(json!({"05":{}}), "invalid compiler matrix dispatch");
        fs::write(&plan, b"{}").unwrap();
        reject(json!({"5":{}}), "missing matrix assignment");
        reject(
            json!({"5":{"phase":"shards","assignment":[0]}}),
            "compiler matrix assignment differs from pinned plan",
        );
        fs::write(
            &plan,
            json!({"kind":"compiler","source":source,"lanes":[[]]}).to_string(),
        )
        .unwrap();
        reject(
            json!({"5":{"phase":"shards","assignment":[0]}}),
            "invalid matrix prerequisite receipts",
        );
        reject(
            json!({"5":{"phase":"shards","assignment":[0,0],"receipts":[]}}),
            "compiler matrix assignment differs from pinned plan",
        );
        fs::write(
            &bundle,
            r#"{"batches":{"5":{"phase":"shards","assignment":[0],"receipts":[]}},"receipts":{}}"#,
        )
        .unwrap();
        let err = select::<Value, _>(
            &File(plan.as_os_str()),
            &File(bundle.as_os_str()),
            &mut File(dir.as_os_str()),
        )
        .unwrap_err();
        assert_eq!(
            err.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::IsADirectory
        );
        fs::remove_dir_all(dir).unwrap();
    }

    struct File<'a>(&'a OsStr);
    impl MatrixFile<Value> for File<'_> {
        // verus-boundary dc2ad7ac5efa8a8739487ba2e961708bc2c5ed998b3c326839c07b9c3c75625d Read and deserialize groups from the input file.
        fn read_groups(&self) -> Result<Vec<Group<Value>>> {
            Ok(serde_json::from_slice(&fs::read(self.0)?)?)
        }
        // verus-boundary a9b54fddcf2107324c3aaea5d374e14d6f86778ddab9bdbec940a15b2a2c6312 Read and deserialize the shared batch and receipt maps.
        fn read_bundle(&self) -> Result<Bundle<Value>> {
            Ok(serde_json::from_slice(&fs::read(self.0)?)?)
        }
        // verus-boundary e092a7f54149f868c62c3726a515b9ee07b338a1adabbec8f452a6cb8bb7d62b Read the pinned plan as a serde_json value.
        fn read_plan(&self) -> Result<Value> {
            Ok(serde_json::from_slice(&fs::read(self.0)?)?)
        }
        // verus-boundary 41fae6ea39e62710fcc8a8d4cb813adaf2a442729152fbd2fd8ea028fc116045 Attempt fs::write with the verified byte slice and return its status.
        fn write(&mut self, bytes: &[u8]) -> Result<()> {
            Ok(fs::write(self.0, bytes)?)
        }
    }

    // verus-boundary cafb8c395fc2064fa0b37482e2183250ac2946ff963ca1991bde86e918b5ee15 Bind OS file names and convert the verified compose status to ExitCode.
    pub fn build(input: &OsStr, output: &OsStr) -> ExitCode {
        ExitCode::from(print_result(compose::<Value, _>(
            &File(input),
            &mut File(output),
        )))
    }

    // verus-boundary 08f0eb7b322288898e1347519ce93ed78c596bd5f89e90a314e51c4f84f84eb4 Bind OS file names and convert the verified select status to ExitCode.
    pub fn run(plan: &OsStr, bundle: &OsStr, receipts: &OsStr) -> ExitCode {
        ExitCode::from(print_result(select::<Value, _>(
            &File(plan),
            &File(bundle),
            &mut File(receipts),
        )))
    }
}
