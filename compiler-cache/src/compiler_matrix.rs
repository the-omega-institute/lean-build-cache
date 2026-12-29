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

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    pub(crate) use super::validate_dispatch;
    use super::*;
    use crate::publication_policy::lowercase_hex;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    #[derive(Deserialize)]
    struct Job {
        batch: u64,
        phase: String,
    }

    #[derive(Deserialize)]
    struct Bundle {
        batches: BTreeMap<String, Value>,
        receipts: BTreeMap<String, Value>,
    }

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    type Group = (u64, String, Vec<Value>, BTreeMap<String, Value>);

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

    fn compose(input: &OsStr, output: &OsStr) -> Result<Value> {
        let groups: Vec<Group> = serde_json::from_slice(&fs::read(input)?)?;
        let mut jobs = Vec::new();
        let mut batches = BTreeMap::new();
        let mut shared = BTreeMap::<String, Value>::new();
        for (id, phase, values, receipts) in groups {
            validate_group(id, &phase, &values, &batches)?;
            let mut keys = Vec::new();
            for (key, row) in receipts {
                if !lowercase_hex(key.as_bytes(), 64) || !row.is_object() {
                    return Err("invalid matrix prerequisite receipts".into());
                }
                let previous = shared.get(&key);
                if !compatible_receipt(previous.is_some(), previous == Some(&row)) {
                    return Err(format!("conflicting compiler receipts for {key}").into());
                }
                keys.push(key.clone());
                shared.entry(key).or_insert(row);
            }
            jobs.push(json!({"batch":id,"phase":phase}));
            batches.insert(
                id.to_string(),
                json!({"phase":phase,"assignment":values,"receipts":keys}),
            );
        }
        if !manifest(jobs.len(), batches.len()) {
            return Err("a compiler matrix requires 1 to 256 distinct batches".into());
        }
        let data = crate::staged_compiler::runtime::wire_json(
            &json!({"batches":batches,"receipts":shared}),
        )?;
        fs::write(output, data)?;
        Ok(Value::Array(jobs))
    }

    pub fn build(input: &OsStr, output: &OsStr) -> ExitCode {
        print_result(compose(input, output))
    }

    fn select(plan: &OsStr, bundle: &OsStr, receipts: &OsStr) -> Result<Value> {
        let jobs: Vec<Job> = serde_json::from_str(&env::var("COMPILER_ASSIGNMENT")?)?;
        let id = env::var("COMPILER_BATCH")?;
        let phase = env::var("COMPILER_BATCH_PHASE")?;
        let exclusive = ["COMPILER_RECEIPTS", "COMPILER_RECEIPT_DIGEST"]
            .iter()
            .all(|key| env::var_os(key).is_none_or(|v| v.is_empty()));
        let mut ids = BTreeSet::new();
        let mut selected = false;
        for job in &jobs {
            if !valid_job(job.batch, job.phase == "units", job.phase == "shards") {
                return Err("invalid compiler matrix dispatch".into());
            }
            let key = job.batch.to_string();
            selected |= key == id && job.phase == phase;
            ids.insert(key);
        }
        let bundle: Bundle = serde_json::from_slice(&fs::read(bundle)?)?;
        if !dispatch(
            jobs.len(),
            ids.len(),
            bundle.batches.len(),
            selected,
            exclusive,
        ) || !ids.iter().eq(bundle.batches.keys())
        {
            return Err("invalid compiler matrix dispatch".into());
        }
        let batch = &bundle.batches[&id];
        let plan: Value = serde_json::from_slice(&fs::read(plan)?)?;
        let source = env::var("COMPILER_SOURCE")?;
        let values = batch["assignment"]
            .as_array()
            .ok_or("missing matrix assignment")?;
        let mut distinct = BTreeSet::new();
        let mut known = 0;
        for value in values {
            if phase == "units" {
                if let Some(key) = value
                    .as_str()
                    .filter(|key| lowercase_hex(key.as_bytes(), 64))
                {
                    distinct.insert(key.to_owned());
                    if plan["compiler_dag"]["units"].get(key).is_some() {
                        known += 1;
                    }
                }
            } else if let Some(lane) = value.as_u64() {
                distinct.insert(lane.to_string());
                if plan["lanes"]
                    .as_array()
                    .is_some_and(|lanes| lane < lanes.len() as u64)
                {
                    known += 1;
                }
            }
        }
        if !assignment(
            plan["kind"] == "compiler"
                && lowercase_hex(source.as_bytes(), 40)
                && plan["source"] == source,
            batch["phase"] == phase,
            values.len(),
            distinct.len(),
            known,
        ) {
            return Err("compiler matrix assignment differs from pinned plan".into());
        }
        let required = batch["receipts"]
            .as_array()
            .ok_or("invalid matrix prerequisite receipts")?;
        let mut rows = BTreeMap::new();
        let mut found = 0;
        for key in required {
            let Some(key) = key.as_str().filter(|k| lowercase_hex(k.as_bytes(), 64)) else {
                return Err("invalid matrix prerequisite receipts".into());
            };
            if let Some(row) = bundle.receipts.get(key) {
                rows.insert(key, row);
                found += 1;
            }
        }
        if !scoped_receipts(required.len(), found, rows.len()) {
            return Err("invalid matrix prerequisite receipts".into());
        }
        fs::write(receipts, serde_json::to_vec(&rows)?)?;
        Ok(json!({"phase":phase,"assignment":values}))
    }

    pub fn run(plan: &OsStr, bundle: &OsStr, receipts: &OsStr) -> ExitCode {
        print_result(select(plan, bundle, receipts))
    }

    fn print_result(result: Result<Value>) -> ExitCode {
        match result {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("compiler matrix: {err}");
                ExitCode::FAILURE
            }
        }
    }
}
