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
pub(crate) trait MatrixValue {
    spec fn text(&self) -> Option<Seq<u8>>;
    spec fn number(&self) -> Option<u64>;
    spec fn key(&self) -> Seq<char>;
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
pub(crate) trait MatrixValue {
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

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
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

    pub(crate) fn validate_dispatch(batch: u64, phase: &str, assignment: &[Value]) -> Result<()> {
        if phase == "matrix" {
            let mut ids = BTreeSet::new();
            for job in assignment {
                let id = job["batch"].as_u64().ok_or("missing compiler batch")?;
                if !valid_job(id, job["phase"] == "units", job["phase"] == "shards") {
                    return Err("invalid compiler matrix job".into());
                }
                ids.insert(id);
            }
            if !manifest(assignment.len(), ids.len()) || assignment[0]["batch"] != batch {
                return Err("invalid compiler dispatch matrix".into());
            }
        } else {
            if !valid_job(batch, phase == "units", phase == "shards") {
                return Err("invalid compiler dispatch batch".into());
            }
            validate_values(phase, assignment)?;
        }
        Ok(())
    }

    fn compose(input: &OsStr, output: &OsStr) -> Result<Value> {
        let groups: Vec<Group> = serde_json::from_slice(&fs::read(input)?)?;
        let mut jobs = Vec::new();
        let mut batches = BTreeMap::new();
        let mut shared = BTreeMap::<String, Value>::new();
        for (id, phase, values, receipts) in groups {
            if !valid_job(id, phase == "units", phase == "shards")
                || batches.contains_key(&id.to_string())
            {
                return Err("invalid compiler matrix batch numbers or phase".into());
            }
            validate_values(&phase, &values)?;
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
