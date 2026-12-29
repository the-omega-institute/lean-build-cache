//! Apache-2.0. Port of .github/scripts/compiler-release-coordinator.py at
//! 22368a348c494f2659568ee1ad264788e1609cbf. The reader, scheduler and verifier
//! come from the same installed compiler-cache package as this executable.
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
        pub directory: Option<PathBuf>,
        pub pending: Option<PathBuf>,
        pub max_active: Option<u64>,
        pub units_per_batch: u64,
        pub shards_per_batch: u64,
    }

    pub fn parse(args: impl IntoIterator<Item = impl AsRef<str>>) -> Result<Options> {
        let mut args = args.into_iter();
        let (mut plan, mut directory, mut pending) = (None, None, None);
        let (mut prepare_only, mut matrix) = (false, false);
        let (mut max_active, mut units_per_batch, mut shards_per_batch) = (None, 3, 1);
        while let Some(arg) = args.next() {
            let raw = arg.as_ref();
            match raw {
                "--prepare-only" => {
                    prepare_only = true;
                    continue;
                }
                "--matrix" => {
                    matrix = true;
                    continue;
                }
                _ => {}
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
            match flag {
                "--plan" => plan = Some(PathBuf::from(value)),
                "--directory" => directory = Some(PathBuf::from(value)),
                "--pending" => pending = Some(PathBuf::from(value)),
                "--max-active" | "--units-per-batch" | "--shards-per-batch" => {
                    let n = value.trim().parse::<u64>()?;
                    if !positive(n) {
                        return Err("expected a positive integer".into());
                    }
                    match flag {
                        "--max-active" => max_active = Some(n),
                        "--units-per-batch" => units_per_batch = n,
                        _ => shards_per_batch = n,
                    }
                }
                _ => return Err(format!("unrecognized argument {flag}").into()),
            }
        }
        if !valid_inputs(
            plan.is_some(),
            prepare_only,
            directory.is_some(),
            pending.is_some(),
        ) {
            return Err(if plan.is_none() {
                "expected --plan"
            } else if prepare_only {
                "--prepare-only requires --directory"
            } else {
                "dispatch requires --pending"
            }
            .into());
        }
        Ok(Options {
            plan: plan.unwrap(),
            prepare_only,
            matrix,
            directory,
            pending,
            max_active,
            units_per_batch,
            shards_per_batch,
        })
    }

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
        if let Some(resume) = resume {
            let pair: Value = serde_json::from_slice(&run(operation, plan, &["--resume"])?)?;
            let pending = pair.get("pending").ok_or("missing pending")?;
            let resumed = pair.get("resume_plan").ok_or("missing resume_plan")?;
            fs::write(resume, serde_json::to_vec(resumed)?)?;
            fs::write(output, serde_json::to_vec(pending)?)?;
        } else {
            fs::write(output, run(operation, plan, &[])?)?;
        }
        Ok(())
    }

    fn publication() -> Result<Command> {
        Ok(Command::new(
            env::current_exe()?.with_file_name("trureturing-compiler-publication"),
        ))
    }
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

    fn execute(opts: Options) -> Result<()> {
        if let Some(directory) = &opts.directory {
            fs::create_dir_all(directory)?;
            return cache(
                "compiler-pending-shards",
                &opts.plan,
                &directory.join("pending.json"),
                Some(&directory.join("module-plan.json")),
                reader,
            );
        }
        Err("dispatch requires the coordinator transport".into())
    }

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

    fn object(v: &Value) -> Result<&Rows> {
        v.as_object()
            .ok_or_else(|| "expected a compiler object".into())
    }
    fn array(v: &Value) -> Result<&Vec<Value>> {
        v.as_array()
            .ok_or_else(|| "expected a compiler list".into())
    }
    fn unit(v: &Value) -> Result<&str> {
        v.as_str().ok_or_else(|| "invalid compiler unit".into())
    }
    fn lane(v: &Value) -> Result<u64> {
        v.as_u64().ok_or_else(|| "invalid compiler lane".into())
    }

    pub fn admission(plan: &Value, query: &mut Query<'_>) -> Result<()> {
        query(
            "check-compiler-release",
            &json!({"kind":plan["kind"],"version":plan["version"],"source":plan["source"]}),
        )?;
        Ok(())
    }

    pub struct Schedule<'a> {
        pub plan: &'a Value,
        units: &'a Rows,
        required: Keys,
        pub receipts: Rows,
        pub waiting: Keys,
        pub lanes: Lanes,
        pub finished: Lanes,
        lane_units: Rows,
        graph: Rows,
    }

    impl<'a> Schedule<'a> {
        pub fn new(
            plan: &'a Value,
            mut pending: Value,
            receipts: Value,
            query: &mut Query<'_>,
        ) -> Result<Self> {
            let units = object(&plan["compiler_dag"]["units"])?;
            let count = array(&plan["lanes"])?.len() as u64;
            query(
                "check-compiler-schedule",
                &json!({"units":units,"lane_count":count,"pending":pending,"receipts":receipts}),
            )?;
            let required: Keys = serde_json::from_value(pending["units"].take())?;
            let lanes: Lanes = serde_json::from_value(pending["lanes"].take())?;
            let lane_units = serde_json::from_value(pending["lane_units"].take())?;
            let receipts: Rows = serde_json::from_value(receipts)?;
            let waiting = required
                .iter()
                .filter(|k| !receipts.contains_key(*k))
                .cloned()
                .collect();
            let finished = (0..count).filter(|i| !lanes.contains(i)).collect();
            let mut graph = Rows::new();
            for k in &required {
                let u = units.get(k).ok_or("unknown pending unit")?;
                graph.insert(k.clone(), json!({"rank":u["rank"],"deps":u["deps"]}));
            }
            Ok(Self {
                plan,
                units,
                required,
                receipts,
                waiting,
                lanes,
                finished,
                lane_units,
                graph,
            })
        }

        fn request(&self) -> Value {
            let lanes: Rows = self
                .lanes
                .iter()
                .map(|i| i.to_string())
                .map(|s| (s.clone(), self.lane_units[&s].clone()))
                .collect();
            json!({"units":self.graph,"waiting":self.waiting,"received":self.receipts.keys().collect::<Vec<_>>(),"lanes":lanes})
        }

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
            let mut projected = Vec::with_capacity(groups.len());
            for chunk in groups.chunks(256) {
                request["groups"] = json!(chunk);
                let scopes = query("compiler-receipt-scopes", &request)?;
                let scopes = array(&scopes)?;
                if !complete_scopes(chunk.len(), scopes.len()) {
                    return Err("incomplete compiler receipt scopes".into());
                }
                for keys in scopes {
                    let mut scope = Rows::new();
                    for value in array(keys)? {
                        let k = unit(value)?;
                        if !valid_scope(self.receipts.contains_key(k), !scope.contains_key(k)) {
                            return Err("invalid compiler receipt scope".into());
                        }
                        scope.insert(k.to_string(), self.receipts[k].clone());
                    }
                    projected.push(Value::Object(scope));
                }
            }
            Ok(projected)
        }

        pub fn assign(
            &mut self,
            serial: u64,
            groups: Vec<Group>,
            scopes: Vec<Value>,
        ) -> Result<Vec<Assignment>> {
            if !complete_scopes(groups.len(), scopes.len()) {
                return Err("incomplete compiler receipt scopes".into());
            }
            let mut assignments = Vec::new();
            for (idx, ((phase, values), scope)) in groups.into_iter().zip(scopes).enumerate() {
                for v in &values {
                    if phase == "shards" {
                        self.lanes.remove(&lane(v)?);
                    } else {
                        self.waiting.remove(unit(v)?);
                    }
                }
                assignments.push((
                    serial
                        .checked_add(idx as u64 + 1)
                        .ok_or("batch id overflow")?,
                    phase,
                    values,
                    scope,
                ));
            }
            Ok(assignments)
        }

        pub fn accept(
            &mut self,
            phase: &str,
            assignment: &[Value],
            result: Value,
            query: &mut Query<'_>,
        ) -> Result<()> {
            let units: Rows = assignment
                .iter()
                .filter_map(Value::as_str)
                .filter_map(|k| self.units.get(k).map(|row| (k.to_owned(), row.clone())))
                .collect();
            query(
                "check-compiler-batch",
                &json!({"phase":phase,"assignment":assignment,"units":units,"receipts":result}),
            )?;
            if phase == "shards" {
                self.finished
                    .extend(assignment.iter().map(lane).collect::<Result<Vec<_>>>()?);
            } else {
                self.receipts.extend(object(&result)?.clone());
            }
            Ok(())
        }
    }
}
#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    runtime::entry()
}
