//! Compiler archive candidates and import invalidation before DAG scheduling.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept == (!unusable && !extra && !shared && !plugin)
))]
fn fallback(unusable: bool, extra: bool, shared: bool, plugin: bool) -> bool {
    !unusable && !extra && !shared && !plugin
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (!cold && same_archive)
))]
fn accepted(cold: bool, same_archive: bool) -> bool {
    !cold && same_archive
}

#[cfg_attr(verus_keep_ghost, verus_spec(cold => ensures
    cold == (direct || dependency)
))]
fn propagate(direct: bool, dependency: bool) -> bool {
    direct || dependency
}

use crate::staged_compiler::IndexFields;

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match row.at(k@).as_name() {
        None => out matches Err(message) && message@ == "missing "@ + k@,
        Some(s) => out == Ok(s),
    },
))]
fn field<'a, V: IndexFields>(row: &'a V, k: &str) -> Result<&'a str, String> {
    match row.text_field(k) {
        Some(s) => Ok(s),
        None => {
            let mut message = String::new();
            message.push_str("missing ");
            message.push_str(k);
            Err(message)
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match row.at("version"@).as_name() {
        None => out matches Err(e) && e@ == "missing "@ + "version"@,
        Some(tag) => match row.at("asset"@).as_name() {
            None => out matches Err(e) && e@ == "missing "@ + "asset"@,
            Some(asset) => out matches Ok(key) && key@ == tag@ + "/"@ + asset@,
        },
    },
))]
fn address<V: IndexFields>(row: &V) -> Result<String, String> {
    let version = field(row, "version")?;
    let asset = field(row, "asset")?;
    let mut key = String::new();
    key.push_str(version);
    key.push_str("/");
    key.push_str(asset);
    Ok(key)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::compiler_archive::runtime::inspect;
    use crate::compiler_imports::runtime::{classify_graph, valid_record};
    use crate::module_promotion::runtime::{Catalogs, validate_base};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsStr,
        fs,
        os::unix::fs::DirBuilderExt,
        path::PathBuf,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Rows = BTreeMap<String, Value>;
    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        plan: Value,
        base: Value,
        modules: Rows,
    }

    fn dependencies(targets: &Rows, modules: &Rows) -> Result<(Graph, Names, Names)> {
        let mut graph = Graph::new();
        let mut facades = Names::new();
        for (n, r) in targets {
            let mut deps: Names = serde_json::from_value(r["deps"].clone())?;
            let m = modules.get(n).ok_or("missing compiler module")?;
            if m["conditional_backends"] == true {
                deps.insert("OmegaBuild.Plan".to_owned());
            }
            if m["extra_builds"].as_array().is_some_and(|a| a.len() == 2) {
                facades.insert(n.clone());
            }
            if deps.iter().any(|d| !targets.contains_key(d)) {
                return Err("unknown compiler dependency".into());
            }
            graph.insert(n.clone(), deps);
        }
        let basis: Names = targets
            .keys()
            .filter(|n| {
                !facades.is_empty()
                    && matches!(n.split('.').next(), Some("OmegaInit" | "OmegaMathlib"))
            })
            .cloned()
            .collect();
        let mut foundation = Names::new();
        let mut todo: Vec<_> = basis.iter().cloned().collect();
        while let Some(n) = todo.pop() {
            if foundation.insert(n.clone()) {
                todo.extend(graph[&n].iter().cloned());
            }
        }
        for n in facades.difference(&foundation) {
            graph
                .get_mut(n)
                .ok_or("missing facade")?
                .extend(basis.iter().cloned());
        }
        Ok((graph, basis, foundation))
    }

    fn invalidate(graph: &Graph, cold: &mut Names) -> Result<()> {
        let mut remaining = BTreeMap::new();
        let mut ready = Vec::new();
        let mut children: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for (name, deps) in graph {
            remaining.insert(name, deps.len());
            if deps.is_empty() {
                ready.push(name);
            }
            for d in deps {
                children.entry(d).or_default().push(name);
            }
        }
        let mut visited = 0;
        while let Some(n) = ready.pop() {
            if propagate(cold.contains(n), graph[n].iter().any(|d| cold.contains(d))) {
                cold.insert(n.clone());
            }
            visited += 1;
            if let Some(next) = children.get(n) {
                for child in next {
                    let count = remaining.get_mut(child).ok_or("missing compiler node")?;
                    *count -= 1;
                    if *count == 0 {
                        ready.push(*child);
                    }
                }
            }
        }
        if visited != graph.len() {
            return Err("cyclic compiler imports".into());
        }
        Ok(())
    }

    struct Scratch(PathBuf);
    impl Drop for Scratch {
        // verus-boundary d95ef87b26a3a2c072150e1a4f9996f7c3335e62fce947c0982d0e6598c2d654 Ask the OS to delete the private selection directory on scope exit, including the error path. Drop cannot return cleanup errors.
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn inspect_rows(rows: &Rows, modules: &Rows, catalogs: &mut Catalogs) -> Result<Rows> {
        let mut records = Rows::new();
        let mut pending: BTreeMap<&str, Vec<(&String, &Value, Names)>> = BTreeMap::new();
        for (key, row) in rows {
            if row["version"] == "actions-cache" {
                continue;
            }
            let sha = field(row, "sha256")?;
            let mut names: Names = serde_json::from_value(row["members"].clone())?;
            names.retain(|n| modules.contains_key(n));
            let evidence = &row["compiler_evidence"];
            if evidence["archive"] == sha
                && evidence["modules"].is_object()
                && names.iter().all(|n| {
                    evidence["modules"]
                        .get(n)
                        .is_some_and(|r| r.is_null() || valid_record(r))
                })
            {
                records.insert(key.clone(), evidence["modules"].clone());
            } else {
                pending.entry(sha).or_default().push((key, row, names));
            }
        }
        if pending.is_empty() {
            return Ok(records);
        }
        let path = env::temp_dir().join(format!("compiler-selection-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        let dir = Scratch(path);
        let file = dir.0.join("archive");
        for (sha, entries) in pending {
            let row = entries[0].1;
            let selected: Rows = entries
                .iter()
                .flat_map(|(_, _, names)| names.iter())
                .map(|n| (n.clone(), modules[n].clone()))
                .collect();
            catalogs.fetch_compiler(row, &file)?;
            let evidence = inspect(
                json!({"archive":file,"sha256":sha,"members":row["members"],"modules":selected}),
            )?;
            fs::remove_file(&file)?;
            for (key, _, names) in entries {
                let mut subset = Rows::new();
                for n in names {
                    let v = evidence["modules"]
                        .get(&n)
                        .ok_or("incomplete compiler evidence")?;
                    subset.insert(n, v.clone());
                }
                records.insert(key.clone(), json!(subset));
            }
        }
        Ok(records)
    }

    // verus-boundary 38cd47bc87342cbe1294fcbd061b9b7d477879284283a226f5b2c58a8220b7c1 Decode serde_json module rows, preserving the original deserialization error, and pass the typed request to select.
    pub(crate) fn selection(plan: Value, base: Value, modules: &Value) -> Result<Value> {
        select(Request {
            plan,
            base,
            modules: serde_json::from_value(modules.clone())?,
        })
    }

    fn select(req: Request) -> Result<Value> {
        let Request {
            mut plan,
            base,
            modules,
        } = req;
        if plan["kind"] != "compiler" || plan["historical_index"] == true {
            return Err("expected current compiler plan".into());
        }
        validate_base(&base, "compiler")?;
        let targets: Rows = serde_json::from_value(plan["targets"].clone())?;
        let (graph, basis, foundation) = dependencies(&targets, &modules)?;
        let mut inherited: Rows = serde_json::from_value(plan["inherited"].clone())?;
        let mut catalogs = Catalogs::default();
        let prior = if base.is_null() {
            Rows::new()
        } else {
            catalogs.confirm(&serde_json::from_value(base["shards"].clone())?, false)?
        };
        let mut rows = Rows::new();
        let mut owners = BTreeMap::<String, String>::new();
        let mut historical = BTreeMap::new();
        for (group, row) in &inherited {
            let key = address(row)?;
            let members: Vec<String> = serde_json::from_value(row["members"].clone())?;
            if members.is_empty() {
                return Err("empty inherited shard".into());
            }
            for n in members {
                if targets.get(&n).is_none_or(|t| t["shard"] != *group)
                    || owners.insert(n, key.clone()).is_some()
                {
                    return Err("inconsistent inherited ownership".into());
                }
            }
            rows.insert(key, row.clone());
        }
        let previous = |name: &str| {
            base["targets"][name]["shard"]
                .as_str()
                .and_then(|group| prior.get(group))
        };
        for (name, t) in &targets {
            let Some(row) = previous(name) else { continue };
            let old = &base["targets"][name];
            if old.get("compiler_input").unwrap_or(&old["key"]) != &t["key"] {
                continue;
            }
            let key = address(row)?;
            historical.insert(name.clone(), key.clone());
            if !owners.contains_key(name) {
                owners.insert(name.clone(), key.clone());
                rows.insert(key, row.clone());
            }
        }
        let mut unusable = BTreeSet::new();
        let mut cold = Names::new();
        if base["compiler_imports_verified"] == 1 || base["compiler_imports_verified"] == true {
            for name in targets.keys() {
                if !owners.contains_key(name) || owners.get(name) != historical.get(name) {
                    cold.insert(name.clone());
                }
            }
        } else {
            let inspected = inspect_rows(&rows, &modules, &mut catalogs)?;
            let mut records = Rows::new();
            for (name, key) in &owners {
                let Some(by_name) = inspected.get(key) else {
                    continue;
                };
                let record = &by_name[name];
                if record.is_null() {
                    unusable.insert((name.clone(), field(&rows[key], "sha256")?.to_owned()));
                }
                records.insert(name.clone(), record.clone());
            }
            owners.retain(|n, _| records.get(n).is_none_or(|v| !v.is_null()));
            let evidence = classify_graph(&graph, records);
            for k in ["mismatch", "unknown"] {
                cold.extend(serde_json::from_value::<Names>(evidence[k].clone())?);
            }
        }
        invalidate(&graph, &mut cold)?;
        if !base.is_null() && base["mathlib"] == plan["mathlib"] {
            for name in &cold {
                if owners.contains_key(name) {
                    continue;
                }
                let Some(row) = previous(name) else { continue };
                let m = &modules[name];
                if fallback(
                    unusable.contains(&(name.clone(), field(row, "sha256")?.to_owned())),
                    m["extra_builds"].as_array().is_some_and(|a| !a.is_empty()),
                    m["shared_builds"].as_array().is_some_and(|a| !a.is_empty()),
                    m["plugin_input"] == true,
                ) {
                    let key = address(row)?;
                    owners.insert(name.clone(), key.clone());
                    rows.insert(key, row.clone());
                }
            }
        }
        for (name, row) in std::mem::take(&mut inherited) {
            let key = address(&row)?;
            let members: Vec<String> = serde_json::from_value(row["members"].clone())?;
            if members
                .iter()
                .all(|n| accepted(cold.contains(n), owners.get(n) == Some(&key)))
            {
                inherited.insert(name, row);
            }
        }
        plan["inherited"] = json!(inherited);
        Ok(
            json!({"plan":plan,"seeds":{"owners":owners,"rows":rows},"cold":cold,
            "graph":graph,"basis":basis,"foundation":foundation}),
        )
    }

    // verus-boundary 959660ae247d7c7370ce3b5f0b000f92e40822749046c162571f3b8bd3d71ede Connect native file reads and strict serde request decoding to select and the verified worker result handler with selection-specific streams.
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { select(serde_json::from_slice(&fs::read(path)?)?) };
        ExitCode::from(crate::compiler_workers::finish(
            request(),
            |value| println!("{value}"),
            |err| eprintln!("compiler selection: {err}"),
        ))
    }

    #[test]
    fn address_requires_version_before_asset_and_keeps_literal_paths() {
        for invalid in [json!(null), json!({}), json!({"version":0,"asset":2})] {
            assert_eq!(address(&invalid).unwrap_err(), "missing version");
        }
        assert_eq!(
            address(&json!({"version":"v","asset":false})).unwrap_err(),
            "missing asset"
        );
        assert_eq!(
            field(&json!({"sha256":[]}), "sha256").unwrap_err(),
            "missing sha256"
        );
        for (tag, asset, want) in [
            ("", "", "/"),
            ("v/a", "/β", "v/a//β"),
            ("cache 版本", "1/2.tar.gz", "cache 版本/1/2.tar.gz"),
        ] {
            assert_eq!(
                address(&json!({"version":tag,"asset":asset})).unwrap(),
                want
            );
        }
    }

    #[test]
    fn selection_keeps_empty_plan_and_decodes_modules_before_plan_validation() -> Result<()> {
        let plan = json!({"kind":"compiler","targets":{},"inherited":{},"extra":"preserved"});
        assert_eq!(
            selection(plan.clone(), Value::Null, &json!({}))?,
            json!({"plan":plan,"seeds":{"owners":{},"rows":{}},"cold":[],"graph":{},"basis":[],"foundation":[]})
        );
        let bad = selection(json!({}), Value::Null, &json!(null)).unwrap_err();
        assert!(bad.is::<serde_json::Error>());
        assert_eq!(
            selection(json!({}), Value::Null, &json!({}))
                .unwrap_err()
                .to_string(),
            "expected current compiler plan"
        );
        Ok(())
    }

    #[test]
    fn selection_cli_rejects_invalid_requests_and_cleans_its_scratch_directory() -> Result<()> {
        let dir = env::temp_dir().join(format!(
            "compiler-selection-test-{}",
            uuid::Uuid::new_v4().simple()
        ));
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        let scratch = Scratch(dir.clone());
        let path = scratch.0.join("input.json");
        assert_eq!(run(path.as_os_str()), ExitCode::FAILURE);
        fs::write(&path, b"{")?;
        assert_eq!(run(path.as_os_str()), ExitCode::FAILURE);
        let mut req = json!({"plan":{"kind":"compiler","targets":{},"inherited":{}},"base":null,"modules":{},"extra":true});
        fs::write(&path, serde_json::to_vec(&req)?)?;
        assert_eq!(run(path.as_os_str()), ExitCode::FAILURE);
        req.as_object_mut().unwrap().remove("extra");
        fs::write(&path, serde_json::to_vec(&req)?)?;
        assert_eq!(run(path.as_os_str()), ExitCode::SUCCESS);
        drop(scratch);
        assert!(!dir.try_exists()?);
        Ok(())
    }
}
