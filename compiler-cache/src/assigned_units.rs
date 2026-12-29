#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (coherent && !legacy && !special)
))]
fn ordinary_assignment(coherent: bool, legacy: bool, special: bool) -> bool {
    coherent && !legacy && !special
}

#[cfg_attr(verus_keep_ghost, verus_spec(shared => ensures
    shared == (plugin && initializer)
))]
fn shared_plugin(plugin: bool, initializer: bool) -> bool {
    plugin && initializer
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count < 512 && used as int + bytes as int <= 49152)
))]
fn fits_lake_batch(count: usize, used: usize, bytes: usize) -> bool {
    count < 512 && used <= 49152 && bytes <= 49152 - used
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{checked as receipts, pending_unit, restore_inputs};
    use crate::module_promotion::{
        receipt_metadata,
        runtime::{
            ArchivePlan, MemberRequest, Scratch, apply_restore, checked_compiler_plan, field,
            plugin_paths, save_unit, share_snapshot, verify_checkout,
        },
    };
    use serde_json::{Value, json};
    use std::{
        collections::BTreeMap,
        env,
        ffi::OsString,
        fs,
        path::PathBuf,
        process::{Command, ExitCode, Stdio},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn names(value: &Value) -> Result<Vec<String>> {
        Ok(serde_json::from_value(value.clone())?)
    }

    fn supported(module: &Value) -> Result<bool> {
        let extra = module["extra_builds"]
            .as_array()
            .ok_or("invalid backend list")?;
        Ok(extra.is_empty())
    }

    fn valid_name(name: &str) -> bool {
        name.split('.').all(|part| {
            !part.is_empty()
                && part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
        })
    }

    fn trace_identities(modules: &Value, scope: &[String]) -> Result<BTreeMap<PathBuf, Value>> {
        let mut traces = BTreeMap::new();
        for name in scope {
            let root = field(&modules[name], "build")?;
            let shared = names(&modules[name]["shared_builds"])?;
            let stem = name.replace('.', "/") + ".trace";
            let mut paths: Vec<_> = std::iter::once(root)
                .chain(shared.iter().map(String::as_str))
                .map(|dir| PathBuf::from(dir).join("lib/lean").join(&stem))
                .collect();
            if modules[name]["plugin_input"] == true {
                paths.extend(
                    plugin_paths(name, root, false)
                        .into_iter()
                        .filter(|p| p.ends_with(".trace"))
                        .map(PathBuf::from),
                );
            }
            for relative in paths {
                let path = PathBuf::from(".lake/build").join(relative);
                let data: Value = serde_json::from_reader(fs::File::open(&path)?)?;
                traces.insert(
                    path,
                    json!([
                        data.get("depHash").ok_or("missing dependency hash")?,
                        data.get("outputs").ok_or("missing trace outputs")?
                    ]),
                );
            }
        }
        Ok(traces)
    }

    fn plugin_targets(modules: &Value, members: &[String]) -> Vec<String> {
        let mut plugins = Vec::new();
        let mut shared = false;
        for name in members {
            let plugin = modules[name]["plugin_input"] == true;
            shared |= shared_plugin(plugin, name == "OmegaChecks.InitCompiler");
            if plugin {
                plugins.push(name);
            }
        }
        plugins.sort_unstable();
        let mut targets: Vec<_> = plugins
            .into_iter()
            .map(|name| format!("+{name}:c.o.export"))
            .collect();
        if shared {
            targets.push("OmegaChecks.InitCompiler:shared".to_owned());
        }
        targets
    }

    #[cfg(test)]
    #[test]
    fn plugin_facets_follow_module_order_and_append_initializer_once() {
        let init = "OmegaChecks.InitCompiler";
        let mut modules = json!({"A":{"plugin_input":true},"A.B":{"plugin_input":true},(init):{"plugin_input":false}});
        let names = ["A.B", init, "A"].map(str::to_owned);
        assert_eq!(
            plugin_targets(&modules, &names),
            ["+A:c.o.export", "+A.B:c.o.export"]
        );
        modules[init]["plugin_input"] = json!(true);
        assert_eq!(
            plugin_targets(&modules, &names),
            [
                "+A:c.o.export",
                "+A.B:c.o.export",
                "+OmegaChecks.InitCompiler:c.o.export",
                "OmegaChecks.InitCompiler:shared"
            ]
        );
    }

    fn build_plugins(modules: &Value, members: &[String]) -> Result<()> {
        let targets = plugin_targets(modules, members);
        if targets.is_empty() {
            return Ok(());
        }
        let status = Command::new("lake")
            .arg("build")
            .args(targets)
            .stdout(Stdio::from(std::io::stderr()))
            .status()?;
        if !status.success() {
            return Err(format!("assigned plugin build failed: {status}").into());
        }
        Ok(())
    }

    #[cfg(all(test, unix))]
    #[test]
    fn assigned_roots_keep_the_lake_scope_and_stop_on_failure() {
        use std::os::unix::process::ExitStatusExt;
        use std::process::ExitStatus;
        let roots: Vec<_> = (0..513).map(|i| format!("Lib.M{i}")).collect();
        let mut modules = json!({});
        for root in &roots {
            modules[root] = json!({"package":"sample"});
        }
        let mut observed = Vec::new();
        build_roots(&modules, &roots, |cmd| {
            let mut args = cmd.get_args();
            if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
                assert_eq!(cmd.get_program(), "lake");
                assert_eq!(args.next().unwrap(), "build");
                assert!(cmd.get_current_dir().is_none());
            } else {
                assert_eq!(cmd.get_program(), "bash");
                assert_eq!(
                    args.by_ref().take(5).collect::<Vec<_>>(),
                    [
                        "tools/scripts/worktree/lean-cache-run.sh",
                        "lake",
                        "-d",
                        "tools/lean-inspector-reg",
                        "build"
                    ]
                );
            }
            observed.push(
                args.map(|s| s.to_str().unwrap().to_owned())
                    .collect::<Vec<_>>(),
            );
            Ok(ExitStatus::from_raw(0))
        })
        .unwrap();
        assert_eq!(observed.iter().map(Vec::len).collect::<Vec<_>>(), [512, 1]);
        assert_eq!(
            observed.concat(),
            roots
                .iter()
                .map(|s| format!("@sample/+{s}:olean"))
                .collect::<Vec<_>>()
        );
        assert!(build_roots(&modules, &[], |_| panic!("empty build")).is_err());
        let mut calls = 0;
        let error = build_roots(&modules, &roots, |_| {
            calls += 1;
            Ok(ExitStatus::from_raw(17 << 8))
        })
        .unwrap_err();
        assert_eq!(calls, 1);
        assert!(
            error
                .to_string()
                .contains("assigned Lake build failed: exit status: 17")
        );
        assert!(fits_lake_batch(1, 49151, 1));
        assert!(!fits_lake_batch(1, 49151, 2));
    }

    fn build_roots(
        modules: &Value,
        roots: &[String],
        mut run: impl FnMut(&mut Command) -> std::io::Result<std::process::ExitStatus>,
    ) -> Result<()> {
        let mut build = |targets: &[String]| -> Result<()> {
            let mut command = if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
                // The bound worker runs in its own prepared Lake checkout.
                Command::new("lake")
            } else {
                let mut launcher = Command::new("bash");
                launcher.args([
                    "tools/scripts/worktree/lean-cache-run.sh",
                    "lake",
                    "-d",
                    "tools/lean-inspector-reg",
                ]);
                launcher
            };
            let status = run(command
                .arg("build")
                .args(targets)
                .stdout(Stdio::from(std::io::stderr())))?;
            if !status.success() {
                return Err(format!("assigned Lake build failed: {status}").into());
            }
            Ok(())
        };
        let mut batch = Vec::new();
        let mut used = 0;
        for name in roots {
            let package = field(&modules[name], "package")?;
            let target = format!("@{package}/+{name}:olean");
            if !fits_lake_batch(batch.len(), used, target.len() + 1) && !batch.is_empty() {
                build(&batch)?;
                used = 0;
                batch.clear();
            }
            used += target.len() + 1;
            batch.push(target);
        }
        if batch.is_empty() {
            return Err("empty compiler roots".into());
        }
        build(&batch)
    }

    fn late_address(mut row: Value, enabled: &mut bool, dir: &Scratch) -> Result<Option<Value>> {
        let Some(id) = row["cache_id"].as_str().filter(|_| *enabled) else {
            return Ok(None);
        };
        let data: Value = if option_env!("LEAN_CACHE_REPOSITORY").is_some() {
            match crate::module_promotion::checkpoint_sdk::runtime::lookup(id) {
                Ok(Some(data)) => data,
                Ok(None) => return Ok(None),
                Err(error) => {
                    *enabled = false;
                    eprintln!("Compiler cache lookup unavailable: {error}");
                    return Ok(None);
                }
            }
        } else {
            let target = dir.0.join(id);
            let status = Command::new("node")
                .args([
                    ".github/actions/lean-cache-shards/run.mjs",
                    "compiler-cache-lookup",
                    "unit",
                    id,
                ])
                .arg(&target)
                .stdout(Stdio::null())
                .status()?;
            if status.code() == Some(4) {
                return Ok(None);
            }
            if !status.success() {
                *enabled = false;
                eprintln!("Compiler cache lookup unavailable: {status}");
                return Ok(None);
            }
            serde_json::from_slice(&fs::read(target)?)?
        };
        let sha = field(&data, "sha256")?;
        let bytes = data["bytes"]
            .as_u64()
            .ok_or("missing compiler cache size")?;
        if !receipt_metadata(true, bytes, sha.as_bytes()) {
            return Err("invalid late compiler address".into());
        }
        row["version"] = json!("actions-cache");
        row["bytes"] = json!(bytes);
        row["sha256"] = json!(sha);
        Ok(Some(row))
    }

    fn select_row(plan: &mut ArchivePlan, key: &str, row: &Value, members: &[String]) {
        plan.rows[key] = row.clone();
        for name in members {
            plan.owners[name] = json!(key);
        }
    }

    pub(crate) fn install(
        plan: &ArchivePlan,
        modules: &Value,
        installed: &mut Vec<String>,
        members: &[String],
        candidates: bool,
        fallbacks: bool,
    ) -> Result<bool> {
        let mut wanted = members.to_vec();
        if candidates {
            let map = if fallbacks {
                &plan.fallbacks
            } else {
                &plan.owners
            };
            wanted.retain(|name| map.get(name).is_some());
        }
        if wanted.is_empty() {
            return Ok(true);
        }
        let req = MemberRequest {
            members: wanted,
            installed: installed.clone(),
            candidates,
            fallbacks,
        };
        let Some(mut data) = apply_restore(plan, modules, req)? else {
            return Ok(false);
        };
        if data["rebuild"] != json!([]) {
            return Err("unexpected rebuild during coherent restore".into());
        }
        *installed = serde_json::from_value(data["installed"].take())?;
        Ok(true)
    }

    fn execute(args: &[OsString]) -> Result<ExitCode> {
        let [path, order, received, destination] = args else {
            return Err("usage: run-compiler-units PLAN ASSIGNMENT RECEIPTS OUTPUT".into());
        };
        let (source, plan) = checked_compiler_plan(path)?;
        let order = serde_json::from_slice(&fs::read(order)?)?;
        let mut rows = receipts(&plan, &serde_json::from_slice(&fs::read(received)?)?)?;
        let inputs = restore_inputs(&plan, &order, rows.clone())?;
        let dag = &plan["compiler_dag"];
        let modules = crate::compiler_workers::runtime::checked_modules(dag)?;
        let steps = inputs["steps"]
            .as_array()
            .ok_or("missing compiler assignment")?;
        if steps.is_empty() {
            return Err("empty compiler assignment".into());
        }
        // Reserve exit 5 for whole assignments that still need the workspace's original worker.
        // A failure after the first write must never cause a second worker to run.
        let mut special = false;
        for step in steps {
            let key = field(step, "unit")?;
            if rows.get(key).is_some() {
                continue;
            }
            let unit = &dag["units"][key];
            let members = names(&unit["members"])?;
            let roots = names(&unit["roots"])?;
            if roots.is_empty() || !roots.iter().all(|root| members.contains(root)) {
                return Err("invalid compiler roots".into());
            }
            for name in members.into_iter().chain(names(&step["restore"])?) {
                if !valid_name(&name) {
                    return Err("invalid compiler module".into());
                }
                special |= !supported(&modules[&name])?;
            }
        }
        if !ordinary_assignment(dag["coherent"] == true, !plan["legacy"].is_null(), special) {
            return Ok(ExitCode::from(5));
        }
        crate::module_publication::runtime::check_compiler_worker()?;
        let dest = std::path::absolute(destination)?;
        if dest.try_exists()? {
            return Err("assignment output already exists".into());
        }
        let scratch = Scratch::named(
            dest.parent().ok_or("missing output parent")?,
            "lean-compiler-units",
        )?;
        let mut lookup = env::var("LEAN_COMPILER_UNIT_LOOKUP").as_deref() == Ok("1");
        let mut installed = Vec::new();
        let mut pinned = BTreeMap::new();
        let mut completed = json!({});
        let mut selected = ArchivePlan {
            source: source.clone(),
            dag: dag.clone(),
            owners: inputs["owners"].clone(),
            fallbacks: inputs["fallbacks"].clone(),
            rows: inputs["rows"].clone(),
        };
        for step in steps {
            let key = field(step, "unit")?;
            if let Some(done) = rows.get(key) {
                completed[key] = done.clone();
                continue;
            }
            let unit = &dag["units"][key];
            let members = names(&unit["members"])?;
            let scope = names(&step["restore"])?;
            if !install(&selected, &modules, &mut installed, &scope, false, false)? {
                return Err("required compiler checkpoint is missing".into());
            }
            let before = trace_identities(&modules, &scope)?;
            for (path, identity) in &before {
                if pinned
                    .entry(path.clone())
                    .or_insert_with(|| identity.clone())
                    != identity
                {
                    return Err("compiler prerequisite changed between assignments".into());
                }
            }
            let check = || -> Result<()> {
                if before != trace_identities(&modules, &scope)? {
                    return Err("Lake changed a pinned compiler prerequisite".into());
                }
                Ok(())
            };
            let row = pending_unit(&plan, &rows, key)?;
            if members.iter().all(|name| !installed.contains(name)) {
                if let Some(hit) = late_address(row.clone(), &mut lookup, &scratch)? {
                    let old = selected.owners.clone();
                    select_row(&mut selected, key, &hit, &members);
                    if install(&selected, &modules, &mut installed, &members, false, false)? {
                        check()?;
                        pinned.extend(trace_identities(&modules, &members)?);
                        rows[key] = hit.clone();
                        completed[key] = hit;
                        continue;
                    }
                    selected.owners = old;
                }
            }
            install(&selected, &modules, &mut installed, &members, true, false)?;
            install(&selected, &modules, &mut installed, &members, true, true)?;
            check()?;
            build_roots(&modules, &names(&unit["roots"])?, Command::status)?;
            build_plugins(&modules, &members)?;
            check()?;
            let saved = save_unit(
                &source,
                &plan,
                &modules,
                row,
                key,
                None,
                |root, files, manifest| {
                    share_snapshot(root, files, &modules, manifest)?;
                    check()?;
                    pinned.extend(trace_identities(&modules, &members)?);
                    Ok(())
                },
            )?;
            select_row(&mut selected, key, &saved, &members);
            for name in members {
                if !installed.contains(&name) {
                    installed.push(name);
                }
            }
            rows[key] = saved.clone();
            completed[key] = saved;
        }
        let output = scratch.0.join("result.json");
        fs::write(&output, serde_json::to_vec(&completed)?)?;
        verify_checkout(&source)?;
        fs::hard_link(output, dest)?;
        Ok(ExitCode::SUCCESS)
    }

    pub fn assignment_command(args: &[OsString]) -> ExitCode {
        match execute(args) {
            Ok(status) => status,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }
}
