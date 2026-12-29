//! Freeze worker module metadata and check its inputs before materializing it.
use crate::publication_policy::{equal_bytes, lowercase_hex};
use crate::source_graph::LakePath;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(bind => ensures
    bind == (pinned && (producer || interface))
))]
fn bind_source(pinned: bool, producer: bool, interface: bool) -> bool {
    pinned && (producer || interface)
}

#[cfg_attr(verus_keep_ghost,verus_spec(accept => ensures
    accept ==> expected@==actual@ && expected@.len()==64
))]
fn file_matches(expected: &[u8], actual: &[u8]) -> bool {
    lowercase_hex(expected, 64) && equal_bytes(expected, actual)
}

#[cfg_attr(verus_keep_ghost,verus_spec(accept => ensures
    accept == (toolchain@ == local@ && elan@==active@ && same_partitions)
))]
fn environment_matches(
    toolchain: &[u8],
    local: &[u8],
    elan: &[u8],
    active: &[u8],
    same_partitions: bool,
) -> bool {
    same_partitions && equal_bytes(toolchain, local) && equal_bytes(elan, active)
}

// Field order is the seven-element tuple in deployed compiler plans.
#[cfg_attr(not(verus_keep_ghost), derive(serde::Serialize, serde::Deserialize))]
struct Module<P> {
    package: String,
    source: P,
    build: P,
    extra_builds: Vec<P>,
    conditional_backends: bool,
    shared_builds: Vec<P>,
    plugin_input: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn build_path<P: LakePath>(p: &P) -> Result<(), P::Fault> {
    if p.here() && !p.empty() { Ok(()) } else { p.clean_result() }
}

spec fn build_paths<P: LakePath>(paths: Seq<P>) -> Result<(), P::Fault>
    decreases paths.len()
{
    if paths.len() == 0 { Ok(()) } else {
        match build_path(&paths[0]) {
            Err(e) => Err(e),
            Ok(()) => build_paths(paths.drop_first()),
        }
    }
}

spec fn checked<P: LakePath>(m: &Module<P>, source: Result<(), P::Fault>) -> Result<(), P::Fault> {
    match source {
        Err(e) => Err(e),
        Ok(()) => match build_path(&m.build) {
            Err(e) => Err(e),
            Ok(()) => match build_paths(m.extra_builds@) {
                Err(e) => Err(e),
                Ok(()) => match build_paths(m.shared_builds@) {
                    Err(e) => Err(e),
                    Ok(()) => if m.package@.len() == 0 {
                        Err(P::diagnostic("missing compiler package"@))
                    } else { Ok(()) },
                },
            },
        },
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == build_path(path)))]
fn check_build<P: LakePath>(path: &P) -> Result<(), P::Fault> {
    // Lake accepts both empty and dot as source defaults. Only dot is a build root.
    if path.local_default() && !path.empty_path() {
        return Ok(());
    }
    path.clean()
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures out == build_paths(paths@)))]
fn check_builds<P: LakePath>(paths: &[P]) -> Result<(), P::Fault> {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { assert(paths@.skip(0) == paths@); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= paths.len(), build_paths(paths@.skip(i as int)) == build_paths(paths@),
        decreases paths.len() - i,
    ))]
    while i < paths.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(paths@.skip(i as int)[0] == paths@[i as int]);
            assert(paths@.skip(i as int).drop_first() == paths@.skip(i+1));
        }
        check_build(&paths[i])?;
        i += 1;
    }
    Ok(())
}

impl<P: LakePath> Module<P> {
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        requires source.requires((name, &self.source)),
        ensures exists|r: Result<(), P::Fault>| #[trigger] source.ensures((name, &self.source), r)
            && out == checked(self, r),
    ))]
    fn check(
        &self,
        name: &str,
        source: impl FnOnce(&str, &P) -> Result<(), P::Fault>,
    ) -> Result<(), P::Fault> {
        source(name, &self.source)?;
        check_build(&self.build)?;
        check_builds(&self.extra_builds)?;
        check_builds(&self.shared_builds)?;
        if self.package.is_empty() {
            return Err(P::problem("missing compiler package"));
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_keys::runtime::current_environment;
    use crate::source_graph::runtime::{
        INSPECTOR, ModuleSources, REG, digest, installed, interface_config,
    };
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::OsStr,
        fs,
        path::{Path, PathBuf},
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    impl Module<PathBuf> {
        // verus-boundary e4c0b83437014aae2439c598652ba529d5a511d1cf5f39be82aefcda7aa697cf Serialize the deployed seven fields in their original order with serde_json.
        fn tuple(&self) -> Value {
            json!([
                self.package,
                self.source,
                self.build,
                self.extra_builds,
                self.conditional_backends,
                self.shared_builds,
                self.plugin_input
            ])
        }
    }

    fn file(root: &Path, path: &Path) -> Result<String> {
        installed(root, path)?;
        digest(fs::File::open(root.join(path))?)
    }

    pub(crate) fn capture(mut request: Value) -> Result<Value> {
        let environment = current_environment()?;
        let root = env::current_dir()?.canonicalize()?;
        let plan = &request["plan"];
        if plan["kind"] != "compiler" || !request["schedule"]["units"].is_object() {
            return Err("invalid compiler worker schedule".into());
        }
        let pin = Path::new("Meta/tools-release.json");
        let pinned = pin.is_file();
        let mut modules = BTreeMap::new();
        let mut paths = BTreeSet::new();
        let mut sources = ModuleSources::default();
        for name in plan["targets"]
            .as_object()
            .ok_or("missing compiler targets")?
            .keys()
        {
            let module: Module<PathBuf> = serde_json::from_value(request["modules"][name].clone())?;
            module.check(name, |name, path| sources.check(name, path))?;
            modules.insert(name.clone(), module.tuple());
            if bind_source(
                pinned,
                module.source.starts_with(INSPECTOR),
                module.package == "leanInspectorInterface",
            ) {
                paths.insert(module.source);
            }
        }
        let mut files = BTreeMap::new();
        if pinned {
            installed(&root, pin)?;
            let data = fs::read(pin)?;
            let release: Value = serde_json::from_slice(&data)?;
            let sha = release["sha256"]
                .as_str()
                .ok_or("missing tools release digest")?;
            if !lowercase_hex(sha.as_bytes(), 64) {
                return Err("invalid tools release digest".into());
            }
            let archive = Path::new("build/tools-releases").join(format!("{sha}.tar.gz"));
            let actual = file(&root, &archive)?;
            if !file_matches(sha.as_bytes(), actual.as_bytes()) {
                return Err("tools release differs from pin".into());
            }
            files.insert(archive, actual);
            files.insert(pin.to_owned(), digest(data.as_slice())?);
            for dir in [
                PathBuf::from(INSPECTOR),
                interface_config(&root)?,
                PathBuf::from(REG),
            ] {
                for name in ["lakefile.toml", "lakefile.lean", "lake-manifest.json"] {
                    let path = dir.join(name);
                    if path.is_file() {
                        paths.insert(path);
                    }
                }
            }
            for path in paths {
                let sha = file(&root, &path)?;
                files.insert(path, sha);
            }
        }
        let mut schedule = request["schedule"].take();
        schedule["modules"] = json!(modules);
        schedule["environment"] = json!(environment);
        schedule["files"] = json!(files);
        Ok(schedule)
    }

    #[derive(Deserialize)]
    struct Snapshot {
        environment: crate::Environment,
        files: BTreeMap<PathBuf, String>,
        modules: BTreeMap<String, Value>,
    }
    pub(crate) fn checked_modules(dag: &Value) -> Result<Value> {
        read(Snapshot {
            environment: serde_json::from_value(dag["environment"].clone())?,
            files: serde_json::from_value(dag["files"].clone())?,
            modules: serde_json::from_value(dag["modules"].clone())?,
        })
    }
    fn read(snapshot: Snapshot) -> Result<Value> {
        let local = current_environment()?;
        let expected = snapshot.environment;
        if !environment_matches(
            expected.0.as_bytes(),
            local.0.as_bytes(),
            expected.2.as_bytes(),
            local.2.as_bytes(),
            expected.1 == local.1,
        ) {
            return Err("compiler environment differs from plan".into());
        }
        let root = env::current_dir()?.canonicalize()?;
        for (path, expected) in snapshot.files {
            if !file_matches(expected.as_bytes(), file(&root, &path)?.as_bytes()) {
                return Err(format!("compiler input differs from plan: {}", path.display()).into());
            }
        }
        let mut modules = BTreeMap::new();
        let mut sources = ModuleSources::default();
        for (name, row) in snapshot.modules {
            if !row.is_array() {
                return Err("expected compiler module tuple".into());
            }
            let module: Module<PathBuf> = serde_json::from_value(row)?;
            module.check(&name, |name, path| sources.check(name, path))?;
            modules.insert(name, module);
        }
        Ok(json!(modules))
    }
    pub fn run(path: &OsStr, worker: bool) -> ExitCode {
        let execute = || -> Result<Value> {
            let bytes = fs::read(path)?;
            if worker {
                read(serde_json::from_slice(&bytes)?)
            } else {
                capture(serde_json::from_slice(&bytes)?)
            }
        };
        match execute() {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler workers: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
