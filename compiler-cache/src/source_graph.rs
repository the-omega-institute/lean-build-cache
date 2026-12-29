//! Source inventory and scoped import readings for the publication planner.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(size => ensures
    size == if remaining <= 512 { remaining } else { 512 },
    remaining > 0 ==> 0 < size && size <= 512
))]
fn batch_size(remaining: usize) -> usize {
    if remaining > 512 { 512 } else { remaining }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (expected > 0 && expected <= 512 && expected == received)
))]
fn complete(expected: usize, received: usize) -> bool {
    expected > 0 && expected <= 512 && expected == received
}

#[cfg_attr(verus_keep_ghost, verus_spec(add => ensures
    add == (in_workspace && !seen)
))]
fn discover(in_workspace: bool, seen: bool) -> bool {
    in_workspace && !seen
}

#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (project || registry)
))]
fn default_root(project: bool, registry: bool) -> bool {
    project || registry
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (member && lean && !repeated)
))]
fn interface_member(member: bool, lean: bool, repeated: bool) -> bool {
    member && lean && !repeated
}

#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (inspector || (interface && !bound))
))]
fn from_bundle(inspector: bool, interface: bool, bound: bool) -> bool {
    inspector || (interface && !bound)
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    choice.0 == (planning && !archive && registered),
    choice.1 == (!planning && !archive && bound),
    !(choice.0 && choice.1),
    archive ==> (!choice.0 && !choice.1)
))]
fn inspector_inputs(planning: bool, archive: bool, registered: bool, bound: bool) -> (bool, bool) {
    (
        planning && !archive && registered,
        !planning && !archive && bound,
    )
}

// Lake's default target names are looked up in their declaration order.
// A present but empty globs or roots array selects no modules.
#[cfg_attr(verus_keep_ghost,verus_spec(patterns => ensures
    match lib {
        Some((Some(globs), _)) => patterns == Some(globs),
        Some((None,Some(roots))) => patterns == Some(roots),
        Some((None,None)) => patterns == Some(target),
        None => match exe {
            None => patterns is None,
            Some(Some(root)) => patterns == Some(root),
            Some(None) => patterns == Some(target),
        },
    },
))]
fn release_patterns<'a>(
    target: &'a [String],
    lib: Option<(Option<&'a [String]>, Option<&'a [String]>)>,
    exe: Option<Option<&'a [String]>>,
) -> Option<&'a [String]> {
    if let Some((globs, roots)) = lib {
        if let Some(patterns) = globs {
            return Some(patterns);
        }
        if let Some(patterns) = roots {
            return Some(patterns);
        }
        return Some(target);
    }
    match exe {
        Some(Some(root)) => Some(root),
        Some(None) => Some(target),
        None => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn wildcard(g: Seq<u8>) -> bool {
    let n = g.len();
    n >= 2 && g[n-2] == 46 && (g[n-1] == 42 || g[n-1] == 43)
}

spec fn selected(g: Seq<u8>, name: Seq<u8>) -> bool {
    let n = g.len() - 2;
    if wildcard(g) {
        name.len() >= n && name.subrange(0,n) == g.subrange(0,n)
        && (if name.len() == n { g[n+1] == 42 } else { name[n] == 46 })
    } else { name == g }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures yes == wildcard(g@)))]
fn glob_suffix(g: &[u8]) -> bool {
    let n = g.len();
    n >= 2 && g[n - 2] == b'.' && (g[n - 1] == b'*' || g[n - 1] == b'+')
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == selected(glob.spec_bytes(),name.spec_bytes()),
))]
fn matches_glob(glob: &str, name: &str) -> bool {
    let g = glob.as_bytes();
    let bytes = name.as_bytes();
    if !glob_suffix(g) {
        return crate::publication_policy::equal_bytes(g, bytes);
    }
    let n = g.len() - 2;
    n <= bytes.len()
        && crate::publication_policy::equal_bytes(&g[0..n], &bytes[0..n])
        && if n == bytes.len() {
            g[n + 1] == b'*'
        } else {
            bytes[n] == b'.'
        }
}

// Keep the original short circuit. A missing pin, a regular pin and an
// unreadable pin have distinct effects on single-package discovery.
#[cfg_attr(verus_keep_ghost,verus_spec(out =>
    requires forall|name: &str| #[trigger] pin.requires((name,)), legacy.requires(()),
    ensures
        archive || manifest || binding ==> out == Ok::<bool,E>(false),
        out == Ok::<bool,E>(true) ==> !archive && !manifest && !binding
            && pin.ensures(("Reg/lakefile.toml",),Ok(false))
            && pin.ensures(("tools/lean-inspector-reg/lakefile.toml",),Ok(false))
            && pin.ensures(("tools/lean-inspector-interface/lakefile.toml",),Ok(false))
            && legacy.ensures((),false),
        out == Ok::<bool,E>(false) ==> archive || manifest || binding
            || pin.ensures(("Reg/lakefile.toml",),Ok(true))
            || pin.ensures(("tools/lean-inspector-reg/lakefile.toml",),Ok(true))
            || pin.ensures(("tools/lean-inspector-interface/lakefile.toml",),Ok(true))
            || legacy.ensures((),true),
        out is Err ==> !archive && !manifest && !binding && (
            pin.ensures(("Reg/lakefile.toml",),out)
            || pin.ensures(("tools/lean-inspector-reg/lakefile.toml",),out)
            || pin.ensures(("tools/lean-inspector-interface/lakefile.toml",),out)),
))]
fn single_package<E, F: Fn(&str) -> Result<bool, E>, G: Fn() -> bool>(
    archive: bool,
    manifest: bool,
    binding: bool,
    pin: &F,
    legacy: &G,
) -> Result<bool, E> {
    Ok(!archive
        && !manifest
        && !binding
        && !pin("Reg/lakefile.toml")?
        && !pin("tools/lean-inspector-reg/lakefile.toml")?
        && !pin("tools/lean-inspector-interface/lakefile.toml")?
        && !legacy())
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use flate2::read::GzDecoder;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsString,
        fs,
        io::{self, Seek, Write},
        path::{Component, Path, PathBuf},
        process::{Command, ExitCode, Stdio},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Names = BTreeSet<String>;
    pub(crate) const INSPECTOR: &str = "tools/lean-inspector";
    const INTERFACE: &str = "tools/lean-inspector-interface";
    pub(crate) const REG: &str = "tools/lean-inspector-reg";
    const TEMPLATE: &str = "LeanInformationAudit.TemplateEnrollment";

    #[derive(Deserialize)]
    struct Library {
        name: String,
        roots: Option<Vec<String>>,
        globs: Option<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct Executable {
        name: String,
        root: Option<String>,
    }

    #[derive(Deserialize)]
    struct Package {
        name: String,
        #[serde(default, rename = "defaultTargets")]
        defaults: Vec<String>,
        #[serde(rename = "buildDir")]
        build: Option<PathBuf>,
        #[serde(default)]
        lean_lib: Vec<Library>,
        #[serde(default)]
        lean_exe: Vec<Executable>,
    }

    impl Package {
        // verus-boundary de8019470c59ea932f91f0d253327b8348ebb7558ca7ce71dae834e9bfc2b0fc Read and decode the selected directory's lakefile.toml through serde.
        fn load(dir: &str) -> Result<Self> {
            Ok(toml::from_str(&fs::read_to_string(
                Path::new(dir).join("lakefile.toml"),
            )?)?)
        }

        fn output(&self, dir: &str) -> Result<PathBuf> {
            let build = self.build.as_deref().unwrap_or(Path::new(".lake/build"));
            let mut normalized = PathBuf::new();
            for part in Path::new(dir).join(build).components() {
                match part {
                    Component::CurDir => {}
                    Component::Normal(p) => normalized.push(p),
                    Component::ParentDir if normalized.pop() => {}
                    _ => return Err("invalid package build directory".into()),
                }
            }
            let rel = normalized.strip_prefix(".lake/build")?;
            Ok(if rel.as_os_str().is_empty() {
                ".".into()
            } else {
                rel.to_owned()
            })
        }

        fn owns(&self, name: &str) -> bool {
            self.lean_exe
                .iter()
                .any(|e| e.root.as_ref().unwrap_or(&e.name) == name)
                || self.lean_lib.iter().any(|lib| {
                    let roots = lib
                        .roots
                        .as_deref()
                        .unwrap_or(std::slice::from_ref(&lib.name));
                    roots.iter().any(|r| {
                        name == r || name.strip_prefix(r).is_some_and(|s| s.starts_with('.'))
                    }) || lib
                        .globs
                        .as_deref()
                        .unwrap_or_default()
                        .iter()
                        .any(|glob| matches_glob(glob, name))
                })
        }

        // verus-boundary 27a6c57e3c22a0e9bcaba10e3e10b96bb44af32c909d24afb9286a0befe2fa24 Project the first matching TOML declarations for each default target and collect the verified release_patterns slices into the original ordered set.
        fn release_globs(&self) -> Result<Names> {
            let mut globs = Names::new();
            for target in &self.defaults {
                let lib = self
                    .lean_lib
                    .iter()
                    .find(|lib| &lib.name == target)
                    .map(|l| (l.globs.as_deref(), l.roots.as_deref()));
                let exe = lib
                    .is_none()
                    .then(|| self.lean_exe.iter().find(|exe| &exe.name == target))
                    .flatten()
                    .map(|e| e.root.as_ref().map(std::slice::from_ref));
                let patterns = release_patterns(std::slice::from_ref(target), lib, exe)
                    .ok_or_else(|| format!("unknown default Lake target: {target}"))?;
                globs.extend(patterns.iter().cloned());
            }
            Ok(globs)
        }
    }

    #[cfg(test)]
    #[test]
    fn single_package_preserves_overlay_and_pin_failures() {
        let absent = |_: &str| Ok::<bool, &str>(false);
        assert_eq!(
            single_package(false, false, false, &absent, &|| false),
            Ok(true)
        );
        for (archive, manifest, binding) in [
            (true, false, false),
            (false, true, false),
            (false, false, true),
        ] {
            assert_eq!(
                single_package(
                    archive,
                    manifest,
                    binding,
                    &|_| Err("unexpected read"),
                    &|| panic!("legacy")
                ),
                Ok(false)
            );
        }
        let present = |name: &str| {
            if name == "Reg/lakefile.toml" {
                Ok(true)
            } else {
                Err("unexpected read")
            }
        };
        assert_eq!(
            single_package(false, false, false, &present, &|| panic!("legacy")),
            Ok(false)
        );
        assert_eq!(
            single_package(false, false, false, &absent, &|| true),
            Ok(false)
        );
        let invalid = |name: &str| {
            if name == "tools/lean-inspector-reg/lakefile.toml" {
                Err("invalid pin")
            } else {
                Ok(false)
            }
        };
        assert_eq!(
            single_package(false, false, false, &invalid, &|| panic!("legacy")),
            Err("invalid pin")
        );
    }

    #[cfg(test)]
    #[test]
    fn release_roots_follow_default_lake_targets() {
        // A target label need not name a module. An explicit glob is still
        // the entry point when the library declares an empty roots array.
        let mut package: Package = toml::from_str(
            r#"
            name = "example"
            defaultTargets = ["One", "Two", "App", "Direct", "Nested", "Empty"]
            [[lean_lib]]
            name = "One"
            roots = []
            globs = ["Lib.Entry"]
            [[lean_lib]]
            name = "Two"
            roots = ["Lib.Root"]
            [[lean_lib]]
            name = "Direct"
            [[lean_lib]]
            name = "Nested"
            globs = ["A.*", "B.+"]
            [[lean_lib]]
            name = "Empty"
            roots = []
            [[lean_lib]]
            name = "NotSelected"
            [[lean_exe]]
            name = "App"
            root = "Main"
        "#,
        )
        .unwrap();
        let globs = package.release_globs().unwrap();
        assert!(matches_glob("代数.*", "代数.群"));
        assert!(!matches_glob("代数.+", "代数"));
        assert!(!matches_glob("代数.*", "代数系"));
        assert!(!matches_glob("Lib.Root", "Lib.Root.More"));
        assert_eq!(package.output(".").unwrap(), Path::new("."));
        let selected = |name| globs.iter().any(|glob| matches_glob(glob, name));
        for name in ["Lib.Entry", "Lib.Root", "Main", "Direct", "A", "A.X", "B.X"] {
            assert!(selected(name), "{name}");
        }
        for name in [
            "One",
            "Two",
            "Lib.Entry.X",
            "B",
            "AB",
            "App",
            "Empty",
            "NotSelected",
        ] {
            assert!(!selected(name), "{name}");
        }
        package.defaults.push("Missing".into());
        assert_eq!(
            package.release_globs().unwrap_err().to_string(),
            "unknown default Lake target: Missing"
        );
    }

    pub(crate) fn clean_path(p: &Path) -> Result<()> {
        if p.as_os_str().is_empty()
            || !p.components().all(|c| matches!(c, Component::Normal(_)))
            || p.to_str().is_none_or(|s| s.contains(['\r', '\n']))
        {
            return Err(format!("invalid source path {}", p.display()).into());
        }
        Ok(())
    }

    fn lean_file(path: &Path) -> bool {
        path.extension().is_some_and(|v| v == "lean")
            && path.file_name().is_some_and(|v| v != "lakefile.lean")
    }

    pub(crate) fn digest(mut reader: impl io::Read) -> Result<String> {
        let mut hash = Sha256::new();
        io::copy(&mut reader, &mut hash)?;
        Ok(format!("{:x}", hash.finalize()))
    }

    pub(crate) fn installed(root: &Path, p: &Path) -> Result<()> {
        clean_path(p)?;
        if !p.is_file() || p.canonicalize()? != root.join(p) {
            return Err(format!("missing or redirected source {}", p.display()).into());
        }
        Ok(())
    }

    #[derive(Deserialize)]
    struct Binding {
        revision: String,
        source_dir: PathBuf,
        config_dir: PathBuf,
        build: PathBuf,
        sources: Vec<PathBuf>,
    }

    pub(crate) fn interface_config(root: &Path) -> Result<PathBuf> {
        Ok(interface_binding(root)?.map_or_else(|| PathBuf::from(INTERFACE), |b| b.config_dir))
    }

    fn interface_binding(root: &Path) -> Result<Option<Binding>> {
        let default = root.join(".config/mise/conf.d");
        let profile = "reg-interface.toml";
        if !default.join(profile).is_file() {
            return Ok(None);
        }
        let binary = match env::var_os("TRURETURING_INTERFACE_INVENTORY").filter(|s| !s.is_empty())
        {
            Some(binary) => binary,
            None => {
                let config = env::var_os("TRURETURING_REG_CONFIG_DIR")
                    .filter(|v| !v.is_empty())
                    .map(PathBuf::from)
                    .unwrap_or(default)
                    .canonicalize()?;
                let selection = Command::new("mise")
                    .arg("-C")
                    .arg(&config)
                    .args([
                        "which",
                        "trureturing-interface-inventory",
                        "--tool",
                        "http:trureturing-interface-inventory",
                    ])
                    .env("MISE_OVERRIDE_CONFIG_FILENAMES", profile)
                    .env(
                        "MISE_CEILING_PATHS",
                        config.parent().ok_or("missing config parent")?,
                    )
                    .output()?;
                if !selection.status.success() {
                    return Err("cannot resolve the Reg inventory".into());
                }
                OsString::from(std::str::from_utf8(&selection.stdout)?.trim_end_matches('\n'))
            }
        };
        let result = Command::new(binary).arg(root).output()?;
        if !result.status.success() {
            return Err(format!(
                "Reg inventory failed: {}",
                String::from_utf8_lossy(&result.stderr)
            )
            .into());
        }
        let binding: Binding = serde_json::from_slice(&result.stdout)?;
        for dir in [&binding.source_dir, &binding.config_dir, &binding.build] {
            clean_path(dir)?;
        }
        if !crate::publication_policy::commit_id(binding.revision.as_bytes())
            || binding.sources.is_empty()
            || !binding.build.starts_with("lean-inspector")
            || binding.source_dir.starts_with(INSPECTOR)
        {
            return Err("invalid Reg interface package".into());
        }
        let mut seen = BTreeSet::new();
        for source in &binding.sources {
            if !interface_member(
                source.starts_with(&binding.source_dir),
                lean_file(source),
                !seen.insert(source),
            ) {
                return Err("invalid Reg interface source".into());
            }
            installed(root, source)?;
        }
        let dsl = binding.config_dir.join("lakefile.lean");
        let config = if dsl.is_file() {
            dsl
        } else {
            binding.config_dir.join("lakefile.toml")
        };
        installed(root, &config)?;
        Ok(Some(binding))
    }

    // verus-boundary bb14c821e95bc4ddf3f0e2247aee75752f063a150eb7b1e281d6a06ec572277f Read symlink metadata and expose regular file, absence or filesystem error to single_package.
    fn regular_pin(path: &str) -> Result<bool> {
        match fs::symlink_metadata(path) {
            Ok(m) if m.is_file() => Ok(true),
            Ok(_) => Err(format!("invalid release pin {path}").into()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    fn plan_files(root: &Path) -> Result<String> {
        let profile = root.join("Meta/checkpoint-workspace");
        installed(root, Path::new("Meta/checkpoint-workspace/mise.toml"))?;
        let trusted = env::join_paths([&profile, &root.join(".config/mise/conf.d")])?;
        let mise = || {
            let mut cmd = Command::new("mise");
            cmd.env("MISE_OVERRIDE_CONFIG_FILENAMES", "mise.toml")
                .env("MISE_TRUSTED_CONFIG_PATHS", &trusted)
                .env("MISE_CEILING_PATHS", root.join("Meta"))
                .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                .env_remove("TRURETURING_CACHE_RUNTIME_HOST")
                .env_remove("TRURETURING_CACHE_RUNTIME_PACKAGE")
                .env_remove("TRURETURING_CACHE_RUNTIME_FILES");
            cmd
        };
        const TOOL: &str = "http:trureturing-compiled-judge-runtime";
        const DRIVER: &str = "trureturing-compiled-judge-runtime";
        if !mise()
            .arg("-C")
            .arg(&profile)
            .args(["exec", TOOL, "--", DRIVER, "--host-root"])
            .arg(root)
            .arg("register-workspace")
            .stdout(Stdio::null())
            .status()?
            .success()
        {
            return Err("cannot register the source Inspector workspace".into());
        }
        let selected = mise()
            .args(["-q", "-C"])
            .arg(&profile)
            .args(["which", "--tool", TOOL, DRIVER])
            .output()?;
        let runtime = PathBuf::from(std::str::from_utf8(&selected.stdout)?.trim_end());
        if !selected.status.success() || !runtime.is_absolute() || !runtime.is_file() {
            return Err("cannot resolve the source Inspector runtime".into());
        }
        let manifest = runtime.canonicalize()?.with_file_name("runtime-files.txt");
        if !manifest.symlink_metadata()?.is_file() {
            return Err("invalid Inspector file manifest".into());
        }
        let files = fs::read_to_string(manifest)?;
        if !files
            .lines()
            .any(|s| Path::new(s).starts_with(INSPECTOR) && lean_file(Path::new(s)))
        {
            return Err("missing Inspector sources in file manifest".into());
        }
        Ok(files)
    }

    fn inspector_sources(
        root: &Path,
        sources: &mut BTreeSet<PathBuf>,
        bound: bool,
        manifest: Option<&str>,
    ) -> Result<bool> {
        let pin = Path::new("Meta/tools-release.json");
        let inspector = |p: &Path| {
            lean_file(p) && from_bundle(p.starts_with(INSPECTOR), p.starts_with(INTERFACE), bound)
        };
        if pin.is_file() {
            let release: Value = serde_json::from_slice(&fs::read(pin)?)?;
            let sha = release["sha256"].as_str().ok_or("missing release digest")?;
            if !crate::publication_policy::lowercase_hex(sha.as_bytes(), 64) {
                return Err("invalid release digest".into());
            }
            let mut file = fs::File::open(format!("build/tools-releases/{sha}.tar.gz"))?;
            if digest(&file)? != sha {
                return Err("incorrect release archive".into());
            }
            file.rewind()?;
            let mut archive = tar::Archive::new(GzDecoder::new(file));
            for item in archive.entries()? {
                let member = item?;
                let p = member.path()?.into_owned();
                if !inspector(&p) {
                    continue;
                }
                installed(root, &p)?;
                if !member.header().entry_type().is_file()
                    || digest(member)? != digest(fs::File::open(&p)?)?
                {
                    return Err(format!("changed Inspector input {}", p.display()).into());
                }
                sources.insert(p);
            }
        } else if let Some(files) = manifest {
            for line in files.lines() {
                let p = Path::new(line);
                if inspector(p) {
                    installed(root, p)?;
                    sources.insert(p.to_owned());
                }
            }
        } else {
            return Ok(false);
        }
        Ok(true)
    }

    struct Inventory {
        modules: BTreeMap<String, Value>,
        release_roots: Names,
        config_dir: PathBuf,
    }

    fn inventory(planning: bool) -> Result<Inventory> {
        let root = env::current_dir()?.canonicalize()?;
        if Path::new("src/OmegaChecks/strict_lake.py").is_file() {
            return Err("Omega workspaces require the overlay planner".into());
        }
        let archive = regular_pin("Meta/tools-release.json")?;
        let (register, inherit) = inspector_inputs(
            planning,
            archive,
            planning && !archive && regular_pin("Meta/checkpoint-workspace/mise.toml")?,
            env::var_os("TRURETURING_CACHE_RUNTIME_HOST").is_some_and(|p| Path::new(&p) == root),
        );
        // Registration supplies the ignored Lake package declarations used below.
        let manifest = if register {
            Some(plan_files(&root)?)
        } else if inherit {
            Some(env::var("TRURETURING_CACHE_RUNTIME_FILES")?)
        } else {
            None
        };
        let binding = interface_binding(&root)?;
        let interface = binding
            .as_ref()
            .map_or(Path::new(INTERFACE), |b| b.source_dir.as_path());
        let single = single_package(
            archive,
            manifest.is_some(),
            binding.is_some(),
            &regular_pin,
            &|| Path::new("src/D5Checks/host_lake.py").is_file(),
        )?;
        let mut packages = BTreeMap::new();
        let dirs: &[&str] = if single {
            &["."]
        } else {
            &[".", "Reg", REG, INTERFACE]
        };
        for &dir in dirs {
            if dir == INTERFACE && binding.is_some() {
                continue;
            }
            let pkg = Package::load(dir)?;
            let build = pkg.output(dir)?;
            packages.insert(dir, (pkg, build));
        }
        let mut sources = BTreeSet::new();
        let mut roots = if single {
            vec!["*.lean"]
        } else {
            vec!["D5", "Reg", "src", "Trureturing.lean"]
        };
        if !single
            && !inspector_sources(&root, &mut sources, binding.is_some(), manifest.as_deref())?
        {
            roots.push(INSPECTOR);
            if binding.is_none() {
                roots.push(INTERFACE);
            }
        }
        if let Some(binding) = &binding {
            sources.extend(binding.sources.iter().cloned());
        }
        let git = Command::new("git")
            .args([
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
            ])
            .args(roots)
            .output()?;
        if !git.status.success() {
            return Err("failed to read workspace sources".into());
        }
        sources.extend(
            std::str::from_utf8(&git.stdout)?
                .split('\0')
                .filter(|n| !n.is_empty())
                .map(PathBuf::from),
        );
        let mut modules = BTreeMap::new();
        let mut release_roots = Names::new();
        let globs = single
            .then(|| packages["."].0.release_globs())
            .transpose()?;
        for p in sources {
            if !lean_file(&p) {
                continue;
            }
            installed(&root, &p)?;
            let relative = if single {
                &p
            } else {
                p.strip_prefix("src")
                    .or_else(|_| p.strip_prefix(INSPECTOR))
                    .or_else(|_| p.strip_prefix(interface))
                    .unwrap_or(&p)
            };
            let name = relative
                .with_extension("")
                .to_str()
                .ok_or("non-UTF8 source")?
                .replace('/', ".");
            let owner = if single {
                "."
            } else if p.starts_with(INSPECTOR) {
                if packages[REG].0.owns(&name) {
                    REG
                } else {
                    INSPECTOR
                }
            } else if p.starts_with(interface) {
                INTERFACE
            } else if p.starts_with("Reg") {
                "Reg"
            } else {
                "."
            };
            let (package, build) = if owner == INSPECTOR {
                ("leanInspector", Path::new("lean-inspector/producer"))
            } else if let (INTERFACE, Some(binding)) = (owner, &binding) {
                ("leanInspectorInterface", binding.build.as_path())
            } else {
                let (pkg, build) = &packages[owner];
                (pkg.name.as_str(), build.as_path())
            };
            let row = json!({"package":package,"build":build,"source":p,"extra_builds":[],"shared_builds":[],
                "report":false,"report_utility":null,"conditional_backends":false,"plugin_input":false});
            if modules.insert(name.clone(), row).is_some() {
                return Err(format!("ambiguous module ownership: {name}").into());
            }
            if let Some(globs) = &globs {
                if globs.iter().any(|glob| matches_glob(glob, &name)) {
                    release_roots.insert(name);
                }
            } else if p.starts_with("D5")
                || p.starts_with("Reg")
                || p == Path::new("Trureturing.lean")
            {
                release_roots.insert(name);
            }
        }
        if let Some(globs) = globs {
            for glob in globs {
                if !glob_suffix(glob.as_bytes()) && !release_roots.contains(&glob) {
                    return Err(format!("unknown Lean module: {glob}").into());
                }
            }
        }
        Ok(Inventory {
            modules,
            release_roots,
            config_dir: binding.map_or_else(|| PathBuf::from(INTERFACE), |b| b.config_dir),
        })
    }

    #[derive(Deserialize)]
    struct Readings {
        imports: Vec<Reading>,
    }

    #[derive(Deserialize)]
    struct Reading {
        errors: Vec<Value>,
        result: Option<Header>,
    }

    #[derive(Deserialize)]
    struct Header {
        imports: Vec<Import>,
    }

    #[derive(Deserialize)]
    struct Import {
        module: String,
    }

    fn headers(names: &[String], inventory: &Inventory) -> Result<Vec<Reading>> {
        let mut input = String::new();
        for name in names {
            input.push_str(
                inventory.modules[name]["source"]
                    .as_str()
                    .ok_or("missing module source")?,
            );
            input.push('\n');
        }
        let mut child = Command::new("lean")
            .args(["--deps-json", "--stdin"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut stdin = child.stdin.take().ok_or("missing Lean input pipe")?;
        let output = std::thread::scope(|scope| -> Result<_> {
            let writer = scope.spawn(move || stdin.write_all(input.as_bytes()));
            let out = child.wait_with_output();
            writer.join().map_err(|_| "header writer failed")??;
            Ok(out?)
        })?;
        if !output.status.success() {
            return Err("Lean header reader failed".into());
        }
        let data: Readings = serde_json::from_slice(&output.stdout)?;
        if !complete(names.len(), data.imports.len()) {
            return Err("wrong number of Lean headers".into());
        }
        Ok(data.imports)
    }

    pub(crate) fn graph(args: &[OsString]) -> Result<(Value, PathBuf)> {
        graph_for(args, false)
    }

    pub(crate) fn graph_for(args: &[OsString], planning: bool) -> Result<(Value, PathBuf)> {
        let inv = inventory(planning)?;
        let requested: Option<Vec<String>> = if args.is_empty() {
            None
        } else {
            Some(
                args.iter()
                    .map(|a| a.to_str().map(str::to_owned).ok_or("invalid root"))
                    .collect::<std::result::Result<_, _>>()?,
            )
        };
        let roots: Names = if let Some(names) = &requested {
            names.iter().cloned().collect()
        } else {
            inv.modules
                .keys()
                .filter(|name| {
                    default_root(inv.release_roots.contains(*name), name.as_str() == TEMPLATE)
                })
                .cloned()
                .collect()
        };
        for root in &roots {
            if !inv.modules.contains_key(root) {
                return Err(format!("unknown Lean module: {root}").into());
            }
        }
        let mut graph = BTreeMap::new();
        let mut external = BTreeMap::new();
        let mut pending = roots.clone();
        let mut seen = roots.clone();
        while !pending.is_empty() {
            let wave: Vec<_> = std::mem::take(&mut pending).into_iter().collect();
            for batch in wave.chunks(batch_size(wave.len())) {
                let readings = headers(batch, &inv)?;
                for (name, header) in batch.iter().zip(readings) {
                    if !header.errors.is_empty() {
                        return Err(format!("invalid Lean header: {name}").into());
                    }
                    let mut local = Names::new();
                    let mut outside = Names::new();
                    for import in header.result.ok_or("missing Lean header")?.imports {
                        let dep = import.module;
                        if dep.is_empty() {
                            return Err("empty imported module name".into());
                        }
                        let internal = inv.modules.contains_key(&dep);
                        if discover(internal, seen.contains(&dep)) {
                            seen.insert(dep.clone());
                            pending.insert(dep.clone());
                        }
                        if internal {
                            local.insert(dep);
                        } else {
                            outside.insert(dep);
                        }
                    }
                    graph.insert(name.clone(), local);
                    external.insert(name.clone(), outside);
                }
            }
        }
        Ok((
            json!({"modules":inv.modules,"release_roots":inv.release_roots,"requested":requested,
            "roots":roots,"graph":graph,"external":external}),
            inv.config_dir,
        ))
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match graph(args) {
            Ok((data, _)) => {
                println!("{data}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("{err}");
                ExitCode::FAILURE
            }
        }
    }
}
