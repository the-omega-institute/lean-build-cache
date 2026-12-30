//! Expand the authored module inventory before requesting utility inputs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (optional || count > 0)
))]
fn registration(optional: bool, count: usize) -> bool {
    optional || count > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (lean && !duplicate)
))]
fn unique_module(lean: bool, duplicate: bool) -> bool {
    lean && !duplicate
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Item {
    pattern: String,
    optional: bool,
}
#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Paths {
    include: Vec<Item>,
    exclude: Vec<String>,
}

#[cfg(verus_keep_ghost)]
verus! {
type Name=Seq<char>;
spec fn wanted(xs:Seq<Item>,p:Name)->bool{
    exists|j:int| 0<=j<xs.len() && !(#[trigger] xs[j]).optional && xs[j].pattern@==p
}
spec fn member(xs:Seq<String>,k:Name)->bool{
    exists|j:int| 0<=j<xs.len() && (#[trigger] xs[j])@==k
}
spec fn same(xs:Seq<String>,expected:Seq<&str>)->bool{
    xs.len()==expected.len() && forall|i:int| 0<=i<expected.len() ==> member(xs,(#[trigger] expected[i])@)
}
}
impl Paths {
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==wanted(self.include@,path@)))]
    fn required(&self, path: &str) -> bool {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.include.len(),
                forall|j:int| 0<=j<i ==> (#[trigger] self.include@[j]).optional || self.include@[j].pattern@!=path@,
            decreases self.include.len()-i,
        ))]
        while i < self.include.len() {
            let item = &self.include[i];
            if !item.optional && item.pattern.as_str() == path {
                return true;
            }
            i += 1;
        }
        false
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==member(values@,k@)))]
fn contains(values: &[String], k: &str) -> bool {
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant j<=values.len(),forall|i:int|0<=i<j ==> (#[trigger] values@[i])@!=k@,
        decreases values.len()-j,
    ))]
    while j < values.len() {
        if values[j].as_str() == k {
            return true;
        }
        j += 1;
    }
    false
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==same(values@,expected@)))]
fn exact(values: &[String], expected: &[&str]) -> bool {
    if values.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=expected.len(),forall|j:int|0<=j<i ==> member(values@,(#[trigger] expected@[j])@),
        decreases expected.len()-i,
    ))]
    while i < expected.len() {
        if !contains(values, expected[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::report_glob::matches_glob;
    use rustix::{
        fs::{self, AtFlags, Dir, FileType, Mode, OFlags},
        io::Errno,
    };
    use serde::{Deserialize, Deserializer};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        fs::File,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const MANIFEST: &str = "lean-report-inputs.json";
    const LOADER: &str = "tools/scripts/report/lean-report-selection.py";
    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW)
        .union(OFlags::CLOEXEC);

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields, rename_all = "kebab-case")]
    struct Scopes {
        lean_report: Paths,
        scribe_content: Paths,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Execution {
        toolchain: String,
        tools: Vec<String>,
        platform: Vec<String>,
        environment: Vec<String>,
    }
    // Optional fields may be omitted, but explicit null is not a declaration.
    // verus-boundary db59af1eae7eb6610ee5562b14e7b80be94ef528723b82a087694c8cf81c55b7 Decode the declared field directly as T through serde before wrapping in Some, retaining the original null and type errors.
    fn present<'de, T: Deserialize<'de>, D: Deserializer<'de>>(
        d: D,
    ) -> std::result::Result<Option<T>, D::Error> {
        T::deserialize(d).map(Some)
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Manifest {
        schema_version: u64,
        report_modules: Paths,
        inspector_sources: Paths,
        config_inputs: Paths,
        producer_scopes: Scopes,
        #[serde(default, deserialize_with = "present")]
        dependency_sources: Option<Paths>,
        #[serde(default, deserialize_with = "present")]
        report_execution: Option<Execution>,
    }

    pub(crate) fn directory(root: &File, prefix: &str) -> Result<Option<File>> {
        let mut dir = root.try_clone()?;
        for part in prefix.split('/').filter(|s| !s.is_empty()) {
            match fs::openat(&dir, part, DIRECTORY, Mode::empty()) {
                Ok(fd) => dir = File::from(fd),
                Err(Errno::NOENT) => return Ok(None),
                Err(e) => return Err(e.into()),
            }
        }
        Ok(Some(dir))
    }

    fn file_type(dir: &File, name: &str) -> Result<Option<FileType>> {
        match fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(st) => Ok(Some(FileType::from_raw_mode(st.st_mode))),
            Err(Errno::NOENT) => Ok(None),
            Err(e) => Err(e.into()),
        }
    }

    fn add(found: &mut BTreeSet<String>, path: String, kind: FileType) -> Result<()> {
        matches_glob(&path, "")?;
        if kind != FileType::RegularFile {
            return Err(format!("unsafe registered input {path}").into());
        }
        found.insert(path);
        Ok(())
    }

    impl Paths {
        fn check(&self) -> Result<()> {
            for pattern in self.include.iter().map(|x| &x.pattern).chain(&self.exclude) {
                matches_glob(pattern, "")?;
            }
            Ok(())
        }
        fn excluded(&self, path: &str) -> Result<bool> {
            for p in &self.exclude {
                if matches_glob(p, path)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        fn walk(
            &self,
            dir: &File,
            prefix: &str,
            pattern: &str,
            found: &mut BTreeSet<String>,
        ) -> Result<()> {
            for entry in Dir::read_from(dir)? {
                let entry = entry?;
                let name = entry.file_name().to_str()?;
                if matches!(name, "." | "..") {
                    continue;
                }
                let path = if prefix.is_empty() {
                    name.to_owned()
                } else {
                    format!("{prefix}/{name}")
                };
                let Some(kind) = file_type(dir, name)? else {
                    continue;
                };
                if kind == FileType::Directory {
                    if !self.excluded(&format!("{path}/"))? {
                        let next = File::from(fs::openat(dir, name, DIRECTORY, Mode::empty())?);
                        self.walk(&next, &path, pattern, found)?;
                    }
                } else if matches_glob(pattern, &path)? && !self.excluded(&path)? {
                    add(found, path, kind)?;
                }
            }
            Ok(())
        }
        fn expand(&self, root: &File) -> Result<BTreeSet<String>> {
            let mut result = BTreeSet::new();
            for item in &self.include {
                let mut found = BTreeSet::new();
                let pattern = &item.pattern;
                if let Some((literal, _)) = pattern.split_once('*') {
                    let prefix = literal.rsplit_once('/').map_or("", |(d, _)| d);
                    if let Some(dir) = directory(root, prefix)? {
                        self.walk(&dir, prefix, pattern, &mut found)?;
                    }
                } else if !self.excluded(pattern)? {
                    let (prefix, name) = pattern.rsplit_once('/').unwrap_or(("", pattern));
                    if let Some(dir) = directory(root, prefix)? {
                        if let Some(kind) = file_type(&dir, name)? {
                            add(&mut found, pattern.clone(), kind)?;
                        }
                    }
                }
                if !registration(item.optional, found.len()) {
                    return Err(format!("missing required registration {pattern}").into());
                }
                result.extend(found);
            }
            Ok(result)
        }
    }

    pub(crate) fn modules() -> Result<Option<BTreeMap<String, String>>> {
        registered(false)
    }
    pub(crate) fn require_execution() -> Result<()> {
        registered(true)?.ok_or("missing report registration")?;
        Ok(())
    }
    fn registered(require_execution: bool) -> Result<Option<BTreeMap<String, String>>> {
        let root = File::open(".")?;
        match file_type(&root, MANIFEST)? {
            None => return Ok(None),
            Some(FileType::RegularFile) => {}
            _ => return Err("unsafe report declaration".into()),
        }
        let file = File::from(fs::openat(
            &root,
            MANIFEST,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )?);
        if !file.metadata()?.is_file() {
            return Err("invalid declaration file".into());
        }
        let data: Manifest = serde_json::from_reader(std::io::BufReader::new(file))?;
        let report = &data.producer_scopes.lean_report;
        if data.schema_version != 1 || !report.required(MANIFEST) || !report.required(LOADER) {
            return Err("invalid report declaration or producer registrations".into());
        }
        for paths in [
            &data.report_modules,
            &data.inspector_sources,
            &data.config_inputs,
            report,
            &data.producer_scopes.scribe_content,
        ]
        .into_iter()
        .chain(data.dependency_sources.as_ref())
        {
            paths.check()?;
        }
        if let Some(execution) = data.report_execution {
            if execution.toolchain != "lean-toolchain"
                || !data.config_inputs.required("lean-toolchain")
                || !data.config_inputs.expand(&root)?.contains("lean-toolchain")
                || !exact(&execution.tools, &["lake", "lean"])
                || !exact(&execution.platform, &["system", "machine"])
                || !exact(
                    &execution.environment,
                    &[
                        "LEAN_PATH",
                        "LEAN_SRC_PATH",
                        "LEAN_SYSROOT",
                        "ELAN_TOOLCHAIN",
                        "LEAN_OPTS",
                    ],
                )
            {
                return Err("unsupported report execution contract".into());
            }
        } else if require_execution {
            return Err("missing report execution contract".into());
        }
        if require_execution {
            report.expand(&root)?;
            data.inspector_sources.expand(&root)?;
            if let Some(paths) = &data.dependency_sources {
                if paths
                    .expand(&root)?
                    .iter()
                    .any(|path| !path.ends_with(".lean"))
                {
                    return Err("non-Lean dependency source".into());
                }
            }
        }
        let mut modules = BTreeMap::new();
        for path in data.report_modules.expand(&root)? {
            let stem = path.strip_suffix(".lean");
            let name = stem.unwrap_or_default().replace('/', ".");
            if !unique_module(stem.is_some(), modules.contains_key(&name)) {
                return Err(format!("invalid or duplicate Lean module {path}").into());
            }
            modules.insert(name, path);
        }
        Ok(Some(modules))
    }
    pub fn run() -> ExitCode {
        use std::io::Write;
        match modules()
            .and_then(|m| Ok(serde_json::to_vec(&m)?))
            .and_then(|bytes| Ok(std::io::stdout().lock().write_all(&bytes)?))
        {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("report selection: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        fn paths(include: &[(&str, bool)], exclude: &[&str]) -> Paths {
            Paths {
                include: include
                    .iter()
                    .map(|(p, b)| Item {
                        pattern: (*p).into(),
                        optional: *b,
                    })
                    .collect(),
                exclude: exclude.iter().map(|s| (*s).into()).collect(),
            }
        }
        #[test]
        fn required_is_literal_nonoptional_and_independent_of_exclusions() {
            let p = paths(
                &[("x.*", false), ("a", true), ("a", false), ("b", true)],
                &["a"],
            );
            assert!(p.required("a"));
            assert!(p.required("x.*"));
            for path in ["A", "b", "x.lean", ""] {
                assert!(!p.required(path));
            }
            assert!(!paths(&[], &[]).required("a"));
        }
        #[test]
        fn exact_matches_declared_length_and_each_expected_name() {
            let a = ["lean", "lake"].map(String::from);
            assert!(exact(&a, &["lake", "lean"]));
            assert!(exact(&[], &[]));
            assert!(!exact(&a, &["lean"]));
            assert!(!exact(&a, &["Lean", "lake"]));
            assert!(!exact(
                &["lean", "lean"].map(String::from),
                &["lake", "lean"]
            ));
            // This private helper tests membership for each expected item, not multiplicities.
            assert!(exact(&a, &["lean", "lean"]));
        }
        #[test]
        fn optional_manifest_fields_allow_absence_but_reject_null_and_unknown_keys() {
            let p = json!({"include":[],"exclude":[]});
            let mut v = json!({"schema_version":1,"report_modules":p,"inspector_sources":p,"config_inputs":p,
            "producer_scopes":{"lean-report":p,"scribe-content":p}});
            let data: Manifest = serde_json::from_value(v.clone()).unwrap();
            assert!(data.dependency_sources.is_none() && data.report_execution.is_none());
            for k in ["dependency_sources", "report_execution", "unknown"] {
                let mut bad = v.clone();
                bad[k] = json!(null);
                assert!(serde_json::from_value::<Manifest>(bad).is_err());
            }
            v["dependency_sources"] = p;
            assert!(
                serde_json::from_value::<Manifest>(v)
                    .unwrap()
                    .dependency_sources
                    .is_some()
            );
        }
    }
}
