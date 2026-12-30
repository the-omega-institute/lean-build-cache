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

use std::collections::BTreeSet;
type Found = BTreeSet<String>;
type Read<S, T> = std::result::Result<T, <S as Rules>::Error>;

#[cfg(verus_keep_ghost)]
verus! {
trait Rules:Sized{
    type Error;
    type Kind;
    spec fn invalid(p:Name)->Self::Error;
    spec fn unsafe_input(p:Name)->Self::Error;
    spec fn is_file(k:Self::Kind)->bool;
    fn matches(p:&str,x:&str)->(r:Read<Self,bool>) ensures r==match crate::report_glob::recognized(vstd::utf8::encode_utf8(p@),vstd::utf8::encode_utf8(x@)){
        Some(b)=>Ok(b),None=>Err(Self::invalid(p@)),
    };
    fn regular(k:&Self::Kind)->(r:bool) ensures r==Self::is_file(*k);
    fn reject(p:&str)->(e:Self::Error) ensures e==Self::unsafe_input(p@);
    fn insert(set:&mut Found,p:String) ensures final(set).deep_view()==old(set).deep_view().insert(p@);
}
spec fn matched<S:Rules>(p:Name,x:Name)->Read<S,bool>{
    match crate::report_glob::recognized(vstd::utf8::encode_utf8(p),vstd::utf8::encode_utf8(x)){
        Some(b)=>Ok(b),None=>Err(S::invalid(p)),
    }
}
spec fn checked<S:Rules>(inc:Seq<Item>,exc:Seq<String>)->Read<S,()>
    decreases inc.len()+exc.len()
{
    if inc.len()>0{
        match matched::<S>(inc[0].pattern@,""@){Err(e)=>Err(e),Ok(_)=>checked::<S>(inc.drop_first(),exc)}
    }else if exc.len()>0{
        match matched::<S>(exc[0]@,""@){Err(e)=>Err(e),Ok(_)=>checked::<S>(inc,exc.drop_first())}
    }else{Ok(())}
}
spec fn excluded_by<S:Rules>(ps:Seq<String>,name:Name)->Read<S,bool>
    decreases ps.len()
{
    if ps.len()==0{Ok(false)}else{
        match matched::<S>(ps[0]@,name){
            Ok(false)=>excluded_by::<S>(ps.drop_first(),name),
            r=>r,
        }
    }
}
spec fn added<S:Rules>(names:Set<Name>,path:Name,kind:S::Kind)->(Set<Name>,Read<S,()>){
    match matched::<S>(path,""@){
        Err(e)=>(names,Err(e)),
        Ok(_)=>if S::is_file(kind){(names.insert(path),Ok(()))}else{(names,Err(S::unsafe_input(path)))},
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Rules: Sized {
    type Error;
    type Kind;
    fn matches(p: &str, x: &str) -> Read<Self, bool>;
    fn regular(k: &Self::Kind) -> bool;
    fn reject(p: &str) -> Self::Error;
    fn insert(set: &mut Found, p: String);
}
impl Paths {
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==checked::<S>(self.include@,self.exclude@)))]
    fn check<S: Rules>(&self) -> Read<S, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(self.include@.skip(0)==self.include@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.include.len(),checked::<S>(self.include@,self.exclude@)==checked::<S>(self.include@.skip(i as int),self.exclude@),
            decreases self.include.len()-i,
        ))]
        while i < self.include.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(self.include@.skip(i as int).drop_first()==self.include@.skip(i+1));}
            S::matches(self.include[i].pattern.as_str(), "")?;
            i += 1;
        }
        let mut j = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(self.include@.skip(i as int)==Seq::<Item>::empty());assert(self.exclude@.skip(0)==self.exclude@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant j<=self.exclude.len(),checked::<S>(self.include@,self.exclude@)==checked::<S>(Seq::empty(),self.exclude@.skip(j as int)),
            decreases self.exclude.len()-j,
        ))]
        while j < self.exclude.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(self.exclude@.skip(j as int).drop_first()==self.exclude@.skip(j+1));}
            S::matches(self.exclude[j].as_str(), "")?;
            j += 1;
        }
        Ok(())
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==excluded_by::<S>(self.exclude@,path@)))]
    fn excluded<S: Rules>(&self, path: &str) -> Read<S, bool> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(self.exclude@.skip(0)==self.exclude@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=self.exclude.len(),excluded_by::<S>(self.exclude@,path@)==excluded_by::<S>(self.exclude@.skip(i as int),path@),
            decreases self.exclude.len()-i,
        ))]
        while i < self.exclude.len() {
            #[cfg(verus_keep_ghost)]
            proof! {assert(self.exclude@.skip(i as int).drop_first()==self.exclude@.skip(i+1));}
            if S::matches(self.exclude[i].as_str(), path)? {
                return Ok(true);
            }
            i += 1;
        }
        Ok(false)
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    (final(found).deep_view(),r)==added::<S>(old(found).deep_view(),path@,kind),
))]
fn add<S: Rules>(found: &mut Found, path: String, kind: S::Kind) -> Read<S, ()> {
    S::matches(path.as_str(), "")?;
    if !S::regular(&kind) {
        return Err(S::reject(path.as_str()));
    }
    S::insert(found, path);
    Ok(())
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

    struct Native;
    impl Rules for Native {
        type Error = Box<dyn Error>;
        type Kind = FileType;
        // verus-boundary a89e458e812c9872060e79387aff98f928321e1ffd5e3a7b77517923c0f6761d Forward native string slices to the shared verified report glob reader, retaining its quoted diagnostic.
        fn matches(p: &str, x: &str) -> Result<bool> {
            matches_glob(p, x)
        }
        // verus-boundary 6191ebd8afedf472b44c63d67d09ec98c83863401067e5bd9447b85346970a9e Compare the observed rustix file type to its regular-file discriminant.
        fn regular(k: &FileType) -> bool {
            *k == FileType::RegularFile
        }
        // verus-boundary 56e96679045c876cade291fda65d773cf4753c3134d6b1e9c3d088c939e3d525 Format the original registered input diagnostic.
        fn reject(p: &str) -> Self::Error {
            format!("unsafe registered input {p}").into()
        }
        // verus-boundary df18301cd005c2d2a050049ce3e5e1f338f4fe633f38063518482f0ab0d9364f Insert the owned path in the native ordered set.
        fn insert(set: &mut Found, p: String) {
            set.insert(p);
        }
    }

    impl Paths {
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
                    if !self.excluded::<Native>(&format!("{path}/"))? {
                        let next = File::from(fs::openat(dir, name, DIRECTORY, Mode::empty())?);
                        self.walk(&next, &path, pattern, found)?;
                    }
                } else if matches_glob(pattern, &path)? && !self.excluded::<Native>(&path)? {
                    add::<Native>(found, path, kind)?;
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
                } else if !self.excluded::<Native>(pattern)? {
                    let (prefix, name) = pattern.rsplit_once('/').unwrap_or(("", pattern));
                    if let Some(dir) = directory(root, prefix)? {
                        if let Some(kind) = file_type(&dir, name)? {
                            add::<Native>(&mut found, pattern.clone(), kind)?;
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
            paths.check::<Native>()?;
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
        #[test]
        fn check_visits_includes_before_excludes_and_rejects_bad_optional_patterns() {
            let p = paths(&[("**", false), ("../optional", true)], &["excluded?"]);
            assert_eq!(
                p.check::<Native>().unwrap_err().to_string(),
                "unsafe report_modules pattern \"../optional\""
            );
            let p = paths(&[("ok", true)], &["**", "excluded?"]);
            assert_eq!(
                p.check::<Native>().unwrap_err().to_string(),
                "unsafe report_modules pattern \"excluded?\""
            );
            assert!(p.excluded::<Native>("ok").unwrap());
            let p = paths(&[], &["a/**", "?"]);
            assert!(p.excluded::<Native>("a/").unwrap());
            assert!(p.excluded::<Native>("A/").is_err());
            assert!(!paths(&[], &[]).excluded::<Native>("a").unwrap());
        }
        #[test]
        fn add_checks_path_before_kind_and_preserves_prior_inputs_on_failure() {
            let mut set = Found::from(["old".to_owned()]);
            for (path, kind, error) in [
                (
                    "../a",
                    FileType::Symlink,
                    "unsafe report_modules pattern \"../a\"",
                ),
                ("a", FileType::Symlink, "unsafe registered input a"),
                ("b", FileType::Directory, "unsafe registered input b"),
            ] {
                assert_eq!(
                    add::<Native>(&mut set, path.into(), kind)
                        .unwrap_err()
                        .to_string(),
                    error
                );
                assert_eq!(set.len(), 1);
            }
            for _ in 0..2 {
                add::<Native>(&mut set, "X".into(), FileType::RegularFile).unwrap();
            }
            assert_eq!(set, Found::from(["old".to_owned(), "X".to_owned()]));
        }
    }
}
