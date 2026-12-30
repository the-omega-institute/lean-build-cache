//! Git-backed utility inputs for the report publication planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(take => ensures
    take == (managed || (scoped && registration))
))]
fn included(managed: bool, registration: bool, scoped: bool) -> bool {
    managed || (scoped && registration)
}

type ResultOf<S, T> = Result<T, <S as Checkout>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Checkout:Sized{
    type Fault;
    type Paths;
    spec fn listed(self,patterns:Seq<Text>,links:bool)->(Self,ResultOf<Self,Self::Paths>);
    fn list(&mut self,patterns:&[&str],links:bool)->(out:ResultOf<Self,Self::Paths>)
        ensures (*final(self),out)==old(self).listed(patterns.deep_view(),links);
}
spec fn inventory_result<S:Checkout>(s:S,scoped:bool)->(S,ResultOf<S,S::Paths>){
    let common=seq!["D5"@,"Trureturing.lean"@,":(glob)Meta/*"@];
    s.listed(if scoped{common.push("Reg"@)}else{common},false)
}
}
#[cfg(not(verus_keep_ghost))]
trait Checkout: Sized {
    type Fault;
    type Paths;
    fn list(&mut self, patterns: &[&str], links: bool) -> ResultOf<Self, Self::Paths>;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures (*final(s),out)==inventory_result::<S>(*old(s),scoped)))]
fn inventory<S: Checkout>(s: &mut S, scoped: bool) -> ResultOf<S, S::Paths> {
    let mut patterns = vec!["D5", "Trureturing.lean", ":(glob)Meta/*"];
    if scoped {
        patterns.push("Reg");
    }
    let args = patterns.as_slice();
    #[cfg(verus_keep_ghost)]
    proof! {
        let common=seq!["D5"@,"Trureturing.lean"@,":(glob)Meta/*"@];
        vstd::assert_seqs_equal!(patterns.deep_view(),if scoped {common.push("Reg"@)}else{common});
        vstd::assert_seqs_equal!(args.deep_view(),patterns.deep_view());
    }
    s.list(args, false)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::lean_imports::{imports, resolved};
    use crate::{
        report_selection::runtime::directory,
        utility_inputs::runtime::{read, references},
    };
    use rustix::{
        fs::{self, AtFlags, FileType, Mode, OFlags},
        io::Errno,
    };
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsString,
        fs::File,
        io::Read,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Sources = BTreeMap<String, String>;

    struct Native;
    impl Checkout for Native {
        type Fault = Box<dyn Error>;
        type Paths = std::collections::btree_map::IntoKeys<String, Option<String>>;
        // verus-boundary 20fc13630b17b1005b8de56923f0bd5c7dc66d97de80d1deab61d35b607dc41c Forward the specified patterns and link mode to the shared Git reader, preserving its ordered keys and first error.
        fn list(&mut self, patterns: &[&str], links: bool) -> Result<Self::Paths> {
            Ok(crate::git_inventory::inventory(patterns, links)?.into_keys())
        }
    }

    fn capture(scoped: bool) -> Result<Sources> {
        let root = File::open(".")?;
        let mut files = Sources::new();
        let mut seen = BTreeSet::new();
        let mut last = None;
        for path in inventory(&mut Native, scoped)? {
            let (prefix, base) = path.rsplit_once('/').unwrap_or(("", &path));
            if last
                .as_ref()
                .is_none_or(|(p, _): &(String, Option<File>)| p != prefix)
            {
                last = Some((prefix.to_owned(), directory(&root, prefix)?));
            }
            let Some((_, Some(dir))) = &last else {
                continue;
            };
            let stat = match fs::statat(dir, base, AtFlags::SYMLINK_NOFOLLOW) {
                Err(Errno::NOENT) => continue,
                other => other?,
            };
            if FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile
                || !seen.insert(path.to_uppercase())
            {
                return Err(format!("unsafe or duplicate workspace path: {path}").into());
            }
            let managed =
                path == "Trureturing.lean" || path.starts_with("D5/") && path.ends_with(".lean");
            let take = included(
                managed,
                path.starts_with("Reg/") && path.ends_with(".lean"),
                scoped,
            );
            let policy =
                prefix == "Meta" && base.starts_with("FILEMAP.") && base.ends_with(".toml");
            if !take && !policy {
                continue;
            }
            let mut file = File::from(fs::openat(
                dir,
                base,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )?);
            if !file.metadata()?.is_file() {
                return Err("invalid workspace source".into());
            }
            let mut text = String::new();
            file.read_to_string(&mut text)?;
            if take {
                files.insert(path, text);
            }
        }
        Ok(files)
    }

    pub(crate) fn workspace(args: &[OsString]) -> Result<Value> {
        let targets = match args {
            [] => return read(capture(false)?),
            [flag, names] if flag == "--targets" => names.to_str().ok_or("invalid targets")?,
            _ => return Err("usage: report-utility-workspace [--targets MODULES]".into()),
        };
        let roots: BTreeSet<_> = targets.split_whitespace().collect();
        if roots.is_empty() {
            return Err("no targets".into());
        }
        let mut files = capture(true)?;
        let mut paths = BTreeMap::new();
        for path in files.keys() {
            let module = path
                .strip_suffix(".lean")
                .ok_or("invalid module path")?
                .replace('/', ".");
            if paths.insert(module, path).is_some() {
                return Err("duplicate module".into());
            }
        }
        let mut pending = Vec::new();
        for &name in &roots {
            let path = paths
                .get(name)
                .ok_or_else(|| format!("missing target {name}"))?;
            if **path != format!("{}.lean", name.replace('.', "/")) {
                return Err("invalid target".into());
            }
            pending.push(name.to_owned());
        }
        let mut seen = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let path = paths[&name];
            let text = &files[path];
            let refs = references(text, roots.contains(name.as_str()));
            for (dep, reference) in imports(text)?
                .into_iter()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .map(|s| (s, false))
                .chain(refs.into_iter().map(|s| (s, true)))
            {
                let owned =
                    dep == "Trureturing" || dep.starts_with("D5.") || dep.starts_with("Reg.");
                let present = paths.contains_key(&dep);
                if !resolved(present, owned, reference) {
                    return Err(format!("missing dependency {dep} of {name}").into());
                }
                if present {
                    pending.push(dep)
                }
            }
        }
        drop(paths);
        files.retain(|path, _| {
            seen.contains(&path.strip_suffix(".lean").unwrap().replace('/', "."))
        });
        let mut result = read(files)?;
        let mut modules: Vec<_> = seen.into_iter().collect();
        modules.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
        result["modules"] = json!(modules);
        Ok(result)
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match workspace(args) {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("utility workspace: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[derive(Default)]
        struct Mock {
            calls: Vec<String>,
            paths: Vec<String>,
            fail: Option<&'static str>,
        }
        impl Checkout for Mock {
            type Fault = Box<dyn Error>;
            type Paths = std::vec::IntoIter<String>;
            fn list(&mut self, patterns: &[&str], links: bool) -> Result<Self::Paths> {
                self.calls
                    .push(format!("git {links} {}", patterns.join(" ")));
                if self.fail == Some("git") {
                    return Err("index unavailable".into());
                }
                Ok(std::mem::take(&mut self.paths).into_iter())
            }
        }
        #[test]
        fn inventory_limits_reg_to_scoped_requests_and_never_allows_links() {
            for (scoped, args) in [
                (false, "git false D5 Trureturing.lean :(glob)Meta/*"),
                (true, "git false D5 Trureturing.lean :(glob)Meta/* Reg"),
            ] {
                let mut s = Mock {
                    paths: vec!["D5/A.lean".into(), "Meta/B".into()],
                    ..Default::default()
                };
                let names = inventory(&mut s, scoped).unwrap().collect::<Vec<_>>();
                assert_eq!(names, ["D5/A.lean", "Meta/B"]);
                assert_eq!(s.calls, [args]);
            }
        }
        #[test]
        fn inventory_keeps_the_git_error_without_a_second_request() {
            let mut s = Mock {
                fail: Some("git"),
                ..Default::default()
            };
            assert_eq!(
                inventory(&mut s, true).unwrap_err().to_string(),
                "index unavailable"
            );
            assert_eq!(s.calls, ["git false D5 Trureturing.lean :(glob)Meta/* Reg"]);
        }
    }
}
