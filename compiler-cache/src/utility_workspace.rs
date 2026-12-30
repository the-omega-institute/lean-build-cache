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

use std::collections::{BTreeMap, BTreeSet};
type Sources = BTreeMap<String, String>;
type Names = BTreeSet<String>;

#[cfg(verus_keep_ghost)]
verus! {
trait Spelling:Checkout{
    fn starts(s:&str,p:&str)->(b:bool) ensures b==prefix(s@,p@);
    fn ends(s:&str,p:&str)->(b:bool) ensures b==suffix(s@,p@);
    spec fn uppercase(s:Text)->Text;
    fn upper(s:&str)->(out:String) ensures out@==Self::uppercase(s@);
    fn remember(names:&mut Names,n:String)->(fresh:bool)
        ensures final(names).deep_view()==old(names).deep_view().insert(n@),fresh==!old(names).deep_view().contains(n@);
    spec fn unsafe_path(p:Text)->Self::Fault;
    fn reject(path:&str)->(e:Self::Fault) ensures e==Self::unsafe_path(path@);
}
spec fn prefix(s:Text,p:Text)->bool{p.len()<=s.len() && s.take(p.len() as int)==p}
spec fn suffix(s:Text,p:Text)->bool{p.len()<=s.len() && s.skip(s.len()-p.len())==p}
spec fn kept(path:Text,scoped:bool)->bool{
    path=="Trureturing.lean"@ || (suffix(path,".lean"@) && (prefix(path,"D5/"@) || (scoped && prefix(path,"Reg/"@))))
}
spec fn policy_file(dir:Text,file:Text)->bool{
    dir=="Meta"@ && prefix(file,"FILEMAP."@) && suffix(file,".toml"@)
}
spec fn checked<S:Spelling>(seen:Set<Text>,regular:bool,path:Text,dir:Text,file:Text,scoped:bool)
    ->(Set<Text>,ResultOf<S,(bool,bool)>){
    let key=S::uppercase(path);
    if !regular || seen.contains(key){(seen,Err(S::unsafe_path(path)))}
    else{(seen.insert(key),Ok((kept(path,scoped),policy_file(dir,file))))}
}
}
#[cfg(not(verus_keep_ghost))]
trait Spelling: Checkout {
    fn starts(s: &str, p: &str) -> bool;
    fn ends(s: &str, p: &str) -> bool;
    fn upper(s: &str) -> String;
    fn remember(names: &mut Names, n: String) -> bool;
    fn reject(path: &str) -> Self::Fault;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (final(seen).deep_view(),out)==checked::<S>(old(seen).deep_view(),regular,path@,dir@,file@,scoped)
))]
fn admit<S: Spelling>(
    seen: &mut Names,
    regular: bool,
    path: &str,
    dir: &str,
    file: &str,
    scoped: bool,
) -> ResultOf<S, (bool, bool)> {
    if !regular {
        return Err(S::reject(path));
    }
    let key = S::upper(path);
    if !S::remember(seen, key) {
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(seen.deep_view(),old(seen).deep_view());}
        return Err(S::reject(path));
    }
    let managed = path == "Trureturing.lean" || S::starts(path, "D5/") && S::ends(path, ".lean");
    let take = included(
        managed,
        S::starts(path, "Reg/") && S::ends(path, ".lean"),
        scoped,
    );
    let policy = dir == "Meta" && S::starts(file, "FILEMAP.") && S::ends(file, ".toml");
    Ok((take, policy))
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
    use std::{error::Error, ffi::OsString, fs::File, io::Read, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    struct Native;
    impl Checkout for Native {
        type Fault = Box<dyn Error>;
        type Paths = std::collections::btree_map::IntoKeys<String, Option<String>>;
        // verus-boundary 20fc13630b17b1005b8de56923f0bd5c7dc66d97de80d1deab61d35b607dc41c Forward the specified patterns and link mode to the shared Git reader, preserving its ordered keys and first error.
        fn list(&mut self, patterns: &[&str], links: bool) -> Result<Self::Paths> {
            Ok(crate::git_inventory::inventory(patterns, links)?.into_keys())
        }
    }

    impl Spelling for Native {
        // verus-boundary 5bd4cc660aeceb792669c1e008cac16e11d10ab62f98ba4c87435d49bb8cbf43 Match the native case-sensitive prefix on the borrowed text.
        fn starts(s: &str, p: &str) -> bool {
            s.starts_with(p)
        }
        // verus-boundary c923c85c1576d18c462932b2be8d3af5d0f8cf309372bbb14de5657158c239cf Match the native case-sensitive suffix on the borrowed text.
        fn ends(s: &str, p: &str) -> bool {
            s.ends_with(p)
        }
        // verus-boundary 0fe9c177d1da4761a0e44129097dcde593600e7ebc3e23dafa128d0912c1b109 Apply the original full Unicode uppercase mapping to the workspace path.
        fn upper(s: &str) -> String {
            s.to_uppercase()
        }
        // verus-boundary e7f089ef0af1d43b227c9efb95ea08f0e73e96da47be3b4e17dc7139f0c0969f Insert a native ordered-set key, returning whether it was new.
        fn remember(names: &mut Names, n: String) -> bool {
            names.insert(n)
        }
        // verus-boundary c15b10205ea002ad703073d1e6c74f4fdc30c45384bcc5a33d00434a88f351b4 Retain the original diagnostic and unmodified offending spelling.
        fn reject(path: &str) -> Self::Fault {
            format!("unsafe or duplicate workspace path: {path}").into()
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
            let (take, policy) = admit::<Native>(
                &mut seen,
                FileType::from_raw_mode(stat.st_mode) == FileType::RegularFile,
                &path,
                prefix,
                base,
                scoped,
            )?;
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
        impl Spelling for Mock {
            fn starts(s: &str, p: &str) -> bool {
                Native::starts(s, p)
            }
            fn ends(s: &str, p: &str) -> bool {
                Native::ends(s, p)
            }
            fn upper(s: &str) -> String {
                Native::upper(s)
            }
            fn remember(names: &mut Names, n: String) -> bool {
                Native::remember(names, n)
            }
            fn reject(path: &str) -> Self::Fault {
                Native::reject(path)
            }
        }
        #[test]
        fn unsafe_type_and_case_collisions_fail_even_for_unselected_paths() {
            let mut seen = Names::new();
            let err =
                admit::<Mock>(&mut seen, false, "D5/a.txt", "D5", "a.txt", false).unwrap_err();
            assert_eq!(
                err.to_string(),
                "unsafe or duplicate workspace path: D5/a.txt"
            );
            assert!(seen.is_empty());
            assert_eq!(
                admit::<Mock>(&mut seen, true, "D5/straße.txt", "D5", "straße.txt", false).unwrap(),
                (false, false)
            );
            let err = admit::<Mock>(
                &mut seen,
                true,
                "D5/STRASSE.txt",
                "D5",
                "STRASSE.txt",
                false,
            )
            .unwrap_err();
            assert_eq!(
                err.to_string(),
                "unsafe or duplicate workspace path: D5/STRASSE.txt"
            );
            assert_eq!(seen, Names::from(["D5/STRASSE.TXT".into()]));
        }
        #[test]
        fn managed_and_scoped_sources_are_distinct_from_exact_meta_policy_reads() {
            for (path, scoped, take, policy) in [
                ("Trureturing.lean", false, true, false),
                ("D5/A.lean", false, true, false),
                ("D5/B.LEAN", true, false, false),
                ("Reg/X.lean", false, false, false),
                ("Reg/X.lean", true, true, false),
                ("RegX/Y.lean", true, false, false),
                ("Meta/FILEMAP.X.toml", false, false, true),
                ("Meta/FILEMAP.toml", true, false, true),
                ("Meta/Sub/FILEMAP.X.toml", true, false, false),
                ("Meta/filemap.X.toml", true, false, false),
                ("Meta/FILEMAP.X.TOML", false, false, false),
            ] {
                let (dir, name) = path.rsplit_once('/').unwrap_or(("", path));
                assert_eq!(
                    admit::<Mock>(&mut Names::new(), true, path, dir, name, scoped).unwrap(),
                    (take, policy),
                    "{path}"
                );
            }
        }
    }
}
