//! Module keys for compiler and report publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(full => ensures
    full == (custom || unknown_family)
))]
fn requires_complete(custom: bool, unknown_family: bool) -> bool {
    custom || unknown_family
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    previous == 0 ==> next.is_none(),
    previous > 0 ==> next.is_some() && next.unwrap() + 1 == previous
))]
fn satisfy(previous: usize) -> Option<usize> {
    if previous == 0 {
        None
    } else {
        Some(previous - 1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(done => ensures
    done == (expected == derived)
))]
fn closed(expected: usize, derived: usize) -> bool {
    expected == derived
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (catalog || registration || inherited)
))]
fn may_register(catalog: bool, registration: bool, inherited: bool) -> bool {
    catalog || registration || inherited
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (registers && !already_bound)
))]
fn needs_registry(registers: bool, already_bound: bool) -> bool {
    registers && !already_bound
}

#[cfg_attr(verus_keep_ghost, verus_spec(explicit => ensures
    explicit == (requested && chars > 0 && chars < 64000)
))]
fn explicit_subset(requested: bool, chars: usize) -> bool {
    requested && chars > 0 && chars < 64000
}

#[cfg_attr(verus_keep_ghost, verus_spec(fail => ensures
    fail == (!restore && (reader_failed || missing_claim))
))]
fn report_failure(restore: bool, reader_failed: bool, missing_claim: bool) -> bool {
    !restore && (reader_failed || missing_claim)
}

#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures
    read == (checkout && selected > 0)
))]
fn needs_workspace(checkout: bool, selected: usize) -> bool {
    checkout && selected > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (wanted || supporting)
))]
fn restore_target(wanted: bool, supporting: bool) -> bool {
    wanted || supporting
}

#[cfg_attr(verus_keep_ghost, verus_spec(dir => ensures
    dir == if package@ == "reg"@ { Ok::<&str,&str>("Reg") }
    else if package@ == "leanInspectorInterface"@ {
        match interface { Some(p) => Ok(p), None => Err("invalid interface directory") }
    } else if package@ == "leanInspector"@ { Ok("tools/lean-inspector") }
    else if package@ == "regInspector"@ { Ok("tools/lean-inspector-reg") }
    else { Ok(".") },
))]
fn package_directory<'a>(
    package: &str,
    interface: Option<&'a str>,
) -> Result<&'a str, &'static str> {
    if package == "reg" {
        Ok("Reg")
    } else if package == "leanInspectorInterface" {
        match interface {
            Some(p) => Ok(p),
            None => Err("invalid interface directory"),
        }
    } else if package == "leanInspector" {
        Ok("tools/lean-inspector")
    } else if package == "regInspector" {
        Ok("tools/lean-inspector-reg")
    } else {
        Ok(".")
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!root || (name is Some && name->Some_0@ == package@)),
))]
fn known_package(root: bool, name: Option<&str>, package: &str) -> bool {
    !root
        || match name {
            Some(n) => n == package,
            None => false,
        }
}

pub mod runtime {
    use super::*;
    #[cfg(not(verus_keep_ghost))]
    use crate::module_settings::{project, rows};
    #[cfg(not(verus_keep_ghost))]
    use crate::staged_compiler::runtime::fingerprint;
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    #[cfg(not(verus_keep_ghost))]
    use std::{env, error::Error, ffi::OsString, fs, path::Path, process::ExitCode};
    #[cfg(not(verus_keep_ghost))]
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    #[cfg(not(verus_keep_ghost))]
    const OMEGA: &str = "the-omega-institute/omegamath";

    #[cfg(not(verus_keep_ghost))]
    struct Package {
        config: Value,
        plain: String,
        mathlib: String,
        complete: String,
    }

    #[cfg(not(verus_keep_ghost))]
    fn upstream(url: &str) -> bool {
        url.strip_suffix(".git").unwrap_or(url)
            == "https://github.com/the-omega-institute/omegamath"
    }

    #[cfg(not(verus_keep_ghost))]
    fn certified(packages: &[Value], requirements: &[Value]) -> Result<bool> {
        let Some(omega) = packages.iter().find(|p| p["name"] == "omegamath") else {
            return Ok(false);
        };
        let file = Path::new("Meta/omegamath-release.json");
        if omega["type"] != "git"
            || !omega["url"].as_str().is_some_and(upstream)
            || !matches!(&omega["subDir"], Value::Null) && omega["subDir"] != ""
            || !omega["rev"].as_str().is_some_and(|s| !s.is_empty())
            || !file.is_file()
            || !Path::new("src/D5Checks/host_lake.py").is_file()
        {
            return Ok(false);
        }
        let receipt: Value = serde_json::from_slice(&fs::read(file)?)?;
        Ok(receipt["repository"] == OMEGA
            && receipt["source"] == omega["rev"]
            && requirements
                .iter()
                .filter(|r| r["name"] == "omegamath")
                .all(|r| {
                    r.as_object().is_some_and(|obj| {
                        obj.keys()
                            .all(|k| matches!(k.as_str(), "name" | "git" | "rev" | "scope"))
                    }) && r
                        .get("git")
                        .is_none_or(|g| g.as_str().is_some_and(upstream))
                }))
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn file_sha(path: &Path) -> Result<String> {
        Ok(format!("{:x}", Sha256::digest(fs::read(path)?)))
    }

    #[cfg(test)]
    #[test]
    fn root_package_requires_the_declared_lake_name() {
        assert_eq!(package_directory("sample", None), Ok("."));
        assert!(known_package(true, Some("sample"), "sample"));
        assert!(!known_package(true, None, "sample"));
        assert!(!known_package(true, Some("other"), "sample"));
        assert_eq!(package_directory("reg", None), Ok("Reg"));
        assert_eq!(
            package_directory("leanInspectorInterface", Some("bound")),
            Ok("bound")
        );
        assert_eq!(
            package_directory("leanInspectorInterface", None),
            Err("invalid interface directory")
        );
        assert!(known_package(false, None, "leanInspectorInterface"));
    }

    #[cfg(test)]
    #[test]
    fn import_closure_keeps_only_reachable_known_roots_and_handles_cycles() {
        let graph: BTreeMap<String, Vec<String>> = BTreeMap::from([
            ("a".into(), vec!["b".into(), "c".into()]),
            ("b".into(), vec!["leaf".into(), "leaf".into()]),
            ("c".into(), vec!["leaf".into()]),
            ("leaf".into(), vec![]),
            ("side".into(), vec![]),
            ("cycle".into(), vec!["back".into()]),
            ("back".into(), vec!["cycle".into()]),
        ]);
        let names = |xs: &[&str]| xs.iter().map(|s| s.to_string()).collect::<BTreeSet<_>>();
        assert_eq!(import_closure(&graph, &names(&["absent"])), names(&[]));
        assert_eq!(
            import_closure(&graph, &names(&["a", "absent", "b"])),
            names(&["a", "b", "c", "leaf"])
        );
        assert_eq!(
            import_closure(&graph, &names(&["c", "cycle"])),
            names(&["c", "leaf", "back", "cycle"])
        );
    }

    #[cfg(test)]
    #[test]
    fn dependency_order_pops_smallest_ready_node_and_counts_repeated_edges() {
        let graph: BTreeMap<String, Vec<String>> = BTreeMap::from([
            ("z".into(), vec![]),
            ("a".into(), vec!["b".into(), "b".into()]),
            ("b".into(), vec![]),
            ("join".into(), vec!["z".into(), "b".into(), "a".into()]),
        ]);
        assert_eq!(
            dependency_order(&graph).unwrap(),
            vec!["b", "a", "z", "join"]
        );
        let graph: BTreeMap<String, Vec<String>> = BTreeMap::new();
        assert!(dependency_order(&graph).unwrap().is_empty());
    }
    #[cfg(test)]
    #[test]
    fn dependency_order_checks_all_missing_edges_before_cycles() {
        let mut graph: BTreeMap<String, Vec<String>> = BTreeMap::from([
            ("loop".into(), vec!["loop".into()]),
            ("b".into(), vec!["absent".into()]),
            ("a".into(), vec!["loop".into(), "z".into(), "c".into()]),
        ]);
        assert_eq!(
            dependency_order(&graph).unwrap_err().to_string(),
            "missing dependency: z"
        );
        graph.remove("a");
        assert_eq!(
            dependency_order(&graph).unwrap_err().to_string(),
            "missing dependency: absent"
        );
        graph.remove("b");
        assert_eq!(
            dependency_order(&graph).unwrap_err().to_string(),
            "cycle in compiler dependencies"
        );
    }

    #[cfg(not(verus_keep_ghost))]
    impl Package {
        fn load(package: &str, interface: &Path) -> Result<Self> {
            let dir = Path::new(package_directory(package, interface.to_str())?);
            let dsl = dir.join("lakefile.lean");
            let config = if dsl.is_file() {
                json!({"lakefile.lean":file_sha(&dsl)?})
            } else {
                let input: toml::Value =
                    toml::from_str(&fs::read_to_string(dir.join("lakefile.toml"))?)?;
                serde_json::to_value(input)?
            };
            if !known_package(dir == Path::new("."), config["name"].as_str(), package) {
                return Err(format!("unknown compiler package: {package}").into());
            }
            let file = dir.join("lake-manifest.json");
            let mut lock: Value = if file.is_file() {
                serde_json::from_slice(&fs::read(file)?)?
            } else {
                json!({})
            };
            let mut packages = rows(&lock, "packages")?.to_vec();
            lock.as_object_mut()
                .ok_or("invalid manifest")?
                .remove("packages");
            let requirements = rows(&config, "require")?;
            if packages
                .iter()
                .chain(requirements)
                .any(|p| !p["name"].is_string())
            {
                return Err("missing package name".into());
            }
            packages.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
            if packages.windows(2).any(|p| p[0]["name"] == p[1]["name"]) {
                return Err("duplicate package in manifest".into());
            }
            let plain = fingerprint(&json!([
                lock,
                packages
                    .iter()
                    .filter(|p| p["type"] == "path")
                    .collect::<Vec<_>>(),
                requirements
                    .iter()
                    .filter(|p| p["path"].as_str().is_some_and(|s| !s.is_empty()))
                    .collect::<Vec<_>>()
            ]))?;
            let complete = fingerprint(&json!([lock, packages, requirements]))?;
            let mathlib = if certified(&packages, requirements)? {
                fingerprint(&json!([
                    lock,
                    packages
                        .iter()
                        .filter(|p| p["name"] != "omegamath")
                        .collect::<Vec<_>>(),
                    requirements
                        .iter()
                        .filter(|p| p["name"] != "omegamath")
                        .collect::<Vec<_>>()
                ]))?
            } else {
                complete.clone()
            };
            Ok(Self {
                config,
                plain,
                complete,
                mathlib,
            })
        }

        fn pin(&self, custom: bool, external: &[String]) -> &str {
            let mut mathlib = false;
            let mut unknown = false;
            for name in external {
                match name.split('.').next().unwrap_or_default() {
                    "Init" | "Lean" | "Std" | "Lake" => {}
                    "Mathlib" | "Archive" | "Counterexamples" | "Batteries" | "Qq" | "Aesop"
                    | "ProofWidgets" | "ImportGraph" | "LeanSearchClient" | "Plausible" | "Cli" => {
                        mathlib = true
                    }
                    _ => unknown = true,
                }
            }
            if requires_complete(custom, unknown) {
                &self.complete
            } else if mathlib {
                &self.mathlib
            } else {
                &self.plain
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn dependency_order(graph: &BTreeMap<String, Vec<String>>) -> Result<Vec<&str>> {
        let mut pending = BTreeMap::new();
        let mut reverse: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        let mut ready = BTreeSet::new();
        for (name, deps) in graph {
            pending.insert(name.as_str(), deps.len());
            if deps.is_empty() {
                ready.insert(name.as_str());
            }
            for dep in deps {
                if !graph.contains_key(dep) {
                    return Err(format!("missing dependency: {dep}").into());
                }
                reverse.entry(dep).or_default().push(name);
            }
        }
        let mut order = Vec::with_capacity(graph.len());
        while let Some(name) = ready.pop_first() {
            order.push(name);
            for dependent in reverse.get(name).into_iter().flatten() {
                let count = pending.get_mut(dependent).ok_or("missing node")?;
                *count = satisfy(*count).ok_or("duplicate dependency")?;
                if *count == 0 {
                    ready.insert(*dependent);
                }
            }
        }
        if !closed(graph.len(), order.len()) {
            return Err("cycle in compiler dependencies".into());
        }
        Ok(order)
    }

    #[cfg(not(verus_keep_ghost))]
    fn project_reports(input: Value) -> Result<Value> {
        const REGISTRY: &str = "LeanInformationAudit.TemplateEnrollment";
        const FORMAT: &str = "stratalint-raw-lean-report-v4";
        let targets = input["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        let utilities = input["utilities"].as_object().ok_or("missing utilities")?;
        let selected = input["selected"].as_object().ok_or("missing selection")?;
        let mut graph = BTreeMap::new();
        for (name, row) in targets {
            graph.insert(name.clone(), serde_json::from_value(row["deps"].clone())?);
        }
        let mut registered = BTreeSet::new();
        for name in dependency_order(&graph)? {
            if may_register(
                name == "LeanInformationAuditInterface.Contract.Catalog",
                name == "LeanInformationAuditInterface.Contract.Registration",
                graph[name].iter().any(|n| registered.contains(n.as_str())),
            ) {
                registered.insert(name);
            }
        }
        let mut reports = BTreeMap::new();
        let mut empty = BTreeMap::new();
        for (name, path) in selected {
            let mut row = targets.get(name).ok_or("unknown report target")?.clone();
            let utility = utilities
                .get(path.as_str().ok_or("invalid report path")?)
                .unwrap_or(&Value::Null);
            let mut deps = BTreeSet::from([name.as_str()]);
            if !utility.is_null() {
                deps.insert(
                    utility["claimModule"]
                        .as_str()
                        .ok_or("missing claim module")?,
                );
            }
            let key = |deps: &BTreeSet<&str>| -> Result<String> {
                let mut keys = Vec::new();
                for n in deps {
                    let compiler = targets
                        .get(*n)
                        .ok_or_else(|| format!("unknown report dependency {n}"))?;
                    keys.push((*n, compiler["key"].as_str().ok_or("missing compiler key")?));
                }
                fingerprint(&json!(["report-v1", name, FORMAT, utility, keys]))
            };
            if needs_registry(registered.contains(name.as_str()), deps.contains(REGISTRY)) {
                // Only producer-checked empty input projections can use this alternative.
                empty.insert(name, json!({"key":key(&deps)?,"deps":deps}));
                deps.insert(REGISTRY);
            }
            row["compiler_input"] = row["key"].take();
            row["key"] = json!(key(&deps)?);
            row["report_inputs"] = json!(deps);
            reports.insert(name, row);
        }
        Ok(json!({"targets":reports,"empty_projections":empty}))
    }

    type Roots = BTreeSet<String>;
    type RootIter<'a> = std::collections::btree_set::Iter<'a, String>;
    #[cfg(verus_keep_ghost)]
    use vstd::{assert_seqs_equal_internal, assert_sets_equal_internal};
    #[cfg(verus_keep_ghost)]
    verus! {
    type Name=Seq<char>;
    type Imports=Map<Name,Seq<Name>>;
    pub(crate) open spec fn refs(xs:Seq<&String>)->Seq<Name>{xs.map_values(|s:&String|s@)}
    pub(crate) trait KeyGraph:Sized{
        spec fn imports(&self)->Imports;
        spec fn remaining<'a>(it:&RootIter<'a>)->Seq<&'a String>;
        fn roots<'a>(names:&'a Roots)->(it:RootIter<'a>)
            ensures refs(Self::remaining(&it)).to_set()==names.deep_view();
        fn next_root<'a>(it:&mut RootIter<'a>)->(r:Option<&'a String>)
            ensures match r{
                None=>Self::remaining(old(it)).len()==0,
                Some(k)=>Self::remaining(old(it)).len()>0 && k==Self::remaining(old(it))[0]
                    && Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
            };
        fn contains(&self,key:&String)->(r:bool)
            ensures r==self.imports().contains_key(key@);
        fn insert(names:&mut Roots,key:&String)->(r:bool)
            ensures final(names).deep_view()==old(names).deep_view().insert(key@), r==!old(names).deep_view().contains(key@);
        fn push_deps<'a>(&'a self,stack:&mut Vec<&'a String>,key:&String)
            requires self.imports().contains_key(key@),
            ensures refs(final(stack)@)==refs(old(stack)@)+self.imports()[key@];
    }
    pub(crate) open spec fn all_known(g:Imports)->bool {
        forall|x:Name| #[trigger] g.contains_key(x) ==> g[x].to_set().subset_of(g.dom())
    }
    pub(crate) open spec fn follows(g:Imports,seen:Set<Name>,all:Set<Name>)->bool {
        forall|x:Name| #[trigger] seen.contains(x) ==> g.contains_key(x) && g[x].to_set().subset_of(all)
    }
    pub(crate) open spec fn covers(g:Imports,start:Set<Name>,names:Set<Name>)->bool {
        start.subset_of(names) && follows(g,names,names)
    }
    pub(crate) open spec fn minimal(g:Imports,start:Set<Name>,names:Set<Name>)->bool {
        forall|other:Set<Name>| #[trigger] covers(g,start,other) ==> names.subset_of(other)
    }
    spec fn frontier(g:Imports,start:Set<Name>,seen:Set<Name>,stack:Seq<Name>)->bool{
        let known=seen.union(stack.to_set());
        &&& start.subset_of(known)
        &&& known.subset_of(g.dom())
        &&& follows(g,seen,known)
        &&& minimal(g,start,known)
    }
    proof fn advance(g:Imports,start:Set<Name>,seen:Set<Name>,rest:Seq<Name>,x:Name)
        requires all_known(g),frontier(g,start,seen,rest.push(x)),
        ensures g.contains_key(x),
            seen.contains(x) ==> frontier(g,start,seen,rest),
            !seen.contains(x) ==> frontier(g,start,seen.insert(x),rest+g[x]),
            !seen.contains(x) ==> g.dom().difference(seen.insert(x)).len()<g.dom().difference(seen).len(),
    {
        let prev=seen.union(rest.push(x).to_set());
        rest.lemma_push_to_set_commute(x);
        assert(prev.contains(x));
        if seen.contains(x) {
            vstd::assert_sets_equal!(prev,seen.union(rest.to_set()));
        } else {
            let next=seen.insert(x).union((rest+g[x]).to_set());
            broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
            vstd::assert_sets_equal!((rest+g[x]).to_set(),rest.to_set().union(g[x].to_set()));
            vstd::assert_sets_equal!(next,prev.union(g[x].to_set()));
            assert(prev.subset_of(next));
            assert forall|n:Name| #[trigger] seen.insert(x).contains(n) implies
                g.contains_key(n) && g[n].to_set().subset_of(next) by {
                if n!=x {assert(seen.contains(n));assert(g[n].to_set().subset_of(prev));}
            }
            assert forall|other:Set<Name>| #[trigger] covers(g,start,other) implies next.subset_of(other) by {
                assert(prev.subset_of(other));
                assert(other.contains(x));
                assert(g[x].to_set().subset_of(other));
            }
            assert(g.dom().difference(seen).contains(x));
            vstd::assert_sets_equal!(g.dom().difference(seen.insert(x)),g.dom().difference(seen).remove(x));
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait KeyGraph: Sized {
        fn roots(names: &Roots) -> RootIter<'_>;
        fn next_root<'a>(it: &mut RootIter<'a>) -> Option<&'a String>;
        fn contains(&self, key: &String) -> bool;
        fn insert(names: &mut Roots, key: &String) -> bool;
        fn push_deps<'a>(&'a self, stack: &mut Vec<&'a String>, key: &String);
    }
    #[cfg(not(verus_keep_ghost))]
    impl KeyGraph for BTreeMap<String, Vec<String>> {
        // verus-boundary 01a2f9d6da13a7afec3e895aa768833c552d0f271e89ae6e188d29bb4abc9bbd Observe the std BTreeSet iterator for the requested root names.
        fn roots(names: &Roots) -> RootIter<'_> {
            names.iter()
        }
        // verus-boundary ea012da782dada871f235c6125c1f93a8a03f5c9b134a07d2d7a68a2beb48489 Advance the borrowed std BTreeSet iterator and expose its next element.
        fn next_root<'a>(it: &mut RootIter<'a>) -> Option<&'a String> {
            it.next()
        }
        // verus-boundary 9c960d4426cf73932d2a3e0c1a4c4e7ecdd474d9f5d6ec817e17cc4b6f9f0625 Use the native BTreeMap string lookup for graph membership.
        fn contains(&self, key: &String) -> bool {
            self.contains_key(key)
        }
        // verus-boundary faeb7823323368cf7b59e046704904e5e953fe990c986a55a5c1c4b26ba6989e Clone a name into the std BTreeSet and return its insertion result.
        fn insert(names: &mut Roots, key: &String) -> bool {
            names.insert(key.clone())
        }
        // verus-boundary 8f40f75773e5e494c7aa9edae491e41b02bac17e98739c9a05378a711270ac02 Extend the borrowed Vec with the existing dependency row in native Vec order, preserving repeats.
        fn push_deps<'a>(&'a self, stack: &mut Vec<&'a String>, key: &String) {
            stack.extend(self[key].iter())
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        refs(out@).to_set()==roots.deep_view().intersect(graph.imports().dom()),
    ))]
    fn known_roots<'a, G: KeyGraph>(graph: &G, roots: &'a Roots) -> Vec<&'a String> {
        let mut pending = Vec::new();
        let mut it = G::roots(roots);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant refs(pending@).to_set().union(refs(G::remaining(&it)).to_set().intersect(graph.imports().dom()))
                ==roots.deep_view().intersect(graph.imports().dom()),
            decreases G::remaining(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(G::remaining(&it)));
            let Some(name) = G::next_root(&mut it) else {
                return pending;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(refs(prev@).drop_first()==refs(G::remaining(&it)));
                assert(refs(prev@)[0]==name@);
                broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
                assert(refs(prev@)==seq![name@]+refs(G::remaining(&it)));
                vstd::assert_sets_equal!(refs(prev@).to_set(),refs(G::remaining(&it)).to_set().insert(name@));
            }
            if graph.contains(name) {
                #[cfg(verus_keep_ghost)]
                let prior: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(refs(pending@)));
                pending.push(name);
                #[cfg(verus_keep_ghost)]
                proof! {assert(refs(pending@)==prior@.push(name@));
                prior@.lemma_push_to_set_commute(name@);}
            }
        }
    }

    // Every current caller has already checked all dependency edges. Unknown
    // requested roots are ignored, but missing transitive imports are not.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires all_known(graph.imports()),
        ensures covers(graph.imports(),roots.deep_view().intersect(graph.imports().dom()),out.deep_view()),
            minimal(graph.imports(),roots.deep_view().intersect(graph.imports().dom()),out.deep_view()),
    ))]
    pub(crate) fn import_closure<G: KeyGraph>(graph: &G, roots: &Roots) -> Roots {
        let mut pending = known_roots(graph, roots);
        let mut result = Roots::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_sets_equal!(result.deep_view(),Set::<Name>::empty());
            let start=roots.deep_view().intersect(graph.imports().dom());
            assert(minimal(graph.imports(),start,start));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant all_known(graph.imports()),
                frontier(graph.imports(),roots.deep_view().intersect(graph.imports().dom()),result.deep_view(),refs(pending@)),
            decreases graph.imports().dom().difference(result.deep_view()).len(),pending.len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&String>, Set<Name>)> =
                verus_exec_expr!(Ghost((pending@,result.deep_view())));
            let Some(name) = pending.pop() else {
                return result;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(refs(prev@.0).last()==name@);vstd::assert_seqs_equal!(refs(prev@.0),refs(pending@).push(name@));
                advance(graph.imports(),roots.deep_view().intersect(graph.imports().dom()),result.deep_view(),refs(pending@),name@);
            }
            if G::insert(&mut result, name) {
                graph.push_deps(&mut pending, name);
            } else {
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_sets_equal!(prev@.1,result.deep_view());}
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    #[derive(serde::Deserialize)]
    struct Scope {
        targets: BTreeMap<String, Value>,
        reported: Option<BTreeMap<String, String>>,
        requested: Option<BTreeSet<String>>,
        scope_roots: Option<BTreeSet<String>>,
        #[serde(default)]
        scope_inputs: BTreeMap<String, BTreeSet<String>>,
        utilities: Option<BTreeMap<String, Value>>,
        #[serde(default)]
        utility_error: bool,
        #[serde(default)]
        restore_only: bool,
    }

    #[cfg(not(verus_keep_ghost))]
    fn resolve_scope(mut req: Scope, checkout: bool) -> Result<Value> {
        let reported = req.reported.unwrap_or_default();
        let mut graph = BTreeMap::new();
        for (name, row) in &req.targets {
            graph.insert(name.clone(), serde_json::from_value(row["deps"].clone())?);
        }
        dependency_order(&graph)?;
        if !reported.keys().all(|name| graph.contains_key(name)) {
            return Err("reported module is outside the compiler release".into());
        }
        let mut wanted = match &req.requested {
            Some(names) => import_closure(&graph, names),
            None => graph.keys().cloned().collect(),
        };
        let select = |names: &BTreeSet<String>| -> BTreeMap<String, String> {
            reported
                .iter()
                .filter(|(name, _)| names.contains(*name))
                .map(|(n, p)| (n.clone(), p.clone()))
                .collect()
        };
        let mut selected = select(&wanted);
        let roots: BTreeSet<_> = req
            .requested
            .iter()
            .flatten()
            .filter(|n| selected.contains_key(*n))
            .cloned()
            .collect();
        let count = selected.keys().map(|n| n.chars().count() + 1).sum();
        let subset = explicit_subset(req.requested.is_some(), count)
            .then(|| selected.keys().collect::<Vec<_>>());
        let mut output = json!({"subset":subset,"roots":roots,"wanted":wanted,"selected":selected});
        if needs_workspace(checkout, selected.len()) {
            let args = match subset {
                Some(names) => vec![
                    OsString::from("--targets"),
                    OsString::from(
                        names
                            .into_iter()
                            .map(String::as_str)
                            .collect::<Vec<_>>()
                            .join(" "),
                    ),
                ],
                None => Vec::new(),
            };
            match crate::utility_workspace::runtime::workspace(&args) {
                Ok(mut inputs) => {
                    req.scope_inputs = serde_json::from_value(inputs["scope_inputs"].take())?;
                    req.utilities = Some(serde_json::from_value(inputs["utilities"].take())?);
                }
                Err(e) if !report_failure(req.restore_only, true, false) => {
                    eprintln!(
                        "Report inputs unavailable; restoring matching compiler artifacts: {e}"
                    );
                    req.utility_error = true;
                }
                Err(e) => return Err(e),
            }
        }
        // Resolve the parser scope before any claim or utility references expand it.
        if !selected.is_empty() && req.utilities.is_none() && !req.utility_error {
            return Ok(output);
        }
        let utilities = req.utilities.unwrap_or_default();
        if checkout {
            output["reported"] = json!(reported);
            output["utilities"] = json!(utilities);
        }
        let mut scope_roots = req.scope_roots;
        if !selected.is_empty() && req.utility_error {
            if report_failure(req.restore_only, true, false) {
                return Err("report utility inputs unavailable".into());
            }
            selected.clear();
        } else if !selected.is_empty() {
            if let Some(scope) = scope_roots.as_mut().filter(|_| !roots.is_empty()) {
                for name in &roots {
                    if let Some(extra) = req.scope_inputs.get(&reported[name]) {
                        scope.extend(extra.iter().cloned());
                    }
                }
                wanted.extend(import_closure(&graph, scope));
                selected = select(&wanted);
            }
            let mut missing = Vec::new();
            for (name, path) in &selected {
                if let Some(row) = utilities.get(path) {
                    let claim = row["claimModule"].as_str().ok_or("missing claim module")?;
                    if !graph.contains_key(claim) {
                        missing.push(name.clone());
                    }
                }
            }
            if report_failure(req.restore_only, false, !missing.is_empty()) {
                return Err("report dependency is outside the compiler publication".into());
            }
            for name in missing {
                selected.remove(&name);
            }
        }
        let mut rows = req.targets;
        let mut projected =
            project_reports(json!({"targets":rows,"selected":selected,"utilities":utilities}))?;
        let mut support = BTreeSet::new();
        for name in reported.keys() {
            if selected.contains_key(name) {
                let report = projected["targets"][name].take();
                support.extend(serde_json::from_value::<Vec<String>>(
                    report["report_inputs"].clone(),
                )?);
                rows.insert(name.clone(), report);
            } else {
                let row = rows.get_mut(name).ok_or("missing report row")?;
                row["compiler_input"] = row["key"].take();
                row["report_inputs"] = json!([]);
            }
        }
        let supporting = import_closure(&graph, &support);
        output["supporting"] = json!(supporting.difference(&wanted).collect::<Vec<_>>());
        output["targets"] = json!(rows);
        output["scope_roots"] = json!(scope_roots);
        output["wanted"] = json!(wanted);
        output["selected"] = json!(selected);
        output["empty_projections"] = projected["empty_projections"].take();
        Ok(output)
    }

    #[cfg(not(verus_keep_ghost))]
    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Checkout {
        targets: BTreeMap<String, Value>,
        requested: Option<BTreeSet<String>>,
        scope_roots: Option<BTreeSet<String>>,
        #[serde(default)]
        restore_only: bool,
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn checkout_reports(data: &[u8]) -> Result<Value> {
        let Checkout {
            targets,
            requested,
            scope_roots,
            restore_only,
        } = serde_json::from_slice(data)?;
        let reported = crate::report_selection::runtime::modules()?;
        resolve_scope(
            Scope {
                targets,
                reported,
                requested,
                scope_roots,
                restore_only,
                scope_inputs: BTreeMap::new(),
                utilities: None,
                utility_error: false,
            },
            true,
        )
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn checkout(file: &std::ffi::OsStr) -> ExitCode {
        report_result(
            fs::read(file)
                .map_err(Into::into)
                .and_then(|data| checkout_reports(&data)),
        )
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn report(file: &std::ffi::OsStr, scope: bool) -> ExitCode {
        report_result(fs::read(file).map_err(Into::into).and_then(|data| {
            if scope {
                resolve_scope(serde_json::from_slice(&data)?, false)
            } else {
                project_reports(serde_json::from_slice(&data)?)
            }
        }))
    }
    #[cfg(not(verus_keep_ghost))]
    fn report_result(result: Result<Value>) -> ExitCode {
        match result {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("report targets: {e}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn current_environment() -> Result<crate::Environment> {
        let platform = crate::Platform {
            system: match env::consts::OS {
                "macos" => "darwin",
                os => os,
            }
            .into(),
            machine: env::consts::ARCH.into(),
        };
        crate::environment(Path::new("."), platform).map_err(|e| match e {
            crate::Failure::Refused(err) => err,
            crate::Failure::Unsupported(msg) => Box::<dyn Error>::from(msg),
        })
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn targets(args: &[OsString]) -> Result<Value> {
        keyed_targets(args, false).map(|(data, _)| data)
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn restore_targets(args: &[OsString]) -> Result<Value> {
        let with_reports = || -> Result<Option<Value>> {
            let Some(reported) = crate::report_selection::runtime::modules()? else {
                return Ok(None);
            };
            if reported.is_empty() {
                return Ok(None);
            }
            let roots: BTreeSet<String> = args
                .iter()
                .map(|s| s.to_str().map(str::to_owned).ok_or("invalid root"))
                .collect::<std::result::Result<_, _>>()?;
            // Utility claims can point outside the compiler imports of the requested roots.
            let mut data = targets(&[])?;
            if !roots.iter().all(|root| data["targets"].get(root).is_some()) {
                return Ok(None);
            }
            let projection = resolve_scope(
                Scope {
                    targets: serde_json::from_value(data["targets"].clone())?,
                    reported: Some(reported),
                    requested: Some(roots.clone()),
                    scope_roots: Some(roots),
                    restore_only: true,
                    scope_inputs: BTreeMap::new(),
                    utilities: None,
                    utility_error: false,
                },
                true,
            )?;
            let wanted: BTreeSet<String> = serde_json::from_value(projection["wanted"].clone())?;
            let supporting: BTreeSet<String> =
                serde_json::from_value(projection["supporting"].clone())?;
            for (name, path) in projection["selected"]
                .as_object()
                .ok_or("invalid report scope")?
            {
                data["reports"][name] = projection["targets"][name].clone();
                data["modules"][name]["report_utility"] =
                    projection["utilities"][path.as_str().ok_or("invalid report path")?].clone();
            }
            // Keep the original compiler keys. Projected keys also bind the report inputs.
            data["targets"]
                .as_object_mut()
                .ok_or("missing compiler targets")?
                .retain(|name, _| restore_target(wanted.contains(name), supporting.contains(name)));
            Ok(Some(data))
        };
        match with_reports() {
            Ok(Some(targets)) => Ok(targets),
            Ok(None) => targets(args),
            Err(error) => {
                eprintln!("Report scope unavailable; restoring compiler imports: {error}");
                targets(args)
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn checkout_targets() -> Result<(Value, std::path::PathBuf)> {
        keyed_targets(&[], true)
    }

    #[cfg(not(verus_keep_ghost))]
    fn keyed_targets(args: &[OsString], planning: bool) -> Result<(Value, std::path::PathBuf)> {
        let environment = current_environment()?;
        let (mut data, interface) = crate::source_graph::runtime::graph_for(args, planning)?;
        let graph: BTreeMap<String, Vec<String>> = serde_json::from_value(data["graph"].clone())?;
        let external: BTreeMap<String, Vec<String>> =
            serde_json::from_value(data["external"].clone())?;
        let mut packages = BTreeMap::new();
        let mut targets: BTreeMap<&str, Value> = BTreeMap::new();
        for name in dependency_order(&graph)? {
            let module = &data["modules"][name];
            if module["plugin_input"] != false || module["conditional_backends"] != false {
                return Err("module needs native compiler inputs".into());
            }
            let owner = module["package"].as_str().ok_or("missing package")?;
            if !packages.contains_key(owner) {
                packages.insert(owner, Package::load(owner, &interface)?);
            }
            let pkg = &packages[owner];
            let (settings, custom) = project(&pkg.config, name)?;
            let pin = pkg.pin(custom, external.get(name).ok_or("incomplete header graph")?);
            let path = module["source"].as_str().ok_or("missing source")?;
            let deps = &graph[name];
            let keys = deps
                .iter()
                .map(|d| (d, &targets[d.as_str()]["key"]))
                .collect::<Vec<_>>();
            let key = fingerprint(&json!([
                environment,
                owner,
                pin,
                path,
                module["build"],
                fingerprint(&settings)?,
                file_sha(Path::new(path))?,
                keys
            ]))?;
            targets.insert(name, json!({"key":key,"deps":deps}));
        }
        data["environment"] = json!(environment);
        data["targets"] = json!(targets);
        Ok((data, interface))
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(args: &[OsString]) -> ExitCode {
        match targets(args) {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }
}
