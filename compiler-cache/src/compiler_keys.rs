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

    struct Package<V> {
        config: V,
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
    impl Package<Value> {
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
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn family(s:Name)->Name
        decreases s.len()
    {
        if s.len()==0 || s[0]=='.' {Seq::empty()} else {seq![s[0]]+family(s.drop_first())}
    }
    trait Family:Sized{
        fn head(name:&str)->(r:&str) ensures r@==family(name@);
    }
    spec fn library(n:Name)->bool{
        n=="Mathlib"@ || n=="Archive"@ || n=="Counterexamples"@ || n=="Batteries"@ || n=="Qq"@ || n=="Aesop"@
            || n=="ProofWidgets"@ || n=="ImportGraph"@ || n=="LeanSearchClient"@ || n=="Plausible"@ || n=="Cli"@
    }
    spec fn toolchain(n:Name)->bool{
        n=="Init"@ || n=="Lean"@ || n=="Std"@ || n=="Lake"@
    }
    spec fn families(xs:Seq<String>,mathlib:bool,unknown:bool)->(bool,bool)
        decreases xs.len()
    {
        if xs.len()==0 {(mathlib,unknown)}
        else{
            let n=family(xs[0]@);
            families(xs.drop_first(),mathlib || library(n),unknown || (!toolchain(n) && !library(n)))
        }
    }
    spec fn package_pin<V>(pkg:&Package<V>,custom:bool,xs:Seq<String>)->Name{
        let f=families(xs,false,false);
        if custom || f.1 {pkg.complete@} else if f.0{pkg.mathlib@} else {pkg.plain@}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Family: Sized {
        fn head(name: &str) -> &str;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Family for Value {
        // verus-boundary bc3b931259d990d30723938e2b29baefd0c9afbc7427eb451787d2821f91b597 Borrow the first component from str::split on a period, retaining empty components.
        fn head(name: &str) -> &str {
            name.split('.').next().unwrap_or_default()
        }
    }

    impl<V: Family> Package<V> {
        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            out@ == package_pin(self,custom,imports@),
            custom ==> out@ == self.complete@,
            out@ == self.complete@ || out@ == self.mathlib@ || out@ == self.plain@,
        ))]
        fn pin(&self, custom: bool, imports: &[String]) -> &str {
            let mut mathlib = false;
            let mut unknown = false;
            let mut i = 0;
            #[cfg(verus_keep_ghost)]
            proof! {assert(imports@.skip(0)==imports@);}
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant i<=imports.len(),families(imports@.skip(i as int),mathlib,unknown)==families(imports@,false,false),
                decreases imports.len()-i,
            ))]
            while i < imports.len() {
                let n = V::head(imports[i].as_str());
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(imports@.skip(i as int)[0]==imports@[i as int]);
                    assert(imports@.skip(i as int).drop_first()==imports@.skip(i+1));
                }
                if n == "Init" || n == "Lean" || n == "Std" || n == "Lake" {
                } else if n == "Mathlib"
                    || n == "Archive"
                    || n == "Counterexamples"
                    || n == "Batteries"
                    || n == "Qq"
                    || n == "Aesop"
                    || n == "ProofWidgets"
                    || n == "ImportGraph"
                    || n == "LeanSearchClient"
                    || n == "Plausible"
                    || n == "Cli"
                {
                    mathlib = true;
                } else {
                    unknown = true;
                }
                i += 1;
            }
            if requires_complete(custom, unknown) {
                self.complete.as_str()
            } else if mathlib {
                self.mathlib.as_str()
            } else {
                self.plain.as_str()
            }
        }
    }

    #[cfg(test)]
    #[test]
    fn package_pin_uses_full_lock_for_custom_or_any_unknown_import() {
        let pkg = Package {
            config: json!({}),
            plain: "plain".into(),
            mathlib: "math".into(),
            complete: "all".into(),
        };
        let pin = |custom: bool, names: &[&str]| {
            pkg.pin(
                custom,
                &names.iter().map(|x| x.to_string()).collect::<Vec<_>>(),
            )
        };
        assert_eq!(pin(false, &[]), "plain");
        assert_eq!(pin(true, &[]), "all");
        assert_eq!(
            pin(false, &["Init", "Lean.A", "Std", "Lake.Tools"]),
            "plain"
        );
        for family in [
            "Mathlib",
            "Archive",
            "Counterexamples",
            "Batteries",
            "Qq",
            "Aesop",
            "ProofWidgets",
            "ImportGraph",
            "LeanSearchClient",
            "Plausible",
            "Cli",
        ] {
            let qualified = format!("{family}.Data");
            assert_eq!(pin(false, &["Lean", &qualified]), "math");
            assert_eq!(pin(true, &[family]), "all");
        }
        for unknown in ["", "MathlibX", ".Lean", "Custom", "测试.A"] {
            assert_eq!(pin(false, &[unknown, "Mathlib"]), "all");
            assert_eq!(pin(false, &["Mathlib", unknown, "Std"]), "all");
        }
    }

    type Counts<'a> = BTreeMap<&'a str, usize>;
    type Reverse<'a> = BTreeMap<&'a str, Vec<&'a str>>;
    type Ready<'a> = BTreeSet<&'a str>;
    type Indexed<'a> = (Counts<'a>, Reverse<'a>, Ready<'a>);
    type GraphIter<'a> = std::collections::btree_map::Iter<'a, String, Vec<String>>;
    type Derived<G, T> = std::result::Result<T, <G as OrderGraph>::Fault>;

    #[cfg(verus_keep_ghost)]
    verus! {
    type GraphRows<'a>=Seq<(&'a String,&'a Vec<String>)>;
    type Degrees=Map<Name,usize>;
    type Index=(Degrees,Imports,Set<Name>);
    pub(crate) open spec fn children(links:Imports,key:Name)->Seq<Name>{
        if links.contains_key(key) {links[key]} else {Seq::empty()}
    }
    pub(crate) open spec fn row_names(xs:GraphRows)->Seq<Name>{xs.map_values(|p:(&String,&Vec<String>)|p.0@)}
    pub(crate) trait OrderGraph:KeyGraph {
        type Fault;
        spec fn missing_error(key:Name)->Self::Fault;
        spec fn sorted(&self)->GraphRows;
        spec fn rest<'a>(it:&GraphIter<'a>)->GraphRows<'a>;
        fn missing(key:&String)->(e:Self::Fault) ensures e==Self::missing_error(key@);
        fn rows(&self)->(it:GraphIter<'_>) ensures Self::rest(&it)==self.sorted(),
            row_names(self.sorted()).to_set()==self.imports().dom(),row_names(self.sorted()).no_duplicates(),
            forall|i:int| 0<=i<self.sorted().len() ==> self.imports()[(#[trigger] self.sorted()[i]).0@]==self.sorted()[i].1.deep_view();
        fn next<'a>(it:&mut GraphIter<'a>)->(r:Option<(&'a String,&'a Vec<String>)>)
            ensures match r {
                None=>Self::rest(old(it)).len()==0,
                Some(row)=>Self::rest(old(it)).len()>0 && row==Self::rest(old(it))[0] && Self::rest(final(it))==Self::rest(old(it)).drop_first(),
            };
        fn count<'a>(counts:&mut Counts<'a>,key:&'a str,value:usize)
            ensures final(counts).deep_view()==old(counts).deep_view().insert(key@,value);
        fn enqueue<'a>(ready:&mut Ready<'a>,key:&'a str)
            ensures final(ready).deep_view()==old(ready).deep_view().insert(key@);
        fn link<'a>(links:&mut Reverse<'a>,key:&'a str,child:&'a str)
            ensures final(links).deep_view()==old(links).deep_view().insert(key@,children(old(links).deep_view(),key@).push(child@));
    }

    // A dependency can appear more than once in the same header. Match
    // multiplicities, not just set membership, in the reverse index.
    spec fn times(xs:Seq<Name>,x:Name)->nat
        decreases xs.len()
    {
        if xs.len()==0 {0} else {times(xs.drop_first(),x)+if xs[0]==x {1nat}else{0nat}}
    }
    proof fn appended(xs:Seq<Name>,x:Name,n:Name)
        ensures times(xs.push(x),n)==times(xs,n)+if x==n {1nat}else{0nat},
        decreases xs.len()
    {
        if xs.len()>0{
            appended(xs.drop_first(),x,n);
            assert(xs.push(x).drop_first()==xs.drop_first().push(x));
        }else{assert(xs.push(x)[0]==x);assert(times(xs.push(x).drop_first(),n)==0);}
    }

    spec fn waiting(xs:Seq<Name>,done:Set<Name>)->nat
        decreases xs.len()
    {
        if xs.len()==0 {0} else {waiting(xs.drop_first(),done)+if done.contains(xs[0]){0nat}else{1nat}}
    }
    proof fn waits(xs:Seq<Name>,done:Set<Name>,x:Name)
        ensures !done.contains(x) ==> waiting(xs,done.insert(x))+times(xs,x)==waiting(xs,done),
            done.len()==0 ==> waiting(xs,done)==xs.len(),
            waiting(xs,done)==0 ==> xs.to_set().subset_of(done),
        decreases xs.len()
    {
        if xs.len()>0{
            waits(xs.drop_first(),done,x);
            if waiting(xs,done)==0 {
                assert forall|n:Name| #[trigger] xs.to_set().contains(n) implies done.contains(n) by {
                    let i=choose|i:int| 0<=i<xs.len() && xs[i]==n;
                    if i>0{assert(xs.drop_first()[i-1]==n);assert(xs.drop_first().to_set().contains(n));}
                }
            }
        }
    }
    proof fn linked_times<G:OrderGraph>(g:Imports,child:Name,deps:Seq<Name>,r:Imports,end:Imports,n:Name,c:Name)
        requires incoming::<G>(g,child,deps,r)==Ok(end),
        ensures times(children(end,n),c)==times(children(r,n),c)+if c==child {times(deps,n)}else{0nat},
        decreases deps.len()
    {
        if deps.len()>0{
            let h=deps[0];
            let next=r.insert(h,children(r,h).push(child));
            linked_times::<G>(g,child,deps.drop_first(),next,end,n,c);
            if n==h {appended(children(r,h),child,c);}
        }
    }

    spec fn reverse_counts(g:Imports,done:Set<Name>,r:Imports)->bool{
        forall|n:Name,c:Name| #[trigger] times(children(r,n),c)==if done.contains(c){times(g[c],n)}else{0nat}
    }
    spec fn indexing(g:Imports,rows:GraphRows,state:Index)->bool{
        let rest=row_names(rows);
        let seen=state.0.dom();
        &&& rest.no_duplicates()
        &&& seen.disjoint(rest.to_set())
        &&& seen.union(rest.to_set())==g.dom()
        &&& forall|i:int| 0<=i<rows.len() ==> g[(#[trigger] rows[i]).0@]==rows[i].1.deep_view()
        &&& forall|c:Name| #[trigger] seen.contains(c) ==> state.0[c]==g[c].len()
        &&& state.2==seen.filter(|c:Name| state.0[c]==0)
        &&& reverse_counts(g,seen,state.1)
    }
    proof fn prepared_index<G:OrderGraph>(g:Imports,xs:GraphRows,state:Index,end:Index)
        requires indexing(g,xs,state),prepare::<G>(g,xs,state)==Ok(end),
        ensures indexing(g,Seq::empty(),end),
        decreases xs.len()
    {
        if xs.len()>0{
            let key=xs[0].0@;
            let deps=xs[0].1.deep_view();
            let links=incoming::<G>(g,key,deps,state.1)->Ok_0;
            let pending=state.0.insert(key,deps.len() as usize);
            let ready=if deps.len()==0 {state.2.insert(key)} else {state.2};
            let next=(pending,links,ready);
            let tail=xs.drop_first();
            let names=row_names(xs);
            let rest=row_names(tail);
            assert(names[0]==key);
            assert(names.to_set().contains(key));
            assert(!state.0.dom().contains(key));
            assert(g[key]==deps);
            assert(deps.len()==xs[0].1.len());
            assert(rest==names.drop_first());
            assert(!rest.contains(key)) by {
                if rest.contains(key){
                    let i=choose|i:int| 0<=i<rest.len() && rest[i]==key;
                    assert(names[i+1]==key);
                }
            }
            vstd::assert_sets_equal!(names.to_set(),rest.to_set().insert(key),n=>{
                if names.contains(n){
                    let i=choose|i:int| 0<=i<names.len() && names[i]==n;
                    if i>0 {assert(rest[i-1]==n);}
                }else if rest.contains(n){
                    let i=choose|i:int| 0<=i<rest.len() && rest[i]==n;
                    assert(names[i+1]==n);
                }
            });
            assert(rest.no_duplicates());
            vstd::assert_sets_equal!(pending.dom().union(rest.to_set()),g.dom());
            vstd::assert_sets_equal!(ready,pending.dom().filter(|c:Name|pending[c]==0));
            assert forall|i:int| 0<=i<tail.len() implies g[(#[trigger] tail[i]).0@]==tail[i].1.deep_view() by {
                assert(tail[i]==xs[i+1]);
            }
            assert forall|n:Name,c:Name| #[trigger] times(children(links,n),c)==
                (if pending.dom().contains(c){times(g[c],n)}else{0nat}) by {
                linked_times::<G>(g,key,deps,state.1,links,n,c);
            }
            assert(indexing(g,tail,next));
            prepared_index::<G>(g,tail,next,end);
        } else {assert(xs==Seq::<(&String,&Vec<String>)>::empty());assert(end==state);}
    }

    spec fn incoming<G:OrderGraph>(g:Imports,child:Name,deps:Seq<Name>,links:Imports)->Derived<G,Imports>
        decreases deps.len()
    {
        if deps.len()==0 {Ok(links)}
        else if !g.contains_key(deps[0]){Err(G::missing_error(deps[0]))}
        else {incoming::<G>(g,child,deps.drop_first(),links.insert(deps[0],children(links,deps[0]).push(child)))}
    }

    spec fn prepare<G:OrderGraph>(g:Imports,xs:GraphRows,state:Index)->Derived<G,Index>
        decreases xs.len()
    {
        if xs.len()==0 {Ok(state)}
        else {
            let k=xs[0].0@;
            let deps=xs[0].1.deep_view();
            match incoming::<G>(g,k,deps,state.1){
                Err(e)=>Err(e),
                Ok(next)=>prepare::<G>(g,xs.drop_first(),(state.0.insert(k,deps.len() as usize),next,
                    if deps.len()==0{state.2.insert(k)}else{state.2})),
            }
        }
    }

    spec fn initialized<G:OrderGraph>(graph:&G)->Derived<G,Index>{
        prepare::<G>(graph.imports(),graph.sorted(),(Map::empty(),Map::empty(),Set::empty()))
    }

    proof fn checked_deps<G:OrderGraph>(g:Imports,k:Name,deps:Seq<Name>,links:Imports)
        requires incoming::<G>(g,k,deps,links).is_ok(),
        ensures deps.to_set().subset_of(g.dom()),
        decreases deps.len()
    {
        if deps.len()>0 {
            checked_deps::<G>(g,k,deps.drop_first(),links.insert(deps[0],children(links,deps[0]).push(k)));
            assert forall|x:Name| #[trigger] deps.to_set().contains(x) implies g.contains_key(x) by {
                let i=choose|i:int| 0<=i<deps.len() && deps[i]==x;
                if i>0 {assert(deps.drop_first()[i-1]==x);assert(deps.drop_first().to_set().contains(x));}
            }
        }
    }
    proof fn checked_rows<G:OrderGraph>(g:Imports,xs:GraphRows,state:Index)
        requires prepare::<G>(g,xs,state).is_ok(),
        ensures forall|i:int| 0<=i<xs.len() ==> (#[trigger] xs[i]).1.deep_view().to_set().subset_of(g.dom()),
        decreases xs.len()
    {
        if xs.len()>0 {
            let k=xs[0].0@;
            let deps=xs[0].1.deep_view();
            let next=incoming::<G>(g,k,deps,state.1);
            checked_deps::<G>(g,k,deps,state.1);
            checked_rows::<G>(g,xs.drop_first(),(state.0.insert(k,deps.len() as usize),next->Ok_0,
                if deps.len()==0{state.2.insert(k)}else{state.2}));
            assert forall|i:int| 0<=i<xs.len() implies (#[trigger] xs[i]).1.deep_view().to_set().subset_of(g.dom()) by {
                if i>0{assert(xs.drop_first()[i-1]==xs[i]);}
            }
        }
    }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait OrderGraph: KeyGraph {
        type Fault;
        fn missing(key: &String) -> Self::Fault;
        fn rows(&self) -> GraphIter<'_>;
        fn next<'a>(it: &mut GraphIter<'a>) -> Option<(&'a String, &'a Vec<String>)>;
        fn count<'a>(counts: &mut Counts<'a>, key: &'a str, value: usize);
        fn enqueue<'a>(ready: &mut Ready<'a>, key: &'a str);
        fn link<'a>(links: &mut Reverse<'a>, key: &'a str, child: &'a str);
    }
    #[cfg(not(verus_keep_ghost))]
    impl OrderGraph for BTreeMap<String, Vec<String>> {
        type Fault = Box<dyn Error>;
        // verus-boundary 525530103d5c6ca4f943f2ed557c8bcc545a30a69fa4474cbb2669ecc7c17ce3 Format the original missing-dependency diagnostic with the offending name and box the error.
        fn missing(key: &String) -> Self::Fault {
            format!("missing dependency: {key}").into()
        }
        // verus-boundary 03096b18d60e16c4f01e24761901ec77fa79441326dbfc7f2f27ab845199d48c Observe the native BTreeMap key-ordered iterator and its correspondence to each borrowed dependency vector.
        fn rows(&self) -> GraphIter<'_> {
            self.iter()
        }
        // verus-boundary bfa3fbc3d386adfd13e14cdc6693e54058186cab1eef390ce1f89e170d01d55e Advance the original BTreeMap iterator by one row.
        fn next<'a>(it: &mut GraphIter<'a>) -> Option<(&'a String, &'a Vec<String>)> {
            it.next()
        }
        // verus-boundary ad18f9a873518fb38e337ed05c27c63838c2186510338a73f4248e758200de85 Insert the supplied dependency count into the borrowed-key std BTreeMap.
        fn count<'a>(counts: &mut Counts<'a>, key: &'a str, value: usize) {
            counts.insert(key, value);
        }
        // verus-boundary 25b55df27fc9af80ebfa2aa2ad0ff617a0c248a125e9767d77c056b439cde4ae Insert the supplied name into the std BTreeSet by string content.
        fn enqueue<'a>(ready: &mut Ready<'a>, key: &'a str) {
            ready.insert(key);
        }
        // verus-boundary 9a5006ee3f02a6ed61cd7482790c0abc04094d64f4a2263cc46ad75ae15a67a8 Append one dependent to the native reverse-map vector without reordering or deduplicating.
        fn link<'a>(links: &mut Reverse<'a>, key: &'a str, child: &'a str) {
            links.entry(key).or_default().push(child);
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        incoming::<G>(g.imports(),child@,deps.deep_view(),old(links).deep_view())==
            match out{Ok(())=>Ok(final(links).deep_view()),Err(e)=>Err(e)},
    ))]
    fn link_imports<'a, G: OrderGraph>(
        g: &G,
        child: &'a str,
        deps: &'a Vec<String>,
        links: &mut Reverse<'a>,
    ) -> Derived<G, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(deps.deep_view().skip(0)==deps.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=deps.len(),incoming::<G>(g.imports(),child@,deps.deep_view().skip(i as int),links.deep_view())
                ==incoming::<G>(g.imports(),child@,deps.deep_view(),old(links).deep_view()),
            decreases deps.len()-i,
        ))]
        while i < deps.len() {
            let dep = &deps[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(deps.deep_view().skip(i as int)[0]==dep@);
                assert(deps.deep_view().skip(i as int).drop_first()==deps.deep_view().skip(i+1));
            }
            if !g.contains(dep) {
                return Err(G::missing(dep));
            }
            G::link(links, dep.as_str(), child);
            i += 1;
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        initialized(graph)==match out{Err(e)=>Err(e),Ok((p,r,q))=>Ok((p.deep_view(),r.deep_view(),q.deep_view()))},
        out.is_ok()==>all_known(graph.imports()),
        out matches Ok((p,r,q)) ==> indexing(graph.imports(),Seq::empty(),(p.deep_view(),r.deep_view(),q.deep_view())),
    ))]
    fn index_imports<G: OrderGraph>(graph: &G) -> Derived<G, Indexed<'_>> {
        let mut pending = Counts::new();
        let mut reverse = Reverse::new();
        let mut ready = Ready::new();
        let mut it = graph.rows();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(pending);
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(reverse);
            vstd::assert_maps_equal!(pending.deep_view(),Degrees::empty());
            vstd::assert_maps_equal!(reverse.deep_view(),Imports::empty());
            vstd::assert_sets_equal!(ready.deep_view(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant prepare::<G>(graph.imports(),G::rest(&it),(pending.deep_view(),reverse.deep_view(),ready.deep_view()))==initialized(graph),
                row_names(graph.sorted()).to_set()==graph.imports().dom(),row_names(graph.sorted()).no_duplicates(),
                forall|i:int| 0<=i<graph.sorted().len() ==> graph.imports()[(#[trigger] graph.sorted()[i]).0@]==graph.sorted()[i].1.deep_view(),
            decreases G::rest(&it).len(),
        ))]
        loop {
            let Some((name, deps)) = G::next(&mut it) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    checked_rows::<G>(graph.imports(),graph.sorted(),(Map::empty(),Map::empty(),Set::empty()));
                    let empty=(Degrees::empty(),Imports::empty(),Set::<Name>::empty());
                    assert forall|n:Name,c:Name| #[trigger] times(children(empty.1,n),c)==0 by {
                        assert(children(empty.1,n).len()==0);
                    }
                    vstd::assert_sets_equal!(empty.0.dom().union(row_names(graph.sorted()).to_set()),graph.imports().dom());
                    vstd::assert_sets_equal!(empty.2,empty.0.dom().filter(|c:Name|empty.0[c]==0));
                    assert(indexing(graph.imports(),graph.sorted(),empty));
                    prepared_index::<G>(graph.imports(),graph.sorted(),empty,(pending.deep_view(),reverse.deep_view(),ready.deep_view()));
                    assert forall|x:Name| #[trigger] graph.imports().contains_key(x) implies graph.imports()[x].to_set().subset_of(graph.imports().dom()) by {
                        let xs=graph.sorted();
                        assert(row_names(xs).to_set().contains(x));
                        let j=choose|j:int| 0<=j<xs.len() && row_names(xs)[j]==x;
                        assert(xs[j].0@==x);
                    }
                }
                return Ok((pending, reverse, ready));
            };
            G::count(&mut pending, name.as_str(), deps.len());
            if deps.is_empty() {
                G::enqueue(&mut ready, name.as_str());
            }
            link_imports(graph, name.as_str(), deps, &mut reverse)?;
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    // Rust str order is lexicographic over its UTF-8 bytes.
    pub(crate) open spec fn before(left:Name,right:Name)->bool{
        let a=vstd::utf8::encode_utf8(left);
        let b=vstd::utf8::encode_utf8(right);
        a.is_prefix_of(b) || exists|i:int| 0<=i<a.len() && i<b.len() && (#[trigger] a.take(i))==b.take(i) && a[i]<b[i]
    }
    pub(crate) trait ReadyGraph:OrderGraph{
        spec fn message(s:Name)->Self::Fault;
        spec fn first(ready:Set<Name>)->Name;
        fn error(msg:&'static str)->(e:Self::Fault) ensures e==Self::message(msg@);
        fn size(&self)->(n:usize) ensures n==self.imports().dom().len();
        fn pop<'a>(q:&mut Ready<'a>)->(r:Option<&'a str>)
            ensures match r{
                None=>old(q).deep_view().len()==0 && *final(q)==*old(q),
                Some(k)=>k@==Self::first(old(q).deep_view()) && old(q).deep_view().contains(k@) &&
                    (forall|n:Name| #[trigger] old(q).deep_view().contains(n) ==> before(k@,n)) &&
                    final(q).deep_view()==old(q).deep_view().remove(k@),
            };
        fn successors<'a,'b>(rev:&'b Reverse<'a>,name:&str)->(xs:&'b [&'a str])
            ensures xs.deep_view()==children(rev.deep_view(),name@);
        fn counter<'a,'b>(d:&'b mut Counts<'a>,name:&str)->(r:Option<&'b mut usize>)
            ensures match r{
                None=>!old(d).deep_view().contains_key(name@),
                Some(n)=>old(d).deep_view().contains_key(name@) && *n==old(d).deep_view()[name@] &&
                    final(d).deep_view()==old(d).deep_view().insert(name@,*final(n)),
            };
    }

    type Queue=(Degrees,Set<Name>);
    spec fn blocked(d:Degrees)->Set<Name>{
        d.dom().filter(|x:Name|d[x]>0)
    }
    spec fn work(d:Degrees,q:Set<Name>)->nat{blocked(d).len()+q.len()}
    spec fn forwarded<G:ReadyGraph>(d:Degrees,q:Set<Name>,xs:Seq<Name>)->Derived<G,Queue>
        decreases xs.len()
    {
        if xs.len()==0{Ok((d,q))}
        else {
            let x=xs[0];
            if !d.contains_key(x){Err(G::message("missing node"@))}
            else if d[x]==0 {Err(G::message("duplicate dependency"@))}
            else {forwarded::<G>(d.insert(x,(d[x]-1) as usize),if d[x]==1 {q.insert(x)}else{q},xs.drop_first())}
        }
    }

    // Repeated imports remain repeated reverse edges. A child can move
    // from a positive count to the ready set only on its last decrement.
    proof fn forward_bound<G:ReadyGraph>(d:Degrees,q:Set<Name>,xs:Seq<Name>)
        ensures match forwarded::<G>(d,q,xs){
            Err(_)=>true,
            Ok((after,ready))=>work(after,ready)<=work(d,q),
        }
        decreases xs.len()
    {
        if xs.len()>0 && d.contains_key(xs[0]) && d[xs[0]]>0 {
            let x=xs[0];
            let d2=d.insert(x,(d[x]-1) as usize);
            let q2=if d[x]==1 {q.insert(x)}else{q};
            forward_bound::<G>(d2,q2,xs.drop_first());
            if d[x]==1 {
                vstd::assert_sets_equal!(blocked(d2),blocked(d).remove(x));
                assert(blocked(d).contains(x));
            } else {
                vstd::assert_sets_equal!(blocked(d2),blocked(d));
            }
        }
    }

    proof fn counts_after<G:ReadyGraph>(d:Degrees,q:Set<Name>,xs:Seq<Name>,end:Queue,c:Name)
        requires forwarded::<G>(d,q,xs)==Ok(end),
        ensures end.0.dom()==d.dom(),
            d.contains_key(c) ==> end.0[c]+times(xs,c)==d[c],
            end.1.contains(c)==(q.contains(c) || (d.contains_key(c) && d[c]>0 && end.0[c]==0)),
        decreases xs.len()
    {
        if xs.len()>0{
            let x=xs[0];
            let d2=d.insert(x,(d[x]-1) as usize);
            let q2=if d[x]==1 {q.insert(x)}else{q};
            counts_after::<G>(d2,q2,xs.drop_first(),end,c);
            vstd::assert_sets_equal!(d2.dom(),d.dom());
        }
    }
    // This condition justifies each targets[dependency] in keyed_targets.
    pub(crate) open spec fn precedence(g:Imports,names:Seq<Name>)->bool {
        &&& names.no_duplicates()
        &&& forall|i:int| 0<=i<names.len() ==> {
            let n=#[trigger] names[i];
            g.contains_key(n) && g[n].to_set().subset_of(names.take(i).to_set())
        }
    }
    spec fn progress(g:Imports,d:Degrees,q:Set<Name>,order:Seq<Name>)->bool{
        let done=order.to_set();
        &&& d.dom()==g.dom()
        &&& done.subset_of(d.dom())
        &&& precedence(g,order)
        &&& q==d.dom().filter(|n:Name| d[n]==0 && !done.contains(n))
        &&& forall|n:Name| #[trigger] d.contains_key(n) ==> d[n]==waiting(g[n],done) && (done.contains(n) ==> d[n]==0)
    }

    proof fn order_start(g:Imports,d:Degrees,r:Imports,q:Set<Name>)
        requires indexing(g,Seq::empty(),(d,r,q)),
        ensures progress(g,d,q,Seq::empty()),reverse_counts(g,g.dom(),r),
    {
        vstd::assert_sets_equal!(d.dom(),g.dom());
        let empty=Seq::<Name>::empty();
        empty.unique_seq_to_set();
        vstd::assert_sets_equal!(q,d.dom().filter(|n:Name| d[n]==0 && !empty.to_set().contains(n)));
        assert forall|n:Name| #[trigger] d.contains_key(n) implies d[n]==waiting(g[n],empty.to_set()) by {
            assert(empty.to_set().len()==0);
            waits(g[n],empty.to_set(),n);
        }
    }
    proof fn order_step<G:ReadyGraph>(g:Imports,d:Degrees,links:Imports,q:Set<Name>,order:Seq<Name>,x:Name,end:Queue)
        requires progress(g,d,q,order),reverse_counts(g,g.dom(),links),q.contains(x),
            forwarded::<G>(d,q.remove(x),children(links,x))==Ok(end),
        ensures progress(g,end.0,end.1,order.push(x)),
    {
        let done=order.to_set();
        assert(d.contains_key(x) && d[x]==0 && !done.contains(x));
        waits(g[x],done,x);
        order.lemma_push_to_set_commute(x);
        let next=order.push(x);
        assert(next.no_duplicates());
        assert forall|i:int| 0<=i<next.len() implies {
            let n=#[trigger] next[i];
            g.contains_key(n) && g[n].to_set().subset_of(next.take(i).to_set())
        } by {
            if i<order.len(){assert(next.take(i)==order.take(i));assert(next[i]==order[i]);}
            else{assert(next[i]==x);assert(next.take(i)==order);}
        }
        let row=children(links,x);
        counts_after::<G>(d,q.remove(x),row,end,x);
        assert forall|n:Name| #[trigger] end.0.contains_key(n) implies end.0[n]==waiting(g[n],next.to_set()) &&
            (next.to_set().contains(n) ==> end.0[n]==0) by {
            counts_after::<G>(d,q.remove(x),row,end,n);
            assert(d.contains_key(n));
            assert(times(row,n)==times(g[n],x));
            waits(g[n],done,x);
        }
        vstd::assert_sets_equal!(end.1,end.0.dom().filter(|n:Name|end.0[n]==0 && !next.to_set().contains(n)),n=>{
            counts_after::<G>(d,q.remove(x),row,end,n);
            if done.contains(n){assert(d.contains_key(n) && d[n]==0);}
        });
    }

    spec fn drained<G:ReadyGraph>(links:Imports,expected:nat,d:Degrees,q:Set<Name>,order:Seq<Name>)->Derived<G,Seq<Name>>
        decreases work(d,q)
        via drain_terminates::<G>
    {
        if q.len()==0 {
            if order.len()==expected {Ok(order)} else {Err(G::message("cycle in compiler dependencies"@))}
        } else {
            let n=G::first(q);
            if !q.contains(n){Err(G::message("missing node"@))}
            else {match forwarded::<G>(d,q.remove(n),children(links,n)){
                Err(e)=>Err(e),
                Ok((counts,ready))=>drained::<G>(links,expected,counts,ready,order.push(n)),
            }}
        }
    }
    #[via_fn]
    proof fn drain_terminates<G:ReadyGraph>(links:Imports,expected:nat,d:Degrees,q:Set<Name>,order:Seq<Name>){
        let n=G::first(q);
        if q.contains(n){forward_bound::<G>(d,q.remove(n),children(links,n));}
    }
    pub(crate) closed spec fn derived<G:ReadyGraph>(graph:&G)->Derived<G,Seq<Name>>{
        match initialized(graph){
            Err(e)=>Err(e),
            Ok((d,links,q))=>drained::<G>(links,graph.imports().dom().len(),d,q,Seq::empty()),
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait ReadyGraph: OrderGraph {
        fn error(msg: &'static str) -> Self::Fault;
        fn size(&self) -> usize;
        fn pop<'a>(q: &mut Ready<'a>) -> Option<&'a str>;
        fn successors<'a, 'b>(rev: &'b Reverse<'a>, name: &str) -> &'b [&'a str];
        fn counter<'a, 'b>(d: &'b mut Counts<'a>, name: &str) -> Option<&'b mut usize>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl ReadyGraph for BTreeMap<String, Vec<String>> {
        // verus-boundary d343ca18d69f9efc3928ccc7d1747c595c4870e81a59475412e0ce2cba16b5e0 Convert the supplied static failure text into the original boxed Rust error.
        fn error(msg: &'static str) -> Self::Fault {
            msg.into()
        }
        // verus-boundary c6c327bcde750731057b1d3e75fe2624926ba88d04ee95beab6a12481020b407 Read the number of rows in the native BTreeMap.
        fn size(&self) -> usize {
            self.len()
        }
        // verus-boundary f019aca61cde74e8831f4a719a323b34f489b107eb708d432e460324fa8ec5ba Observe BTreeSet::pop_first on borrowed strings, returning and removing the smallest name in Rust string order.
        fn pop<'a>(q: &mut Ready<'a>) -> Option<&'a str> {
            q.pop_first()
        }
        // verus-boundary d321a850771da0872bc750d98ffb712702934bb44a582514d69c2ebdc3266301 Borrow the existing reverse-map vector as a slice, or the empty slice on a missing entry.
        fn successors<'a, 'b>(rev: &'b Reverse<'a>, name: &str) -> &'b [&'a str] {
            rev.get(name).map(Vec::as_slice).unwrap_or_default()
        }
        // verus-boundary ab93725c59cb222aa979336f52725b5d3b142f3c2c08c90ae0601fc6a7fd6294 Borrow the mutable usize stored for this name using the standard BTreeMap string lookup.
        fn counter<'a, 'b>(d: &'b mut Counts<'a>, name: &str) -> Option<&'b mut usize> {
            d.get_mut(name)
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        forwarded::<G>(old(pending).deep_view(),old(ready).deep_view(),xs.deep_view())==
            match out{Err(e)=>Err(e),Ok(())=>Ok((final(pending).deep_view(),final(ready).deep_view()))},
        out.is_ok()==>work(final(pending).deep_view(),final(ready).deep_view())<=work(old(pending).deep_view(),old(ready).deep_view()),
    ))]
    fn forward_imports<'a, G: ReadyGraph>(
        pending: &mut Counts<'a>,
        ready: &mut Ready<'a>,
        xs: &[&'a str],
    ) -> Derived<G, ()> {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(xs.deep_view().skip(0)==xs.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=xs.len(),forwarded::<G>(pending.deep_view(),ready.deep_view(),xs.deep_view().skip(i as int))==
                forwarded::<G>(old(pending).deep_view(),old(ready).deep_view(),xs.deep_view()),
            decreases xs.len()-i,
        ))]
        while i < xs.len() {
            let dependent = xs[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(xs.deep_view().skip(i as int)[0]==dependent@);
                assert(xs.deep_view().skip(i as int).drop_first()==xs.deep_view().skip(i+1));
            }
            let Some(count) = G::counter(pending, dependent) else {
                return Err(G::error("missing node"));
            };
            let Some(next) = satisfy(*count) else {
                return Err(G::error("duplicate dependency"));
            };
            *count = next;
            if *count == 0 {
                G::enqueue(ready, dependent);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {forward_bound::<G>(old(pending).deep_view(),old(ready).deep_view(),xs.deep_view());}
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
        derived(graph)==match out{Err(e)=>Err(e),Ok(xs)=>Ok(xs.deep_view())},
        out matches Ok(xs) ==> all_known(graph.imports()) && xs@.len()==graph.imports().dom().len()
            && precedence(graph.imports(),xs.deep_view()) && xs.deep_view().to_set()==graph.imports().dom(),
    ))]
    pub(crate) fn dependency_order<G: ReadyGraph>(graph: &G) -> Derived<G, Vec<&str>> {
        let (mut pending, reverse, mut ready) = index_imports(graph)?;
        let mut order = Vec::with_capacity(graph.size());
        #[cfg(verus_keep_ghost)]
        proof! {assert(order.deep_view()==Seq::<Name>::empty());
        order_start(graph.imports(),pending.deep_view(),reverse.deep_view(),ready.deep_view());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant all_known(graph.imports()),progress(graph.imports(),pending.deep_view(),ready.deep_view(),order.deep_view()),
                reverse_counts(graph.imports(),graph.imports().dom(),reverse.deep_view()),
                drained::<G>(reverse.deep_view(),graph.imports().dom().len(),pending.deep_view(),ready.deep_view(),order.deep_view())==derived(graph),
            decreases work(pending.deep_view(),ready.deep_view()),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let state: Ghost<Queue> =
                verus_exec_expr!(Ghost((pending.deep_view(), ready.deep_view())));
            let Some(name) = G::pop(&mut ready) else {
                if !closed(graph.size(), order.len()) {
                    return Err(G::error("cycle in compiler dependencies"));
                }
                #[cfg(verus_keep_ghost)]
                proof! {
                    order.deep_view().unique_seq_to_set();
                    vstd::set_lib::lemma_subset_equality(order.deep_view().to_set(),graph.imports().dom());
                }
                return Ok(order);
            };
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(order.deep_view()));
            order.push(name);
            #[cfg(verus_keep_ghost)]
            proof! {vstd::assert_seqs_equal!(order.deep_view(),prior@.push(name@));}
            forward_imports::<G>(&mut pending, &mut ready, G::successors(&reverse, name))?;
            #[cfg(verus_keep_ghost)]
            proof! {order_step::<G>(graph.imports(),state@.0,reverse.deep_view(),state@.1,prior@,name@,(pending.deep_view(),ready.deep_view()));}
        }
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
    use vstd::{
        assert_seqs_equal_internal, assert_sets_equal_internal, map::assert_maps_equal_internal,
    };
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
