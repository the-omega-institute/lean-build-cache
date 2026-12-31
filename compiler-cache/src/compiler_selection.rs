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

use crate::compiler_schedule::runtime::{GraphDiagnostic, ScheduleOps, fronts};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{map::assert_maps_equal_internal, std_specs::iter::IteratorSpec, string::StringSliceAdditionalSpecFns};

type Names = BTreeSet<String>;
type Graph = BTreeMap<String, Names>;

#[cfg(verus_keep_ghost)]
verus! {
type Name = Seq<char>;
type Imports = Map<Name,Set<Name>>;

// A module needs rebuilding if it was already marked or an import changed.
// The schedule visits each import in an earlier level than its consumers.
spec fn marked(g:Imports, rest:Seq<Name>, cold:Set<Name>) -> Set<Name>
    decreases rest.len()
{
    if rest.len()==0 {cold}
    else {
        let n=rest[0];
        let changed=cold.contains(n) || !g[n].disjoint(cold);
        marked(g,rest.drop_first(),if changed {cold.insert(n)} else {cold})
    }
}

spec fn propagated<T:ScheduleOps>(g:Imports, levels:Seq<Names>, cold:Set<Name>) -> Set<Name>
    decreases levels.len()
{
    if levels.len()==0 {cold}
    else {
        let next=marked(g,T::ascending(levels[0].deep_view()),cold);
        propagated::<T>(g,levels.drop_first(),next)
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    requires level.deep_view().subset_of(graph.deep_view().dom()),
    ensures final(cold).deep_view()==marked(graph.deep_view(),T::ascending(level.deep_view()),old(cold).deep_view()),
))]
fn mark_level<T: ScheduleOps>(graph: &Graph, level: Names, cold: &mut Names) {
    let mut it = T::into_keys(level);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            T::rest(&it).to_set().subset_of(graph.deep_view().dom()),
            marked(graph.deep_view(),T::rest(&it),cold.deep_view())==
                marked(graph.deep_view(),T::ascending(level.deep_view()),old(cold).deep_view()),
        decreases T::rest(&it).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(T::rest(&it)));
        let Some(name) = T::next_name(&mut it) else {
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(prev@.to_set().contains(name@));
            assert(T::rest(&it).to_set().subset_of(prev@.to_set()));
        }
        if propagate(
            T::contains(cold, &name),
            !T::disjoint(T::parents(graph, &name), cold),
        ) {
            T::insert_owned(cold, name);
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Err(e) => e=="cyclic compiler imports" && *final(cold)==*old(cold) &&
            exists |reason:&'static str| #[trigger] crate::compiler_schedule::runtime::result_for(
                graph.deep_view(),Err::<Vec<Names>,&'static str>(reason)),
        Ok(()) => exists |levels:Vec<Names>| #[trigger] crate::compiler_schedule::runtime::result_for(
                graph.deep_view(),Ok::<Vec<Names>,&'static str>(levels)) &&
            final(cold).deep_view()==propagated::<T>(graph.deep_view(),levels@,old(cold).deep_view()),
    },
    out is Ok ==> *final(diagnostic)==*old(diagnostic),
))]
fn invalidate<T: ScheduleOps>(
    graph: &Graph,
    cold: &mut Names,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> Result<(), &'static str> {
    let levels = match fronts::<T>(graph, diagnostic) {
        Err(_reason) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(crate::compiler_schedule::runtime::result_for(
                    graph.deep_view(),Err::<Vec<Names>,&'static str>(_reason)));
            }
            return Err("cyclic compiler imports");
        }
        Ok(levels) => levels,
    };
    let mut it = levels.into_iter();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            *diagnostic==*old(diagnostic),
            crate::compiler_schedule::runtime::result_for(graph.deep_view(),Ok::<Vec<Names>,&'static str>(levels)),
            forall|i:int| 0<=i<it.remaining().len() ==>
                (#[trigger] it.remaining()[i]).deep_view().subset_of(graph.deep_view().dom()),
            propagated::<T>(graph.deep_view(),it.remaining(),cold.deep_view())==
                propagated::<T>(graph.deep_view(),levels@,old(cold).deep_view()),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<Names>> = verus_exec_expr!(Ghost(it.remaining()));
        let Some(level) = it.next() else {
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(before@[0]==level);
            assert(before@.drop_first()==it.remaining());
            assert forall|i:int| 0<=i<it.remaining().len() implies
                (#[trigger] it.remaining()[i]).deep_view().subset_of(graph.deep_view().dom()) by {
                assert(it.remaining()[i]==before@[i+1]);
            }
        }
        mark_level::<T>(graph, level, cold);
    }
}

// Only the two top-level packages supply the shared facade basis.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==(bytes@==root@ || (bytes.len()>root.len() && bytes@.take(root.len() as int)==root@
        && bytes@[root.len() as int]==('.' as u8))),
))]
fn within(bytes: &[u8], root: &[u8]) -> bool {
    if bytes.len() == root.len() {
        return crate::publication_policy::equal_bytes(bytes, root);
    }
    bytes.len() > root.len()
        && bytes[root.len()] == b'.'
        && crate::publication_policy::equal_bytes(&bytes[..root.len()], root)
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn basis_name(bytes:Seq<u8>)->bool{
    let a="OmegaInit".spec_bytes();
    let b="OmegaMathlib".spec_bytes();
    bytes==a || bytes==b ||
        (bytes.len()>a.len() && bytes.take(a.len() as int)==a && bytes[a.len() as int]==('.' as u8)) ||
        (bytes.len()>b.len() && bytes.take(b.len() as int)==b && bytes[b.len() as int]==('.' as u8))
}
spec fn closure(g:Imports,basis:Set<Name>,all:Set<Name>) -> bool {
    basis.subset_of(all) && (forall |n:Name| #[trigger] all.contains(n) ==>
        g.contains_key(n) && g[n].subset_of(all))
}
spec fn minimal(g:Imports,basis:Set<Name>,all:Set<Name>) -> bool {
    forall |b:Set<Name>| #[trigger] closure(g,basis,b) ==> all.subset_of(b)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==basis_name(name.spec_bytes())))]
fn in_basis(name: &str) -> bool {
    let bytes = name.as_bytes();
    within(bytes, "OmegaInit".as_bytes()) || within(bytes, "OmegaMathlib".as_bytes())
}

#[cfg(verus_keep_ghost)]
use crate::compiler_schedule::runtime::names_of;

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(stack).deep_view().to_set()==old(stack).deep_view().to_set().union(names.deep_view()),
))]
fn queue_names<'a, T: ScheduleOps>(stack: &mut Vec<&'a String>, names: &'a Names) {
    let mut it = T::keys(names);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant stack.deep_view().to_set().union(names_of(it.remaining()))==
            old(stack).deep_view().to_set().union(names.deep_view()),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<(Seq<Name>,Seq<&String>)> = verus_exec_expr!(Ghost((stack.deep_view(),it.remaining())));
        let Some(n) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(stack.deep_view().to_set().union(names_of(before@.1)),stack.deep_view().to_set());
            }
            return;
        };
        stack.push(n);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(stack.deep_view()==before@.0.push(n@));
            before@.0.lemma_push_to_set_commute(n@);
            assert(names_of(before@.1)==names_of(it.remaining()).insert(n@));
            vstd::assert_sets_equal!(stack.deep_view().to_set().union(names_of(it.remaining())),
                before@.0.to_set().union(names_of(before@.1)));
        }
    }
}

// Follow imports transitively, including cycles. The separate graph check
// rejects cycles after the original archive evidence has been considered.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    match out {
        Ok(all)=>closure(graph.deep_view(),basis.deep_view(),all.deep_view()) &&
            minimal(graph.deep_view(),basis.deep_view(),all.deep_view()),
        Err(e)=>e=="unknown compiler dependency" &&
            !(exists|all:Set<Name>| #[trigger] closure(graph.deep_view(),basis.deep_view(),all)),
    },
))]
fn foundation<T: ScheduleOps>(graph: &Graph, basis: &Names) -> Result<Names, &'static str> {
    let mut found = Names::new();
    let mut todo = Vec::new();
    queue_names::<T>(&mut todo, basis);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(*graph);
        vstd::assert_sets_equal!(found.deep_view(),Set::<Name>::empty());
        vstd::assert_sets_equal!(todo.deep_view().to_set(),basis.deep_view());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            found.deep_view().subset_of(graph.deep_view().dom()),
            basis.deep_view().subset_of(found.deep_view().union(todo.deep_view().to_set())),
            forall |n:Name| #[trigger] found.deep_view().contains(n) ==>
                graph.deep_view()[n].subset_of(found.deep_view().union(todo.deep_view().to_set())),
            minimal(graph.deep_view(),basis.deep_view(),found.deep_view().union(todo.deep_view().to_set())),
        decreases graph.deep_view().dom().difference(found.deep_view()).len(), todo.len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<(Set<Name>,Seq<Name>)> = verus_exec_expr!(Ghost((found.deep_view(),todo.deep_view())));
        let Some(n) = todo.pop() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(found.deep_view().union(prev@.1.to_set()),found.deep_view());
            }
            return Ok(found);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(prev@.1==todo.deep_view().push(n@));
            todo.deep_view().lemma_push_to_set_commute(n@);
            assert(prev@.1.to_set()==todo.deep_view().to_set().insert(n@));
        }
        if T::contains(&found, n) {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(found.deep_view().union(todo.deep_view().to_set()),
                    prev@.0.union(prev@.1.to_set()));
            }
            continue;
        }
        if !T::has(graph, n) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall |a:Set<Name>| ! #[trigger] closure(graph.deep_view(),basis.deep_view(),a) by {
                    if closure(graph.deep_view(),basis.deep_view(),a) {assert(a.contains(n@));}
                }
            }
            return Err("unknown compiler dependency");
        }
        queue_names::<T>(&mut todo, T::parents(graph, n));
        T::insert(&mut found, n);
        #[cfg(verus_keep_ghost)]
        proof! {
            let g=graph.deep_view();
            let all=found.deep_view().union(todo.deep_view().to_set());
            vstd::assert_sets_equal!(all,prev@.0.union(prev@.1.to_set()).union(g[n@]));
            assert forall|a:Set<Name>| #[trigger] closure(g,basis.deep_view(),a) implies all.subset_of(a) by {
                assert(prev@.0.union(prev@.1.to_set()).subset_of(a));
                assert(a.contains(n@));
            }
            assert forall|k:Name| #[trigger] found.deep_view().contains(k) implies
                g[k].subset_of(all) by {
                if k!=n@ {assert(prev@.0.contains(k));}
            }
            let unseen=g.dom().difference(prev@.0);
            vstd::assert_sets_equal!(g.dom().difference(found.deep_view()),unseen.remove(n@));
            assert(unseen.contains(n@));
        }
    }
}

use crate::staged_compiler::{JsonShape, ReleaseRow};

type Documents<V> = BTreeMap<String, V>;
type Entries<'a, V> = std::collections::btree_map::Iter<'a, String, V>;
type InputResult<V, T> = Result<T, <V as ReleaseRow>::Fault>;

#[cfg(verus_keep_ghost)]
verus! {
trait Input: ReleaseRow {
    type Ops: ScheduleOps;
    spec fn imports(&self)->InputResult<Self,Names>;
    spec fn read(rows:&Documents<Self>,name:Name)->Option<&Self>;
    spec fn sorted(rows:&Documents<Self>)->Seq<(&String,&Self)>;
    fn decode_names(&self)->(r:InputResult<Self,Names>) ensures r==self.imports();
    fn row<'a>(rows:&'a Documents<Self>,name:&String)->(r:Option<&'a Self>)
        ensures r==Self::read(rows,name@);
    fn entries(rows:&Documents<Self>)->(r:Entries<'_,Self>)
        ensures r.remaining()==Self::sorted(rows);
}

spec fn missing_import<V:Input>(targets:&Documents<V>,deps:Set<Name>)->bool{
    exists|d:Name| #[trigger] deps.contains(d) && V::read(targets,d).is_none()
}

spec fn imports_for<V:Input>(row:&V,name:Name,targets:&Documents<V>,modules:&Documents<V>)
    -> InputResult<V,(Set<Name>,bool)>
{
    match row.at("deps"@).imports() {
        Err(e)=>Err(e),
        Ok(ids)=>match V::read(modules,name) {
            None=>Err(V::diagnostic("missing compiler module"@)),
            Some(m)=>{
                let deps=if m.at("conditional_backends"@).shape()==JsonShape::Bool(true){
                    ids.deep_view().insert("OmegaBuild.Plan"@)
                }else{ids.deep_view()};
                if missing_import(targets,deps) {
                    Err(V::diagnostic("unknown compiler dependency"@))
                } else {
                    Ok((deps,match m.at("extra_builds"@).list(){Some(a)=>a.len()==2,None=>false}))
                }
            }
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Input: ReleaseRow {
    type Ops: ScheduleOps;
    fn decode_names(&self) -> InputResult<Self, Names>;
    fn row<'a>(rows: &'a Documents<Self>, name: &String) -> Option<&'a Self>;
    fn entries(rows: &Documents<Self>) -> Entries<'_, Self>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.is_some()==missing_import(targets,deps.deep_view()),
    out matches Some(d) ==> deps.deep_view().contains(d@) && V::read(targets,d@).is_none(),
))]
fn missing<'a, V: Input>(targets: &Documents<V>, deps: &'a Names) -> Option<&'a String> {
    let mut it = V::Ops::keys(deps);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            names_of(it.remaining()).subset_of(deps.deep_view()),
            forall|n:Name| #[trigger] deps.deep_view().contains(n) && V::read(targets,n).is_none() ==>
                names_of(it.remaining()).contains(n),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
        let Some(d) = it.next() else {
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(names_of(before@)==names_of(it.remaining()).insert(d@));
            assert(deps.deep_view().contains(d@));
        }
        if V::row(targets, d).is_none() {
            return Some(d);
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    imports_for(row,name@,targets,modules)==match r {
        Err(e)=>Err(e),
        Ok((deps,facade))=>Ok((deps.deep_view(),facade)),
    },
    r is Ok ==> *final(diagnostic)==*old(diagnostic),
    *final(diagnostic)!=*old(diagnostic) ==> (
        r==Err::<(Names,bool),V::Fault>(V::diagnostic("unknown compiler dependency"@)) &&
        match *final(diagnostic) {
            Some(GraphDiagnostic::MissingEdge{importer,dependency}) =>
                importer@==name@ && V::read(targets,dependency@).is_none() &&
                match (row.at("deps"@).imports(),V::read(modules,name@)) {
                    (Ok(ids),Some(module)) => ids.deep_view().contains(dependency@) ||
                        (dependency@=="OmegaBuild.Plan"@ &&
                            module.at("conditional_backends"@).shape()==JsonShape::Bool(true)),
                    _=>false,
                },
            _=>false,
        }),
))]
fn imports<V: Input>(
    row: &V,
    name: &String,
    targets: &Documents<V>,
    modules: &Documents<V>,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> InputResult<V, (Names, bool)> {
    let mut deps = row.get_field("deps").decode_names()?;
    let Some(module) = V::row(modules, name) else {
        return Err(V::problem("missing compiler module"));
    };
    if matches!(
        module.get_field("conditional_backends").json_shape(),
        JsonShape::Bool(true)
    ) {
        let mut plan = String::new();
        plan.push_str("OmegaBuild.Plan");
        V::Ops::insert_owned(&mut deps, plan);
    }
    let facade = match module.get_field("extra_builds").array() {
        Some(extra) => extra.len() == 2,
        None => false,
    };
    if let Some(dependency) = missing::<V>(targets, &deps) {
        *diagnostic = Some(GraphDiagnostic::MissingEdge {
            importer: name.clone(),
            dependency: dependency.clone(),
        });
        return Err(V::problem("unknown compiler dependency"));
    }
    Ok((deps, facade))
}

#[cfg(verus_keep_ghost)]
verus! {
type Indexed=(Imports,Set<Name>,Set<Name>);

spec fn scanned<V:Input>(targets:&Documents<V>,modules:&Documents<V>,
    rows:Seq<(&String,&V)>,g:Imports,facades:Set<Name>,basis:Set<Name>) -> InputResult<V,Indexed>
    decreases rows.len()
{
    if rows.len()==0 { Ok((g,facades,basis)) }
    else {
        let name=rows[0].0@;
        match imports_for(rows[0].1,name,targets,modules) {
            Err(e)=>Err(e),
            Ok((deps,facade))=>scanned(targets,modules,rows.drop_first(),g.insert(name,deps),
                if facade {facades.insert(name)} else {facades},
                if basis_name(vstd::utf8::encode_utf8(name)){basis.insert(name)} else {basis}),
        }
    }
}

spec fn linked(g:Imports,facades:Seq<Name>,basis:Set<Name>,found:Set<Name>)->Result<Imports,&'static str>
    decreases facades.len()
{
    if facades.len()==0 {Ok(g)}
    else {
        let name=facades[0];
        if found.contains(name) {linked(g,facades.drop_first(),basis,found)}
        else if !g.contains_key(name) {Err("missing facade")}
        else {linked(g.insert(name,g[name].union(basis)),facades.drop_first(),basis,found)}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    scanned(targets,modules,V::sorted(targets),Map::empty(),Set::empty(),Set::empty())==
        match out {Err(e)=>Err(e),Ok((g,f,b))=>Ok((g.deep_view(),f.deep_view(),b.deep_view()))},
    out is Ok ==> *final(diagnostic)==*old(diagnostic),
))]
fn scan<V: Input>(
    targets: &Documents<V>,
    modules: &Documents<V>,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> InputResult<V, (Graph, Names, Names)> {
    let mut graph = Graph::new();
    let mut facades = Names::new();
    let mut basis = Names::new();
    let mut rows = V::entries(targets);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(graph);
        vstd::assert_maps_equal!(graph.deep_view(),Map::<Name,Set<Name>>::empty());
        vstd::assert_sets_equal!(facades.deep_view(),Set::<Name>::empty());
        vstd::assert_sets_equal!(basis.deep_view(),Set::<Name>::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant scanned(targets,modules,rows.remaining(),graph.deep_view(),facades.deep_view(),basis.deep_view())
            ==scanned(targets,modules,V::sorted(targets),Map::empty(),Set::empty(),Set::empty()),
            *diagnostic==*old(diagnostic),
        decreases rows.remaining().len(),
    ))]
    loop {
        let Some((name, row)) = rows.next() else {
            return Ok((graph, facades, basis));
        };
        let (deps, facade) = imports(row, name, targets, modules, diagnostic)?;
        if facade {
            V::Ops::insert(&mut facades, name);
        }
        if in_basis(name) {
            V::Ops::insert(&mut basis, name);
        }
        V::Ops::save_parents(&mut graph, name.clone(), deps);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    linked(graph.deep_view(),T::ascending(facades.deep_view()),basis.deep_view(),found.deep_view())==
        match out {Err(e)=>Err(e),Ok(g)=>Ok(g.deep_view())},
    out matches Err(e) ==> e=="missing facade",
))]
fn link<T: ScheduleOps>(
    graph: Graph, facades: Names, basis: &Names, found: &Names,
) -> Result<Graph, &'static str> {
    let mut current = graph;
    let mut it = T::into_keys(facades);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant linked(current.deep_view(),T::rest(&it),basis.deep_view(),found.deep_view())==
            linked(graph.deep_view(),T::ascending(facades.deep_view()),basis.deep_view(),found.deep_view()),
        decreases T::rest(&it).len(),
    ))]
    loop {
        let Some(name) = T::next_name(&mut it) else { return Ok(current) };
        if !T::contains(found, &name) {
            if !T::has(&current, &name) {
                return Err("missing facade");
            }
            let mut row = T::copy(T::parents(&current, &name));
            T::borrowed_extend(&mut row, basis);
            T::save_parents(&mut current, name, row);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn assembled<T:ScheduleOps>(g:Imports,facades:Set<Name>,candidates:Set<Name>,out:Indexed)->bool{
    let (graph,basis,found)=out;
    &&& basis==(if facades.is_empty(){Set::empty()}else{candidates})
    &&& closure(g,basis,found)
    &&& minimal(g,basis,found)
    &&& linked(g,T::ascending(facades),basis,found)==Ok::<Imports,&'static str>(graph)
}
spec fn basis_for(facades:Set<Name>,candidates:Set<Name>)->Set<Name>{
    if facades.is_empty(){Set::empty()}else{candidates}
}

spec fn inputs<V:Input>(targets:&Documents<V>,modules:&Documents<V>,out:InputResult<V,Indexed>)->bool{
    match scanned(targets,modules,V::sorted(targets),Map::empty(),Set::empty(),Set::empty()){
        Err(e)=>out==Err::<Indexed,V::Fault>(e),
        Ok((g,facades,candidates))=>{
            let basis=basis_for(facades,candidates);
            match out{
                Ok(data)=>assembled::<V::Ops>(g,facades,candidates,data),
                Err(e)=> (e==V::diagnostic("unknown compiler dependency"@) &&
                            !(exists|all:Set<Name>| #[trigger] closure(g,basis,all))) ||
                    (e==V::diagnostic("missing facade"@) && exists|f:Set<Name>| #[trigger] closure(g,basis,f)
                        && minimal(g,basis,f) &&
                        linked(g,V::Ops::ascending(facades),basis,f)==Err::<Imports,&'static str>("missing facade")),
            }
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    inputs(targets,modules,match out {
        Err(e)=>Err(e),
        Ok((g,b,f))=>Ok((g.deep_view(),b.deep_view(),f.deep_view())),
    }),
    out is Ok ==> *final(diagnostic)==*old(diagnostic),
))]
fn dependencies<V: Input>(
    targets: &Documents<V>, modules: &Documents<V>,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> InputResult<V, (Graph, Names, Names)> {
    let (graph, facades, candidates) = scan(targets, modules, diagnostic)?;
    let basis = if V::Ops::len(&facades) == 0 {
        let empty = Names::new();
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(empty.deep_view(),Set::<Name>::empty());}
        empty
    } else {
        candidates
    };
    let found = match foundation::<V::Ops>(&graph, &basis) {
        Err(e) => return Err(V::problem(e)),
        Ok(found) => found,
    };
    let graph = match link::<V::Ops>(graph, facades, &basis, &found) {
        Err(e) => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(basis.deep_view()==basis_for(facades.deep_view(),candidates.deep_view()));
                assert(closure(graph.deep_view(),basis.deep_view(),found.deep_view()));
                assert(e=="missing facade");
            }
            return Err(V::problem(e));
        }
        Ok(graph) => graph,
    };
    Ok((graph, basis, found))
}

use crate::compiler_imports::runtime::{Evidence, valid_record};
#[cfg(verus_keep_ghost)]
use crate::compiler_imports::runtime::parsed;

enum Source<'a, V> {
    Skip,
    Cached(&'a V),
    Inspect(&'a str, Names),
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn requested<V:Input>(names:Set<Name>,modules:&Documents<V>) -> Set<Name> {
    names.filter(|n:Name| V::read(modules,n).is_some())
}

spec fn documented<V:Input+Evidence>(table:&V,n:Name)->bool{
    &&& table.item(n).is_some()
    &&& table.at(n).shape()==JsonShape::Null || parsed(*table.at(n)).is_some()
}

spec fn covers<V:Input+Evidence>(table:&V,names:Set<Name>)->bool{
    forall|n:Name| #[trigger] names.contains(n) ==> documented(table,n)
}

spec fn reuse<V:Input+Evidence>(row:&V,sha:&str,names:Set<Name>)->bool{
    let data=row.at("compiler_evidence"@);
    let table=data.at("modules"@);
    &&& (match data.at("archive"@).as_name() { Some(a)=>a@==sha@,None=>false })
    &&& table.is_object_value()
    &&& covers(table,names)
}

spec fn source_for<V:Input+Evidence>(row:&V,modules:&Documents<V>,out:InputResult<V,Source<V>>)->bool {
    decision(row,modules)==match out {
        Err(e)=>Err(e),
        Ok(Source::Skip)=>Ok(Decision::Skip),
        Ok(Source::Cached(table))=>Ok(Decision::Cached(table)),
        Ok(Source::Inspect(sha,names))=>Ok(Decision::Inspect(sha,names.deep_view())),
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out.deep_view()==requested(names.deep_view(),modules),
))]
fn required_names<V: Input>(names: Names, modules: &Documents<V>) -> Names {
    let mut keep = Names::new();
    let mut it = V::Ops::into_keys(names);
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_sets_equal!(keep.deep_view(),Set::<Name>::empty());}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant keep.deep_view().union(requested(V::Ops::rest(&it).to_set(),modules))==
            requested(names.deep_view(),modules),
        decreases V::Ops::rest(&it).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(V::Ops::rest(&it)));
        let Some(n) = V::Ops::next_name(&mut it) else {
            #[cfg(verus_keep_ghost)]
            proof! { vstd::assert_sets_equal!(requested(before@.to_set(),modules),Set::<Name>::empty()); }
            return keep;
        };
        if V::row(modules, &n).is_some() {
            V::Ops::insert_owned(&mut keep, n);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest=V::Ops::rest(&it).to_set();
            assert(before@.to_set()==rest.insert(n@)) by {
                assert(before@.contains(n@));
                assert forall|k:Name| #[trigger] before@.contains(k) implies rest.insert(n@).contains(k) by {
                    let i=before@.index_of(k);
                    if i>0 {assert(V::Ops::rest(&it)[i-1]==k);}
                }
                assert forall|k:Name| rest.contains(k) implies #[trigger] before@.contains(k) by {
                    let i=V::Ops::rest(&it).index_of(k);
                    assert(before@[i+1]==k);
                }
                vstd::assert_sets_equal!(before@.to_set(),rest.insert(n@));
            }
            vstd::assert_sets_equal!(keep.deep_view().union(requested(rest,modules)),
                requested(names.deep_view(),modules));
        }
    }
}

// A stored null is a known unusable module. An absent record needs inspection.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==covers(table,names.deep_view())))]
fn complete<V: Input + Evidence>(table: &V, names: &Names) -> bool {
    let mut it = V::Ops::keys(names);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            names_of(it.remaining()).subset_of(names.deep_view()),
            forall|n:Name| #[trigger] names.deep_view().contains(n) && !documented(table,n) ==>
                names_of(it.remaining()).contains(n),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
        let Some(n) = it.next() else { return true };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(names_of(before@)==names_of(it.remaining()).insert(n@));
            assert(names.deep_view().contains(n@));
        }
        if !table.has_field(n.as_str()) {
            return false;
        }
        let record = table.get_field(n.as_str());
        if !matches!(record.json_shape(), JsonShape::Null) && !valid_record(record) {
            return false;
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures source_for(row,modules,out)))]
fn source<'a, V: Input + Evidence>(
    row: &'a V, modules: &Documents<V>,
) -> InputResult<V, Source<'a, V>> {
    if let Some(version) = row.text_field("version") {
        if version == "actions-cache" {
            return Ok(Source::Skip);
        }
    }
    let Some(sha) = row.text_field("sha256") else {
        return Err(V::problem("missing sha256"));
    };
    let members = row.get_field("members").decode_names()?;
    let names = required_names(members, modules);
    let evidence = row.get_field("compiler_evidence");
    if let Some(archive) = evidence.text_field("archive") {
        if archive == sha {
            let table = evidence.get_field("modules");
            if table.object() && complete(table, &names) {
                return Ok(Source::Cached(table));
            }
        }
    }
    Ok(Source::Inspect(sha, names))
}

type Part<'a, V> = (&'a String, &'a V, Names);

#[cfg(verus_keep_ghost)]
verus! {
spec fn restricted<V:Input>(docs:&Documents<V>,names:Set<Name>,initial:Map<Name,V>) -> Map<Name,V> {
    let active=requested(names,docs);
    Map::new(active.union(initial.dom()),
        |n:Name| if active.contains(n) { *V::read(docs,n).unwrap() } else { initial[n] })
}

spec fn membership<V:Input>(parts:Seq<Part<V>>)->Set<Name>
    decreases parts.len()
{
    if parts.len()==0 { Set::empty() }
    else { membership(parts.drop_last()).union(parts.last().2.deep_view()) }
}

spec fn present<V:Input>(table:&V,names:Set<Name>)->bool{
    forall|n:Name| #[trigger] names.contains(n) ==> table.item(n).is_some()
}

spec fn portion<V:Input>(table:&V,names:Set<Name>)->InputResult<V,Map<Name,V>>{
    if present(table,names) {
        Ok(Map::new(names,|n:Name| *table.at(n)))
    } else { Err(V::diagnostic("incomplete compiler evidence"@)) }
}
}

// Group requests by archive. Only pass modules still present in this project.
#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures V::table(final(selected))==restricted(modules,names.deep_view(),V::table(old(selected))),
))]
fn include<V: Input>(modules: &Documents<V>, names: &Names, selected: &mut V::Assets) {
    let mut it = V::Ops::keys(names);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant restricted(modules,names_of(it.remaining()),V::table(selected))==
            restricted(modules,names.deep_view(),V::table(old(selected))),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<(Seq<&String>,Map<Name,V>)> = verus_exec_expr!(Ghost((it.remaining(),V::table(selected))));
        let Some(name) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_maps_equal!(restricted(modules,names_of(prev@.0),prev@.1),prev@.1);
            }
            return;
        };
        if let Some(row) = V::row(modules, name) {
            V::register(selected, name.as_str(), row);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(names_of(prev@.0)==names_of(it.remaining()).insert(name@));
            vstd::assert_maps_equal!(restricted(modules,names_of(it.remaining()),V::table(selected)),
                restricted(modules,names_of(prev@.0),prev@.1));
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    V::table(&out)==restricted(modules,membership(entries@),Map::empty()),
))]
fn selected_modules<V: Input>(modules: &Documents<V>, entries: &[Part<'_, V>]) -> V::Assets {
    let mut selected = V::new_assets();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            i<=entries.len(),
            V::table(&selected)==restricted(modules,membership(entries@.take(i as int)),Map::empty()),
        decreases entries.len()-i,
    ))]
    while i < entries.len() {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Map<Name,V>> = verus_exec_expr!(Ghost(V::table(&selected)));
        include(modules, &entries[i].2, &mut selected);
        #[cfg(verus_keep_ghost)]
        proof! {
            let first=entries@.take(i as int);
            let next=entries@.take(i+1);
            let added=entries@[i as int].2.deep_view();
            assert(next.drop_last()==first);
            assert(next.last()==entries@[i as int]);
            assert(membership(next)==membership(first).union(added));
            vstd::assert_maps_equal!(restricted(modules,added,before@),
                restricted(modules,membership(next),Map::<Name,V>::empty()));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(entries@.take(i as int)==entries@); }
    selected
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    portion(table,names.deep_view())==match out{Ok(m)=>Ok(V::table(&m)),Err(e)=>Err(e)},
))]
fn subset<V: Input>(table: &V, names: &Names) -> InputResult<V, V::Assets> {
    let mut rows = V::new_assets();
    let mut it = V::Ops::keys(names);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            V::table(&rows).dom().union(names_of(it.remaining()))==names.deep_view(),
            forall|n:Name| #[trigger] V::table(&rows).contains_key(n) ==>
                table.item(n).is_some() && V::table(&rows)[n]==*table.at(n),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
        let Some(name) = it.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(V::table(&rows).dom(),names.deep_view());
                assert(present(table,names.deep_view()));
                vstd::assert_maps_equal!(V::table(&rows),
                    Map::new(names.deep_view(),|n:Name| *table.at(n)));
            }
            return Ok(rows);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(names_of(prev@)==names_of(it.remaining()).insert(name@));
            assert(names.deep_view().contains(name@));
        }
        if !table.has_field(name.as_str()) {
            return Err(V::problem("incomplete compiler evidence"));
        }
        V::register(&mut rows, name.as_str(), table.get_field(name.as_str()));
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_sets_equal!(V::table(&rows).dom().union(names_of(it.remaining())),names.deep_view());
        }
    }
}

type Pending<'a, V> = BTreeMap<&'a str, Vec<Part<'a, V>>>;

#[cfg(verus_keep_ghost)]
verus! {
type Batch<V> = Seq<(String,V,Set<Name>)>;
type Queue<V> = Map<Name,Batch<V>>;
type Prepared<V> = (Map<Name,V>,Queue<V>);
enum Decision<'a,V> {
    Skip,
    Cached(&'a V),
    Inspect(&'a str, Set<Name>),
}
spec fn decision<'a,V:Input+Evidence>(row:&'a V,modules:&Documents<V>)->InputResult<V,Decision<'a,V>> {
    if (match row.at("version"@).as_name() { Some(v)=>v@=="actions-cache"@,None=>false }) {
        Ok(Decision::Skip)
    } else {
        match row.at("sha256"@).as_name() {
            None=>Err(V::diagnostic("missing sha256"@)),
            Some(sha)=>match row.at("members"@).imports(){
                Err(error)=>Err(error),
                Ok(all)=>{
                    let names=requested(all.deep_view(),modules);
                    if reuse(row,sha,names) {
                        Ok(Decision::Cached(row.at("compiler_evidence"@).at("modules"@)))
                    } else { Ok(Decision::Inspect(sha,names)) }
                }
            }
        }
    }
}

spec fn batch<V:Input>(parts:Seq<Part<V>>)->Batch<V>{
    parts.map_values(|p:Part<V>|(*p.0,*p.1,p.2.deep_view()))
}

spec fn queued<V:Input>(pending:Queue<V>,sha:Name,key:&String,row:&V,names:Set<Name>)->Queue<V>{
    let prior=if pending.contains_key(sha) {pending[sha]} else {Seq::empty()};
    pending.insert(sha,prior.push((*key,*row,names)))
}

trait ArchiveRows: Input+Evidence {
    spec fn documents(rows:&Documents<Self>)->Map<Name,Self>;
    spec fn packed(data:Map<Name,Self>)->Self;
    spec fn groups(rows:&Pending<Self>)->Queue<Self>;
    fn blank()->(out:Documents<Self>)
        ensures Self::documents(&out)==Map::<Name,Self>::empty();
    fn put(rows:&mut Documents<Self>,name:&String,value:Self)
        ensures Self::documents(final(rows))==Self::documents(old(rows)).insert(name@,value);
    fn wrap(table:Self::Assets)->(v:Self)
        ensures v==Self::packed(Self::table(&table));
    fn pending<'a>()->(out:Pending<'a,Self>)
        ensures Self::groups(&out)==Map::<Name,Batch<Self>>::empty();
    fn append<'a>(rows:&mut Pending<'a,Self>,sha:&'a str,part:Part<'a,Self>)
        ensures Self::groups(final(rows))==queued(Self::groups(old(rows)),sha@,part.0,part.1,part.2.deep_view());
}

spec fn prepared<V:ArchiveRows>(modules:&Documents<V>,rows:Seq<(&String,&V)>,
    records:Map<Name,V>,pending:Queue<V>)->InputResult<V,Prepared<V>>
    decreases rows.len()
{
    if rows.len()==0 { Ok((records,pending)) }
    else {
        let (key,row)=rows[0];
        match decision(row,modules) {
            Err(e)=>Err(e),
            Ok(Decision::Skip)=>prepared(modules,rows.drop_first(),records,pending),
            Ok(Decision::Cached(table))=>prepared(modules,rows.drop_first(),records.insert(key@,*table),pending),
            Ok(Decision::Inspect(sha,names))=>prepared(modules,rows.drop_first(),records,queued(pending,sha@,key,row,names)),
        }
    }
}

spec fn distributed<V:ArchiveRows>(table:&V,entries:Batch<V>,records:Map<Name,V>)->InputResult<V,Map<Name,V>>
    decreases entries.len()
{
    if entries.len()==0 { Ok(records) }
    else {
        match portion(table,entries[0].2){
            Err(e)=>Err(e),
            Ok(m)=>distributed(table,entries.drop_first(),records.insert(entries[0].0@,V::packed(m))),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ArchiveRows: Input + Evidence {
    fn blank() -> Documents<Self>;
    fn put(rows: &mut Documents<Self>, name: &String, value: Self);
    fn wrap(table: Self::Assets) -> Self;
    fn pending<'a>() -> Pending<'a, Self>;
    fn append<'a>(rows: &mut Pending<'a, Self>, sha: &'a str, part: Part<'a, Self>);
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    prepared(modules,V::sorted(rows),Map::empty(),Map::empty())==
        match out {Err(e)=>Err(e),Ok((r,p))=>Ok((V::documents(&r),V::groups(&p)))},
    out matches Ok((r,p)) ==> forall|k:Name| #[trigger] V::groups(&p).contains_key(k) ==>
        V::groups(&p)[k].len()>0,
))]
fn prepare<'a, V: ArchiveRows>(
    rows: &'a Documents<V>,
    modules: &Documents<V>,
) -> InputResult<V, (Documents<V>, Pending<'a, V>)> {
    let mut records = V::blank();
    let mut pending = V::pending();
    let mut it = V::entries(rows);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            prepared(modules,it.remaining(),V::documents(&records),V::groups(&pending))==
                prepared(modules,V::sorted(rows),Map::empty(),Map::empty()),
            forall|k:Name| #[trigger] V::groups(&pending).contains_key(k) ==> V::groups(&pending)[k].len()>0,
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((key, row)) = it.next() else {
            return Ok((records, pending));
        };
        match source(row, modules)? {
            Source::Skip => continue,
            Source::Cached(table) => V::put(&mut records, key, table.copy_row()),
            Source::Inspect(sha, names) => {
                #[cfg(verus_keep_ghost)]
                let before: Ghost<Queue<V>> = verus_exec_expr!(Ghost(V::groups(&pending)));
                V::append(&mut pending, sha, (key, row, names));
                #[cfg(verus_keep_ghost)]
                proof! {
                    let items=if before@.contains_key(sha@){before@[sha@]}else{Seq::empty()};
                    assert(V::groups(&pending)[sha@]==items.push((*key,*row,names.deep_view())));
                    assert(V::groups(&pending)[sha@].len()>0);
                    assert forall|k: Name| #[trigger] V::groups(&pending).contains_key(k) implies
                        V::groups(&pending)[k].len()>0 by {
                        if k!=sha@ {
                            assert(before@.contains_key(k));
                            assert(before@[k].len()>0);
                            assert(V::groups(&pending)[k]==before@[k]);
                        }
                    }
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    distributed(table,batch(entries@),V::documents(old(records)))==
        match out {Err(e)=>Err(e),Ok(())=>Ok(V::documents(final(records)))},
))]
fn distribute<V: ArchiveRows>(
    records: &mut Documents<V>,
    table: &V,
    entries: Vec<Part<'_, V>>,
) -> InputResult<V, ()> {
    let mut it = entries.into_iter();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant distributed(table,batch(it.remaining()),V::documents(records))==
            distributed(table,batch(entries@),V::documents(old(records))),
        decreases it.remaining().len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let prev: Ghost<Seq<Part<V>>> = verus_exec_expr!(Ghost(it.remaining()));
        let Some((key, _, names)) = it.next() else {
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(batch(prev@)[0]==(*key,*prev@[0].1,names.deep_view()));
            vstd::assert_seqs_equal!(batch(prev@).drop_first(),batch(it.remaining()));
        }
        let portion = subset(table, &names)?;
        V::put(records, key, V::wrap(portion));
    }
}

#[cfg(not(verus_keep_ghost))]
type Groups<'a, V> = std::collections::btree_map::IntoIter<&'a str, Vec<Part<'a, V>>>;

#[cfg(verus_keep_ghost)]
verus! {
// Each external operation supplies its own result and successor state.
// Native iteration supplies ascending digest order with one batch per digest.
trait Inspection<'a,V:ArchiveRows>: Sized {
    type File;
    type Order;
    spec fn digests(queue: Queue<V>)->Seq<Name>;
    spec fn remaining(it:&Self::Order)->Seq<Name>;
    spec fn contents(it:&Self::Order)->Queue<V>;
    spec fn opened(&self)->(Self,InputResult<V,Self::File>);
    spec fn fetched(&self,row:&V,file:&Self::File)->(Self,InputResult<V,()>);
    spec fn inspected(&self,file:&Self::File,sha:Name,members:&V,selected:Map<Name,V>)
        ->(Self,InputResult<V,V>);
    spec fn removed(&self,file:&Self::File)->(Self,InputResult<V,()>);
    fn ordered(queue:Pending<'a,V>)->(it:Self::Order)
        ensures
            Self::remaining(&it)==Self::digests(V::groups(&queue)),
            Self::contents(&it)==V::groups(&queue),
            Self::digests(V::groups(&queue)).to_set()==V::groups(&queue).dom(),
            Self::digests(V::groups(&queue)).no_duplicates();
    fn next(it:&mut Self::Order)->(out:Option<(&'a str,Vec<Part<'a,V>>)>)
        ensures match out{
            None=>Self::remaining(old(it)).len()==0,
            Some((sha,parts))=>Self::remaining(old(it)).len()>0 &&
                Self::remaining(old(it))[0]==sha@ && batch(parts@)==Self::contents(old(it))[sha@] &&
                Self::contents(final(it))==Self::contents(old(it)) &&
                Self::remaining(final(it))==Self::remaining(old(it)).drop_first(),
        };
    fn open(&mut self)->(r:InputResult<V,Self::File>)
        ensures (*final(self),r)==old(self).opened();
    fn fetch(&mut self,row:&V,file:&Self::File)->(r:InputResult<V,()>)
        ensures (*final(self),r)==old(self).fetched(row,file);
    fn inspect(&mut self,file:&Self::File,sha:&str,members:&V,selected:V::Assets)->(r:InputResult<V,V>)
        ensures (*final(self),r)==old(self).inspected(file,sha@,members,V::table(&selected));
    fn remove(&mut self,file:&Self::File)->(r:InputResult<V,()>)
        ensures (*final(self),r)==old(self).removed(file);
}

spec fn all_members<V:ArchiveRows>(parts:Batch<V>)->Set<Name>
    decreases parts.len()
{
    if parts.len()==0 { Set::empty() }
    else { all_members(parts.drop_last()).union(parts.last().2) }
}

proof fn batch_members<V:ArchiveRows>(parts:Seq<Part<V>>)
    ensures membership(parts)==all_members(batch(parts))
    decreases parts.len()
{
    if parts.len()>0 {
        batch_members(parts.drop_last());
        assert(batch(parts).last().2==parts.last().2.deep_view());
        vstd::assert_seqs_equal!(batch(parts).drop_last(),batch(parts.drop_last()));
    }
}

type Progress<V,I>=(I,InputResult<V,Map<Name,V>>);

spec fn inspected_batch<'a,V:ArchiveRows,I:Inspection<'a,V>>(
    io:I,file:&I::File,modules:&Documents<V>,sha:Name,parts:Batch<V>,records:Map<Name,V>,
)->Progress<V,I>{
    let row=&parts[0].1;
    let selected=restricted(modules,all_members(parts),Map::empty());
    match io.fetched(row,file) {
        (after,Err(e))=>(after,Err(e)),
        (after,Ok(()))=>match after.inspected(file,sha,row.at("members"@),selected) {
            (read,Err(e))=>(read,Err(e)),
            (read,Ok(value))=>match read.removed(file) {
                (end,Err(e))=>(end,Err(e)),
                (end,Ok(()))=>(end,distributed(value.at("modules"@),parts,records)),
            }
        }
    }
}

spec fn inspected_all<'a,V:ArchiveRows,I:Inspection<'a,V>>(
    io:I,file:&I::File,modules:&Documents<V>,keys:Seq<Name>,queue:Queue<V>,records:Map<Name,V>,
)->Progress<V,I> decreases keys.len(){
    if keys.len()==0 { (io,Ok(records)) }
    else {
        match inspected_batch(io,file,modules,keys[0],queue[keys[0]],records) {
            (after,Err(e))=>(after,Err(e)),
            (after,Ok(data))=>inspected_all(after,file,modules,keys.drop_first(),queue,data),
        }
    }
}

spec fn result<'a,V:ArchiveRows,I:Inspection<'a,V>>(
    io:I,rows:&Documents<V>,modules:&Documents<V>,
)->Progress<V,I>{
    match prepared(modules,V::sorted(rows),Map::empty(),Map::empty()){
        Err(e)=>(io,Err(e)),
        Ok((data,queue))=>{
            if queue.dom().is_empty(){ (io,Ok(data)) }
            else {match io.opened(){
                (after,Err(e))=>(after,Err(e)),
                (after,Ok(file))=>inspected_all(after,&file,modules,I::digests(queue),queue,data),
            }}
        }
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Inspection<'a,V: ArchiveRows>: Sized {
    type File;
    type Order;
    fn ordered(queue: Pending<'a, V>) -> Self::Order;
    fn next(it: &mut Self::Order) -> Option<(&'a str, Vec<Part<'a, V>>)>;
    fn open(&mut self) -> InputResult<V, Self::File>;
    fn fetch(&mut self, row: &V, file: &Self::File) -> InputResult<V, ()>;
    fn inspect(&mut self, file: &Self::File, sha: &str, members: &V, selected: V::Assets) -> InputResult<V, V>;
    fn remove(&mut self, file: &Self::File) -> InputResult<V, ()>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires parts.len()>0,
    ensures inspected_batch(*old(io),file,modules,sha@,batch(parts@),V::documents(old(records)))==
        (*final(io),match out {Err(e)=>Err(e),Ok(())=>Ok(V::documents(final(records)))}),
))]
fn inspect_batch<'a,V: ArchiveRows, I: Inspection<'a,V>>(
    io: &mut I,
    file: &I::File,
    modules: &Documents<V>,
    sha: &str,
    parts: Vec<Part<'_, V>>,
    records: &mut Documents<V>,
) -> InputResult<V, ()> {
    let row = parts[0].1;
    let selected = selected_modules(modules, &parts);
    #[cfg(verus_keep_ghost)]
    proof! {
        batch_members(parts@);
        assert(batch(parts@)[0].1==*row);
    }
    io.fetch(row, file)?;
    let evidence = io.inspect(file, sha, row.get_field("members"), selected)?;
    io.remove(file)?;
    distribute(records, evidence.get_field("modules"), parts)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    result(*old(io),rows,modules)==(*final(io),match out {
        Err(e)=>Err(e),Ok(data)=>Ok(V::documents(&data))
    }),
))]
fn inspect_rows<'a,V: ArchiveRows, I: Inspection<'a,V>>(
    rows: &'a Documents<V>,
    modules: &Documents<V>,
    io: &mut I,
) -> InputResult<V, Documents<V>> {
    let (mut records, pending) = prepare(rows, modules)?;
    #[cfg(verus_keep_ghost)]
    let queue: Ghost<Queue<V>> = verus_exec_expr!(Ghost(V::groups(&pending)));
    let mut it = I::ordered(pending);
    let Some(mut group) = I::next(&mut it) else {
        #[cfg(verus_keep_ghost)]
        proof! { assert(queue@.dom().is_empty()); }
        return Ok(records);
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(I::digests(queue@).contains(group.0@));
        assert(queue@.contains_key(group.0@));
        assert(batch(group.1@).len()==group.1@.len());
        assert(!queue@.dom().is_empty());
        vstd::assert_seqs_equal!(seq![group.0@]+I::remaining(&it),I::digests(queue@));
        assert(I::remaining(&it).to_set().subset_of(queue@.dom()));
    }
    let file = io.open()?;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            group.1.len()>0,
            queue@.contains_key(group.0@),
            batch(group.1@)==queue@[group.0@],
            I::contents(&it)==queue@,
            I::remaining(&it).to_set().subset_of(queue@.dom()),
            forall|k:Name| #[trigger] queue@.contains_key(k) ==> queue@[k].len()>0,
            inspected_all(*io,&file,modules,seq![group.0@]+I::remaining(&it),queue@,V::documents(&records))==
                result(*old(io),rows,modules),
        decreases I::remaining(&it).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(I::remaining(&it)));
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((seq![group.0@]+before@)[0]==group.0@);
            vstd::assert_seqs_equal!((seq![group.0@]+before@).drop_first(),before@);
        }
        let (sha, parts) = group;
        inspect_batch(io, &file, modules, sha, parts, &mut records)?;
        #[cfg(verus_keep_ghost)]
        proof! { assert(inspected_all(*io,&file,modules,before@,queue@,V::documents(&records))==result(*old(io),rows,modules)); }
        let Some(next) = I::next(&mut it) else {
            return Ok(records);
        };
        group = next;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(before@.contains(group.0@));
            assert(queue@.contains_key(group.0@));
            assert(batch(group.1@).len()==group.1@.len());
            vstd::assert_seqs_equal!(seq![group.0@]+I::remaining(&it),before@);
            assert(I::remaining(&it).to_set().subset_of(before@.to_set()));
        }
    }
}

type Owners = BTreeMap<String, String>;

#[cfg(verus_keep_ghost)]
verus! {
type Ownership=Map<Name,Name>;

trait OwnerRows:ArchiveRows {
    spec fn member_list(&self)->InputResult<Self,Vec<String>>;
    spec fn boxed(e:Name)->Self::Fault;
    fn member_names(&self)->(out:InputResult<Self,Vec<String>>)
        ensures out==self.member_list();
    fn from_string(e:String)->(error:Self::Fault) ensures error==Self::boxed(e@);
    fn owner<'a>(owners:&'a Owners,key:&String)->(out:Option<&'a String>)
        ensures match out {
            None=>!owners.deep_view().contains_key(key@),
            Some(v)=>owners.deep_view().contains_key(key@) && v@==owners.deep_view()[key@],
        };
}

spec fn location<V:OwnerRows>(row:&V)->InputResult<V,Name>{
    match row.at("version"@).as_name(){
        None=>Err(V::boxed("missing "@+"version"@)),
        Some(tag)=>match row.at("asset"@).as_name(){
            None=>Err(V::boxed("missing "@+"asset"@)),
            Some(asset)=>Ok(tag@+"/"@+asset@),
        }
    }
}

spec fn belongs<V:OwnerRows>(targets:&Documents<V>,name:Name,group:Name)->bool{
    match V::read(targets,name){
        None=>false,
        Some(t)=>match t.at("shard"@).as_name(){Some(g)=>g@==group,None=>false},
    }
}
spec fn claimed<V:OwnerRows>(targets:&Documents<V>,group:Name,key:Name,members:Seq<String>,owners:Ownership)
    ->InputResult<V,Ownership>
    decreases members.len()
{
    if members.len()==0 {Ok(owners)}
    else {
        let n=members[0]@;
        if !belongs(targets,n,group) || owners.contains_key(n) {
            Err(V::diagnostic("inconsistent inherited ownership"@))
        } else { claimed(targets,group,key,members.drop_first(),owners.insert(n,key)) }
    }
}

spec fn seeds<V:OwnerRows>(targets:&Documents<V>,shards:Seq<(&String,&V)>,rows:Map<Name,V>,owners:Ownership)
    ->InputResult<V,(Map<Name,V>,Ownership)>
    decreases shards.len()
{
    if shards.len()==0 {Ok((rows,owners))}
    else {
        let (group,row)=shards[0];
        match location(row){
            Err(e)=>Err(e),
            Ok(key)=>match row.at("members"@).member_list(){
                Err(e)=>Err(e),
                Ok(names)=>if names.len()==0 { Err(V::diagnostic("empty inherited shard"@)) }
                else { match claimed(targets,group@,key,names@,owners) {
                    Err(e)=>Err(e),
                    Ok(next)=>seeds(targets,shards.drop_first(),rows.insert(key,*row),next),
                }}
            }
        }
    }
}

spec fn reusable(key:Name,members:Seq<String>,cold:Set<Name>,owners:Ownership)->bool {
    forall|i:int| 0<=i<members.len() ==> {
        let name=(#[trigger] members[i])@;
        !cold.contains(name) && owners.contains_key(name) && owners[name]==key
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait OwnerRows: ArchiveRows {
    fn member_names(&self) -> InputResult<Self, Vec<String>>;
    fn from_string(e: String) -> Self::Fault;
    fn owner<'a>(owners: &'a Owners, key: &String) -> Option<&'a String>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    location(row)==match out {Err(e)=>Err(e),Ok(key)=>Ok(key@)},
))]
fn archive_key<V: OwnerRows>(row: &V) -> InputResult<V, String> {
    match address(row) {
        Err(e) => Err(V::from_string(e)),
        Ok(key) => Ok(key),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    claimed(targets,group@,key@,members@,old(owners).deep_view())==
        match out {Err(e)=>Err(e),Ok(())=>Ok(final(owners).deep_view())},
))]
fn claim<V: OwnerRows>(
    targets: &Documents<V>,
    group: &String,
    key: &String,
    members: Vec<String>,
    owners: &mut Owners,
) -> InputResult<V, ()> {
    let mut it = members.into_iter();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant claimed(targets,group@,key@,it.remaining(),owners.deep_view())==
            claimed(targets,group@,key@,members@,old(owners).deep_view()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(name) = it.next() else { return Ok(()) };
        let Some(target) = V::row(targets, &name) else {
            return Err(V::problem("inconsistent inherited ownership"));
        };
        let Some(tag) = target.text_field("shard") else {
            return Err(V::problem("inconsistent inherited ownership"));
        };
        if tag != group.as_str() || V::owner(owners, &name).is_some() {
            return Err(V::problem("inconsistent inherited ownership"));
        }
        V::Ops::save_identity(owners, &name, key.clone());
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    seeds(targets,V::sorted(inherited),Map::empty(),Map::empty())==match out {
        Err(e)=>Err(e),Ok((r,o))=>Ok((V::documents(&r),o.deep_view())),
    },
))]
fn inherited_rows<V: OwnerRows>(
    targets: &Documents<V>,
    inherited: &Documents<V>,
) -> InputResult<V, (Documents<V>, Owners)> {
    let mut rows = V::blank();
    let mut owners = Owners::new();
    let mut it = V::entries(inherited);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(owners);
        vstd::assert_maps_equal!(owners.deep_view(),Map::<Name,Name>::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant seeds(targets,it.remaining(),V::documents(&rows),owners.deep_view())==
            seeds(targets,V::sorted(inherited),Map::empty(),Map::empty()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((group, row)) = it.next() else { return Ok((rows, owners)) };
        let key = archive_key(row)?;
        let members = row.get_field("members").member_names()?;
        if members.is_empty() {
            return Err(V::problem("empty inherited shard"));
        }
        claim(targets, group, &key, members, &mut owners)?;
        V::put(&mut rows, &key, row.copy_row());
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==reusable(key@,members@,cold.deep_view(),owners.deep_view()),
))]
fn keep_shard<V: OwnerRows>(key: &String, members: &[String], cold: &Names, owners: &Owners) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=members.len(),reusable(key@,members@.take(i as int),cold.deep_view(),owners.deep_view()),
        decreases members.len()-i,
    ))]
    while i < members.len() {
        let n = &members[i];
        let same = match V::owner(owners,n) {
            Some(owner) => V::Ops::equal(owner, key),
            None => false,
        };
        if !accepted(V::Ops::contains(cold,n),same) {return false;}
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|j:int|0<=j<i+1 implies {
                let name=(#[trigger] members@.take(i+1)[j])@;
                !cold.deep_view().contains(name) && owners.deep_view().contains_key(name) &&
                    owners.deep_view()[name]==key@
            } by {
                if j<i {assert(members@.take(i as int)[j]==members@[j]);}
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(members@.take(i as int)==members@);}
    true
}

#[cfg(verus_keep_ghost)]
verus! {
trait History:OwnerRows {
    spec fn integer(&self)->Option<i64>;
    fn signed(&self)->(n:Option<i64>) ensures n==self.integer();
    fn same(&self,other:&Self)->(b:bool) ensures b==self.equal_json(other);
    fn prior<'a>(rows:&'a Documents<Self>,name:&str)->(r:Option<&'a Self>)
        ensures r==Self::read(rows,name@);
}

spec fn previous_row<'a,V:History>(base:&V,prior:&'a Documents<V>,name:Name)->Option<&'a V>{
    match base.at("targets"@).at(name).at("shard"@).as_name(){
        Some(group)=>V::read(prior,group@),
        None=>None,
    }
}

spec fn input_matches<V:History>(old:&V,target:&V)->bool{
    let field=if old.item("compiler_input"@).is_some() {"compiler_input"@} else {"key"@};
    old.at(field).equal_json(target.at("key"@))
}

type Histories<V>=(Map<Name,V>,Ownership,Ownership);

spec fn from_history<V:History>(base:&V,prior:&Documents<V>,targets:Seq<(&String,&V)>,
    rows:Map<Name,V>,owners:Ownership,history:Ownership)->InputResult<V,Histories<V>>
    decreases targets.len()
{
    if targets.len()==0 {Ok((rows,owners,history))}
    else {
        let (name,t)=targets[0];
        let old=base.at("targets"@).at(name@);
        match previous_row(base,prior,name@){
            Some(row) if input_matches(old,t)=>match location(row){
                Err(e)=>Err(e),
                Ok(key)=>{
                    let next=history.insert(name@,key);
                    if owners.contains_key(name@) {
                        from_history(base,prior,targets.drop_first(),rows,owners,next)
                    } else {
                        from_history(base,prior,targets.drop_first(),rows.insert(key,*row),owners.insert(name@,key),next)
                    }
                }
            },
            _=>from_history(base,prior,targets.drop_first(),rows,owners,history),
        }
    }
}

spec fn verified_imports<V:History>(base:&V)->bool{
    let flag=base.at("compiler_imports_verified"@);
    flag.integer()==Some(1i64) || flag.shape()==JsonShape::Bool(true)
}

spec fn stale<V:History>(items:Seq<(&String,&V)>,owners:Ownership,historical:Ownership,cold:Set<Name>)->Set<Name>
    decreases items.len()
{
    if items.len()==0 {cold}
    else {
        let n=items[0].0@;
        let warm=owners.contains_key(n) && historical.contains_key(n) && owners[n]==historical[n];
        stale(items.drop_first(),owners,historical,if warm {cold} else {cold.insert(n)})
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait History: OwnerRows {
    fn signed(&self) -> Option<i64>;
    fn same(&self, other: &Self) -> bool;
    fn prior<'a>(rows: &'a Documents<Self>, name: &str) -> Option<&'a Self>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==previous_row(base,prior,name@),
))]
fn previous<'a, V: History>(base: &V, prior: &'a Documents<V>, name: &String) -> Option<&'a V> {
    let old = base.get_field("targets").get_field(name.as_str());
    match old.text_field("shard") {
        Some(group) => V::prior(prior, group),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==input_matches(old,target)))]
fn same_input<V: History>(old: &V, target: &V) -> bool {
    let field = if old.has_field("compiler_input") { "compiler_input" } else { "key" };
    old.get_field(field).same(target.get_field("key"))
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    from_history(base,prior,V::sorted(targets),V::documents(old(rows)),old(owners).deep_view(),Map::empty())==
        match out {
            Err(e)=>Err(e),
            Ok(h)=>Ok((V::documents(final(rows)),final(owners).deep_view(),h.deep_view())),
        },
))]
fn restore_history<V: History>(
    base: &V,
    prior: &Documents<V>,
    targets: &Documents<V>,
    rows: &mut Documents<V>,
    owners: &mut Owners,
) -> InputResult<V, Owners> {
    let mut historical = Owners::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(historical);
        vstd::assert_maps_equal!(historical.deep_view(),Map::<Name,Name>::empty());
    }
    let mut it = V::entries(targets);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant from_history(base,prior,it.remaining(),V::documents(rows),owners.deep_view(),historical.deep_view())==
            from_history(base,prior,V::sorted(targets),V::documents(old(rows)),old(owners).deep_view(),Map::empty()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((name, target)) = it.next() else {
            return Ok(historical);
        };
        let Some(row) = previous(base, prior, name) else { continue };
        let old = base.get_field("targets").get_field(name.as_str());
        if !same_input(old, target) {
            continue;
        }
        let key = archive_key(row)?;
        V::Ops::save_identity(&mut historical, name, key.clone());
        if V::owner(owners, name).is_none() {
            V::Ops::save_identity(owners, name, key.clone());
            V::put(rows, &key, row.copy_row());
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==verified_imports(base)))]
fn imports_verified<V: History>(base: &V) -> bool {
    let flag = base.get_field("compiler_imports_verified");
    flag.signed() == Some(1) || matches!(flag.json_shape(), JsonShape::Bool(true))
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(cold).deep_view()==stale(V::sorted(targets),owners.deep_view(),historical.deep_view(),old(cold).deep_view()),
))]
fn mark_changed<V: History>(
    targets: &Documents<V>,
    owners: &Owners,
    historical: &Owners,
    cold: &mut Names,
) {
    let mut it = V::entries(targets);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant stale(it.remaining(),owners.deep_view(),historical.deep_view(),cold.deep_view())==
            stale(V::sorted(targets),owners.deep_view(),historical.deep_view(),old(cold).deep_view()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((name, _)) = it.next() else { return };
        let same = match (V::owner(owners, name), V::owner(historical, name)) {
            (Some(a), Some(b)) => V::Ops::equal(a, b),
            _ => false,
        };
        if !same {
            V::Ops::insert(cold, name);
        }
    }
}

use crate::compiler_imports::runtime::{Archive, classify_graph};
#[cfg(verus_keep_ghost)]
use crate::compiler_imports::runtime::classified;

type Pairs<'a> = std::collections::btree_map::Iter<'a, String, String>;

#[cfg(verus_keep_ghost)]
verus! {
trait ImportRows: History+Archive {
    spec fn owner_pairs(owners:&Owners)->Seq<(&String,&String)>;
    fn pairs(owners:&Owners)->(it:Pairs<'_>) ensures it.remaining()==Self::owner_pairs(owners);
    fn forget(owners:&mut Owners,name:&String)
        ensures final(owners).deep_view()==old(owners).deep_view().remove(name@);
}

type Observations<V>=(Map<Name,V>,Ownership);
spec fn observed<V:ImportRows>(pairs:Seq<(&String,&String)>,rows:&Documents<V>,inspected:&Documents<V>,
    data:Map<Name,V>,unusable:Ownership)->InputResult<V,Observations<V>>
    decreases pairs.len()
{
    if pairs.len()==0 {Ok((data,unusable))}
    else {
        let (name,key)=pairs[0];
        match V::read(inspected,key@){
            None=>observed(pairs.drop_first(),rows,inspected,data,unusable),
            Some(table)=>{
                let record=table.at(name@);
                let next=data.insert(name@,*record);
                if record.shape()!=JsonShape::Null {observed(pairs.drop_first(),rows,inspected,next,unusable)}
                else {
                    match V::read(rows,key@){
                        None=>Err(V::diagnostic("missing sha256"@)),
                        Some(row)=>match row.at("sha256"@).as_name(){
                            None=>Err(V::diagnostic("missing sha256"@)),
                            Some(sha)=>observed(pairs.drop_first(),rows,inspected,next,unusable.insert(name@,sha@)),
                        }
                    }
                }
            }
        }
    }
}
spec fn exclude(pairs:Seq<(&String,&String)>,owners:Ownership)->Ownership
    decreases pairs.len()
{
    if pairs.len()==0 {owners} else {exclude(pairs.drop_first(),owners.remove(pairs[0].0@))}
}

spec fn changed_records<V:ImportRows>(evidence:&V)->InputResult<V,Set<Name>>{
    match evidence.at("mismatch"@).imports(){
        Err(e)=>Err(e),
        Ok(changed)=>match evidence.at("unknown"@).imports(){
            Err(e)=>Err(e),
            Ok(unknown)=>Ok(changed.deep_view().union(unknown.deep_view())),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait ImportRows: History + Archive {
    fn pairs(owners: &Owners) -> Pairs<'_>;
    fn forget(owners: &mut Owners, name: &String);
}

// Each name has a single owner. For a known-unusable record remember its
// digest so a different prior archive can still seed this module.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    observed(V::owner_pairs(owners),rows,inspected,Map::empty(),Map::empty())==
    match out{Err(e)=>Err(e),Ok((data,bad))=>Ok((V::documents(&data),bad.deep_view()))},
))]
fn collect_evidence<V: ImportRows>(
    owners: &Owners,
    rows: &Documents<V>,
    inspected: &Documents<V>,
) -> InputResult<V, (Documents<V>, Owners)> {
    let mut records = V::blank();
    let mut unusable = Owners::new();
    let mut it = V::pairs(owners);
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::std_specs::btree::lemma_btree_map_deepview_dom(unusable);
        vstd::assert_maps_equal!(unusable.deep_view(),Map::<Name,Name>::empty());
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant observed(it.remaining(),rows,inspected,V::documents(&records),unusable.deep_view())==
            observed(V::owner_pairs(owners),rows,inspected,Map::empty(),Map::empty()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((name, key)) = it.next() else { return Ok((records, unusable)) };
        let Some(table) = V::row(inspected, key) else { continue };
        let record = table.get_field(name.as_str());
        if matches!(record.json_shape(), JsonShape::Null) {
            let Some(row) = V::row(rows, key) else { return Err(V::problem("missing sha256")) };
            let Some(sha) = row.text_field("sha256") else { return Err(V::problem("missing sha256")) };
            let mut digest = String::new();
            digest.push_str(sha);
            V::Ops::save_identity(&mut unusable, name, digest);
        }
        V::put(&mut records, name, record.copy_row());
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    ensures final(owners).deep_view()==exclude(V::owner_pairs(unusable),old(owners).deep_view()),
))]
fn remove_unusable<V: ImportRows>(owners: &mut Owners, unusable: &Owners) {
    let mut it = V::pairs(unusable);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant exclude(it.remaining(),owners.deep_view())==
            exclude(V::owner_pairs(unusable),old(owners).deep_view()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some((name, _)) = it.next() else { return };
        V::forget(owners, name);
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    changed_records(&classified(graph,&records))==
        match out{Ok(cold)=>Ok(cold.deep_view()),Err(e)=>Err(e)},
))]
fn cold_records<V: ImportRows>(graph: &Graph, records: Documents<V>) -> InputResult<V, Names> {
    let evidence = classify_graph(graph, records);
    let mut changed = evidence.get_field("mismatch").decode_names()?;
    let unknown = evidence.get_field("unknown").decode_names()?;
    V::Ops::extend(&mut changed, unknown);
    Ok(changed)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out==(unusable.deep_view().contains_key(name@) && unusable.deep_view()[name@]==sha@),
))]
fn unusable_archive<V: History>(unusable: &Owners, name: &String, sha: &str) -> bool {
    match V::owner(unusable, name) {
        Some(digest) => digest.as_str() == sha,
        None => false,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn has_builds<V:History>(field:&V)->bool{
    match field.list(){Some(a)=>a.len()>0,None=>false}
}

spec fn candidate<V:History>(unusable:Ownership,name:Name,row:&V,modules:&Documents<V>)
    ->InputResult<V,Option<Name>>
{
    match V::read(modules,name){
        None=>Err(V::diagnostic("missing compiler module"@)),
        Some(m)=>match row.at("sha256"@).as_name(){
            None=>Err(V::diagnostic("missing sha256"@)),
            Some(sha)=>if (unusable.contains_key(name) && unusable[name]==sha@)
                || has_builds(m.at("extra_builds"@)) || has_builds(m.at("shared_builds"@))
                || m.at("plugin_input"@).shape()==JsonShape::Bool(true) { Ok(None) }
                else {match location(row){Err(e)=>Err(e),Ok(key)=>Ok(Some(key))}},
        }
    }
}

spec fn fallbacks<V:History>(base:&V,prior:&Documents<V>,modules:&Documents<V>,unusable:Ownership,
    names:Seq<&String>,rows:Map<Name,V>,owners:Ownership)->InputResult<V,(Map<Name,V>,Ownership)>
    decreases names.len()
{
    if names.len()==0 {Ok((rows,owners))}
    else {
        let name=names[0]@;
        match previous_row(base,prior,name){
            Some(row) if !owners.contains_key(name)=>match candidate(unusable,name,row,modules){
                Err(e)=>Err(e),
                Ok(Some(key))=>fallbacks(base,prior,modules,unusable,names.drop_first(),
                    rows.insert(key,*row),owners.insert(name,key)),
                Ok(None)=>fallbacks(base,prior,modules,unusable,names.drop_first(),rows,owners),
            },
            _=>fallbacks(base,prior,modules,unusable,names.drop_first(),rows,owners),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(b=>ensures b==has_builds(field)))]
fn builds<V: History>(field: &V) -> bool {
    match field.array() {
        Some(items) => !items.is_empty(),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    candidate(unusable.deep_view(),name@,row,modules)==match out {
        Err(e)=>Err(e),Ok(Some(key))=>Ok(Some(key@)),Ok(None)=>Ok(None),
    },
))]
fn fallback_key<V: History>(
    unusable: &Owners,
    name: &String,
    row: &V,
    modules: &Documents<V>,
) -> InputResult<V, Option<String>> {
    let Some(m) = V::row(modules, name) else { return Err(V::problem("missing compiler module")) };
    let Some(sha) = row.text_field("sha256") else { return Err(V::problem("missing sha256")) };
    if fallback(
        unusable_archive::<V>(unusable, name, sha),
        builds(m.get_field("extra_builds")),
        builds(m.get_field("shared_builds")),
        matches!(m.get_field("plugin_input").json_shape(), JsonShape::Bool(true)),
    ) {
        Ok(Some(archive_key(row)?))
    } else {
        Ok(None)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (if base.shape()==JsonShape::Null || !base.at("mathlib"@).equal_json(plan.at("mathlib"@)) {
        Ok((V::documents(old(rows)),old(owners).deep_view()))
    } else {
        fallbacks(base,prior,modules,unusable.deep_view(),V::Ops::ordered(cold),
            V::documents(old(rows)),old(owners).deep_view())
    })==match out{Err(e)=>Err(e),Ok(())=>Ok((V::documents(final(rows)),final(owners).deep_view()))},
))]
fn seed_cold<V: History>(
    plan: &V,
    base: &V,
    prior: &Documents<V>,
    modules: &Documents<V>,
    unusable: &Owners,
    cold: &Names,
    rows: &mut Documents<V>,
    owners: &mut Owners,
) -> InputResult<V, ()> {
    if matches!(base.json_shape(), JsonShape::Null)
        || !base.get_field("mathlib").same(plan.get_field("mathlib"))
    {
        return Ok(());
    }
    let mut it = V::Ops::keys(cold);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant
            base.shape()!=JsonShape::Null,
            base.at("mathlib"@).equal_json(plan.at("mathlib"@)),
            fallbacks(base,prior,modules,unusable.deep_view(),it.remaining(),V::documents(rows),owners.deep_view())==
            fallbacks(base,prior,modules,unusable.deep_view(),V::Ops::ordered(cold),
                V::documents(old(rows)),old(owners).deep_view()),
        decreases it.remaining().len(),
    ))]
    loop {
        let Some(name) = it.next() else { return Ok(()) };
        if V::owner(owners, name).is_some() {
            continue;
        }
        let Some(row) = previous(base, prior, name) else { continue };
        let Some(key) = fallback_key(unusable, name, row, modules)? else { continue };
        V::Ops::save_identity(owners, name, key.clone());
        V::put(rows, &key, row.copy_row());
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn retained<V:ImportRows>(shards:Seq<(String,V)>,cold:Set<Name>,owners:Ownership,
    kept:Map<Name,V>)->InputResult<V,Map<Name,V>>
    decreases shards.len()
{
    if shards.len()==0 {Ok(kept)}
    else {
        let (name,row)=shards[0];
        match location(&row){
            Err(e)=>Err(e),
            Ok(key)=>match row.at("members"@).member_list(){
                Err(e)=>Err(e),
                Ok(names)=>{
                    let next=if reusable(key,names@,cold,owners){kept.insert(name@,row)}else{kept};
                    retained(shards.drop_first(),cold,owners,next)
                }
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    retained(V::raw(&inherited),cold.deep_view(),owners.deep_view(),Map::empty())==
        match out{Err(e)=>Err(e),Ok(kept)=>Ok(V::documents(&kept))},
))]
fn retain_shards<V: ImportRows>(
    inherited: Documents<V>,
    cold: &Names,
    owners: &Owners,
) -> InputResult<V, Documents<V>> {
    let mut kept = V::blank();
    let mut it = <V as Archive>::entries(inherited);
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant retained(V::remaining(&it),cold.deep_view(),owners.deep_view(),V::documents(&kept))==
            retained(V::raw(&inherited),cold.deep_view(),owners.deep_view(),Map::empty()),
        decreases V::remaining(&it).len(),
    ))]
    loop {
        let Some((group, row)) = V::next(&mut it) else { return Ok(kept) };
        let key = archive_key(&row)?;
        let members = row.get_field("members").member_names()?;
        if keep_shard::<V>(&key, &members, cold, owners) {
            V::put(&mut kept, &group, row);
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
type Marking=(Set<Name>,Ownership,Ownership);

spec fn based_on_archive<V:ImportRows>(graph:&Graph,owners:&Owners,rows:&Documents<V>,
    inspected:&Documents<V>,records:&Documents<V>,bad:&Owners,
    out:InputResult<V,Marking>)->bool
{
    match observed(V::owner_pairs(owners),rows,inspected,Map::empty(),Map::empty()){
        Err(e)=>out==Err(e),
        Ok((data,rejected))=>{
            &&& data==V::documents(records)
            &&& rejected==bad.deep_view()
            &&& out==match changed_records(&classified(graph,records)){
                Err(e)=>Err(e),
                Ok(cold)=>Ok((cold,exclude(V::owner_pairs(bad),owners.deep_view()),rejected)),
            }
        }
    }
}

spec fn choice<'a,V:ImportRows,I:Inspection<'a,V>>(
    base:&V,graph:&Graph,targets:&Documents<V>,modules:&Documents<V>,rows:&'a Documents<V>,
    history:&Owners,owners:&Owners,io:I,after:I,out:InputResult<V,Marking>)->bool
{
    if verified_imports(base) {
        after==io && out==Ok((stale(V::sorted(targets),owners.deep_view(),history.deep_view(),Set::empty()),
            owners.deep_view(),Map::empty()))
    } else {
        let (end,answer)=result(io,rows,modules);
        after==end && match answer {
            Err(e)=>out==Err(e),
            Ok(data)=>exists|inspected:Documents<V>,records:Documents<V>,bad:Owners|
                V::documents(&inspected)==data && #[trigger] based_on_archive(
                    graph,owners,rows,&inspected,&records,&bad,out),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    choice(base,graph,targets,modules,rows,history,old(owners),*old(io),*final(io),
        match out {Err(e)=>Err(e),Ok((cold,bad))=>Ok((cold.deep_view(),final(owners).deep_view(),bad.deep_view()))}),
))]
fn choose_cold<'a,V: ImportRows,I: Inspection<'a,V>>(
    base: &V,
    graph: &Graph,
    targets: &Documents<V>,
    modules: &Documents<V>,
    rows: &'a Documents<V>,
    history: &Owners,
    owners: &mut Owners,
    io: &mut I,
) -> InputResult<V, (Names, Owners)> {
    if imports_verified(base) {
        let mut cold = Names::new();
        let bad = Owners::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_sets_equal!(cold.deep_view(),Set::<Name>::empty());
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(bad);
            vstd::assert_maps_equal!(bad.deep_view(),Map::<Name,Name>::empty());
        }
        mark_changed(targets, owners, history, &mut cold);
        Ok((cold, bad))
    } else {
        let inspected = inspect_rows(rows, modules, io)?;
        let (records, unusable) = match collect_evidence(owners, rows, &inspected) {
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(based_on_archive(graph,owners,rows,&inspected,&inspected,owners,Err(e)));
                }
                return Err(e);
            }
            Ok(pair) => pair,
        };
        remove_unusable::<V>(owners, &unusable);
        let marked = cold_records(graph, records);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(based_on_archive(graph,old(owners),rows,&inspected,&records,&unusable,
                match marked{Err(e)=>Err(e),Ok(cold)=>Ok((cold.deep_view(),owners.deep_view(),unusable.deep_view()))}));
        }
        Ok((marked?, unusable))
    }
}

struct Selected<V> {
    inherited: Documents<V>,
    rows: Documents<V>,
    owners: Owners,
    cold: Names,
}

#[cfg(verus_keep_ghost)]
verus! {
type Output<V>=(Map<Name,V>,Map<Name,V>,Ownership,Set<Name>);
spec fn selected<V:ImportRows>(item:&Selected<V>)->Output<V>{
    (V::documents(&item.inherited),V::documents(&item.rows),item.owners.deep_view(),item.cold.deep_view())
}

spec fn completion<V:ImportRows>(plan:&V,base:&V,prior:&Documents<V>,modules:&Documents<V>,
    inherited:&Documents<V>,rows:&Documents<V>,owners:&Owners,bad:&Owners,cold:&Names)
    ->InputResult<V,Output<V>>
{
    let next=if base.shape()==JsonShape::Null || !base.at("mathlib"@).equal_json(plan.at("mathlib"@)) {
        Ok((V::documents(rows),owners.deep_view()))
    } else {
        fallbacks(base,prior,modules,bad.deep_view(),V::Ops::ordered(cold),V::documents(rows),owners.deep_view())
    };
    match next{
        Err(e)=>Err(e),
        Ok((data,refs))=>match retained(V::raw(inherited),cold.deep_view(),refs,Map::empty()){
            Err(e)=>Err(e),
            Ok(kept)=>Ok((kept,data,refs,cold.deep_view())),
        }
    }
}

spec fn final_selection<V:ImportRows>(plan:&V,base:&V,prior:&Documents<V>,modules:&Documents<V>,
    inherited:&Documents<V>,rows:&Documents<V>,owners:&Owners,bad:&Owners,graph:&Graph,
    marked:Set<Name>,out:InputResult<V,Output<V>>)->bool
{
    ||| out==Err(V::diagnostic("cyclic compiler imports"@)) &&
        exists |reason:&'static str| #[trigger] crate::compiler_schedule::runtime::result_for(
            graph.deep_view(),Err::<Vec<Names>,&'static str>(reason))
    ||| exists|levels:Vec<Names>,cold:Names|
        #[trigger] crate::compiler_schedule::runtime::result_for(
            graph.deep_view(),Ok::<Vec<Names>,&'static str>(levels)) &&
        cold.deep_view()==propagated::<V::Ops>(graph.deep_view(),levels@,marked) &&
        #[trigger] completion(plan,base,prior,modules,inherited,rows,owners,bad,&cold)==out
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    completion(plan,base,prior,modules,&inherited,&rows,&owners,bad,&cold)==
        match out{Err(e)=>Err(e),Ok(data)=>Ok(selected(&data))},
))]
fn complete_selection<V: ImportRows>(
    plan: &V,
    base: &V,
    prior: &Documents<V>,
    modules: &Documents<V>,
    inherited: Documents<V>,
    rows: Documents<V>,
    owners: Owners,
    bad: &Owners,
    cold: Names,
) -> InputResult<V, Selected<V>> {
    let mut rows = rows;
    let mut owners = owners;
    seed_cold(plan, base, prior, modules, bad, &cold, &mut rows, &mut owners)?;
    let inherited = retain_shards(inherited, &cold, &owners)?;
    Ok(Selected { inherited, rows, owners, cold })
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    final_selection(plan,base,prior,modules,&inherited,&rows,&owners,bad,graph,cold.deep_view(),
        match out{Err(e)=>Err(e),Ok(data)=>Ok(selected(&data))}),
    out is Ok ==> *final(diagnostic)==*old(diagnostic),
))]
fn finish_selection<V: ImportRows>(
    plan: &V,
    base: &V,
    prior: &Documents<V>,
    modules: &Documents<V>,
    inherited: Documents<V>,
    rows: Documents<V>,
    owners: Owners,
    bad: &Owners,
    graph: &Graph,
    cold: Names,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> InputResult<V, Selected<V>> {
    let mut cold = cold;

    if let Err(e) = invalidate::<V::Ops>(graph, &mut cold, diagnostic) {
        return Err(V::problem(e));
    }
    let answer = complete_selection(plan, base, prior, modules, inherited, rows, owners, bad, cold);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(completion(plan,base,prior,modules,&inherited,&rows,&owners,bad,&cold)==
            match answer{Err(e)=>Err(e),Ok(data)=>Ok(selected(&data))});
    }
    answer
}

#[cfg(verus_keep_ghost)]
verus! {
trait Plan:ImportRows{
    spec fn decoded_table(&self)->InputResult<Self,Documents<Self>>;
    spec fn base_result(&self)->InputResult<Self,()>;
    fn decode_rows(&self)->(r:InputResult<Self,Documents<Self>>) ensures r==self.decoded_table();
    fn check_base(&self)->(r:InputResult<Self,()>) ensures r==self.base_result();
}

trait Confirmation<V:Plan>:Sized{
    spec fn confirmed(&self,shards:&Documents<V>)->(Self,InputResult<V,Documents<V>>);
    fn confirm_prior(&mut self,shards:&Documents<V>)->(r:InputResult<V,Documents<V>>)
        ensures (*final(self),r)==old(self).confirmed(shards);
}

spec fn current<V:Plan>(plan:&V,base:&V)->InputResult<V,Documents<V>>{
    if !(plan.at("kind"@).as_name() matches Some(t) && t@=="compiler"@)
        || plan.at("historical_index"@).shape()==JsonShape::Bool(true) {
        Err(V::diagnostic("expected current compiler plan"@))
    } else {match base.base_result(){
        Err(e)=>Err(e),
        Ok(())=>plan.at("targets"@).decoded_table(),
    }}
}

spec fn catalog<V:Plan,I:Confirmation<V>>(base:&V,io:I,after:I,out:InputResult<V,Documents<V>>)->bool{
    if base.shape()==JsonShape::Null {
        after==io && (out matches Ok(rows) && V::documents(&rows)==Map::<Name,V>::empty())
    } else {
        match base.at("shards"@).decoded_table(){
            Err(e)=>after==io && out==Err(e),
            Ok(shards)=>(after,out)==io.confirmed(&shards),
        }
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Plan: ImportRows {
    fn decode_rows(&self) -> InputResult<Self, Documents<Self>>;
    fn check_base(&self) -> InputResult<Self, ()>;
}
#[cfg(not(verus_keep_ghost))]
trait Confirmation<V: Plan> {
    fn confirm_prior(&mut self, shards: &Documents<V>) -> InputResult<V, Documents<V>>;
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==current(plan,base)))]
fn current_targets<V: Plan>(plan: &V, base: &V) -> InputResult<V, Documents<V>> {
    if !matches!(plan.text_field("kind"), Some(kind) if kind == "compiler")
        || matches!(plan.get_field("historical_index").json_shape(), JsonShape::Bool(true))
    {
        return Err(V::problem("expected current compiler plan"));
    }
    base.check_base()?;
    plan.get_field("targets").decode_rows()
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures catalog(base,*old(io),*final(io),out)))]
fn prior_rows<V: Plan, I: Confirmation<V>>(base: &V, io: &mut I) -> InputResult<V, Documents<V>> {
    if matches!(base.json_shape(), JsonShape::Null) {
        Ok(V::blank())
    } else {
        io.confirm_prior(&base.get_field("shards").decode_rows()?)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn committing<V:Plan,I:for<'a> Inspection<'a,V>>(
    plan:&V,base:&V,prior:&Documents<V>,modules:&Documents<V>,targets:&Documents<V>,graph:&Graph,
    inherited:&Documents<V>,rows:&Documents<V>,owners:&Owners,history:&Owners,
    io:I,after:I,out:InputResult<V,Output<V>>)->bool
{
    ||| out matches Err(e) && choice(base,graph,targets,modules,rows,history,owners,io,after,Err(e))
    ||| exists|cold:Names,bad:Owners,updated:Owners|
        choice(base,graph,targets,modules,rows,history,owners,io,after,
            Ok((cold.deep_view(),updated.deep_view(),bad.deep_view()))) &&
        #[trigger] final_selection(plan,base,prior,modules,inherited,rows,&updated,&bad,graph,cold.deep_view(),out)
}

spec fn chosen<V:Plan,I:for<'a> Inspection<'a,V>>(
    plan:&V,base:&V,prior:&Documents<V>,modules:&Documents<V>,targets:&Documents<V>,graph:&Graph,
    inherited:&Documents<V>,io:I,after:I,out:InputResult<V,Output<V>>)->bool
{
    match seeds(targets,V::sorted(inherited),Map::empty(),Map::empty()) {
        Err(e)=>io==after && out==Err(e),
        Ok((rows,owners))=>match from_history(base,prior,V::sorted(targets),rows,owners,Map::empty()){
            Err(e)=>io==after && out==Err(e),
            Ok((data,refs,hist))=>exists|items:Documents<V>,initial:Owners,history:Owners|
                V::documents(&items)==data && initial.deep_view()==refs && history.deep_view()==hist &&
                #[trigger] committing(plan,base,prior,modules,targets,graph,inherited,
                    &items,&initial,&history,io,after,out),
        },
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    committing(plan,base,prior,modules,targets,graph,&inherited,&rows,&owners,history,
        *old(io),*final(io),match out{Err(e)=>Err(e),Ok(data)=>Ok(selected(&data))}),
    out is Ok ==> *final(diagnostic)==*old(diagnostic),
))]
fn choose_for_graph<V: Plan, I: for<'a> Inspection<'a,V>>(
    plan: &V, base: &V, prior: &Documents<V>, modules: &Documents<V>,
    targets: &Documents<V>, graph: &Graph, inherited: Documents<V>,
    rows: Documents<V>, owners: Owners, history: &Owners, io: &mut I,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> InputResult<V, Selected<V>> {
    let mut owners = owners;
    let (cold, unusable) = choose_cold(
        base, graph, targets, modules, &rows, history, &mut owners, io,
    )?;
    finish_selection(plan, base, prior, modules, inherited, rows, owners, &unusable, graph, cold, diagnostic)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    chosen(plan,base,prior,modules,targets,graph,&inherited,*old(io),*final(io),
        match out{Err(e)=>Err(e),Ok(data)=>Ok(selected(&data))}),
    out is Ok ==> *final(diagnostic)==*old(diagnostic),
))]
fn choose_sources<V: Plan, I: for<'a> Inspection<'a,V>>(
    plan: &V, base: &V, prior: &Documents<V>, modules: &Documents<V>,
    targets: &Documents<V>, graph: &Graph, inherited: Documents<V>, io: &mut I,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> InputResult<V, Selected<V>> {
    let (mut rows, mut owners) = inherited_rows(targets, &inherited)?;
    let historical = restore_history(base, prior, targets, &mut rows, &mut owners)?;
    choose_for_graph(plan, base, prior, modules, targets, graph, inherited,
        rows, owners, &historical, io, diagnostic)
}

struct Selection<V> {
    graph: Graph,
    basis: Names,
    foundation: Names,
    chosen: Selected<V>,
}

#[cfg(verus_keep_ghost)]
verus! {
type SelectionView<V>=(Indexed,Output<V>);

spec fn selection_view<V: Plan>(s:&Selection<V>)->SelectionView<V>{
    ((s.graph.deep_view(),s.basis.deep_view(),s.foundation.deep_view()),selected(&s.chosen))
}

spec fn after_confirm<V:Plan,I:Confirmation<V>+for<'a> Inspection<'a,V>>(
    plan:&V,base:&V,modules:&Documents<V>,targets:&Documents<V>,graph:&Graph,
    inherited:&Documents<V>,io:I,after:I,out:InputResult<V,Output<V>>)->bool
{
    ||| (out matches Err(e) && catalog::<V,I>(base,io,after,Err(e)))
    ||| exists|middle:I,prior:Documents<V>| catalog(base,io,middle,Ok(prior)) &&
        #[trigger] chosen(plan,base,&prior,modules,targets,graph,inherited,middle,after,out)
}

spec fn archives<V:Plan,I:Confirmation<V>+for<'a> Inspection<'a,V>>(
    plan:&V,base:&V,modules:&Documents<V>,targets:&Documents<V>,graph:&Graph,
    io:I,after:I,out:InputResult<V,Output<V>>)->bool
{
    match plan.at("inherited"@).decoded_table(){
        Err(e)=>after==io && out==Err(e),
        Ok(inherited)=>after_confirm(plan,base,modules,targets,graph,&inherited,io,after,out),
    }
}

spec fn selection_result<V:Plan,I:Confirmation<V>+for<'a> Inspection<'a,V>>(
    plan:&V,base:&V,modules:&Documents<V>,io:I,after:I,out:InputResult<V,SelectionView<V>>)->bool
{
    match current(plan,base){
        Err(e)=>out==Err(e) && after==io,
        Ok(targets)=>{
            ||| (out matches Err(e) && after==io && inputs(&targets,modules,Err(e)))
            ||| exists|graph:Graph,basis:Set<Name>,foundation:Set<Name>,selection:InputResult<V,Output<V>>|
                #[trigger] inputs(&targets,modules,Ok((graph.deep_view(),basis,foundation))) &&
                #[trigger] archives(plan,base,modules,&targets,&graph,io,after,selection) &&
                out==match selection {
                    Err(e)=>Err(e),
                    Ok(data)=>Ok(((graph.deep_view(),basis,foundation),data)),
                }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    archives(plan,base,modules,targets,graph,*old(io),*final(io),
        match out{Err(e)=>Err(e),Ok(data)=>Ok(selected(&data))}),
    out is Ok ==> *final(diagnostic)==*old(diagnostic),
))]
fn select_archives<V: Plan, I: Confirmation<V> + for<'a> Inspection<'a,V>>(
    plan: &V, base: &V, modules: &Documents<V>, targets: &Documents<V>, graph: &Graph, io: &mut I,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> InputResult<V, Selected<V>> {
    let inherited = plan.get_field("inherited").decode_rows()?;
    let prior = prior_rows(base, io)?;
    choose_sources(plan, base, &prior, modules, targets, graph, inherited, io, diagnostic)
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    selection_result(plan,base,modules,*old(io),*final(io),
        match out{Err(e)=>Err(e),Ok(data)=>Ok(selection_view(&data))}),
    out is Ok ==> *final(diagnostic)==*old(diagnostic),
))]
fn select_with_diagnostic<V: Plan, I: Confirmation<V> + for<'a> Inspection<'a,V>>(
    plan: &V, base: &V, modules: &Documents<V>, io: &mut I,
    diagnostic: &mut Option<GraphDiagnostic>,
) -> InputResult<V, Selection<V>> {
    let targets = current_targets(plan, base)?;
    let (graph, basis, foundation) = dependencies(&targets, modules, diagnostic)?;
    let chosen = select_archives(plan, base, modules, &targets, &graph, io, diagnostic)?;
    Ok(Selection { graph, basis, foundation, chosen })
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::compiler_archive::runtime::inspect;
    use crate::module_promotion::runtime::{Catalogs, validate_base};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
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

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        plan: Value,
        base: Value,
        modules: Rows,
    }

    impl Plan for Value {
        // verus-boundary 55c4aa16a75ecc749d1ffe114109051c2a78441613d2cabf8ff39e9f5fb8accc Decode the native ordered serde_json table, propagating its original type error.
        fn decode_rows(&self) -> Result<Rows> {
            Ok(serde_json::from_value(self.clone())?)
        }

        // verus-boundary fcdce69a45a9f2f0a07859dc926d6068c0a16f61f2d992804a0603935741072a Call the existing publication index validator for compiler inputs and propagate its exact result.
        fn check_base(&self) -> Result<()> {
            validate_base(self, "compiler")
        }
    }

    impl Confirmation<Value> for Catalogs {
        // verus-boundary 8893cef8d3d6bb7676e4a4ce0fa69e7aaf4b9a932cb0ff9d995f77c81b86da26 Forward the decoded release rows to the production catalog reader with report mode disabled.
        fn confirm_prior(&mut self, shards: &Rows) -> Result<Rows> {
            self.confirm(shards, false)
        }
    }

    impl Input for Value {
        type Ops = Graph;

        // verus-boundary 88ee70c200c71998c557d650554362ac6641c585ac5b67fe8a2add524021755a Decode the JSON dependency array into the native sorted set, propagating serde type errors.
        fn decode_names(&self) -> Result<Names> {
            Ok(serde_json::from_value(self.clone())?)
        }

        // verus-boundary 7559c0b01c6d0ce094a437eb238f04edccc45aa2ee8ae16442525303a88e8122 Borrow an exact string key from the native module or target map.
        fn row<'a>(rows: &'a Rows, name: &String) -> Option<&'a Value> {
            rows.get(name)
        }

        // verus-boundary 6a8228b78dc2c165eb69d7133fa6a4dc0f26906272ffea1cc2142c66d6ee9bbe Iterate each target and its row in the native BTreeMap order used for first errors.
        fn entries(rows: &Rows) -> Entries<'_, Value> {
            rows.iter()
        }
    }

    impl ArchiveRows for Value {
        // verus-boundary 9b5092cbe714fb7842828f3fa7008cf20b98038909124b2714d0da80a3843e14 Create the native empty ordered record map.
        fn blank() -> Rows {
            Rows::new()
        }

        // verus-boundary acbecddfd3174eca236ed327402770b71187b00cb3950658bfd1fcb6b2fa674f Clone the string key and store the value in the native ordered record map.
        fn put(rows: &mut Rows, name: &String, value: Value) {
            rows.insert(name.clone(), value);
        }

        // verus-boundary 485c7f52d251f2ec1664077ab147e682e3b6c98e3aedbe3a2788aafad1b784f6 Wrap a serde_json field map as an object without serializing it again.
        fn wrap(table: Self::Assets) -> Value {
            Value::Object(table)
        }

        // verus-boundary 43590b10624ad896bba855d8f62e46174b5d3595ce61b77de98494099e179174 Initialize an empty ordered map of borrowed digests to archive requests.
        fn pending<'a>() -> Pending<'a, Value> {
            Pending::new()
        }

        // verus-boundary 1ad76dca3d1d7d7e390dbfd7e7784cd7de7782025899df72a17b357ebc191e23 Append the original request to the native BTreeMap entry for its borrowed digest.
        fn append<'a>(rows: &mut Pending<'a, Value>, sha: &'a str, part: Part<'a, Value>) {
            rows.entry(sha).or_default().push(part);
        }
    }

    impl OwnerRows for Value {
        // verus-boundary 70ac7297e074232b335b27b5369f4e0788a6417413d21e70f4156e0b9d07d2de Deserialize the native JSON string vector without removing duplicates or reordering members.
        fn member_names(&self) -> Result<Vec<String>> {
            Ok(serde_json::from_value(self.clone())?)
        }

        // verus-boundary 485ca7463c284197711dab78435daf407a4636c8a0b51ac35aaa869908dffa7b Convert an existing diagnostic into the native boxed error without changing its text.
        fn from_string(e: String) -> Self::Fault {
            e.into()
        }

        // verus-boundary ea138cde5447b84697595150bf6d06ebe6ecae97e36bb6ac9fa9209e787134a0 Look up the exact module key in the native archive ownership map.
        fn owner<'a>(owners: &'a Owners, key: &String) -> Option<&'a String> {
            owners.get(key)
        }
    }

    impl History for Value {
        // verus-boundary 33069e7536567d71d6a59990e89da20d9c6e729a6837b62e018afd9541e37d27 Expose the native JSON signed integer conversion without coercing floats, booleans or strings.
        fn signed(&self) -> Option<i64> {
            self.as_i64()
        }

        // verus-boundary b8b9ef36ef01af937018873cdf15bbe7dfc1789968db8e592b8946fe1834412f Compare the two serde_json values using their native equality semantics.
        fn same(&self, other: &Self) -> bool {
            self == other
        }

        // verus-boundary aff79a1c5bd57aebf1c65fd2b5ef8df1479e34314cb9f179612a01f5d3a4b38b Borrow an exact historical group by text from the confirmed release map.
        fn prior<'a>(rows: &'a Rows, name: &str) -> Option<&'a Value> {
            rows.get(name)
        }
    }

    impl ImportRows for Value {
        // verus-boundary 629745c76e9383e7759de913d8871e2f9fab143606b34a1937678f3194fd44aa Borrow the native sorted ownership map iterator without cloning the archive names.
        fn pairs(owners: &Owners) -> Pairs<'_> {
            owners.iter()
        }

        // verus-boundary 6b39beb4af03c02ad89d17c46d952b34fe52181498aa33a46bfd1047c53f527a Remove one named key from the native map of owners.
        fn forget(owners: &mut Owners, name: &String) {
            owners.remove(name);
        }
    }

    struct Scratch(PathBuf);
    impl Drop for Scratch {
        // verus-boundary d95ef87b26a3a2c072150e1a4f9996f7c3335e62fce947c0982d0e6598c2d654 Ask the OS to delete the private selection directory on scope exit, including the error path. Drop cannot return cleanup errors.
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    pub(super) struct Staging {
        _dir: Scratch,
        file: PathBuf,
    }

    impl<'a> Inspection<'a, Value> for Catalogs {
        type File = Staging;

        type Order = Groups<'a, Value>;
        // verus-boundary 3285672eaeabead6b92cff562bce2f3e39fc71d25a938d9d012f8963389b1b0b Use the standard ordered map iterator over digest keys without copying borrowed rows.
        fn ordered(queue: Pending<'a, Value>) -> Groups<'a, Value> {
            queue.into_iter()
        }
        // verus-boundary 0adadc077a40d3b247dc66924c9f016e706c0f85cc7cffb9259387bb226c4bdc Advance that native iterator once, moving the digest and requested rows in ascending digest order.
        fn next(it: &mut Groups<'a, Value>) -> Option<(&'a str, Vec<Part<'a, Value>>)> {
            it.next()
        }
        // verus-boundary 41662024aff76782c68651f2d4bd1e44c2e2eb85ee5e4f48cd955dac931786f1 Ask the OS to create the private 0700 staging directory and bind its archive path to the existing drop guard.
        fn open(&mut self) -> Result<Staging> {
            let path = env::temp_dir().join(format!("compiler-selection-{}", std::process::id()));
            fs::DirBuilder::new().mode(0o700).create(&path)?;
            let dir = Scratch(path);
            Ok(Staging {
                file: dir.0.join("archive"),
                _dir: dir,
            })
        }
        // verus-boundary 39531281f85e0a0c68993f61047c798ab5629e558a752b6d34e905da68e89061 Forward the first release row and the private destination path to the native compiler archive fetcher.
        fn fetch(&mut self, row: &Value, staging: &Staging) -> Result<()> {
            self.fetch_compiler(row, &staging.file)
        }
        // verus-boundary 0c82d402420cf267fc3394577ae5295e7c5e3dcc3263ec13dcdbb9c0c2b6cacb Encode the selected modules, original members, path and digest for the existing archive inspector and forward its response.
        fn inspect(
            &mut self,
            staging: &Staging,
            sha: &str,
            members: &Value,
            selected: <Value as ReleaseRow>::Assets,
        ) -> Result<Value> {
            inspect(json!({"archive":staging.file,"sha256":sha,"members":members,"modules":selected}))
        }
        // verus-boundary 4baf59bb149e96245b8849974c99a8dacd8f3e2fb303eab71ca2a945c7ed5d52 Remove the archive from the private staging directory and propagate the native file error.
        fn remove(&mut self, staging: &Staging) -> Result<()> {
            Ok(fs::remove_file(&staging.file)?)
        }
    }

    // verus-boundary 9a3376a0a8ac7e728f4f1906bb66e7904f21e33c556e78227cd36221f77842a0 Decode module rows with serde_json before forwarding the typed request to the selection encoder.
    pub(crate) fn selection(plan: Value, base: Value, modules: &Value) -> Result<Value> {
        encode_selection(Request {
            plan,
            base,
            modules: serde_json::from_value(modules.clone())?,
        })
    }

    // verus-boundary 7f9b2e913818974c9d3240e9e1eab35da014fea845a3f0b14e9d48b4b5f2b020 Forward the verified selection and optional node evidence, serializing success to the original JSON shape.
    fn encode_selection(req: Request) -> Result<Value> {
        let Request {
            mut plan,
            base,
            modules,
        } = req;
        let mut diagnostic = None;
        let result = super::select_with_diagnostic(
            &plan, &base, &modules, &mut Catalogs::default(), &mut diagnostic,
        );
        let Selection { graph, basis, foundation, chosen } =
            crate::graph_summary::runtime::attach(result, diagnostic)?;
        let Selected { inherited, rows, owners, cold } = chosen;
        plan["inherited"] = json!(inherited);
        Ok(
            json!({"plan":plan,"seeds":{"owners":owners,"rows":rows},"cold":cold,
            "graph":graph,"basis":basis,"foundation":foundation}),
        )
    }

    // verus-boundary 93c8c8812713474d6d9978a76acce3be653824d978ab0add5303cfea6d2d2049 Connect the original native request and streams to selection; append graph evidence only while reporting its error.
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { encode_selection(serde_json::from_slice(&fs::read(path)?)?) };
        ExitCode::from(crate::compiler_workers::finish(
            request(),
            |value| println!("{value}"),
            |err| {
                eprintln!("compiler selection: {err}");
                crate::graph_summary::runtime::record_failure(err.as_ref());
            },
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

    #[test]
    fn invalidation_matches_reachability_for_every_four_node_dag_and_seed_set() {
        // Consumer names are deliberately out of dependency order.
        let nodes = ["X", "A", "Z", "B"].map(String::from);
        for edges in 0u8..64 {
            let mut graph = Graph::new();
            let mut bit = 1;
            for (i, name) in nodes.iter().enumerate() {
                let mut deps = Names::new();
                for dep in &nodes[..i] {
                    if edges & bit != 0 {
                        deps.insert(dep.clone());
                    }
                    bit <<= 1;
                }
                graph.insert(name.clone(), deps);
            }
            for seeds in 0u8..16 {
                let mut cold = Names::from(["unrelated".to_owned()]);
                for (i, name) in nodes.iter().enumerate() {
                    if seeds & (1 << i) != 0 {
                        cold.insert(name.clone());
                    }
                }
                // Compute the least closed set without using the production schedule.
                let mut expected = cold.clone();
                loop {
                    let old = expected.clone();
                    for (name, deps) in &graph {
                        if deps.iter().any(|d| old.contains(d)) {
                            expected.insert(name.clone());
                        }
                    }
                    if old == expected {
                        break;
                    }
                }
                assert_eq!(invalidate::<Graph>(&graph, &mut cold, &mut None), Ok(()));
                assert_eq!(cold, expected, "edges={edges}, seeds={seeds}");
            }
        }
    }

    #[test]
    fn invalidation_keeps_cycle_diagnostic_and_selection_checks_unknown_imports_first() -> Result<()> {
        for input in [
            json!({"A":["A"]}),
            json!({"A":[],"B":["A"],"C":["D"],"D":["C"]}),
            json!({"A":["missing"]}),
        ] {
            let graph: Graph = serde_json::from_value(input)?;
            let mut cold = Names::from(["A".to_owned()]);
            assert_eq!(
                invalidate::<Graph>(&graph, &mut cold, &mut None),
                Err("cyclic compiler imports")
            );
            assert_eq!(cold, Names::from(["A".to_owned()]));
        }
        let modules = json!({"A":{},"B":{}});
        let rows: Rows = serde_json::from_value(modules.clone())?;
        let mut plan = json!({"kind":"compiler","targets":{"A":{"deps":["A"]},"B":{"deps":["missing"]}},"inherited":{}});
        let checked = |plan: &Value, diagnostic: &mut Option<GraphDiagnostic>| {
            select_with_diagnostic(plan, &Value::Null, &rows, &mut Catalogs::default(), diagnostic)
        };
        let mut diagnostic = None;
        assert_eq!(
            selection(plan.clone(), Value::Null, &modules).unwrap_err().to_string(),
            "unknown compiler dependency"
        );
        assert_eq!(
            checked(&plan, &mut diagnostic).err().unwrap().to_string(),
            "unknown compiler dependency"
        );
        assert_eq!(diagnostic, Some(GraphDiagnostic::MissingEdge {
            importer: "B".into(), dependency: "missing".into(),
        }));
        plan["targets"]["B"]["deps"] = json!([]);
        diagnostic = None;
        assert_eq!(
            selection(plan.clone(), Value::Null, &modules).unwrap_err().to_string(),
            "cyclic compiler imports"
        );
        assert_eq!(
            checked(&plan, &mut diagnostic).err().unwrap().to_string(),
            "cyclic compiler imports"
        );
        assert_eq!(diagnostic, Some(GraphDiagnostic::Cycle { path: ["A", "A"].map(String::from).to_vec() }));
        plan["inherited"] = json!([]);
        diagnostic = None;
        assert!(checked(&plan, &mut diagnostic).err().unwrap().is::<serde_json::Error>());
        assert_eq!(diagnostic, None);
        Ok(())
    }

    #[test]
    fn dependency_basis_uses_whole_package_names_only_when_facades_exist() -> Result<()> {
        let targets: Rows = serde_json::from_value(json!({
            "OmegaInit":{"deps":["Nested","Nested"]},
            "OmegaMathlib.Linear":{"deps":[]},
            "OmegaInitX":{"deps":[]},
            "x.OmegaMathlib":{"deps":[]},
            "Nested":{"deps":["Leaf"]},
            "Leaf":{"deps":[]},
            "Facade":{"deps":["Leaf"]}
        }))?;
        let mut modules: Rows = targets.keys().map(|n| (n.clone(), json!({}))).collect();
        let mut expected: Graph = serde_json::from_value(json!({
            "OmegaInit":["Nested"],"OmegaMathlib.Linear":[],"OmegaInitX":[],"x.OmegaMathlib":[],
            "Nested":["Leaf"],"Leaf":[],"Facade":["Leaf"]
        }))?;
        for wrong in [
            json!(null),
            json!(["x"]),
            json!(["x", "y", "z"]),
            json!("xy"),
        ] {
            modules.get_mut("Facade").unwrap()["extra_builds"] = wrong;
            assert_eq!(
                dependencies(&targets, &modules, &mut None)?,
                (expected.clone(), Names::new(), Names::new())
            );
        }
        for n in ["Nested", "Facade"] {
            modules.get_mut(n).unwrap()["extra_builds"] = json!([null, false]);
        }
        expected
            .get_mut("Facade")
            .unwrap()
            .extend(["OmegaInit", "OmegaMathlib.Linear"].map(String::from));
        let basis = Names::from(["OmegaInit", "OmegaMathlib.Linear"].map(String::from));
        let all = Names::from(["OmegaInit", "OmegaMathlib.Linear", "Nested", "Leaf"].map(String::from));
        assert_eq!(dependencies(&targets, &modules, &mut None)?, (expected, basis, all));
        Ok(())
    }

    #[test]
    fn dependency_scan_preserves_first_error_and_only_true_adds_backend_plan() -> Result<()> {
        let mut targets: Rows = serde_json::from_value(json!({"A":{"deps":false},"Z":{"deps":null}}))?;
        let mut modules = Rows::new();
        let mut diagnostic = None;
        assert!(
            dependencies(&targets, &modules, &mut diagnostic)
                .unwrap_err()
                .is::<serde_json::Error>()
        );
        assert_eq!(diagnostic, None);
        targets.insert("A".into(), json!({"deps":["missing"]}));
        assert_eq!(
            dependencies(&targets, &modules, &mut diagnostic).unwrap_err().to_string(),
            "missing compiler module"
        );
        assert_eq!(diagnostic, None);
        modules.insert("A".into(), json!({}));
        assert_eq!(
            dependencies(&targets, &modules, &mut diagnostic).unwrap_err().to_string(),
            "unknown compiler dependency"
        );
        assert_eq!(diagnostic, Some(GraphDiagnostic::MissingEdge {
            importer: "A".into(), dependency: "missing".into(),
        }));
        targets.remove("Z");
        targets.insert("A".into(), json!({"deps":[]}));
        for flag in [json!(false), json!(null), json!("true"), json!(1)] {
            modules.insert("A".into(), json!({"conditional_backends":flag}));
            assert!(dependencies(&targets, &modules, &mut None)?.0["A"].is_empty());
        }
        modules.insert("A".into(), json!({"conditional_backends":true}));
        diagnostic = None;
        assert_eq!(
            dependencies(&targets, &modules, &mut diagnostic).unwrap_err().to_string(),
            "unknown compiler dependency"
        );
        assert_eq!(diagnostic, Some(GraphDiagnostic::MissingEdge {
            importer: "A".into(), dependency: "OmegaBuild.Plan".into(),
        }));
        targets.insert("OmegaBuild.Plan".into(), json!({"deps":[]}));
        modules.insert("OmegaBuild.Plan".into(), json!({}));
        assert_eq!(
            dependencies(&targets, &modules, &mut None)?.0["A"],
            Names::from(["OmegaBuild.Plan".to_owned()])
        );
        Ok(())
    }

    #[test]
    fn dependency_foundation_closes_cycles_and_rejects_missing_graph_rows() {
        let mut graph: Graph =
            serde_json::from_value(json!({"A":["B","C"],"B":["C"],"C":["A"],"D":[]})).unwrap();
        let basis = Names::from(["A".to_owned()]);
        let all = Names::from(["A", "B", "C"].map(String::from));
        assert_eq!(foundation::<Graph>(&graph, &basis), Ok(all.clone()));
        assert_eq!(
            link::<Graph>(graph.clone(), Names::from(["E".to_owned()]), &basis, &all),
            Err("missing facade")
        );
        graph.remove("C");
        assert_eq!(
            foundation::<Graph>(&graph, &basis),
            Err("unknown compiler dependency")
        );
    }

    #[test]
    fn selection_checks_version_digest_and_members_before_inspecting() -> Result<()> {
        let modules = Rows::new();
        assert!(matches!(
            source(
                &json!({"version":"actions-cache","members":false}),
                &modules
            )?,
            Source::Skip
        ));
        for invalid in [
            json!({}),
            json!({"version":"Actions-cache","sha256":7,"members":false}),
        ] {
            assert_eq!(
                source(&invalid, &modules).err().unwrap().to_string(),
                "missing sha256"
            );
        }
        for members in [json!(null), json!("A"), json!(["A", false])] {
            let row = json!({"sha256":"a","members":members,"compiler_evidence":{"archive":"a","modules":{}}});
            assert!(
                source(&row, &modules)
                    .err()
                    .unwrap()
                    .is::<serde_json::Error>()
            );
        }
        let empty = json!({"sha256":"a","members":["unrelated"],"compiler_evidence":{"archive":"a","modules":[]}});
        assert!(matches!(source(&empty,&modules)?,Source::Inspect("a",keys) if keys.is_empty()));
        Ok(())
    }

    #[test]
    fn selection_accepts_explicit_null_and_keeps_the_entire_cached_table() -> Result<()> {
        let modules = serde_json::from_value(json!({"A":{},"B":{},"other":{}}))?;
        let evidence = json!({"A":null,"B":{"parts":["0000000000000001"],"imports":[],"native":false},"unused":42});
        let row = json!({"sha256":"a","members":["B","A","B","removed"],"compiler_evidence":{"archive":"a","modules":evidence}});
        let Source::Cached(table) = source(&row, &modules)? else {
            panic!("matching archive evidence should be reused");
        };
        assert_eq!(table, &evidence);
        Ok(())
    }

    #[test]
    fn selection_reopens_stale_missing_or_malformed_archive_evidence() -> Result<()> {
        let modules = serde_json::from_value(json!({"A":{},"B":{}}))?;
        let keep = Names::from(["A", "B"].map(String::from));
        for bad in [
            json!(null),
            json!({"archive":"x","modules":{"A":null,"B":null}}),
            json!({"archive":"a","modules":{"A":null}}),
            json!({"archive":"a","modules":{"A":false,"B":null}}),
            json!({"archive":"a","modules":{"A":null,"B":{"parts":[],"imports":[],"native":false}}}),
            json!({"archive":"a","modules":{"A":null,"B":{"parts":["ABCDEF1234567890"],"imports":[],"native":false}}}),
        ] {
            let row = json!({"sha256":"a","members":["B","A","B","removed"],"compiler_evidence":bad});
            assert!(
                matches!(source(&row,&modules)?,Source::Inspect("a",names) if names==keep),
                "{row}"
            );
        }
        Ok(())
    }

    #[test]
    fn inspection_unions_project_modules_and_splits_evidence_per_archive_key() -> Result<()> {
        let modules = serde_json::from_value(json!({"A":{"kind":1},"B":2,"β":false,"D":null}))?;
        let first = "first".to_owned();
        let second = "second".to_owned();
        let a = json!({"members":["A","B"]});
        let b = json!({"members":["B","β","absent"]});
        let parts = vec![
            (&first, &a, Names::from(["A", "B"].map(String::from))),
            (
                &second,
                &b,
                Names::from(["B", "β", "absent"].map(String::from)),
            ),
        ];
        assert_eq!(
            Value::Object(selected_modules(&modules, &parts)),
            json!({"A":{"kind":1},"B":2,"β":false})
        );
        let evidence = json!({"A":null,"B":1,"β":true,"unused":false});
        assert_eq!(
            Value::Object(subset(&evidence, &parts[0].2)?),
            json!({"A":null,"B":1})
        );
        let keep = Names::from(["B", "β"].map(String::from));
        assert_eq!(
            Value::Object(subset(&evidence, &keep)?),
            json!({"B":1,"β":true})
        );
        Ok(())
    }

    #[test]
    fn inspection_requires_each_requested_entry_even_after_an_explicit_null() -> Result<()> {
        let names = Names::from(["A", "B", "Z"].map(String::from));
        for incomplete in [json!(null), json!(["A", "B", "Z"]), json!({"A":null,"B":1})] {
            assert_eq!(
                subset(&incomplete, &names).unwrap_err().to_string(),
                "incomplete compiler evidence"
            );
        }
        assert!(subset(&Value::Null, &Names::new())?.is_empty());
        let modules = Rows::new();
        assert!(selected_modules(&modules, &[]).is_empty());
        Ok(())
    }

    #[cfg(test)]
    #[derive(Default)]
    struct FakeCatalogs {
        fail: Option<&'static str>,
        log: Vec<String>,
        requests: Vec<Value>,
    }

    #[cfg(test)]
    impl FakeCatalogs {
        fn event(&mut self, name: &'static str) -> Result<()> {
            self.log.push(name.to_string());
            if self.fail == Some(name) {
                return Err(name.into());
            }
            Ok(())
        }
    }

    #[cfg(test)]
    impl<'a> Inspection<'a, Value> for FakeCatalogs {
        type File = ();
        type Order = Groups<'a, Value>;
        fn ordered(queue: Pending<'a, Value>) -> Self::Order {
            <Catalogs as Inspection<'a, Value>>::ordered(queue)
        }
        fn next(it: &mut Self::Order) -> Option<(&'a str, Vec<Part<'a, Value>>)> {
            <Catalogs as Inspection<'a, Value>>::next(it)
        }
        fn open(&mut self) -> Result<()> {
            self.event("open")
        }
        fn fetch(&mut self, row: &Value, _: &()) -> Result<()> {
            self.event("fetch")?;
            self.log.push(row["asset"].as_str().unwrap().to_owned());
            Ok(())
        }
        fn inspect(
            &mut self,
            _: &(),
            sha: &str,
            members: &Value,
            selected: <Value as ReleaseRow>::Assets,
        ) -> Result<Value> {
            self.event("inspect")?;
            self.requests.push(json!([sha, members, selected]));
            if self.fail == Some("incomplete") {
                return Ok(json!({"modules":{"A":null}}));
            }
            Ok(json!({"modules":{"A":null,"B":sha,"C":3,"unused":true}}))
        }
        fn remove(&mut self, _: &()) -> Result<()> {
            self.event("remove")
        }
    }

    #[test]
    fn inspection_fetches_once_per_digest_in_order_and_retains_full_cached_rows() -> Result<()> {
        let rows = serde_json::from_value(json!({
            "z":{"sha256":"a","asset":"second-a","members":["A","B","removed"]},
            "a":{"sha256":"z","asset":"first-z","members":["C"]},
            "b":{"sha256":"a","asset":"first-a","members":["B","removed"]},
            "skip":{"version":"actions-cache"},
            "kept":{"sha256":"a","members":["B"],"compiler_evidence":{"archive":"a","modules":{"B":null,"extra":42}}}
        }))?;
        let modules = serde_json::from_value(json!({"A":1,"B":2,"C":3,"D":4}))?;
        let mut io = FakeCatalogs::default();
        let records = inspect_rows(&rows, &modules, &mut io)?;
        assert_eq!(
            io.log,
            [
                "open", "fetch", "first-a", "inspect", "remove", "fetch", "first-z", "inspect",
                "remove"
            ]
        );
        assert_eq!(
            io.requests,
            [
                json!(["a",["B","removed"],{"A":1,"B":2}]),
                json!(["z",["C"],{"C":3}]),
            ]
        );
        assert_eq!(
            json!(records),
            json!({"a":{"C":3},"b":{"B":"a"},"z":{"A":null,"B":"a"},"kept":{"B":null,"extra":42}})
        );
        Ok(())
    }

    #[test]
    fn inspection_avoids_scratch_for_cached_rows_or_any_input_error() -> Result<()> {
        let modules = serde_json::from_value(json!({"A":1}))?;
        let mut rows: Rows = serde_json::from_value(json!({"x":{"version":"actions-cache"},
            "y":{"sha256":"a","members":["A"],"compiler_evidence":{"archive":"a","modules":{"A":null}}}}))?;
        let mut io = FakeCatalogs {
            fail: Some("open"),
            ..Default::default()
        };
        assert!(inspect_rows(&Rows::new(), &modules, &mut io)?.is_empty());
        assert_eq!(
            json!(inspect_rows(&rows, &modules, &mut io)?),
            json!({"y":{"A":null}})
        );
        rows.insert("a".into(), json!({"sha256":"b","members":["A"]}));
        rows.insert("b".into(), json!({}));
        rows.insert("c".into(), json!({"sha256":"a","members":5}));
        assert_eq!(
            inspect_rows(&rows, &modules, &mut io)
                .unwrap_err()
                .to_string(),
            "missing sha256"
        );
        assert!(io.log.is_empty());
        Ok(())
    }

    #[test]
    fn inspection_stops_on_the_first_io_or_missing_member_failure() -> Result<()> {
        let rows = serde_json::from_value(json!({
            "a":{"sha256":"1","asset":"first","members":["A","B"]},
            "b":{"sha256":"2","asset":"later","members":["C"]},
        }))?;
        let modules = serde_json::from_value(json!({"A":1,"B":2,"C":3}))?;
        let calls = ["open", "fetch", "first", "inspect", "remove"];
        for (failure, count, want) in [
            ("open", 1, "open"),
            ("fetch", 2, "fetch"),
            ("inspect", 4, "inspect"),
            ("remove", 5, "remove"),
            ("incomplete", 5, "incomplete compiler evidence"),
        ] {
            let mut io = FakeCatalogs {
                fail: Some(failure),
                ..Default::default()
            };
            assert_eq!(
                inspect_rows(&rows, &modules, &mut io)
                    .unwrap_err()
                    .to_string(),
                want
            );
            assert_eq!(io.log, calls[..count]);
        }
        Ok(())
    }

    #[test]
    fn inherited_shards_check_address_then_members_before_claiming_any_target() -> Result<()> {
        let targets = Rows::new();
        for (entry, want) in [
            (json!({"members":false}), "missing version"),
            (json!({"version":"v","members":[]}), "missing asset"),
            (
                json!({"version":"v","asset":"x","members":[]}),
                "empty inherited shard",
            ),
            (
                json!({"version":"v","asset":"x","members":["absent"]}),
                "inconsistent inherited ownership",
            ),
        ] {
            let rows = Rows::from([("group".to_owned(), entry)]);
            assert_eq!(
                inherited_rows(&targets, &rows).unwrap_err().to_string(),
                want
            );
        }
        let bad = serde_json::from_value(
            json!({"a":{"version":"v","asset":"a","members":["unassigned",1]},"b":{}}),
        )?;
        assert!(
            inherited_rows(&targets, &bad)
                .unwrap_err()
                .is::<serde_json::Error>()
        );
        Ok(())
    }

    #[test]
    fn inherited_ownership_rejects_duplicate_members_and_wrong_groups() -> Result<()> {
        let targets: Rows =
            serde_json::from_value(json!({"a":{"shard":"x"},"b":{"shard":"y"},"c":{"shard":false}}))?;
        for members in [
            json!(["a", "a"]),
            json!(["a", "b"]),
            json!(["c"]),
            json!(["a", "d"]),
        ] {
            let inherited =
                serde_json::from_value(json!({"x":{"version":"v","asset":"a","members":members}}))?;
            assert_eq!(
                inherited_rows(&targets, &inherited)
                    .unwrap_err()
                    .to_string(),
                "inconsistent inherited ownership"
            );
        }
        let entries = serde_json::from_value(
            json!({"x":{"version":"v","asset":"a","members":["a"]},"y":{"version":"v","asset":"a","members":["b"]}}),
        )?;
        let (rows, owners) = inherited_rows(&targets, &entries)?;
        assert_eq!(json!(rows), json!({"v/a":entries["y"]}));
        assert_eq!(json!(owners), json!({"a":"v/a","b":"v/a"}));
        Ok(())
    }

    #[test]
    fn inherited_shard_survives_only_when_all_members_still_use_this_archive() {
        let key = "v/archive".to_owned();
        let names = ["B", "A"].map(String::from);
        let mut owners = Owners::from([(names[0].clone(), key.clone())]);
        let mut cold = Names::new();
        assert!(!keep_shard::<Value>(&key, &names, &cold, &owners));
        owners.insert(names[1].clone(), "other".into());
        assert!(!keep_shard::<Value>(&key, &names, &cold, &owners));
        owners.insert(names[1].clone(), key.clone());
        assert!(keep_shard::<Value>(&key, &names, &cold, &owners));
        cold.insert(names[1].clone());
        assert!(!keep_shard::<Value>(&key, &names, &cold, &owners));
    }

    #[test]
    fn history_compares_present_compiler_input_even_when_explicitly_null() {
        let current = json!({"key":"v"});
        for (old, want) in [
            (json!({"key":"v"}), true),
            (json!({"compiler_input":"v","key":"stale"}), true),
            (json!({"compiler_input":"stale","key":"v"}), false),
            (json!({"compiler_input":null,"key":"v"}), false),
            (json!({}), false),
        ] {
            assert_eq!(same_input(&old, &current), want);
        }
        assert!(same_input(&json!({"compiler_input":null}), &json!({})));
        assert!(same_input(
            &json!({"key":{"a":[1]}}),
            &json!({"key":{"a":[1]}})
        ));
    }

    #[test]
    fn history_never_overrides_an_inherited_owner_and_marks_changed_or_unknown_units() -> Result<()> {
        let base = json!({"targets":{
            "A":{"shard":"x","key":"a"},
            "B":{"shard":"y","compiler_input":"b"},
            "C":{"shard":"bad","key":"stale"},
            "D":{"shard":"gone","key":"d"},
            "E":{"key":"e"}
        }});
        let prior: Rows = serde_json::from_value(
            json!({"x":{"version":"old","asset":"x"},"y":{"version":"old","asset":"y"},"bad":{}}),
        )?;
        let targets: Rows = serde_json::from_value(
            json!({"A":{"key":"a"},"B":{"key":"b"},"C":{"key":"c"},"D":{"key":"d"},"E":{"key":"e"}}),
        )?;
        let mut rows = Rows::from([("new/x".into(), json!({"tag":1}))]);
        let mut owners = Owners::from([("A".into(), "new/x".into())]);
        let old = restore_history(&base, &prior, &targets, &mut rows, &mut owners)?;
        assert_eq!(json!(old), json!({"A":"old/x","B":"old/y"}));
        assert_eq!(json!(owners), json!({"A":"new/x","B":"old/y"}));
        assert_eq!(json!(rows), json!({"new/x":{"tag":1},"old/y":prior["y"]}));
        let mut cold = Names::from(["outside".to_owned()]);
        mark_changed(&targets, &owners, &old, &mut cold);
        assert_eq!(
            cold,
            Names::from(["A", "C", "D", "E", "outside"].map(String::from))
        );
        Ok(())
    }

    #[test]
    fn verified_import_flag_accepts_only_integer_one_or_true_and_keeps_address_errors() -> Result<()> {
        for flag in [
            json!(null),
            json!(false),
            json!(0),
            json!("1"),
            json!(1.0),
            json!(-1),
            json!(2),
            json!({}),
        ] {
            assert!(!imports_verified(
                &json!({"compiler_imports_verified":flag})
            ));
        }
        for flag in [json!(1), json!(true)] {
            assert!(imports_verified(&json!({"compiler_imports_verified":flag})));
        }
        let base = json!({"targets":{"a":{"shard":"g"},"b":{"shard":"h"}}});
        let prior: Rows = serde_json::from_value(json!({"g":{"version":"wrong"},"h":{}}))?;
        let targets: Rows = serde_json::from_value(json!({"a":{},"b":{}}))?;
        let mut owners = Owners::from([("a".into(), "current/a".into())]);
        assert_eq!(
            restore_history(&base, &prior, &targets, &mut Rows::new(), &mut owners)
                .unwrap_err()
                .to_string(),
            "missing asset"
        );
        Ok(())
    }

    #[test]
    fn compiler_evidence_excludes_only_null_members_and_the_same_unusable_digest() -> Result<()> {
        let mut owners: Owners =
            serde_json::from_value(json!({"A":"one","B":"one","C":"two","D":"other"}))?;
        let rows: Rows =
            serde_json::from_value(json!({"one":{"sha256":"old"},"two":{"sha256":"prior"}}))?;
        let inspected: Rows = serde_json::from_value(json!({"one":{"A":null,"B":false},"two":{}}))?;
        let (data, bad) = collect_evidence(&owners, &rows, &inspected)?;
        assert_eq!(json!(data), json!({"A":null,"B":false,"C":null}));
        assert_eq!(json!(bad), json!({"A":"old","C":"prior"}));
        remove_unusable::<Value>(&mut owners, &bad);
        assert_eq!(json!(owners), json!({"B":"one","D":"other"}));
        assert!(unusable_archive::<Value>(&bad, &"A".to_owned(), "old"));
        assert!(!unusable_archive::<Value>(&bad, &"A".to_owned(), "prior"));
        assert!(!unusable_archive::<Value>(&bad, &"B".to_owned(), "old"));
        Ok(())
    }

    #[test]
    fn compiler_evidence_requires_digest_only_for_a_rejected_record() -> Result<()> {
        let owners: Owners = serde_json::from_value(json!({"A":"r"}))?;
        let rows: Rows = serde_json::from_value(json!({"r":{"sha256":7}}))?;
        let inspected: Rows = serde_json::from_value(json!({"r":{"A":null}}))?;
        assert_eq!(
            collect_evidence(&owners, &rows, &inspected)
                .unwrap_err()
                .to_string(),
            "missing sha256"
        );
        let cached: Rows = serde_json::from_value(json!({"r":{"A":true}}))?;
        assert!(collect_evidence(&owners, &rows, &cached)?.1.is_empty());
        assert!(collect_evidence(&owners, &rows, &Rows::new())?.0.is_empty());
        Ok(())
    }

    #[test]
    fn compiler_evidence_rebuilds_mismatched_unknown_and_native_records() -> Result<()> {
        let graph: Graph = serde_json::from_value(json!({"A":[],"B":["A"],"C":[],"D":[],"E":[]}))?;
        let records: Rows = serde_json::from_value(json!({
            "A":{"parts":["0000000000000001"],"imports":[],"native":false},
            "B":{"parts":["0000000000000001"],"imports":[["A","legacy","0000000000000000","0000000000000000"]],"native":false},
            "C":null,
            "D":{"parts":["0000000000000001"],"imports":[],"native":true}
        }))?;
        assert_eq!(
            classify_graph(&graph, records.clone()),
            json!({"mismatch":["B"],"unknown":["C","D","E"]})
        );
        assert_eq!(
            cold_records(&graph, records)?,
            Names::from(["B", "C", "D", "E"].map(String::from))
        );
        Ok(())
    }

    #[test]
    fn fallback_preserves_existing_owners_and_reuses_only_a_different_digest() -> Result<()> {
        let plan = json!({"mathlib":{"rev":"m"}});
        let base = json!({"mathlib":{"rev":"m"},"targets":{"A":{"shard":"absent_sha"},"B":{"shard":"other"},"C":{"shard":"same"}}});
        let prior: Rows = serde_json::from_value(
            json!({"absent_sha":{},"other":{"sha256":"new","asset":"tar","version":"v"},"same":{"sha256":"bad"}}),
        )?;
        let modules: Rows = serde_json::from_value(json!({"B":{},"C":{}}))?;
        let bad: Owners = serde_json::from_value(json!({"B":"bad","C":"bad"}))?;
        let names = Names::from(["A", "B", "C", "D"].map(String::from));
        let mut owners: Owners = serde_json::from_value(json!({"A":"inherited"}))?;
        let mut rows = Rows::from([("inherited".to_string(), json!("old"))]);
        seed_cold(
            &plan,
            &base,
            &prior,
            &modules,
            &bad,
            &names,
            &mut rows,
            &mut owners,
        )?;
        assert_eq!(json!(owners), json!({"A":"inherited","B":"v/tar"}));
        assert_eq!(
            json!(rows),
            json!({"inherited":"old","v/tar":prior["other"]})
        );
        Ok(())
    }

    #[test]
    fn fallback_rejects_backend_and_plugin_inputs_before_checking_address() -> Result<()> {
        let name = "A".to_string();
        for m in [
            json!({"extra_builds":[null]}),
            json!({"shared_builds":["A"]}),
            json!({"plugin_input":true}),
        ] {
            let modules = Rows::from([(name.clone(), m)]);
            assert_eq!(
                fallback_key(&Owners::new(), &name, &json!({"sha256":"ok"}), &modules)?,
                None
            );
            assert_eq!(
                fallback_key(&Owners::new(), &name, &json!({}), &modules)
                    .unwrap_err()
                    .to_string(),
                "missing sha256"
            );
        }
        let modules = Rows::from([(
            name.clone(),
            json!({"extra_builds":[],"shared_builds":true,"plugin_input":1}),
        )]);
        let prior = json!({"sha256":"ok","version":"v","asset":"x"});
        assert_eq!(
            fallback_key(&Owners::new(), &name, &prior, &modules)?.as_deref(),
            Some("v/x")
        );
        Ok(())
    }

    #[test]
    fn fallback_compares_mathlib_and_reports_the_first_eligible_error() -> Result<()> {
        let base = json!({"targets":{"A":{"shard":"a"},"B":{"shard":"b"}}});
        let prior: Rows = serde_json::from_value(json!({"a":{"sha256":"ok","version":"v"},"b":{}}))?;
        let modules: Rows = serde_json::from_value(json!({"A":{},"B":{}}))?;
        let names = Names::from(["B", "A"].map(String::from));
        let mut owners = Owners::new();
        let mut rows = Rows::new();
        let mut run = |plan: &Value, b: &Value| {
            seed_cold(
                plan,
                b,
                &prior,
                &modules,
                &Owners::new(),
                &names,
                &mut rows,
                &mut owners,
            )
        };
        run(&json!({"mathlib":"new"}), &base)?;
        run(&json!({}), &Value::Null)?;
        assert_eq!(
            run(&json!({"mathlib":null}), &base)
                .unwrap_err()
                .to_string(),
            "missing asset"
        );
        assert!(owners.is_empty() && rows.is_empty());
        Ok(())
    }

    #[test]
    fn retained_shards_keep_whole_rows_and_remove_partial_or_reassigned_groups() -> Result<()> {
        let shards: Rows = serde_json::from_value(json!({
            "cold":{"version":"v","asset":"one","members":["A","B"]},
            "mixed":{"version":"v","asset":"two","members":["C","D"]},
            "kept":{"version":"v","asset":"three","members":["E","F"],"metadata":{"n":9}},
            "missing":{"version":"v","asset":"four","members":["G"]}
        }))?;
        let owners: Owners = serde_json::from_value(
            json!({"A":"v/one","B":"v/one","C":"v/two","D":"new/two","E":"v/three","F":"v/three"}),
        )?;
        let expected = Rows::from([("kept".to_owned(), shards["kept"].clone())]);
        let cold = Names::from(["B".to_owned()]);
        assert_eq!(retain_shards(shards, &cold, &owners)?, expected);
        Ok(())
    }

    #[test]
    fn retained_shards_check_address_then_members_even_without_owners() -> Result<()> {
        let mut shards: Rows =
            serde_json::from_value(json!({"b":{},"a":{"version":"v","members":false}}))?;
        let check = |rows: Rows| {
            retain_shards(rows, &Names::new(), &Owners::new())
                .unwrap_err()
                .to_string()
        };
        assert_eq!(check(shards.clone()), "missing asset");
        shards.get_mut("a").unwrap()["asset"] = json!("x");
        let message = serde_json::from_value::<Vec<String>>(json!(false))
            .unwrap_err()
            .to_string();
        assert_eq!(check(shards), message);
        Ok(())
    }

    #[test]
    fn cold_choice_verified_history_skips_archive_reads_only_for_matching_owners() -> Result<()> {
        let graph: Graph = serde_json::from_value(json!({"A":[],"B":[],"C":[]}))?;
        let targets: Rows = serde_json::from_value(json!({"A":{},"B":{},"C":{}}))?;
        let history: Owners = serde_json::from_value(json!({"A":"x","B":"z","C":"x"}))?;
        let mut owners: Owners = serde_json::from_value(json!({"A":"x","B":"y"}))?;
        let rows = Rows::from([("x".to_string(), json!({}))]);
        let mut io = FakeCatalogs::default();
        let (cold, bad) = choose_cold(
            &json!({"compiler_imports_verified":true}),
            &graph,
            &targets,
            &targets,
            &rows,
            &history,
            &mut owners,
            &mut io,
        )?;
        assert_eq!(cold, Names::from(["B", "C"].map(String::from)));
        assert!(bad.is_empty() && io.log.is_empty());
        assert_eq!(json!(owners), json!({"A":"x","B":"y"}));
        Ok(())
    }

    #[test]
    fn cold_choice_unverified_history_removes_null_owner_and_keeps_proven_imports() -> Result<()> {
        let graph: Graph = serde_json::from_value(json!({"A":[],"B":[],"C":[]}))?;
        let targets: Rows = serde_json::from_value(json!({"A":{},"B":{},"C":{}}))?;
        let history: Owners = serde_json::from_value(json!({"A":"x","B":"x"}))?;
        let mut owners = history.clone();
        let rows = Rows::from([(
            "x".to_string(),
            json!({"sha256":"sha","members":["A","B"],"compiler_evidence":{
                "archive":"sha","modules":{"A":null,"B":{"parts":["0000000000000001"],"imports":[],"native":false}}
            }}),
        )]);
        let mut io = FakeCatalogs::default();
        let (cold, bad) = choose_cold(
            &json!({"compiler_imports_verified":"1"}),
            &graph,
            &targets,
            &targets,
            &rows,
            &history,
            &mut owners,
            &mut io,
        )?;
        assert_eq!(cold, Names::from(["A", "C"].map(String::from)));
        assert_eq!(json!(owners), json!({"B":"x"}));
        assert_eq!(json!(bad), json!({"A":"sha"}));
        assert!(io.log.is_empty());
        Ok(())
    }

    #[test]
    fn cold_choice_propagates_fetch_error_before_changing_owners() -> Result<()> {
        let graph: Graph = serde_json::from_value(json!({"A":[]}))?;
        let targets = Rows::from([("A".to_string(), json!({}))]);
        let history: Owners = serde_json::from_value(json!({"A":"x"}))?;
        let mut owners = history.clone();
        let rows = Rows::from([("x".to_string(), json!({"sha256":"sha","members":["A"]}))]);
        let mut io = FakeCatalogs {
            fail: Some("fetch"),
            ..Default::default()
        };
        let err = choose_cold(
            &Value::Null,
            &graph,
            &targets,
            &targets,
            &rows,
            &history,
            &mut owners,
            &mut io,
        )
        .unwrap_err();
        assert_eq!(err.to_string(), "fetch");
        assert_eq!(owners, history);
        assert_eq!(io.log, ["open", "fetch"]);
        Ok(())
    }

    #[test]
    fn finish_propagates_cold_members_before_filtering_otherwise_valid_groups() -> Result<()> {
        let graph: Graph = serde_json::from_value(json!({"A":[],"B":["A"],"C":["B"],"D":[]}))?;
        let inherited: Rows = serde_json::from_value(json!({
            "g":{"version":"v","asset":"x","members":["C"]},
            "h":{"version":"v","asset":"y","members":["D"]}
        }))?;
        let owners: Owners = serde_json::from_value(json!({"C":"v/x","D":"v/y"}))?;
        let Selected {
            inherited,
            owners,
            rows,
            cold,
        } = finish_selection(
            &json!({}),
            &Value::Null,
            &Rows::new(),
            &Rows::new(),
            inherited,
            Rows::new(),
            owners,
            &Owners::new(),
            &graph,
            Names::from(["A".to_string()]),
            &mut None,
        )?;
        assert_eq!(cold, Names::from(["A", "B", "C"].map(String::from)));
        assert_eq!(
            json!(inherited),
            json!({"h":{"version":"v","asset":"y","members":["D"]}})
        );
        assert_eq!(json!(owners), json!({"C":"v/x","D":"v/y"}));
        assert!(rows.is_empty());
        Ok(())
    }

    #[test]
    fn finish_preserves_cycle_then_seed_then_retention_error_order() -> Result<()> {
        let base = json!({"targets":{"A":{"shard":"x"}}});
        let prior = Rows::from([("x".to_string(), json!({}))]);
        let modules = Rows::from([("A".to_string(), json!({}))]);
        let inherited = Rows::from([("g".to_string(), json!({}))]);
        let fail = |graph: &Graph, old: &Value| {
            finish_selection(
                &json!({}),
                old,
                &prior,
                &modules,
                inherited.clone(),
                Rows::new(),
                Owners::new(),
                &Owners::new(),
                graph,
                Names::from(["A".to_string()]),
                &mut None,
            )
            .err()
            .unwrap()
            .to_string()
        };
        let cycle: Graph = serde_json::from_value(json!({"A":["A"]}))?;
        assert_eq!(fail(&cycle, &base), "cyclic compiler imports");
        let graph: Graph = serde_json::from_value(json!({"A":[]}))?;
        assert_eq!(fail(&graph, &base), "missing sha256");
        assert_eq!(fail(&graph, &Value::Null), "missing version");
        Ok(())
    }

    #[test]
    fn current_plan_checks_kind_then_base_before_decoding_targets() -> Result<()> {
        for plan in [
            json!(null),
            json!({"kind":false}),
            json!({"kind":"report"}),
            json!({"kind":"compiler","historical_index":true}),
        ] {
            assert_eq!(
                current_targets(&plan, &json!({})).unwrap_err().to_string(),
                "expected current compiler plan"
            );
        }
        let plan = json!({"kind":"compiler","historical_index":1,"targets":false});
        assert_eq!(
            current_targets(&plan, &json!({})).unwrap_err().to_string(),
            "invalid source"
        );
        let message = serde_json::from_value::<Rows>(json!(false))
            .unwrap_err()
            .to_string();
        assert_eq!(
            current_targets(&plan, &Value::Null)
                .unwrap_err()
                .to_string(),
            message
        );
        let request = json!({"kind":"compiler","historical_index":"true","targets":{"A":{}}});
        assert_eq!(
            json!(current_targets(&request, &Value::Null)?),
            request["targets"]
        );
        Ok(())
    }

    #[cfg(test)]
    impl Confirmation<Value> for FakeCatalogs {
        fn confirm_prior(&mut self, shards: &Rows) -> Result<Rows> {
            self.event("confirm")?;
            Ok(shards.clone())
        }
    }

    #[test]
    fn prior_rows_skip_null_base_and_decode_before_consulting_catalogs() -> Result<()> {
        let mut io = FakeCatalogs {
            fail: Some("confirm"),
            ..Default::default()
        };
        assert!(prior_rows(&Value::Null, &mut io)?.is_empty());
        let malformed = json!({"shards":false});
        let message = serde_json::from_value::<Rows>(json!(false))
            .unwrap_err()
            .to_string();
        assert_eq!(
            prior_rows(&malformed, &mut io).unwrap_err().to_string(),
            message
        );
        assert!(io.log.is_empty());
        let old = json!({"shards":{"v":{"asset":"data"}}});
        assert_eq!(
            prior_rows(&old, &mut io).unwrap_err().to_string(),
            "confirm"
        );
        io.fail = None;
        assert_eq!(json!(prior_rows(&old, &mut io)?), old["shards"]);
        assert_eq!(io.log, ["confirm", "confirm"]);
        Ok(())
    }

    #[test]
    fn selection_returns_only_whole_warm_groups_and_the_dependents_to_rebuild() -> Result<()> {
        let valid = json!({"parts":["0000000000000001"],"imports":[],"native":false});
        let plan = json!({
            "kind":"compiler","trace":"keep",
            "targets":{"A":{"deps":[],"shard":"g"},"B":{"deps":["A"],"shard":"h"},"C":{"deps":[],"shard":"k"}},
            "inherited":{
                "g":{"version":"v","asset":"a","sha256":"x","members":["A"],"compiler_evidence":{"archive":"x","modules":{"A":null}}},
                "h":{"version":"v","asset":"b","sha256":"y","members":["B"],"compiler_evidence":{"archive":"y","modules":{"B":valid}}},
                "k":{"version":"v","asset":"c","sha256":"z","members":["C"],"compiler_evidence":{"archive":"z","modules":{"C":valid}}}
            }
        });
        let modules = json!({"A":{},"B":{},"C":{}});
        let result = selection(plan.clone(), Value::Null, &modules)?;
        let mut expected = plan.clone();
        expected["inherited"] = json!({"k":plan["inherited"]["k"]});
        assert_eq!(
            result,
            json!({"plan":expected,
            "seeds":{"owners":{"B":"v/b","C":"v/c"},
            "rows":{"v/a":plan["inherited"]["g"],"v/b":plan["inherited"]["h"],"v/c":plan["inherited"]["k"]}},
            "graph":{"A":[],"B":["A"],"C":[]},"basis":[],"foundation":[],"cold":["A","B"]})
        );
        Ok(())
    }

    #[test]
    fn selection_orders_graph_inheritance_and_archive_errors_before_emission() {
        let mut plan = json!({"kind":"compiler","targets":{"A":{"deps":["not-present"],"shard":"g"}},"inherited":false});
        let fail = |p: &Value| {
            selection(p.clone(), Value::Null, &json!({"A":{}}))
                .unwrap_err()
                .to_string()
        };
        assert_eq!(fail(&plan), "unknown compiler dependency");
        plan["targets"]["A"]["deps"] = json!([]);
        let message = serde_json::from_value::<Rows>(json!(false))
            .unwrap_err()
            .to_string();
        assert_eq!(fail(&plan), message);
        plan["inherited"] = json!({"g":{"version":"v","asset":"x","members":["A","A"]}});
        assert_eq!(fail(&plan), "inconsistent inherited ownership");
        plan["inherited"]["g"]["members"] = json!(["A"]);
        assert_eq!(fail(&plan), "missing sha256");
    }

    #[test]
    fn selection_requires_confirmation_before_using_published_history() -> Result<()> {
        let mut io = FakeCatalogs {
            fail: Some("confirm"),
            ..Default::default()
        };
        let plan = json!({"inherited":{}});
        let base = json!({"targets":{"A":{"key":"old","shard":"g"}},"shards":{"g":{"version":"v","asset":"a"}},"compiler_imports_verified":1});
        let targets: Rows = serde_json::from_value(json!({"A":{"key":"old","deps":[]}}))?;
        let modules = Rows::from([("A".to_string(), json!({}))]);
        let graph: Graph = serde_json::from_value(json!({"A":[]}))?;
        let run = |graph: &Graph, io: &mut FakeCatalogs, diagnostic: &mut Option<GraphDiagnostic>| {
            select_archives(&plan, &base, &modules, &targets, graph, io, diagnostic)
        };
        let mut diagnostic = None;
        assert_eq!(run(&graph, &mut io, &mut diagnostic).err().unwrap().to_string(), "confirm");
        assert_eq!(diagnostic, None);
        io.fail = None;
        let chosen = run(&graph, &mut io, &mut diagnostic)?;
        assert_eq!(diagnostic, None);
        assert_eq!(json!(chosen.owners), json!({"A":"v/a"}));
        assert_eq!(json!(chosen.rows), json!({"v/a":base["shards"]["g"]}));
        assert!(chosen.cold.is_empty());
        assert_eq!(io.log, ["confirm", "confirm"]);
        Ok(())
    }
}
