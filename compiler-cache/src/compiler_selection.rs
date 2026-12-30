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

use crate::compiler_schedule::runtime::{ScheduleOps, fronts};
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
))]
fn invalidate<T: ScheduleOps>(graph: &Graph, cold: &mut Names) -> Result<(), &'static str> {
    let levels = match fronts::<T>(graph) {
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

#[cfg_attr(verus_keep_ghost,verus_spec(b=>ensures
    b==missing_import(targets,deps.deep_view()),
))]
fn missing<V: Input>(targets: &Documents<V>, deps: &Names) -> bool {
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
            return false;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(names_of(before@)==names_of(it.remaining()).insert(d@));
            assert(deps.deep_view().contains(d@));
        }
        if V::row(targets, d).is_none() {
            return true;
        }
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures
    imports_for(row,name@,targets,modules)==match r {
        Err(e)=>Err(e),
        Ok((deps,facade))=>Ok((deps.deep_view(),facade)),
    },
))]
fn imports<V: Input>(
    row: &V,
    name: &String,
    targets: &Documents<V>,
    modules: &Documents<V>,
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
    if missing::<V>(targets, &deps) {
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
))]
fn scan<V: Input>(targets: &Documents<V>, modules: &Documents<V>) -> InputResult<V, (Graph, Names, Names)> {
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
        decreases rows.remaining().len(),
    ))]
    loop {
        let Some((name, row)) = rows.next() else {
            return Ok((graph, facades, basis));
        };
        let (deps, facade) = imports(row, name, targets, modules)?;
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
))]
fn dependencies<V: Input>(
    targets: &Documents<V>, modules: &Documents<V>,
) -> InputResult<V, (Graph, Names, Names)> {
    let (graph, facades, candidates) = scan(targets, modules)?;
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
    if (match row.at("version"@).as_name() { Some(v)=>v@=="actions-cache"@,None=>false }) {
        out matches Ok(Source::Skip)
    } else {
        match row.at("sha256"@).as_name() {
            None=>out matches Err(e) && e==V::diagnostic("missing sha256"@),
            Some(sha)=>match row.at("members"@).imports(){
                Err(error)=>out matches Err(e) && e==error,
                Ok(all)=>{
                    let names=requested(all.deep_view(),modules);
                    if reuse(row,sha,names) {
                        out matches Ok(Source::Cached(records)) && records==row.at("compiler_evidence"@).at("modules"@)
                    } else {
                        out matches Ok(Source::Inspect(digest,keep)) && digest==sha && keep.deep_view()==names
                    }
                }
            }
        }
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

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::compiler_archive::runtime::inspect;
    use crate::compiler_imports::runtime::classify_graph;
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

    struct Scratch(PathBuf);
    impl Drop for Scratch {
        // verus-boundary d95ef87b26a3a2c072150e1a4f9996f7c3335e62fce947c0982d0e6598c2d654 Ask the OS to delete the private selection directory on scope exit, including the error path. Drop cannot return cleanup errors.
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn inspect_rows(rows: &Rows, modules: &Rows, catalogs: &mut Catalogs) -> Result<Rows> {
        let mut records = Rows::new();
        let mut pending: BTreeMap<&str, Vec<Part<'_, Value>>> = BTreeMap::new();
        for (key, row) in rows {
            match source(row, modules)? {
                Source::Skip => continue,
                Source::Cached(table) => {
                    records.insert(key.clone(), table.clone());
                }
                Source::Inspect(sha, names) => pending.entry(sha).or_default().push((key, row, names)),
            }
        }
        if pending.is_empty() {
            return Ok(records);
        }
        let path = env::temp_dir().join(format!("compiler-selection-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        let dir = Scratch(path);
        let file = dir.0.join("archive");
        for (sha, entries) in pending {
            let row = entries[0].1;
            let selected = selected_modules(modules, &entries);
            catalogs.fetch_compiler(row, &file)?;
            let evidence = inspect(
                json!({"archive":file,"sha256":sha,"members":row["members"],"modules":selected}),
            )?;
            fs::remove_file(&file)?;
            for (key, _, names) in entries {
                let records_for_key = subset(&evidence["modules"], &names)?;
                records.insert(key.clone(), Value::Object(records_for_key));
            }
        }
        Ok(records)
    }

    // verus-boundary 38cd47bc87342cbe1294fcbd061b9b7d477879284283a226f5b2c58a8220b7c1 Decode serde_json module rows, preserving the original deserialization error, and pass the typed request to select.
    pub(crate) fn selection(plan: Value, base: Value, modules: &Value) -> Result<Value> {
        select(Request {
            plan,
            base,
            modules: serde_json::from_value(modules.clone())?,
        })
    }

    fn select(req: Request) -> Result<Value> {
        let Request {
            mut plan,
            base,
            modules,
        } = req;
        if plan["kind"] != "compiler" || plan["historical_index"] == true {
            return Err("expected current compiler plan".into());
        }
        validate_base(&base, "compiler")?;
        let targets: Rows = serde_json::from_value(plan["targets"].clone())?;
        let (graph, basis, foundation) = dependencies(&targets, &modules)?;
        let mut inherited: Rows = serde_json::from_value(plan["inherited"].clone())?;
        let mut catalogs = Catalogs::default();
        let prior = if base.is_null() {
            Rows::new()
        } else {
            catalogs.confirm(&serde_json::from_value(base["shards"].clone())?, false)?
        };
        let mut rows = Rows::new();
        let mut owners = BTreeMap::<String, String>::new();
        let mut historical = BTreeMap::new();
        for (group, row) in &inherited {
            let key = address(row)?;
            let members: Vec<String> = serde_json::from_value(row["members"].clone())?;
            if members.is_empty() {
                return Err("empty inherited shard".into());
            }
            for n in members {
                if targets.get(&n).is_none_or(|t| t["shard"] != *group)
                    || owners.insert(n, key.clone()).is_some()
                {
                    return Err("inconsistent inherited ownership".into());
                }
            }
            rows.insert(key, row.clone());
        }
        let previous = |name: &str| {
            base["targets"][name]["shard"]
                .as_str()
                .and_then(|group| prior.get(group))
        };
        for (name, t) in &targets {
            let Some(row) = previous(name) else { continue };
            let old = &base["targets"][name];
            if old.get("compiler_input").unwrap_or(&old["key"]) != &t["key"] {
                continue;
            }
            let key = address(row)?;
            historical.insert(name.clone(), key.clone());
            if !owners.contains_key(name) {
                owners.insert(name.clone(), key.clone());
                rows.insert(key, row.clone());
            }
        }
        let mut unusable = BTreeSet::new();
        let mut cold = Names::new();
        if base["compiler_imports_verified"] == 1 || base["compiler_imports_verified"] == true {
            for name in targets.keys() {
                if !owners.contains_key(name) || owners.get(name) != historical.get(name) {
                    cold.insert(name.clone());
                }
            }
        } else {
            let inspected = inspect_rows(&rows, &modules, &mut catalogs)?;
            let mut records = Rows::new();
            for (name, key) in &owners {
                let Some(by_name) = inspected.get(key) else {
                    continue;
                };
                let record = &by_name[name];
                if record.is_null() {
                    unusable.insert((name.clone(), field(&rows[key], "sha256")?.to_owned()));
                }
                records.insert(name.clone(), record.clone());
            }
            owners.retain(|n, _| records.get(n).is_none_or(|v| !v.is_null()));
            let evidence = classify_graph(&graph, records);
            for k in ["mismatch", "unknown"] {
                cold.extend(serde_json::from_value::<Names>(evidence[k].clone())?);
            }
        }
        invalidate::<Graph>(&graph, &mut cold)?;
        if !base.is_null() && base["mathlib"] == plan["mathlib"] {
            for name in &cold {
                if owners.contains_key(name) {
                    continue;
                }
                let Some(row) = previous(name) else { continue };
                let m = &modules[name];
                if fallback(
                    unusable.contains(&(name.clone(), field(row, "sha256")?.to_owned())),
                    m["extra_builds"].as_array().is_some_and(|a| !a.is_empty()),
                    m["shared_builds"].as_array().is_some_and(|a| !a.is_empty()),
                    m["plugin_input"] == true,
                ) {
                    let key = address(row)?;
                    owners.insert(name.clone(), key.clone());
                    rows.insert(key, row.clone());
                }
            }
        }
        for (name, row) in std::mem::take(&mut inherited) {
            let key = address(&row)?;
            let members: Vec<String> = serde_json::from_value(row["members"].clone())?;
            if members
                .iter()
                .all(|n| accepted(cold.contains(n), owners.get(n) == Some(&key)))
            {
                inherited.insert(name, row);
            }
        }
        plan["inherited"] = json!(inherited);
        Ok(
            json!({"plan":plan,"seeds":{"owners":owners,"rows":rows},"cold":cold,
            "graph":graph,"basis":basis,"foundation":foundation}),
        )
    }

    // verus-boundary 959660ae247d7c7370ce3b5f0b000f92e40822749046c162571f3b8bd3d71ede Connect native file reads and strict serde request decoding to select and the verified worker result handler with selection-specific streams.
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { select(serde_json::from_slice(&fs::read(path)?)?) };
        ExitCode::from(crate::compiler_workers::finish(
            request(),
            |value| println!("{value}"),
            |err| eprintln!("compiler selection: {err}"),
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
                assert_eq!(invalidate::<Graph>(&graph, &mut cold), Ok(()));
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
                invalidate::<Graph>(&graph, &mut cold),
                Err("cyclic compiler imports")
            );
            assert_eq!(cold, Names::from(["A".to_owned()]));
        }
        let modules = json!({"A":{},"B":{}});
        let mut plan = json!({"kind":"compiler","targets":{"A":{"deps":["A"]},"B":{"deps":["missing"]}},"inherited":{}});
        assert_eq!(
            selection(plan.clone(), Value::Null, &modules)
                .unwrap_err()
                .to_string(),
            "unknown compiler dependency"
        );
        plan["targets"]["B"]["deps"] = json!([]);
        assert_eq!(
            selection(plan, Value::Null, &modules)
                .unwrap_err()
                .to_string(),
            "cyclic compiler imports"
        );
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
                dependencies(&targets, &modules)?,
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
        assert_eq!(dependencies(&targets, &modules)?, (expected, basis, all));
        Ok(())
    }

    #[test]
    fn dependency_scan_preserves_first_error_and_only_true_adds_backend_plan() -> Result<()> {
        let mut targets: Rows = serde_json::from_value(json!({"A":{"deps":false},"Z":{"deps":null}}))?;
        let mut modules = Rows::new();
        assert!(
            dependencies(&targets, &modules)
                .unwrap_err()
                .is::<serde_json::Error>()
        );
        targets.insert("A".into(), json!({"deps":["missing"]}));
        assert_eq!(
            dependencies(&targets, &modules).unwrap_err().to_string(),
            "missing compiler module"
        );
        modules.insert("A".into(), json!({}));
        assert_eq!(
            dependencies(&targets, &modules).unwrap_err().to_string(),
            "unknown compiler dependency"
        );
        targets.remove("Z");
        targets.insert("A".into(), json!({"deps":[]}));
        for flag in [json!(false), json!(null), json!("true"), json!(1)] {
            modules.insert("A".into(), json!({"conditional_backends":flag}));
            assert!(dependencies(&targets, &modules)?.0["A"].is_empty());
        }
        modules.insert("A".into(), json!({"conditional_backends":true}));
        assert_eq!(
            dependencies(&targets, &modules).unwrap_err().to_string(),
            "unknown compiler dependency"
        );
        targets.insert("OmegaBuild.Plan".into(), json!({"deps":[]}));
        modules.insert("OmegaBuild.Plan".into(), json!({}));
        assert_eq!(
            dependencies(&targets, &modules)?.0["A"],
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
}
