//! Build compiler units and immutable checkpoint addresses before worker recovery.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(available => ensures
    available >= 1,
    workers > 1 && reserved ==> available == workers - 1,
    workers > 0 && !reserved ==> available == workers,
    workers <= 1 ==> available == 1
))]
fn slots(workers: usize, reserved: bool) -> usize {
    if workers <= 1 {
        1
    } else if reserved {
        workers - 1
    } else {
        workers
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(keep => ensures
    keep == (!same && !indirect)
))]
fn direct_edge(same: bool, indirect: bool) -> bool {
    !same && !indirect
}

#[cfg_attr(verus_keep_ghost,verus_spec(flush => ensures flush == (count >= 32)))]
fn full(count: usize) -> bool {
    count >= 32
}

pub mod runtime {
    use super::*;
    #[cfg(not(verus_keep_ghost))]
    use crate::staged_compiler::runtime::fingerprint;
    #[cfg(not(verus_keep_ghost))]
    use base64::{Engine, engine::general_purpose::STANDARD};
    #[cfg(not(verus_keep_ghost))]
    use flate2::{Compression, write::ZlibEncoder};
    #[cfg(not(verus_keep_ghost))]
    use serde::Deserialize;
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use std::{error::Error, ffi::OsStr, fs, io::Write, process::ExitCode};

    #[cfg(not(verus_keep_ghost))]
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    #[cfg(test)]
    type Rows = BTreeMap<String, Value>;
    use std::collections::{BTreeMap, BTreeSet};
    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;

    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
    #[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
    pub(crate) struct Selection<V> {
        plan: V,
        graph: Graph,
        cold: Names,
        seeds: V,
        foundation: Names,
        basis: Names,
    }
    #[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
    #[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
    struct Request<V> {
        selection: Selection<V>,
        modules: BTreeMap<String, V>,
        workers: usize,
    }

    type Counts<'a> = BTreeMap<&'a String, usize>;
    type Children<'a> = BTreeMap<&'a String, Vec<&'a String>>;
    type ScheduleResult<T> = std::result::Result<T, &'static str>;

    #[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
    pub(crate) enum GraphDiagnostic {
        MissingEdge { importer: String, dependency: String },
        Cycle { path: Vec<String> },
    }

    #[cfg(verus_keep_ghost)]
    use vstd::{
        assert_sets_equal_internal, map::assert_maps_equal_internal, std_specs::iter::IteratorSpec,
    };
    #[cfg(verus_keep_ghost)]
    verus! {
    type Name = Seq<char>;
    type Edges = Map<Name,Set<Name>>;
    type Links = Map<Name,Seq<Name>>;
    type RowList<'a> = Seq<(&'a String,&'a Names)>;

    pub(crate) closed spec fn rows_of(rows:RowList) -> Edges
        decreases rows.len()
    {
        if rows.len()==0 {Map::empty()} else {
            rows_of(rows.drop_first()).insert(rows[0].0@,rows[0].1.deep_view())
        }
    }

    pub(crate) closed spec fn distinct_rows(rows:RowList) -> bool
        decreases rows.len()
    {
        rows.len()==0 || (!rows_of(rows.drop_first()).contains_key(rows[0].0@) && distinct_rows(rows.drop_first()))
    }

    pub(crate) open spec fn names_of(items:Seq<&String>)->Set<Name>
        decreases items.len()
    {
        if items.len()==0 {Set::empty()} else {names_of(items.drop_first()).insert(items[0]@)}
    }

    pub(crate) closed spec fn unique(items:Seq<&String>)->bool
        decreases items.len()
    {
        items.len()==0 || (!names_of(items.drop_first()).contains(items[0]@) && unique(items.drop_first()))
    }

    pub(crate) closed spec fn kids(children:Links,p:Name)->Seq<Name> {
        if children.contains_key(p) {children[p]} else {Seq::empty()}
    }

    spec fn reverse_edges(g:Edges,seen:Set<Name>,links:Links)->bool {
        forall|p:Name| {
            let list=#[trigger] kids(links,p);
            list.no_duplicates() && (forall|k:Name| #[trigger] list.contains(k) == (seen.contains(k) && g[k].contains(p)))
        }
    }

    proof fn linked(g:Edges,seen:Set<Name>,k:Name,old_links:Links,links:Links)
        requires !seen.contains(k),reverse_edges(g,seen,old_links),
            forall|p:Name| #[trigger] kids(links,p) ==
                if g[k].contains(p) {kids(old_links,p).push(k)} else {kids(old_links,p)},
        ensures reverse_edges(g,seen.insert(k),links),
    {
        assert forall|p:Name| {
            let list=#[trigger] kids(links,p);
            list.no_duplicates() && (forall|name:Name| #[trigger] list.contains(name) == (seen.insert(k).contains(name) && g[name].contains(p)))
        } by {
            let prev=kids(old_links,p);
            assert(prev.no_duplicates());
            assert(!prev.contains(k));
            if g[k].contains(p) {
                assert(prev.push(k).no_duplicates());
                assert forall|name:Name| #[trigger] prev.push(k).contains(name) ==
                    (seen.insert(k).contains(name) && g[name].contains(p)) by {
                    vstd::seq_lib::lemma_seq_contains_after_push(prev,k,name);
                    assert(prev.contains(name) == (seen.contains(name) && g[name].contains(p)));
                }
            }
        }
    }

    spec fn valid(g:Edges,seen:Set<Name>)->bool {
        forall|k:Name| #[trigger] seen.contains(k) ==> g[k].subset_of(g.dom())
    }

    spec fn initialized(g:Edges,remaining:Edges,c:Map<Name,usize>,links:Links,ready:Set<Name>)->bool {
        &&& remaining.dom().disjoint(c.dom())
        &&& remaining.dom().union(c.dom()) == g.dom()
        &&& forall |k:Name| #[trigger] remaining.contains_key(k) ==> remaining[k]==g[k]
        &&& valid(g,c.dom())
        &&& forall |k:Name| #[trigger] c.contains_key(k) ==> c[k]==g[k].len()
        &&& reverse_edges(g,c.dom(),links)
        &&& forall |k:Name| #[trigger] ready.contains(k) == (c.contains_key(k) && g[k].is_empty())
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        ensures deps.len()==deps.deep_view().len(), out.is_ok() == deps.deep_view().subset_of(graph.deep_view().dom()),
            out.is_err() ==> out == Err::<(),&str>("unknown compiler dependency"),
            out.is_err() ==> match *final(diagnostic) {
                Some(GraphDiagnostic::MissingEdge{importer,dependency}) =>
                    importer@==key@ && deps.deep_view().contains(dependency@)
                        && !graph.deep_view().contains_key(dependency@),
                _ => false,
            },
            out.is_ok() ==> *final(diagnostic)==*old(diagnostic),
            out.is_ok() ==> forall|p:Name| #[trigger] kids(final(children).deep_view(),p) ==
                if deps.deep_view().contains(p) {kids(old(children).deep_view(),p).push(key@)}
                else {kids(old(children).deep_view(),p)},
    ))]
    fn connect<'a, T: ScheduleOps>(
        graph: &Graph,
        key: &'a String,
        deps: &'a Names,
        children: &mut Children<'a>,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> ScheduleResult<()> {
        let mut it = T::keys(deps);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant deps.len()==deps.deep_view().len(),unique(it.remaining()), names_of(it.remaining()).subset_of(deps.deep_view()),
                *diagnostic==*old(diagnostic),
                deps.deep_view().difference(names_of(it.remaining())).subset_of(graph.deep_view().dom()),
                forall|p:Name| #[trigger] kids(children.deep_view(),p) ==
                    if deps.deep_view().contains(p) && !names_of(it.remaining()).contains(p) {
                        kids(old(children).deep_view(),p).push(key@)
                    } else {kids(old(children).deep_view(),p)},
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
            let Some(dep) = it.next() else {
                return Ok(());
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(prev@)==names_of(it.remaining()).insert(dep@));
                assert(!names_of(it.remaining()).contains(dep@));
                assert(deps.deep_view().contains(dep@));
            }
            if !T::has(graph, dep) {
                *diagnostic = Some(GraphDiagnostic::MissingEdge {
                    importer: key.clone(),
                    dependency: dep.clone(),
                });
                return Err("unknown compiler dependency");
            }
            #[cfg(verus_keep_ghost)]
            let old_links: Ghost<Links> = verus_exec_expr!(Ghost(children.deep_view()));
            T::link(children, dep, key);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|p:Name| #[trigger] kids(children.deep_view(),p) ==
                    if deps.deep_view().contains(p) && !names_of(it.remaining()).contains(p) {
                        kids(old(children).deep_view(),p).push(key@)
                    } else {kids(old(children).deep_view(),p)} by {
                        assert(kids(old_links@,p) == if deps.deep_view().contains(p) && !names_of(prev@).contains(p)
                            { kids(old(children).deep_view(),p).push(key@) } else {kids(old(children).deep_view(),p)});
                    }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        ensures out.is_ok() == valid(graph.deep_view(),graph.deep_view().dom()),
            out.is_err() ==> out == Err::<(Counts,Children,Names),&str>("unknown compiler dependency"),
            out.is_err() ==> missing_edge(graph.deep_view(),*final(diagnostic)),
            out.is_ok() ==> *final(diagnostic)==*old(diagnostic),
            out.is_ok() ==> initialized(graph.deep_view(),Map::empty(),out->Ok_0.0.deep_view(),out->Ok_0.1.deep_view(),out->Ok_0.2.deep_view()),
            graph.deep_view().len()==graph.len(),
    ))]
    fn index<'a, T: ScheduleOps>(
        graph: &'a Graph,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> ScheduleResult<(Counts<'a>, Children<'a>, Names)> {
        let mut counts = Counts::new();
        let mut children = Children::new();
        let mut ready = Names::new();
        let mut rows = T::entries(graph);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(counts);
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(children);
            assert(ready.deep_view().is_empty());
            assert(reverse_edges(graph.deep_view(),counts.deep_view().dom(),children.deep_view()));
            vstd::assert_sets_equal!(rows_of(rows.remaining()).dom().union(counts.deep_view().dom()),graph.deep_view().dom());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant graph.deep_view().len()==graph.len(),distinct_rows(rows.remaining()),
                *diagnostic==*old(diagnostic),
                initialized(graph.deep_view(),rows_of(rows.remaining()),counts.deep_view(),children.deep_view(),ready.deep_view()),
            decreases rows.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(RowList, Map<Name, usize>, Links)> = verus_exec_expr!(Ghost((
                rows.remaining(),
                counts.deep_view(),
                children.deep_view()
            )));
            let Some((key, deps)) = rows.next() else {
                return Ok((counts, children, ready));
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(rows_of(before@.0) == rows_of(rows.remaining()).insert(key@,deps.deep_view()));
                assert(!rows_of(rows.remaining()).contains_key(key@));
                assert(rows_of(before@.0).contains_key(key@));
                assert(graph.deep_view().dom().contains(key@));
                assert(graph.deep_view()[key@] == deps.deep_view());
            }
            T::set_count(&mut counts, key, deps.len());
            if deps.len() == 0 {
                T::insert(&mut ready, key);
            }
            if let Err(error) = connect::<T>(graph, key, deps, &mut children, diagnostic) {
                #[cfg(verus_keep_ghost)]
                proof! {assert(!valid(graph.deep_view(),graph.deep_view().dom()));}
                return Err(error);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(rows_of(rows.remaining()).dom().union(counts.deep_view().dom()),graph.deep_view().dom());
                assert(valid(graph.deep_view(),counts.deep_view().dom()));
                linked(graph.deep_view(),before@.1.dom(),key@,before@.2,children.deep_view());
                vstd::assert_sets_equal!(counts.deep_view().dom(),before@.1.dom().insert(key@));
                assert(rows_of(rows.remaining()).dom().disjoint(counts.deep_view().dom()));
                assert forall|k:Name| #[trigger] rows_of(rows.remaining()).contains_key(k) implies rows_of(rows.remaining())[k]==graph.deep_view()[k] by {
                    assert(rows_of(before@.0).contains_key(k));
                }
                assert forall|k:Name| #[trigger] ready.deep_view().contains(k) == (counts.deep_view().contains_key(k) && graph.deep_view()[k].is_empty()) by {
                    if k!=key@ {assert(counts.deep_view().contains_key(k)==before@.1.contains_key(k));}
                }
                assert forall|k:Name| #[trigger] counts.deep_view().contains_key(k) implies counts.deep_view()[k]==graph.deep_view()[k].len() by {
                    if k!=key@ {assert(before@.1.contains_key(k));}
                }
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Degrees = Map<Name,usize>;

    spec fn positive(c:Degrees,work:Seq<Name>) -> bool {
        work.no_duplicates() &&
        forall|i:int| 0<=i<work.len() ==> c.contains_key(#[trigger] work[i]) && c[work[i]]>0
    }

    spec fn updated(c:Degrees,live:Set<Name>,touched:Set<Name>,after:Degrees,ready:Set<Name>)->bool {
        &&& after.dom()==c.dom()
        &&& forall|n:Name| #[trigger] c.contains_key(n) ==> c[n]==after[n]+if touched.contains(n) {1int} else {0int}
        &&& forall|n:Name| #[trigger] ready.contains(n) == (live.contains(n) || (touched.contains(n) && after[n]==0))
    }

    proof fn decrement(c:Degrees,live:Set<Name>,xs:Seq<Name>,i:int,d:Degrees,ready:Set<Name>)
        requires positive(c,xs),0<=i<xs.len(),updated(c,live,xs.take(i).to_set(),d,ready),
        ensures d.contains_key(xs[i]), d[xs[i]]>0,
            updated(c,live,xs.take(i+1).to_set(),d.insert(xs[i],(d[xs[i]]-1) as usize),
                if d[xs[i]]==1 {ready.insert(xs[i])} else {ready}),
    {
        let n=xs[i];
        assert(!xs.take(i).to_set().contains(n)) by {
            if xs.take(i).contains(n) {
                let j=choose |j:int| 0<=j<i && #[trigger] xs.take(i)[j]==n;
                assert(xs[j]==n);
            }
        }
        xs.lemma_take_succ_push(i);
        xs.take(i).lemma_push_to_set_commute(n);
        assert(d.contains_key(n));
        assert(c[n]==d[n]);
        vstd::assert_sets_equal!(d.insert(n,(d[n]-1) as usize).dom(),c.dom());
        let following=if d[n]==1 {ready.insert(n)} else {ready};
        assert forall|k:Name| #[trigger] following.contains(k)==(live.contains(k) ||
            (xs.take(i+1).to_set().contains(k) && d.insert(n,(d[n]-1) as usize)[k]==0)) by {
            assert(ready.contains(k)==(live.contains(k)||(xs.take(i).to_set().contains(k) && d[k]==0)));
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires positive(old(counts).deep_view(),next.deep_view()),
        ensures out.is_ok(), updated(old(counts).deep_view(),old(ready).deep_view(),next.deep_view().to_set(),
            final(counts).deep_view(),final(ready).deep_view()),
    ))]
    fn release<T: ScheduleOps>(
        counts: &mut Counts,
        ready: &mut Names,
        next: &[&String],
    ) -> ScheduleResult<()> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=next.len(),positive(old(counts).deep_view(),next.deep_view()),
                updated(old(counts).deep_view(),old(ready).deep_view(),next.deep_view().take(i as int).to_set(),
                    counts.deep_view(),ready.deep_view()),
            decreases next.len()-i,
        ))]
        while i < next.len() {
            let child = next[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(child@==next.deep_view()[i as int]);
                decrement(old(counts).deep_view(),old(ready).deep_view(),next.deep_view(),i as int,counts.deep_view(),ready.deep_view());
            }
            let Some(count) = T::counter(counts, child) else {
                return Err("missing child");
            };
            *count -= 1;
            if *count == 0 {
                T::insert(ready, child);
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {assert(next.deep_view().take(i as int)==next.deep_view());}
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Layers=Seq<Set<Name>>;

    spec fn done(levels:Layers)->Set<Name>
        decreases levels.len()
    {
        if levels.len()==0 { Set::empty() } else { done(levels.drop_last()).union(levels.last()) }
    }

    spec fn frontier(g:Edges,seen:Set<Name>)->Set<Name> {
        g.dom().filter(|n:Name| !seen.contains(n) && g[n].subset_of(seen))
    }

    spec fn layered(g:Edges,levels:Layers)->bool
        decreases levels.len()
    {
        levels.len()==0 || (layered(g,levels.drop_last()) && !levels.last().is_empty()
            && levels.last()==frontier(g,done(levels.drop_last())))
    }

    // Include the unprocessed part of the current level while releasing edges.
    // It stays disjoint from newly enabled children until the level is complete.
    spec fn wave(g:Edges,seen:Set<Name>,counts:Degrees,ready:Set<Name>)->bool {
        &&& seen.subset_of(g.dom())
        &&& counts.dom()==g.dom()
        &&& forall|n:Name| #[trigger] g.contains_key(n) ==> (
            counts[n]==g[n].difference(seen).len() && (seen.contains(n) ==> g[n].subset_of(seen)))
        &&& ready==frontier(g,seen)
    }

    proof fn start(g:Edges,c:Degrees,links:Links,ready:Set<Name>)
        requires initialized(g,Map::empty(),c,links,ready),
        ensures reverse_edges(g,g.dom(),links),wave(g,Set::empty(),c,ready),
    {
        assert(c.dom()==g.dom());
        assert forall|n:Name| #[trigger] g.contains_key(n) implies c[n]==g[n].difference(Set::empty()).len() by {
            assert(c.contains_key(n));
            vstd::assert_sets_equal!(g[n].difference(Set::empty()),g[n]);
        }
        vstd::assert_sets_equal!(ready,frontier(g,Set::empty()),n=>{
            assert(c.contains_key(n)==g.contains_key(n));
            if g.contains_key(n) { assert(g[n].is_empty()==g[n].subset_of(Set::empty())); }
        });
    }

    proof fn positive_children(g:Edges,seen:Set<Name>,c:Degrees,live:Set<Name>,links:Links,p:Name)
        requires wave(g,seen,c,live),live.contains(p),reverse_edges(g,g.dom(),links),
        ensures positive(c,kids(links,p)),
    {
        let xs=kids(links,p);
        assert(!seen.contains(p));
        assert forall|i:int| 0<=i<xs.len() implies c.contains_key(#[trigger] xs[i]) && c[xs[i]]>0 by {
            let k=xs[i];
            assert(xs.contains(k));
            assert(g.contains_key(k));
            assert(g[k].difference(seen).contains(p));
            if c[k]==0 { g[k].difference(seen).lemma_len0_is_empty(); }
        }
    }

    proof fn advance(g:Edges,seen:Set<Name>,c:Degrees,remaining:Set<Name>,ready:Set<Name>,links:Links,p:Name,
                     after:Degrees,next:Set<Name>)
        requires wave(g,seen,c,remaining.union(ready)),remaining.contains(p),remaining.disjoint(ready),
            reverse_edges(g,g.dom(),links),
            updated(c,ready,kids(links,p).to_set(),after,next),
        ensures wave(g,seen.insert(p),after,remaining.remove(p).union(next)),remaining.remove(p).disjoint(next),
    {
        let later=seen.insert(p);
        let xs=kids(links,p);
        assert(remaining.union(ready).contains(p));
        assert(!seen.contains(p));
        assert(g[p].subset_of(seen));
        assert(g.contains_key(p));
        assert forall|n:Name| #[trigger] g.contains_key(n) implies (
                after[n]==g[n].difference(later).len() && (later.contains(n) ==> g[n].subset_of(later))) by {
            assert(c.contains_key(n));
            assert(xs.contains(n)==g[n].contains(p));
            let deps=g[n].difference(seen);
            vstd::assert_sets_equal!(g[n].difference(later),deps.remove(p));
            if !deps.contains(p) { vstd::assert_sets_equal!(deps,deps.remove(p)); }
        }
        assert forall|n:Name| #[trigger] next.contains(n) implies !remaining.contains(n) by {
            if remaining.contains(n) {
                assert(remaining.union(ready).contains(n));
                assert(g[n].subset_of(seen));
                assert(!xs.contains(n));
            }
        }
        vstd::assert_sets_equal!(remaining.remove(p).union(next),frontier(g,later),n=>{
            assert(next.contains(n) == (ready.contains(n) || (xs.to_set().contains(n) && after[n]==0)));
            assert(xs.contains(n)==(g.contains_key(n) && g[n].contains(p)));
            assert(remaining.union(ready).contains(n)==frontier(g,seen).contains(n));
            if g.contains_key(n) {
                assert(after[n]==g[n].difference(later).len());
                if after[n]==0 {
                    g[n].difference(later).lemma_len0_is_empty();
                    assert forall |p:Name| #[trigger] g[n].contains(p) implies later.contains(p) by {
                        assert(!g[n].difference(later).contains(p));
                    }
                }
                if g[n].subset_of(later) {
                    vstd::assert_sets_equal!(g[n].difference(later),Set::<Name>::empty());
                    if !g[n].contains(p) { assert(g[n].subset_of(seen)); }
                }
                if seen.contains(n) {assert(g[n].subset_of(seen));assert(!g[n].contains(p));}
                if n==p {assert(!ready.contains(p));assert(!g[n].contains(p));}
                if g[n].subset_of(seen) { assert(g[n].subset_of(later)); }
                assert(g[n].subset_of(later) == (after[n]==0));
            }
            assert(remaining.remove(p).union(next).contains(n) == frontier(g,later).contains(n));
        });
    }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    pub(crate) open spec fn missing_edge(g:Edges, diagnostic:Option<GraphDiagnostic>)->bool {
        match diagnostic {
            Some(GraphDiagnostic::MissingEdge{importer,dependency}) =>
                g.contains_key(importer@) && g[importer@].contains(dependency@)
                    && !g.contains_key(dependency@),
            _ => false,
        }
    }

    spec fn walk(g:Edges, path:Seq<Name>)->bool {
        forall|i:int| 0<=i && i+1<path.len() ==>
            g.contains_key(#[trigger] path[i]) && g[path[i]].contains(path[i+1])
    }

    pub(crate) closed spec fn closed_cycle(g:Edges, path:Seq<Name>)->bool {
        path.len()>=2 && path.first()==path.last() && walk(g,path)
    }

    spec fn blocked(g:Edges,c:Degrees)->bool {
        &&& c.dom()==g.dom()
        &&& exists|n:Name| #[trigger] g.contains_key(n) && c[n]>0
        &&& forall|n:Name| #[trigger] g.contains_key(n) && c[n]>0 ==>
            exists|p:Name| #[trigger] g[n].contains(p) && g.contains_key(p) && c[p]>0
    }

    proof fn blocked_at_empty_frontier(g:Edges,seen:Set<Name>,c:Degrees)
        requires wave(g,seen,c,Set::empty()), valid(g,g.dom()), seen!=g.dom(),
        ensures blocked(g,c),
    {
        if !(exists|n:Name| #[trigger] g.contains_key(n) && !seen.contains(n)) {
            vstd::assert_sets_equal!(seen,g.dom());
        }
        let n=choose|n:Name| g.contains_key(n) && !seen.contains(n);
        assert(!frontier(g,seen).contains(n));
        assert(!g[n].subset_of(seen));
        let p=choose|p:Name| g[n].contains(p) && !seen.contains(p);
        assert(g[n].difference(seen).contains(p));
        if c[n]==0 {g[n].difference(seen).lemma_len0_is_empty();}
        assert(exists|k:Name| #[trigger] g.contains_key(k) && c[k]>0);
        assert forall|k:Name| #[trigger] g.contains_key(k) && c[k]>0 implies
            exists|p:Name| #[trigger] g[k].contains(p) && g.contains_key(p) && c[p]>0 by {
            if g[k].subset_of(seen) {
                vstd::assert_sets_equal!(g[k].difference(seen),Set::<Name>::empty());
            }
            let p=choose|p:Name| g[k].contains(p) && !seen.contains(p);
            assert(g.contains_key(p));
            assert(!frontier(g,seen).contains(p));
            assert(!g[p].subset_of(seen));
            let q=choose|q:Name| g[p].contains(q) && !seen.contains(q);
            assert(g[p].difference(seen).contains(q));
            if c[p]==0 {g[p].difference(seen).lemma_len0_is_empty();}
        }
    }

    pub(crate) closed spec fn result_for(g:Edges,out:ScheduleResult<Vec<Names>>)->bool {
        if !valid(g,g.dom()) {out == Err::<Vec<Names>,&str>("unknown compiler dependency")}
        else {
            match out {
                Ok(levels) => layered(g,levels.deep_view()) && done(levels.deep_view())==g.dom(),
                Err(error) => error=="cyclic compiler schedule" &&
                    exists |partial:Layers| #[trigger] layered(g,partial) &&
                        done(partial)!=g.dom() && frontier(g,done(partial)).is_empty(),
            }
        }
    }

    proof fn extend_order(g:Edges,ls:Layers,level:Set<Name>)
        requires layered(g,ls), done(ls).subset_of(g.dom()), level==frontier(g,done(ls)), !level.is_empty(),
        ensures layered(g,ls.push(level)), done(ls.push(level))==done(ls).union(level),
            done(ls).len()+level.len() == done(ls.push(level)).len() <= g.len(),
    {
        assert(ls.push(level).drop_last()==ls);
        assert(level.disjoint(done(ls)));
        assert(done(ls).disjoint(level));
        vstd::set_lib::lemma_set_disjoint_lens(done(ls),level);
        vstd::set_lib::lemma_len_subset(done(ls).union(level),g.dom());
    }

    proof fn completed_fronts(g:Edges,levels:Vec<Names>)
        requires valid(g,g.dom()),layered(g,levels.deep_view()),
            done(levels.deep_view()).subset_of(g.dom()),done(levels.deep_view()).len()==g.len(),
        ensures result_for(g,Ok::<Vec<Names>,&str>(levels)),
            forall|i:int| 0<=i<levels.len() ==> (#[trigger] levels@[i]).deep_view().subset_of(g.dom()),
    {
        vstd::set_lib::lemma_subset_equality(done(levels.deep_view()),g.dom());
        assert forall|i:int| 0<=i<levels.len() implies
            (#[trigger] levels@[i]).deep_view().subset_of(g.dom()) by {
            prefix(g,levels.deep_view(),i);
            assert(levels.deep_view()[i]==levels@[i].deep_view());
        }
    }

    proof fn unfinished_fronts(g:Edges,levels:Layers,c:Degrees)
        requires valid(g,g.dom()),layered(g,levels),done(levels)!=g.dom(),
            wave(g,done(levels),c,Set::empty()),
        ensures result_for(g,Err::<Vec<Names>,&str>("cyclic compiler schedule")),blocked(g,c),
    {
        blocked_at_empty_frontier(g,done(levels),c);
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires counts.deep_view().dom()==graph.deep_view().dom(),
        ensures
        match out {
            Some(n)=>graph.deep_view().contains_key(n@) && counts.deep_view()[n@]>0,
            None=>forall|n:Name| #[trigger] graph.deep_view().contains_key(n) ==> counts.deep_view()[n]==0,
        },
    ))]
    fn first_blocked<'a, T: ScheduleOps>(graph: &'a Graph, counts: &Counts) -> Option<&'a String> {
        let mut rows = T::entries(graph);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                counts.deep_view().dom()==graph.deep_view().dom(),
                rows_of(rows.remaining()).dom().subset_of(graph.deep_view().dom()),
                forall|n:Name| #[trigger] graph.deep_view().contains_key(n) && counts.deep_view()[n]>0
                    ==> rows_of(rows.remaining()).contains_key(n),
            decreases rows.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<RowList> = verus_exec_expr!(Ghost(rows.remaining()));
            let Some((name, _)) = rows.next() else {
                return None;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(rows_of(before@)==rows_of(rows.remaining()).insert(name@,before@[0].1.deep_view()));
                assert(graph.deep_view().contains_key(name@));
                assert(rows_of(rows.remaining()).dom().subset_of(rows_of(before@).dom()));
            }
            if T::ordinal(counts, name) != 0 {
                return Some(name);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires deps.deep_view().subset_of(counts.deep_view().dom()),
        ensures
        match out {
            Some(p)=>deps.deep_view().contains(p@) && counts.deep_view()[p@]>0,
            None=>forall|p:Name| #[trigger] deps.deep_view().contains(p) ==> counts.deep_view()[p]==0,
        },
    ))]
    fn blocked_parent<'a, T: ScheduleOps>(deps: &'a Names, counts: &Counts) -> Option<&'a String> {
        let mut parents = T::keys(deps);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant names_of(parents.remaining()).subset_of(deps.deep_view()),
                deps.deep_view().subset_of(counts.deep_view().dom()),
                forall|p:Name| #[trigger] deps.deep_view().contains(p) && counts.deep_view()[p]>0
                    ==> names_of(parents.remaining()).contains(p),
            decreases parents.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(parents.remaining()));
            let Some(parent) = parents.next() else {
                return None;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(before@)==names_of(parents.remaining()).insert(parent@));
                assert(deps.deep_view().contains(parent@));
            }
            if T::ordinal(counts, parent) != 0 {
                return Some(parent);
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires start<path.len(),
        ensures
        out.deep_view()==path.deep_view().skip(start as int).push(path.deep_view()[start as int]),
    ))]
    fn close_path(path: &[&String], start: usize) -> Vec<String> {
        let mut cycle = Vec::new();
        let mut i = start;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant start<=i<=path.len(),
                cycle.deep_view()==path.deep_view().subrange(start as int,i as int),
            decreases path.len()-i,
        ))]
        while i < path.len() {
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(cycle.deep_view()));
            cycle.push(String::clone(path[i]));
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(cycle.deep_view(),prior@.push(path.deep_view()[i as int]));
                vstd::assert_seqs_equal!(cycle.deep_view(),path.deep_view().subrange(start as int,i+1));
            }
            i += 1;
        }
        let first = String::clone(path[start]);
        #[cfg(verus_keep_ghost)]
        let prior: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(cycle.deep_view()));
        cycle.push(first);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(prior@,path.deep_view().skip(start as int));
            vstd::assert_seqs_equal!(cycle.deep_view(),prior@.push(path.deep_view()[start as int]));
        }
        cycle
    }

    // Walk only unscheduled dependencies from the existing counts. Emit the
    // repeated suffix, excluding any prefix merely blocked by that cycle.
    #[cfg_attr(verus_keep_ghost,verus_spec(out=>
        requires valid(graph.deep_view(),graph.deep_view().dom()), blocked(graph.deep_view(),counts.deep_view()),
        ensures
        match out {
            Some(path)=>closed_cycle(graph.deep_view(),path.deep_view()),
            None=>false,
        },
    ))]
    fn cycle_path<T: ScheduleOps>(graph: &Graph, counts: &Counts) -> Option<Vec<String>> {
        let mut current = first_blocked::<T>(graph, counts)?;
        let mut path = Vec::<&String>::new();
        let mut positions = Counts::new();
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(*graph);
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(positions);
            assert(positions.deep_view().dom().is_empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant valid(graph.deep_view(),graph.deep_view().dom()),
                blocked(graph.deep_view(),counts.deep_view()),
                graph.deep_view().contains_key(current@),counts.deep_view()[current@]>0,
                positions.deep_view().dom().subset_of(graph.deep_view().dom()),
                forall|n:Name| #[trigger] positions.deep_view().contains_key(n) ==>
                    positions.deep_view()[n]<path.len() && path.deep_view()[positions.deep_view()[n] as int]==n,
                walk(graph.deep_view(),path.deep_view().push(current@)),
            decreases graph.deep_view().dom().difference(positions.deep_view().dom()).len(),
        ))]
        loop {
            if let Some(start) = T::owner_index(&positions, current) {
                let cycle = close_path(&path, start);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let p=path.deep_view();
                    let c=cycle.deep_view();
                    let full=p.push(current@);
                    assert(p[start as int]==current@);
                    assert(walk(graph.deep_view(),full));
                    assert(c.len()>=2 && c.first()==c.last());
                    assert forall|i:int| 0<=i && i+1<c.len() implies
                        (#[trigger] c[i])==full[(start as int)+i] && c[i+1]==full[(start as int)+i+1] by {
                        if i+1==c.len()-1 {assert(full.last()==current@);}
                    }
                    assert forall|i:int| 0<=i && i+1<c.len() implies
                        graph.deep_view().contains_key(#[trigger] c[i])
                        && graph.deep_view()[c[i]].contains(c[i+1]) by {
                        let at=(start as int)+i;
                        assert(0<=at && at+1<full.len());
                        assert(c[i]==full[at] && c[i+1]==full[at+1]);
                    }
                    assert(walk(graph.deep_view(),c));
                }
                return Some(cycle);
            }
            #[cfg(verus_keep_ghost)]
            let prior: Ghost<(Seq<Name>,Degrees)> =
                verus_exec_expr!(Ghost((path.deep_view(),positions.deep_view())));
            T::set_count(&mut positions, current, path.len());
            path.push(current);
            #[cfg(verus_keep_ghost)]
            proof! {
                let g=graph.deep_view();
                assert(g.dom().contains(current@));
                assert(g[current@].subset_of(counts.deep_view().dom()));
                assert(exists|p:Name| #[trigger] g[current@].contains(p) && g.contains_key(p) && counts.deep_view()[p]>0);
            }
            let parent = blocked_parent::<T>(T::parents(graph, current), counts)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                let p=path.deep_view();
                let g=graph.deep_view();
                vstd::assert_seqs_equal!(p,prior@.0.push(current@));
                assert(g[current@].contains(parent@));
                assert forall|n:Name| #[trigger] positions.deep_view().contains_key(n) implies
                    positions.deep_view()[n]<p.len() && p[positions.deep_view()[n] as int]==n by {
                    if n==current@ {
                        assert(positions.deep_view()[n]==prior@.0.len());
                    } else {
                        assert(prior@.1.contains_key(n));
                        assert(p[positions.deep_view()[n] as int]==prior@.0[prior@.1[n] as int]);
                    }
                }
                assert forall|i:int| 0<=i && i+1<p.push(parent@).len() implies
                    g.contains_key(#[trigger] p.push(parent@)[i]) &&
                        g[p.push(parent@)[i]].contains(p.push(parent@)[i+1]) by {
                    if i+1<p.len() {assert(walk(g,p));}
                    else {assert(p.last()==current@);}
                }
                let remaining=g.dom().difference(prior@.1.dom());
                assert(remaining.contains(current@));
                vstd::assert_sets_equal!(g.dom().difference(positions.deep_view().dom()),remaining.remove(current@));
            }
            current = parent;
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        result_for(graph.deep_view(),out),
        out is Ok ==> *final(diagnostic)==*old(diagnostic),
        out == Err::<Vec<Names>,&str>("unknown compiler dependency") ==>
            missing_edge(graph.deep_view(),*final(diagnostic)),
        out == Err::<Vec<Names>,&str>("cyclic compiler schedule") ==>
            match *final(diagnostic) {
                Some(GraphDiagnostic::Cycle{path})=>closed_cycle(graph.deep_view(),path.deep_view()),
                _=>false,
            },
        out matches Ok(levels) ==> forall|i:int| 0<=i<levels.len() ==>
            (#[trigger] levels@[i]).deep_view().subset_of(graph.deep_view().dom()),
    ))]
    pub(crate) fn fronts<T: ScheduleOps>(
        graph: &Graph,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> ScheduleResult<Vec<Names>> {
        let (mut counts, children, mut ready) = index::<T>(graph, diagnostic)?;
        let mut levels: Vec<Names> = Vec::new();
        let mut visited: usize = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            start(graph.deep_view(),counts.deep_view(),children.deep_view(),ready.deep_view());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                *diagnostic==*old(diagnostic),
                graph.deep_view().len()==graph.len(),valid(graph.deep_view(),graph.deep_view().dom()),
                visited==done(levels.deep_view()).len(),visited<=graph.len(),
                layered(graph.deep_view(),levels.deep_view()),
                reverse_edges(graph.deep_view(),graph.deep_view().dom(),children.deep_view()),
                wave(graph.deep_view(),done(levels.deep_view()),counts.deep_view(),ready.deep_view()),
            ensures ready.deep_view().is_empty(),
            decreases graph.len()-visited,
        ))]
        loop {
            let width = T::len(&ready);
            if width == 0 {
                break;
            }
            let level = T::take(&mut ready);
            #[cfg(verus_keep_ghost)]
            proof! {
                extend_order(graph.deep_view(),levels.deep_view(),level.deep_view());
                vstd::assert_sets_equal!(done(levels.deep_view()).union(level.deep_view().difference(level.deep_view())),done(levels.deep_view()));
                vstd::assert_sets_equal!(level.deep_view().union(ready.deep_view()),level.deep_view());
            }
            visited += width;
            let mut nodes = T::keys(&level);
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant
                    reverse_edges(graph.deep_view(),graph.deep_view().dom(),children.deep_view()),
                    unique(nodes.remaining()),names_of(nodes.remaining()).subset_of(level.deep_view()),
                    names_of(nodes.remaining()).disjoint(ready.deep_view()),
                    wave(graph.deep_view(),done(levels.deep_view()).union(level.deep_view().difference(names_of(nodes.remaining()))),
                        counts.deep_view(),names_of(nodes.remaining()).union(ready.deep_view())),
                ensures wave(graph.deep_view(),done(levels.deep_view()).union(level.deep_view()),counts.deep_view(),ready.deep_view()),
                decreases nodes.remaining().len(),
            ))]
            loop {
                #[cfg(verus_keep_ghost)]
                let before: Ghost<(Seq<&String>, Degrees, Set<Name>)> = verus_exec_expr!(Ghost((
                    nodes.remaining(),
                    counts.deep_view(),
                    ready.deep_view()
                )));
                let Some(n) = nodes.next() else {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        vstd::assert_sets_equal!(level.deep_view().difference(names_of(before@.0)),level.deep_view());
                        vstd::assert_sets_equal!(names_of(before@.0).union(ready.deep_view()),ready.deep_view());
                    }
                    break;
                };
                let next = T::next_keys(&children, n);
                #[cfg(verus_keep_ghost)]
                proof! {
                    let rem=names_of(before@.0);
                    assert(rem==names_of(nodes.remaining()).insert(n@));
                    assert(rem.union(ready.deep_view()).contains(n@));
                    positive_children(graph.deep_view(),done(levels.deep_view()).union(level.deep_view().difference(rem)),
                        counts.deep_view(),rem.union(ready.deep_view()),children.deep_view(),n@);
                }
                release::<T>(&mut counts, &mut ready, next)?;
                #[cfg(verus_keep_ghost)]
                proof! {
                    let rem=names_of(before@.0);
                    let prior=done(levels.deep_view()).union(level.deep_view().difference(rem));
                    advance(graph.deep_view(),prior,before@.1,rem,before@.2,children.deep_view(),n@,counts.deep_view(),ready.deep_view());
                    assert(!names_of(nodes.remaining()).contains(n@));
                    vstd::assert_sets_equal!(rem.remove(n@),names_of(nodes.remaining()));
                    vstd::assert_sets_equal!(prior.insert(n@),done(levels.deep_view()).union(level.deep_view().difference(names_of(nodes.remaining()))));
                }
            }
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Layers> = verus_exec_expr!(Ghost(levels.deep_view()));
            levels.push(level);
            #[cfg(verus_keep_ghost)]
            proof! {assert(levels.deep_view()==prev@.push(level.deep_view()));}
        }
        if visited != graph.len() {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(layered(graph.deep_view(),levels.deep_view()));
                assert(done(levels.deep_view()) != graph.deep_view().dom());
                unfinished_fronts(graph.deep_view(),levels.deep_view(),counts.deep_view());
            }
            if let Some(path) = cycle_path::<T>(graph, &counts) {
                *diagnostic = Some(GraphDiagnostic::Cycle { path });
            }
            return Err("cyclic compiler schedule");
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            completed_fronts(graph.deep_view(),levels);
        }
        Ok(levels)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    // Standard collections expose their values by String content. The verified
    // callers perform the edge checks, decrements and grouping decisions.
    pub(crate) trait ScheduleOps: Sized {

        spec fn positions_of(ids:Set<usize>)->Seq<usize>;
        spec fn graph_names(graph:&Graph)->Seq<&String>;
        type Sorted;
        spec fn rest(it:&Self::Sorted)->Seq<Name>;
        spec fn ascending(keys:Set<Name>)->Seq<Name>;
        spec fn first_of(keys:Set<Name>)->Option<Name>;
        spec fn ordered(keys:&Names)->Seq<&String>;
        fn ceil(n:usize,d:usize) -> (r: usize)
            requires d>0, ensures r==(n+d-1)/(d as int);
        fn keys(set:&Names) -> (r: std::collections::btree_set::Iter<'_,String>)
            ensures r.remaining()==Self::ordered(set), names_of(r.remaining()) == set.deep_view(), unique(r.remaining()), set.len()==set.deep_view().len();
        fn entries(g:&Graph) -> (r: std::collections::btree_map::Iter<'_,String,Names>)
            ensures rows_of(r.remaining()) == g.deep_view(), distinct_rows(r.remaining()), g.deep_view().len()==g.len();
        fn has(graph:&Graph,key:&String) -> (r: bool)
            ensures r == graph.deep_view().contains_key(key@);
        fn insert(set:&mut Names,key:&String) -> (r: ())
            ensures final(set).deep_view()==old(set).deep_view().insert(key@), final(set).len()==final(set).deep_view().len();
        fn set_count<'a>(counts:&mut Counts<'a>,key:&'a String,value:usize) -> (r: ())
            ensures final(counts).deep_view()==old(counts).deep_view().insert(key@,value);
        fn link<'a>(children:&mut Children<'a>,parent:&'a String,child:&'a String) -> (r: ())
            ensures final(children).deep_view()==old(children).deep_view().insert(parent@,kids(old(children).deep_view(),parent@).push(child@));
        fn counter<'a,'b>(counts:&'a mut Counts<'b>,key:&String) -> (r: Option<&'a mut usize>)
            ensures match r {Some(v) => old(counts).deep_view().contains_key(key@) && *v==old(counts).deep_view()[key@] && final(counts).deep_view()==old(counts).deep_view().insert(key@,*final(v)), None => !old(counts).deep_view().contains_key(key@)};
        fn next_keys<'a,'b>(rows:&'a Children<'b>,key:&String) -> (r: &'a [&'b String])
            ensures r.deep_view()==kids(rows.deep_view(),key@);
        fn len(set:&Names) -> (r: usize)
            ensures r==set.deep_view().len();
        fn take(set:&mut Names) -> (r: Names)
            ensures r==*old(set),final(set).deep_view()==Set::<Name>::empty();
        fn intersect(left:&Names,right:&Names) -> (r: Names)
            ensures r.deep_view()==left.deep_view().intersect(right.deep_view());
        fn first(keys:&Names) -> (r: Option<&String>)
            ensures anchor_name(r)==Self::first_of(keys.deep_view()), anchored(keys.deep_view(),r);
        fn contains(keys:&Names,key:&String) -> (r: bool)
            ensures r==keys.deep_view().contains(key@);
        fn equal(a:&String,b:&String) -> (r: bool)
            ensures r==(a@==b@);
        fn parents<'a>(graph:&'a Graph,key:&String) -> (r: &'a Names)
            requires graph.deep_view().contains_key(key@), ensures r.deep_view()==graph.deep_view()[key@];
        fn edge<'a>(graph:&'a mut Graph,key:&String) -> (r: &'a mut Names)
            ensures r.deep_view()==prior(old(graph).deep_view(),key@), final(graph).deep_view()==old(graph).deep_view().insert(key@,final(r).deep_view());
        fn insert_owned(set:&mut Names,key:String) -> (r: ())
            ensures final(set).deep_view()==old(set).deep_view().insert(key@);
        fn into_keys(keys:Names) -> (r: Self::Sorted)
            ensures Self::rest(&r)==Self::ascending(keys.deep_view()), Self::rest(&r).len()==keys.deep_view().len(), Self::rest(&r).to_set()==keys.deep_view(), Self::rest(&r).no_duplicates();
        fn chunk(it:&mut Self::Sorted,n:usize) -> (r: Names)
            requires n<=Self::rest(old(it)).len(), ensures r.deep_view()==Self::rest(old(it)).take(n as int).to_set(), Self::rest(final(it))==Self::rest(old(it)).skip(n as int);
        fn remove(ready:&mut Names,key:&String) -> (r: bool)
            ensures r==old(ready).deep_view().contains(key@),final(ready).deep_view()==old(ready).deep_view().remove(key@);
        fn extend(keys:&mut Names,other:Names) -> (r: ())
            ensures final(keys).deep_view()==old(keys).deep_view().union(other.deep_view());
        fn copy(keys:&Names) -> (r: Names)
            ensures r.deep_view()==keys.deep_view();
        fn sorted_names(graph:&Graph) -> (r: Vec<&String>)
            ensures names_of(r@)==graph.deep_view().dom(),unique(r@),r@==Self::graph_names(graph);
        fn subset(left:&Names,right:&Names) -> (r: bool)
            ensures r==left.deep_view().subset_of(right.deep_view());
        fn mask<'a>(closure:&'a Closures,key:&String) -> (r: &'a Mask)
            requires closure.deep_view().contains_key(key@), ensures r.0@==closure.deep_view()[key@];
        fn borrowed_extend(row:&mut Names,deps:&Names) -> (r: ())
            ensures final(row).deep_view()==old(row).deep_view().union(deps.deep_view());
        fn ordinals<'a>(names:&[&'a String]) -> (r: Counts<'a>)
            requires unique(names@), ensures r.deep_view().dom()==names_of(names@),forall|i:int| 0<=i<names.len() ==> r.deep_view()[#[trigger] names@[i]@]==i;
        fn ordinal(ord:&Counts,n:&String) -> (r: usize)
            requires ord.deep_view().contains_key(n@), ensures r==ord.deep_view()[n@];
        fn next_name(it:&mut Self::Sorted) -> (r: Option<String>)
            ensures match r {Some(n)=>Self::rest(old(it)).len()>0 && Self::rest(old(it))[0]==n@ && Self::rest(final(it))==Self::rest(old(it)).drop_first(), None=>Self::rest(old(it)).len()==0};
        fn save_mask(closure:&mut Closures,n:&String,mask:Mask) -> (r: ())
            ensures final(closure).deep_view()==old(closure).deep_view().insert(n@,mask.0@);
        fn save_parents(parents:&mut Graph,n:String,cold:Names) -> (r: ())
            ensures final(parents).deep_view()==old(parents).deep_view().insert(n@,cold.deep_view());
        fn save_identity(identities:&mut Identities,n:&String,id:String) -> (r: ())
            ensures final(identities).deep_view()==old(identities).deep_view().insert(n@,id@);
        fn same_set(a:&Names,b:&Names) -> (r: bool)
            ensures r==(a.deep_view()==b.deep_view());
        fn owner_index(owners:&Counts,n:&String) -> (r: Option<usize>)
            ensures r==if owners.deep_view().contains_key(n@) {Some(owners.deep_view()[n@])} else {None};
        fn candidate(ids:&mut Candidates,index:usize) -> (r: ())
            ensures final(ids)@==old(ids)@.insert(index);
        fn positions(ids:&Candidates) -> (r: std::collections::btree_set::Iter<'_,usize>)
            ensures r.remaining().unref().to_set()==ids@, r.remaining().unref()==Self::positions_of(ids@);
        fn disjoint(a:&Names,b:&Names) -> (r: bool)
            ensures r==a.deep_view().disjoint(b.deep_view());
        fn successors(count:usize) -> (r: Vec<Names>)
            ensures r.len()==count, forall |j:int| 0<=j<count ==> (#[trigger] r@[j]).deep_view()==Set::<Name>::empty();
    }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait ScheduleOps: Sized {
        type Sorted;
        fn ceil(n: usize, d: usize) -> usize;
        fn keys(set: &Names) -> std::collections::btree_set::Iter<'_, String>;
        fn entries(g: &Graph) -> std::collections::btree_map::Iter<'_, String, Names>;
        fn has(graph: &Graph, key: &String) -> bool;
        fn insert(set: &mut Names, key: &String) -> ();
        fn set_count<'a>(counts: &mut Counts<'a>, key: &'a String, value: usize) -> ();
        fn link<'a>(children: &mut Children<'a>, parent: &'a String, child: &'a String) -> ();
        fn counter<'a, 'b>(counts: &'a mut Counts<'b>, key: &String) -> Option<&'a mut usize>;
        fn next_keys<'a, 'b>(rows: &'a Children<'b>, key: &String) -> &'a [&'b String];
        fn len(set: &Names) -> usize;
        fn take(set: &mut Names) -> Names;
        fn intersect(left: &Names, right: &Names) -> Names;
        fn first(keys: &Names) -> Option<&String>;
        fn contains(keys: &Names, key: &String) -> bool;
        fn equal(a: &String, b: &String) -> bool;
        fn parents<'a>(graph: &'a Graph, key: &String) -> &'a Names;
        fn edge<'a>(graph: &'a mut Graph, key: &String) -> &'a mut Names;
        fn insert_owned(set: &mut Names, key: String) -> ();
        fn into_keys(keys: Names) -> Self::Sorted;
        fn chunk(it: &mut Self::Sorted, n: usize) -> Names;
        fn remove(ready: &mut Names, key: &String) -> bool;
        fn extend(keys: &mut Names, other: Names) -> ();
        fn copy(keys: &Names) -> Names;
        fn sorted_names(graph: &Graph) -> Vec<&String>;
        fn subset(left: &Names, right: &Names) -> bool;
        fn mask<'a>(closure: &'a Closures, key: &String) -> &'a Mask;
        fn borrowed_extend(row: &mut Names, deps: &Names) -> ();
        fn ordinals<'a>(names: &[&'a String]) -> Counts<'a>;
        fn ordinal(ord: &Counts, n: &String) -> usize;
        fn next_name(it: &mut Self::Sorted) -> Option<String>;
        fn save_mask(closure: &mut Closures, n: &String, mask: Mask) -> ();
        fn save_parents(parents: &mut Graph, n: String, cold: Names) -> ();
        fn save_identity(identities: &mut Identities, n: &String, id: String) -> ();
        fn same_set(a: &Names, b: &Names) -> bool;
        fn owner_index(owners: &Counts, n: &String) -> Option<usize>;
        fn candidate(ids: &mut Candidates, index: usize) -> ();
        fn positions(ids: &Candidates) -> std::collections::btree_set::Iter<'_, usize>;
        fn disjoint(a: &Names, b: &Names) -> bool;
        fn successors(count: usize) -> Vec<Names>;
    }

    #[cfg(not(verus_keep_ghost))]
    impl ScheduleOps for Graph {
        type Sorted = std::collections::btree_set::IntoIter<String>;
        // verus-boundary 56966a350d08548ee661a70a513399daf5fdbed306ff8f85dbe53b5e4e65533f Use std usize::div_ceil with a verified positive divisor.
        fn ceil(n: usize, d: usize) -> usize {
            n.div_ceil(d)
        }
        // verus-boundary 8ff4c78452cb922f445cb98b083b11f1b7d20c61eeec84aac9c28b2048f4267f Observe std BTreeSet iteration exactly once per String value.
        fn keys(set: &Names) -> std::collections::btree_set::Iter<'_, String> {
            set.iter()
        }
        // verus-boundary 385f2ed1a91367129c5eee1911f4dd10c67c4dcd59d7772325eb0dd78ce4c115 Observe std BTreeMap entries with their original dependency sets and unique String keys.
        fn entries(g: &Graph) -> std::collections::btree_map::Iter<'_, String, Names> {
            g.iter()
        }
        // verus-boundary 1bd270821a986c899624f2be08850c324085bd16a7c1f9118026f88f011b7cce Observe std map membership by String content.
        fn has(graph: &Graph, key: &String) -> bool {
            graph.contains_key(key)
        }
        // verus-boundary 17402cfb73010f6b3082e6c44aea33da91a202738976c8f205fca8e1ef79917b Observe insertion of one cloned String in the std set.
        fn insert(set: &mut Names, key: &String) -> () {
            set.insert(key.clone());
        }
        // verus-boundary c10b2ee0dcaf139f2650ce7e981a3d036ef1a655aa6f098084f725aca83abeec Assume std map insertion associates the supplied count with its borrowed key.
        fn set_count<'a>(counts: &mut Counts<'a>, key: &'a String, value: usize) -> () {
            counts.insert(key, value);
        }
        // verus-boundary 3b381f5d690cea025109fe26e2bc9e298b1206346ac8fcca3faae39d582b9bb3 Assume std entry/or_default appends one borrowed child to the specified parent list.
        fn link<'a>(children: &mut Children<'a>, parent: &'a String, child: &'a String) -> () {
            children.entry(parent).or_default().push(child);
        }
        // verus-boundary ba262a292fd7742f38f1eb66a61cf438e305d8a1a1cd9cbe9cad7a47f620d7bb Borrow one std map element by String content, preserving all other counts.
        fn counter<'a, 'b>(counts: &'a mut Counts<'b>, key: &String) -> Option<&'a mut usize> {
            counts.get_mut(key)
        }
        // verus-boundary f5bfcc5fb23425cb1b9e6b096e6bc3d0adff5875de76a6319242e7b3fa4ef9ff Observe an optional std adjacency row as a borrowed slice, empty if absent.
        fn next_keys<'a, 'b>(rows: &'a Children<'b>, key: &String) -> &'a [&'b String] {
            rows.get(key).map(Vec::as_slice).unwrap_or_default()
        }
        // verus-boundary 5ee9de8e33247598fe2ea957e92fd31a259e52c9f6e5f40120462c9917be3b2d Use std BTreeSet cardinality by String content.
        fn len(set: &Names) -> usize {
            set.len()
        }
        // verus-boundary edb4ae5cd4f291416734445338cad622a96be4b43f9cc99663eb65339ff99a59 Use std mem::take to move out the set and leave the empty default.
        fn take(set: &mut Names) -> Names {
            std::mem::take(set)
        }
        // verus-boundary c2687793174e716d8d3ece28b03a025f3c580b644815ee79ca5c62581b800af1 Observe std BTreeSet intersection as a set of String values.
        fn intersect(left: &Names, right: &Names) -> Names {
            left.intersection(right).cloned().collect()
        }
        // verus-boundary 63c56ee473696614323a5c25324ffe7baa3970431bc1bb3e048d3c2be895df47 Observe the first String key in std BTreeSet order, absent only for the empty set.
        fn first(keys: &Names) -> Option<&String> {
            keys.first()
        }
        // verus-boundary 2b1d0e1e85b15315890ccec3e360c55253cf05d3b7ec6fb3514e5e789f0ea1e6 Use std BTreeSet membership by String content.
        fn contains(keys: &Names, key: &String) -> bool {
            keys.contains(key)
        }
        // verus-boundary 0023cd5a16e012b5981407c297eb6264b16a8d2f30afcd2e39bc386eb92049ba Use std String equality on borrowed values.
        fn equal(a: &String, b: &String) -> bool {
            a == b
        }
        // verus-boundary 408b8d472dfb144b4b3bee9e2f1df4b9f9a3d53c558e973d54a7787ee79a81b0 Read the dependency row for the proven std BTreeMap key.
        fn parents<'a>(graph: &'a Graph, key: &String) -> &'a Names {
            &graph[key]
        }
        // verus-boundary b48e26aa8d28bcb29938b42c3c36732eb8fc7cc0c6ea1d19d9e29b4e0490ff03 Borrow or default the requested std BTreeMap entry, preserving other rows.
        fn edge<'a>(graph: &'a mut Graph, key: &String) -> &'a mut Names {
            graph.entry(key.clone()).or_default()
        }
        // verus-boundary 436cda06955cb1364048e5ca9d4423d47ea9a580fa5547d18304afb7f35f5921 Observe std BTreeSet insertion of an owned String.
        fn insert_owned(set: &mut Names, key: String) -> () {
            set.insert(key);
        }
        // verus-boundary 3f08650b69982d334e4df98396a920405c0e86cf1d806780165800116300f8b7 Observe std BTreeSet owned iteration in ascending order without duplicate String keys.
        fn into_keys(keys: Names) -> Self::Sorted {
            keys.into_iter()
        }
        // verus-boundary acd4925f58dc81afe176ddff6bca97eceae302274f8b8bf4e1dfe7507feb3ead Collect exactly the caller-proved prefix of a std iterator and retain its tail.
        fn chunk(it: &mut Self::Sorted, n: usize) -> Names {
            it.by_ref().take(n).collect()
        }
        // verus-boundary 52315ce7045640f9ad8d4b1196c9b7d22acb354284664022c8dc74981751bcd1 Use std BTreeSet removal and its prior membership result.
        fn remove(ready: &mut Names, key: &String) -> bool {
            ready.remove(key)
        }
        // verus-boundary fbf17f752c4b7c1063f58b902974777f0c3432e38e8f10adc94d1ef929e509cc Use std BTreeSet extension to form the union of two String sets.
        fn extend(keys: &mut Names, other: Names) -> () {
            keys.extend(other);
        }
        // verus-boundary a56f5a96f7138021f40e3ee37e4267d18962add07b38524c8be46a364c41926b Clone the std BTreeSet without changing its String keys.
        fn copy(keys: &Names) -> Names {
            keys.clone()
        }
        // verus-boundary 0b8948b648803fec9d6c27dd328940078c552f97616341f36c9ddeaa40a47dbc Collect all std BTreeMap String keys once in map order.
        fn sorted_names(graph: &Graph) -> Vec<&String> {
            graph.keys().collect()
        }
        // verus-boundary 8459f19e86fd9591e6628451a7b421ec246b1fe83401879eecdd9649e21e5c4e Observe the standard BTreeSet subset relation by String value.
        fn subset(left: &Names, right: &Names) -> bool {
            left.is_subset(right)
        }
        // verus-boundary 742fde7da96f3ed310811544fec4defd9bc9fd5093b370c44783c340c67d3b34 Borrow a mask by String from the std BTreeMap after proving the dependency is present.
        fn mask<'a>(closure: &'a Closures, key: &String) -> &'a Mask {
            &closure[key]
        }
        // verus-boundary 445b0b1acc9e8d9380771f6eb8eee8f94d0ac916d37a54087875f37af29e751d Observe cloned String insertion by std BTreeSet::extend as a union with a borrowed dependency set.
        fn borrowed_extend(row: &mut Names, deps: &Names) -> () {
            row.extend(deps.iter().cloned());
        }
        // verus-boundary 1d9681ad52c6d1b3eadfb63bbff918bd70536745d85f70b11f7c913b5d8134df Enumerate the unique borrowed names in vector order and collect each position in a std BTreeMap.
        fn ordinals<'a>(names: &[&'a String]) -> Counts<'a> {
            names.iter().enumerate().map(|(i, n)| (*n, i)).collect()
        }
        // verus-boundary 541dec1603e1ae8c350404351a64cf8fa537c27ea1bdb38f39259be6615035c9 Read a std map position for a previously enumerated name.
        fn ordinal(ord: &Counts, n: &String) -> usize {
            ord[n]
        }
        // verus-boundary 85d9089231262ef9ab2abbcbe21f3ba9c4d3e5b588e4d504f31c3e384a220321 Observe the next owned String and remaining order of std BTreeSet::IntoIter.
        fn next_name(it: &mut Self::Sorted) -> Option<String> {
            it.next()
        }
        // verus-boundary 4a7c4ddd0d1dfbd1cb9c30db4471eea3d62da8194552a38c42bb4484442607bb Bind one owned mask to its cloned String key with std BTreeMap insertion.
        fn save_mask(closure: &mut Closures, n: &String, mask: Mask) -> () {
            closure.insert(n.clone(), mask);
        }
        // verus-boundary d2281a77fa7bd1a29851ae2c58f2f6e97e3c3a3e8220141f36e5610d5c418d83 Move one resolved set and its name into a std BTreeMap.
        fn save_parents(parents: &mut Graph, n: String, cold: Names) -> () {
            parents.insert(n, cold);
        }
        // verus-boundary 2ce0eefb6192551f7e2da10a56a7bfa1a0ed53c86d6ac5971b57295be428a85f Insert the external digest under the cloned key in a std BTreeMap.
        fn save_identity(identities: &mut Identities, n: &String, id: String) -> () {
            identities.insert(n.clone(), id);
        }
        // verus-boundary f0f6aba69a329763111361c2e69d3d8d059a146756f91fd2ff19ed6abd821ea6 Observe standard BTreeSet equality by String value.
        fn same_set(a: &Names, b: &Names) -> bool {
            a == b
        }
        // verus-boundary 4c7b38e359372a627a77a5793dc0f8413db0e88e069b806184025e6c2b22fc91 Look up an optional group ordinal in the std map by its member name.
        fn owner_index(owners: &Counts, n: &String) -> Option<usize> {
            owners.get(n).copied()
        }
        // verus-boundary fde825f7ee8fe1c59b8c88870c92c33fddd65c0abf6fc0d9a9bc3ed00a591e5b Insert a group index in the std BTreeSet.
        fn candidate(ids: &mut Candidates, index: usize) -> () {
            ids.insert(index);
        }
        // verus-boundary 8032117c7167b879f807d8925f2088f7d0276edd5e3fdd1a09b3ec7f5e1f0b99 Observe the borrowed std BTreeSet indices once in ascending order.
        fn positions(ids: &Candidates) -> std::collections::btree_set::Iter<'_, usize> {
            ids.iter()
        }
        // verus-boundary 89209f23617de64249437d40240ee23b0af005a9a518d26cfcd72f3386dcc539 Observe std BTreeSet disjointness by String content for the checked basis and members.
        fn disjoint(a: &Names, b: &Names) -> bool {
            a.is_disjoint(b)
        }
        // verus-boundary a2e91666e8b298788523aa0c7c766ea6c2f1be70e17c243a5b6138ac0a74fb50 Allocate a std Vec with the requested number of empty BTreeSets.
        fn successors(count: usize) -> Vec<Names> {
            vec![Names::new(); count]
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn split_count(width:int, workers:usize, reserved:bool) -> int {
        let capacity = if workers <= 1 {1int} else if reserved {workers-1} else {workers as int};
        let allocated = if width < capacity {width} else {capacity};
        let minimum = (width + 31) / 32;
        if allocated < minimum {minimum} else {allocated}
    }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(count =>
        requires width>0,
        ensures count == split_count(width as int,workers,reserved),
            1<=count<=width, width<=32*count,
    ))]
    fn parts<T: ScheduleOps>(width: usize, workers: usize, reserved: bool) -> usize {
        width.min(slots(workers, reserved)).max(T::ceil(width, 32))
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(pair =>
        requires 1<=count<=width, width<=32*count,
        ensures
            pair.0 == width/count, pair.1 == width%count,
            count*pair.0 + pair.1 == width, pair.1<count,
            1<=pair.0<=32, pair.1>0 ==> pair.0<32,
    ))]
    fn sizes(width: usize, count: usize) -> (usize, usize) {
        #[cfg(verus_keep_ghost)]
        proof! {
            use vstd::arithmetic::div_mod::*;
            let n=width as int;
            let d=count as int;
            lemma_div_non_zero(n,d);
            lemma_div_is_ordered(n,d*32,d);
            lemma_div_multiples_vanish(32,d);
            lemma_fundamental_div_mod(n,d);
            if n/d==32 {assert(n%d==0);}
        }
        (width / count, width % count)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(size =>
        requires 1<=base<=32, extra>0 ==> base<32,
        ensures 1<=size<=32, size==if i<extra {base+1} else {base as int},
    ))]
    fn group_size(base: usize, extra: usize, i: usize) -> usize {
        base + if i < extra { 1 } else { 0 }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    pub(crate) closed spec fn anchor_name(anchor:Option<&String>) -> Option<Name> {
        match anchor {Some(n)=>Some(n@), None=>None}
    }

    pub(crate) closed spec fn anchored(f:Set<Name>,anchor:Option<&String>)->bool {
        match anchor {Some(n)=>f.contains(n@), None=>f.is_empty()}
    }

    spec fn representative(f:Set<Name>,anchor:Option<Name>,key:Name)->Name {
        if f.contains(key) { anchor->Some_0 } else {key}
    }

    pub(crate) closed spec fn prior(g:Edges,k:Name)->Set<Name> {
        if g.contains_key(k) {g[k]} else {Set::empty()}
    }

    spec fn folded(deps:Set<Name>,f:Set<Name>,anchor:Option<Name>,k:Name)->Set<Name> {
        deps.map(|p:Name| representative(f,anchor,p)).remove(k)
    }

    spec fn collapse(names:Seq<&String>,parents:Edges,f:Set<Name>,a:Option<Name>,g:Edges)->Edges
        decreases names.len()
    {
        if names.len()==0 {g} else {
            let n=names[0]@;
            let k=representative(f,a,n);
            let deps=prior(g,k).union(folded(parents[n],f,a,k));
            collapse(names.drop_first(),parents,f,a,g.insert(k,deps))
        }
    }

    proof fn folded_step(deps:Set<Name>,p:Name,f:Set<Name>,anchor:Option<Name>,k:Name)
        ensures folded(deps.insert(p),f,anchor,k) ==
            if representative(f,anchor,p)==k {folded(deps,f,anchor,k)}
            else {folded(deps,f,anchor,k).insert(representative(f,anchor,p))},
    {
        broadcast use {Set::lemma_map_contains,Set::lemma_set_map_insert_commute};
        vstd::assert_sets_equal!(folded(deps.insert(p),f,anchor,k),
            if representative(f,anchor,p)==k {folded(deps,f,anchor,k)}
            else {folded(deps,f,anchor,k).insert(representative(f,anchor,p))});
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(key =>
        requires anchored(foundation.deep_view(),anchor),
        ensures key@ == representative(foundation.deep_view(),anchor_name(anchor),n@),
    ))]
    fn owner<T: ScheduleOps>(foundation: &Names, anchor: Option<&String>, n: &String) -> String {
        if T::contains(foundation, n) {
            anchor.unwrap().clone()
        } else {
            n.clone()
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires anchored(foundation.deep_view(),anchor),
        ensures final(row).deep_view()==old(row).deep_view().union(folded(deps.deep_view(),foundation.deep_view(),anchor_name(anchor),key@)),
    ))]
    fn add_parents<T: ScheduleOps>(
        row: &mut Names,
        key: &String,
        deps: &Names,
        foundation: &Names,
        anchor: Option<&String>,
    ) {
        let mut it = T::keys(deps);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant anchored(foundation.deep_view(),anchor),
                row.deep_view().union(folded(names_of(it.remaining()),foundation.deep_view(),anchor_name(anchor),key@))==
                    old(row).deep_view().union(folded(deps.deep_view(),foundation.deep_view(),anchor_name(anchor),key@)),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Seq<&String>, Set<Name>)> =
                verus_exec_expr!(Ghost((it.remaining(), row.deep_view())));
            let Some(dep) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    broadcast use Set::lemma_map_contains;
                    vstd::assert_sets_equal!(row.deep_view().union(folded(names_of(before@.0),foundation.deep_view(),anchor_name(anchor),key@)),row.deep_view());
                }
                return;
            };
            let parent = owner::<T>(foundation, anchor, dep);
            if !T::equal(&parent, key) {
                T::insert_owned(row, parent);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let f=foundation.deep_view();
                let a=anchor_name(anchor);
                let rest=names_of(it.remaining());
                assert(names_of(before@.0)==rest.insert(dep@));
                folded_step(rest,dep@,f,a,key@);
                vstd::assert_sets_equal!(row.deep_view().union(folded(rest,f,a,key@)),
                    before@.1.union(folded(names_of(before@.0),f,a,key@)));
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn expanded(keys:Set<Name>,f:Set<Name>,a:Option<Name>)->Set<Name> {
        if a is Some && keys.contains(a->Some_0) {keys.union(f)} else {keys}
    }

    proof fn merged_groups(prev:Layers,rest:Layers)
        ensures done(prev+rest)==done(prev).union(done(rest)),
        decreases rest.len(),
    {
        if rest.len()==0 {
            assert(prev+rest==prev);
            vstd::assert_sets_equal!(done(prev).union(done(rest)),done(prev));
        } else {
            assert((prev+rest).drop_last()==prev+rest.drop_last());
            assert((prev+rest).last()==rest.last());
            merged_groups(prev,rest.drop_last());
            vstd::assert_sets_equal!(done(prev+rest),done(prev).union(done(rest)));
        }
    }

    proof fn domain_of_fold(names:Seq<&String>,parents:Edges,f:Set<Name>,a:Option<Name>,g:Edges)
        ensures collapse(names,parents,f,a,g).dom()==g.dom().union(names_of(names).map(|k:Name|representative(f,a,k))),
        decreases names.len(),
    {
        broadcast use {Set::lemma_map_contains,Set::lemma_set_map_insert_commute};
        if names.len()==0 {
            vstd::assert_sets_equal!(g.dom(),g.dom().union(names_of(names).map(|k:Name|representative(f,a,k))));
        } else {
            let n=names[0]@;
            let k=representative(f,a,n);
            let edge=prior(g,k).union(folded(parents[n],f,a,k));
            let updated=g.insert(k,edge);
            let rep=|x:Name|representative(f,a,x);
            domain_of_fold(names.drop_first(),parents,f,a,updated);
            assert(names_of(names).map(rep)==names_of(names.drop_first()).map(rep).insert(k));
            vstd::assert_sets_equal!(updated.dom().union(names_of(names.drop_first()).map(rep)),
                g.dom().union(names_of(names).map(rep)));
        }
    }

    proof fn expand_fold(keys:Set<Name>,f:Set<Name>,anchor:Option<&String>)
        requires anchored(f,anchor),f.subset_of(keys),
        ensures expanded(keys.map(|k:Name|representative(f,anchor_name(anchor),k)),f,anchor_name(anchor))==keys,
    {
        broadcast use Set::lemma_map_contains;
        let a=anchor_name(anchor);
        let rep=|k:Name|representative(f,a,k);
        let compact=keys.map(rep);
        if a is Some {
            assert(keys.contains(a->Some_0));
            assert(rep(a->Some_0)==a->Some_0);
            assert(compact.contains(a->Some_0));
        }
        vstd::assert_sets_equal!(expanded(compact,f,a),keys,k=>{
            if keys.contains(k) && !f.contains(k) {
                assert(rep(k)==k);assert(compact.contains(k));
            }
            if compact.contains(k) {
                let v=choose|v:Name| keys.contains(v) && rep(v)==k;
                assert(keys.contains(v));
            }
        });
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(g =>
        requires anchored(foundation.deep_view(),anchor),cold.deep_view().subset_of(parents.deep_view().dom()),
        ensures g.deep_view()==collapse(T::ordered(cold),parents.deep_view(),foundation.deep_view(),anchor_name(anchor),Map::empty()),
            g.deep_view().dom()==cold.deep_view().map(|k:Name|representative(foundation.deep_view(),anchor_name(anchor),k)),
    ))]
    fn edges<T: ScheduleOps>(
        cold: &Names,
        parents: &Graph,
        foundation: &Names,
        anchor: Option<&String>,
    ) -> Graph {
        let mut edges = Graph::new();
        let mut it = T::keys(cold);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(edges);
            vstd::assert_maps_equal!(edges.deep_view(),Map::<Name,Set<Name>>::empty());
            let a=anchor_name(anchor);
            let f=foundation.deep_view();
            let m=Map::<Name,Set<Name>>::empty();
            domain_of_fold(T::ordered(cold),parents.deep_view(),f,a,m);
            let mapped=cold.deep_view().map(|k:Name|representative(f,a,k));
            vstd::assert_sets_equal!(m.dom().union(mapped),mapped);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant anchored(foundation.deep_view(),anchor),
                names_of(it.remaining()).subset_of(parents.deep_view().dom()),
                collapse(T::ordered(cold),parents.deep_view(),foundation.deep_view(),anchor_name(anchor),Map::empty()).dom()==
                    cold.deep_view().map(|k:Name|representative(foundation.deep_view(),anchor_name(anchor),k)),
                collapse(it.remaining(),parents.deep_view(),foundation.deep_view(),anchor_name(anchor),edges.deep_view())==
                    collapse(T::ordered(cold),parents.deep_view(),foundation.deep_view(),anchor_name(anchor),Map::empty()),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Seq<&String>, Edges)> =
                verus_exec_expr!(Ghost((it.remaining(), edges.deep_view())));
            let Some(n) = it.next() else {
                return edges;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(before@.0)==names_of(it.remaining()).insert(n@));
                assert(parents.deep_view().contains_key(n@));
            }
            let key = owner::<T>(foundation, anchor, n);
            let row = T::edge(&mut edges, &key);
            add_parents::<T>(row, &key, T::parents(parents, n), foundation, anchor);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(collapse(before@.0,parents.deep_view(),foundation.deep_view(),anchor_name(anchor),before@.1)==
                    collapse(it.remaining(),parents.deep_view(),foundation.deep_view(),anchor_name(anchor),edges.deep_view()));
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn offset(i:int,size:int,extra:int)->int {
        i*size+if i<extra {i} else {extra}
    }

    spec fn chunks(ns:Seq<Name>,i:int,size:int,extra:int)->Layers
        decreases i when i>=0
    {
        if i<=0 {Seq::empty()}
        else {
            let k=offset(i-1,size,extra);
            chunks(ns,i-1,size,extra).push(ns.skip(k).take(if i<=extra {size+1} else {size}).to_set())
        }
    }

    spec fn split<T:ScheduleOps>(keys:Set<Name>,workers:usize,reserved:bool)->Layers {
        let width=keys.len() as int;
        let count=split_count(width,workers,reserved);
        if width==0 {Seq::empty()} else {chunks(T::ascending(keys),count,width/count,width%count)}
    }

    // The width bound applies to ordinary splits. The reserved foundation
    // remains one unit, even when it contains more than 32 members.
    spec fn partitioned(parts:Layers,keys:Set<Name>)->bool
        decreases parts.len()
    {
        if parts.len()==0 { keys.is_empty() } else {
            let last=parts.last();
            0 < last.len() <= 32 && keys==done(parts.drop_last()).union(last)
                && last.disjoint(done(parts.drop_last()))
                && partitioned(parts.drop_last(),done(parts.drop_last()))
        }
    }

    proof fn take_part(xs:Seq<Name>,k:int,n:int,prev:Layers)
        requires xs.no_duplicates(),0<=k,0<n<=32,k+n<=xs.len(),
            done(prev)==xs.take(k).to_set(),partitioned(prev,done(prev)),
        ensures ({
            let next=prev.push(xs.skip(k).take(n).to_set());
            done(next)==xs.take(k+n).to_set() && partitioned(next,done(next))
        }),
    {
        broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
        let row=xs.skip(k).take(n);
        assert forall|i:int,j:int| 0<=i<row.len() && 0<=j<row.len() && i!=j
            implies (#[trigger] row[i])!=(#[trigger] row[j]) by {
            assert(row[i]==xs[k+i]);assert(row[j]==xs[k+j]);
        }
        row.unique_seq_to_set();
        assert(xs.take(k+n)==xs.take(k)+row);
        vstd::assert_sets_equal!(xs.take(k+n).to_set(),done(prev).union(row.to_set()));
        assert forall |x:Name| #[trigger] row.to_set().contains(x) implies !done(prev).contains(x) by {
            if done(prev).contains(x) {
                let i=choose|i:int| 0<=i<row.len() && #[trigger] row[i]==x;
                let j=choose|j:int| 0<=j<k && #[trigger] xs.take(k)[j]==x;
                assert(xs[k+i]==xs[j]);
            }
        }
        assert(prev.push(row.to_set()).drop_last()==prev);
    }

    proof fn bounds(i:int,count:int,size:int,extra:int)
        requires 0<=i<count, size>=1,0<=extra<count,
        ensures offset(i+1,size,extra)==offset(i,size,extra)+if i<extra {size+1} else {size},
            offset(i+1,size,extra)<=count*size+extra,
    {
        assert((i+1)*size==i*size+size) by(nonlinear_arith);
        assert((i+1)*size<=count*size) by(nonlinear_arith)
            requires i+1<=count,size>=1;
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires ready.deep_view().len()>0,
        ensures final(result).deep_view()==old(result).deep_view()+split::<T>(ready.deep_view(),workers,reserved),
            partitioned(split::<T>(ready.deep_view(),workers,reserved),ready.deep_view()),
    ))]
    fn wide<T: ScheduleOps>(result: &mut Vec<Names>, ready: Names, workers: usize, reserved: bool) {
        let width = T::len(&ready);
        let count = parts::<T>(width, workers, reserved);
        let (size, extra) = sizes(width, count);
        let mut it = T::into_keys(ready);
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            let ns=T::ascending(ready.deep_view());
            assert(offset(0,size as int,extra as int)==0);
            assert(ns.skip(0)==ns);
            assert(chunks(ns,0,size as int,extra as int)==Seq::<Set<Name>>::empty());
            vstd::assert_sets_equal!(ns.take(0).to_set(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                i<=count, 1<=size<=32, extra>0 ==> size<32, extra<count,
                width==ready.deep_view().len(),width==count*size+extra,
                count==split_count(width as int,workers,reserved),size==width/count,extra==width%count,
                T::ascending(ready.deep_view()).len()==width,
                T::ascending(ready.deep_view()).no_duplicates(),
                T::ascending(ready.deep_view()).to_set()==ready.deep_view(),
                partitioned(chunks(T::ascending(ready.deep_view()),i as int,size as int,extra as int),
                    T::ascending(ready.deep_view()).take(offset(i as int,size as int,extra as int)).to_set()),
                done(chunks(T::ascending(ready.deep_view()),i as int,size as int,extra as int))==
                    T::ascending(ready.deep_view()).take(offset(i as int,size as int,extra as int)).to_set(),
                0<=offset(i as int,size as int,extra as int)<=width,
                T::rest(&it)==T::ascending(ready.deep_view()).skip(offset(i as int,size as int,extra as int)),
                result.deep_view()==old(result).deep_view()+chunks(T::ascending(ready.deep_view()),i as int,size as int,extra as int),
            decreases count-i,
        ))]
        while i < count {
            let n = group_size(size, extra, i);
            #[cfg(verus_keep_ghost)]
            proof! { bounds(i as int,count as int,size as int,extra as int); }
            let chunk = T::chunk(&mut it, n);
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<Layers> = verus_exec_expr!(Ghost(result.deep_view()));
            result.push(chunk);
            #[cfg(verus_keep_ghost)]
            proof! {
                let ns=T::ascending(ready.deep_view());
                take_part(ns,offset(i as int,size as int,extra as int),n as int,chunks(ns,i as int,size as int,extra as int));
                assert(T::rest(&it)==ns.skip(offset(i+1,size as int,extra as int)));
                assert(result.deep_view()==prev@.push(chunk.deep_view()));
                assert(chunks(ns,i+1,size as int,extra as int)==chunks(ns,i as int,size as int,extra as int).push(chunk.deep_view()));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(offset(count as int,size as int,extra as int)==width);
            assert(T::rest(&it).len()==0);
            assert(T::ascending(ready.deep_view()).take(width as int)==T::ascending(ready.deep_view()));
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    type Packed=(Layers,Set<Name>);

    spec fn flushed(rows:Layers,narrow:Set<Name>)->Layers {
        if narrow.is_empty() {rows} else {rows.push(narrow)}
    }

    spec fn pack_level<T:ScheduleOps>(state:Packed,level:Set<Name>,foundation:Set<Name>,anchor:Option<Name>,workers:usize)->Packed {
        let reserved=anchor is Some && level.contains(anchor->Some_0);
        let ready=if anchor is Some {level.remove(anchor->Some_0)} else {level};
        let rows=if reserved {flushed(state.0,state.1).push(foundation)} else {state.0};
        let narrow=if reserved {Set::empty()} else {state.1};
        if ready.len()==1 {
            let chain=narrow.union(ready);
            if chain.len()>=32 {(rows.push(chain),Set::empty())} else {(rows,chain)}
        } else {
            let prefix=flushed(rows,narrow);
            if ready.is_empty() {(prefix,Set::empty())}
            else {(prefix+split::<T>(ready,workers,reserved),Set::empty())}
        }
    }

    spec fn packed<T:ScheduleOps>(state:Packed,levels:Seq<Names>,foundation:Set<Name>,anchor:Option<Name>,workers:usize)->Layers
        decreases levels.len()
    {
        if levels.len()==0 {flushed(state.0,state.1)}
        else {
            let updated=pack_level::<T>(state,levels[0].deep_view(),foundation,anchor,workers);
            packed::<T>(updated,levels.drop_first(),foundation,anchor,workers)
        }
    }

    spec fn grouped<T:ScheduleOps,V>(sel:&Selection<V>,parents:&Graph,workers:usize,out:ScheduleResult<Vec<Names>>)->bool {
        let f=sel.foundation.deep_view().intersect(sel.cold.deep_view());
        let a=T::first_of(f);
        let g=collapse(T::ordered(&sel.cold),parents.deep_view(),f,a,Map::empty());
        exists|layers:ScheduleResult<Vec<Names>>| #[trigger] result_for(g,layers) &&
            match layers {
                Err(e) => out == Err::<Vec<Names>,&str>(e),
                Ok(levels) => out is Ok && out->Ok_0.deep_view()==packed::<T>((Seq::empty(),Set::empty()),levels@,f,a,workers),
            }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        ensures final(result).deep_view()==flushed(old(result).deep_view(),old(narrow).deep_view()),
            final(narrow).deep_view().is_empty(),
    ))]
    fn flush<T: ScheduleOps>(result: &mut Vec<Names>, narrow: &mut Names) {
        if T::len(narrow) > 0 {
            result.push(T::take(narrow));
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    proof fn flushed_keys(ls:Layers,row:Set<Name>)
        ensures done(flushed(ls,row))==done(ls).union(row),
    {
        if row.is_empty() { vstd::assert_sets_equal!(done(ls).union(row),done(ls)); }
        else {assert(ls.push(row).drop_last()==ls);}
    }

    // The reserved foundation can exceed the ordinary width limit. Keep
    // disjointness separate from the size bounds in partitioned().
    spec fn separate(rows:Layers)->bool
        decreases rows.len()
    {
        rows.len()==0 || (separate(rows.drop_last()) && rows.last().disjoint(done(rows.drop_last())))
    }

    spec fn one_owner(rows:Layers,cold:Set<Name>)->bool {
        &&& forall|n:Name| #[trigger] cold.contains(n) <==>
            exists|i:int| 0<=i<rows.len() && #[trigger] rows[i].contains(n)
        &&& forall|i:int,j:int| 0<=i<j<rows.len() ==> (#[trigger] rows[i]).disjoint(#[trigger] rows[j])
    }

    proof fn ownership(rows:Layers)
        requires separate(rows),
        ensures one_owner(rows,done(rows)),
        decreases rows.len(),
    {
        if rows.len()>0 {
            let prev=rows.drop_last();
            ownership(prev);
            assert forall|n:Name| #[trigger] done(rows).contains(n) <==>
                (exists|i:int| 0<=i<rows.len() && #[trigger] rows[i].contains(n)) by {
                if done(prev).contains(n) {
                    let i=choose|i:int| 0<=i<prev.len() && #[trigger] prev[i].contains(n);
                    assert(rows[i]==prev[i]);
                }
                if rows.last().contains(n) { assert(rows[rows.len()-1].contains(n)); }
                if exists|i:int| 0<=i<rows.len() && #[trigger] rows[i].contains(n) {
                    let i=choose|i:int| 0<=i<rows.len() && #[trigger] rows[i].contains(n);
                    if i<prev.len() {
                        assert(prev[i].contains(n));
                        assert(done(prev).contains(n));
                    } else {assert(rows.last().contains(n));}
                }
            }
            assert forall|i:int,j:int| 0<=i<j<rows.len() implies (#[trigger] rows[i]).disjoint(#[trigger] rows[j]) by {
                assert(rows[i]==prev[i]);
                if j<prev.len() {
                    assert(rows[j]==prev[j]);
                    assert(prev[i].disjoint(prev[j]));
                } else {
                    group_included(prev,i);
                    assert(rows[j].disjoint(done(prev)));
                }
            }
        }
    }

    spec fn distinct_pack(state:Packed)->bool {
        separate(state.0) && state.1.disjoint(done(state.0))
    }

    // Folded levels contain at most one representative of the foundation.
    spec fn compacted(keys:Set<Name>,f:Set<Name>,a:Option<Name>)->bool {
        forall|n:Name| #[trigger] keys.contains(n) && f.contains(n) ==> a==Some(n)
    }

    proof fn compact_image(cold:Set<Name>,f:Set<Name>,anchor:Option<&String>)
        requires anchored(f,anchor),
        ensures compacted(cold.map(|n:Name|representative(f,anchor_name(anchor),n)),f,anchor_name(anchor)),
    {
        broadcast use Set::lemma_map_contains;
        let a=anchor_name(anchor);
        let rep=|n:Name|representative(f,a,n);
        assert forall |n:Name| #[trigger] cold.map(rep).contains(n) && f.contains(n) implies a==Some(n) by {
            let v=choose|v:Name| cold.contains(v) && rep(v)==n;
            if !f.contains(v) {assert(v==n);}
        }
    }

    proof fn distinct_levels(g:Edges,ls:Layers)
        requires layered(g,ls),
        ensures separate(ls),
        decreases ls.len(),
    {
        if ls.len()>0 {
            distinct_levels(g,ls.drop_last());
            assert(ls.last().disjoint(done(ls.drop_last())));
        }
    }

    proof fn next_distinct(ls:Layers,i:int,f:Set<Name>,a:Option<Name>)
        requires separate(ls),compacted(done(ls),f,a),0<=i<ls.len(),
        ensures compacted(ls[i],f,a),
            expanded(ls[i],f,a).disjoint(expanded(done(ls.take(i)),f,a)),
        decreases ls.len(),
    {
        let prev=ls.drop_last();
        assert(compacted(done(prev),f,a)) by {
            assert forall|k:Name| #[trigger] done(prev).contains(k) && f.contains(k) implies a==Some(k) by {assert(done(ls).contains(k));}
        }
        if i+1==ls.len() {
            assert(ls.take(i)==prev);
            assert forall|k:Name| #[trigger] ls[i].contains(k) && f.contains(k) implies a==Some(k) by {assert(done(ls).contains(k));}
            assert forall|k:Name| #[trigger] expanded(ls[i],f,a).contains(k) implies !expanded(done(prev),f,a).contains(k) by {
                if ls[i].contains(k) {assert(!done(prev).contains(k));}
                if a is Some && ls[i].contains(a->Some_0) {assert(!done(prev).contains(a->Some_0));}
            }
        } else {
            next_distinct(prev,i,f,a);
            assert(prev.take(i)==ls.take(i));
        }
    }

    proof fn separate_splits(prefix:Layers,parts:Layers)
        requires separate(prefix),partitioned(parts,done(parts)),done(parts).disjoint(done(prefix)),
        ensures separate(prefix+parts),
        decreases parts.len(),
    {
        if parts.len()==0 {assert(prefix+parts==prefix);}
        else {
            let prev=parts.drop_last();
            assert(done(prev).disjoint(done(prefix)));
            separate_splits(prefix,prev);
            merged_groups(prefix,prev);
            assert((prefix+parts).drop_last()==prefix+prev);
            assert((prefix+parts).last()==parts.last());
            assert(parts.last().disjoint(done(prefix+prev)));
        }
    }

    proof fn distinct_flush(state:Packed)
        requires distinct_pack(state),
        ensures separate(flushed(state.0,state.1)),
    {
        if !state.1.is_empty() {assert(state.0.push(state.1).drop_last()==state.0);}
    }

    proof fn included<T:ScheduleOps>(state:Packed,l:Set<Name>,f:Set<Name>,a:Option<Name>,workers:usize)
        requires a is Some ==> f.contains(a->Some_0),
            distinct_pack(state),compacted(l,f,a),expanded(l,f,a).disjoint(done(state.0).union(state.1)),
              ({
                let ready=if a is Some {l.remove(a->Some_0)} else {l};
                let reserved=a is Some && l.contains(a->Some_0);
                ready.len()>1 ==> partitioned(split::<T>(ready,workers,reserved),ready)
              }),
        ensures ({
            let out=pack_level::<T>(state,l,f,a,workers);
            distinct_pack(out) && done(out.0).union(out.1)==done(state.0).union(state.1).union(expanded(l,f,a))
        }),
    {
        let ready=if a is Some {l.remove(a->Some_0)} else {l};
        let reserved=a is Some && l.contains(a->Some_0);
        let rows=if reserved {flushed(state.0,state.1).push(f)} else {state.0};
        let narrow=if reserved {Set::empty()} else {state.1};
        let out=pack_level::<T>(state,l,f,a,workers);
        flushed_keys(state.0,state.1);
        if reserved {
            distinct_flush(state);
            assert(rows.drop_last()==flushed(state.0,state.1));
            assert(f.disjoint(done(flushed(state.0,state.1))));
            assert(ready.disjoint(f));
        }
        assert(distinct_pack((rows,narrow)));
        assert(ready.disjoint(done(rows).union(narrow)));
        vstd::assert_sets_equal!(done(rows).union(narrow).union(ready),done(state.0).union(state.1).union(expanded(l,f,a)));
        if ready.len()==1 {
            let chain=narrow.union(ready);
            assert(chain.disjoint(done(rows)));
            if chain.len()>=32 {assert(rows.push(chain).drop_last()==rows);}
        } else {
            let prefix=flushed(rows,narrow);
            flushed_keys(rows,narrow);
            distinct_flush((rows,narrow));
            if !ready.is_empty() {
                let parts=split::<T>(ready,workers,reserved);
                assert(parts.len()>0);
                assert(done(parts)==ready);
                merged_groups(prefix,parts);
                separate_splits(prefix,parts);
            }
        }
        vstd::assert_sets_equal!(done(out.0).union(out.1),done(rows).union(narrow).union(ready));
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires anchored(foundation.deep_view(),anchor),
            distinct_pack((old(result).deep_view(),old(narrow).deep_view())),
            compacted(level.deep_view(),foundation.deep_view(),anchor_name(anchor)),
            expanded(level.deep_view(),foundation.deep_view(),anchor_name(anchor)).disjoint(done(old(result).deep_view()).union(old(narrow).deep_view())),
        ensures distinct_pack((final(result).deep_view(),final(narrow).deep_view())),
            done(final(result).deep_view()).union(final(narrow).deep_view())==
            done(old(result).deep_view()).union(old(narrow).deep_view()).union(expanded(level.deep_view(),foundation.deep_view(),anchor_name(anchor))),
            (final(result).deep_view(),final(narrow).deep_view()) == pack_level::<T>(
            (old(result).deep_view(),old(narrow).deep_view()),level.deep_view(),foundation.deep_view(),anchor_name(anchor),workers),
    ))]
    fn group_level<T: ScheduleOps>(
        result: &mut Vec<Names>,
        narrow: &mut Names,
        level: Names,
        foundation: &Names,
        anchor: Option<&String>,
        workers: usize,
    ) {
        let mut ready = level;
        let reserved = match anchor {
            Some(n) => T::remove(&mut ready, n),
            None => false,
        };
        if reserved {
            flush::<T>(result, narrow);
            result.push(T::copy(foundation));
        }
        if T::len(&ready) == 1 {
            T::extend(narrow, ready);
            if full(T::len(narrow)) {
                result.push(T::take(narrow));
            }
        } else {
            flush::<T>(result, narrow);
            if T::len(&ready) > 0 {
                wide::<T>(result, ready, workers, reserved);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let state=(old(result).deep_view(),old(narrow).deep_view());
            let layer=level.deep_view();
            let f=foundation.deep_view();
            let a=anchor_name(anchor);
            assert((result.deep_view(),narrow.deep_view())==pack_level::<T>(state,layer,f,a,workers));
            included::<T>(state,layer,f,a,workers);
            assert(done(result.deep_view()).union(narrow.deep_view())==done(state.0).union(state.1).union(expanded(layer,f,a)));
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires anchored(foundation.deep_view(),anchor),
            separate(levels.deep_view()),compacted(done(levels.deep_view()),foundation.deep_view(),anchor_name(anchor)),
        ensures separate(out.deep_view()),done(out.deep_view())==expanded(done(levels.deep_view()),foundation.deep_view(),anchor_name(anchor)),
        out.deep_view()==packed::<T>((Seq::empty(),Set::empty()),levels@,foundation.deep_view(),anchor_name(anchor),workers),
    ))]
    fn pack<T: ScheduleOps>(
        levels: Vec<Names>,
        foundation: &Names,
        anchor: Option<&String>,
        workers: usize,
    ) -> Vec<Names> {
        let mut result = Vec::new();
        let mut narrow = Names::new();
        let mut it = levels.into_iter();
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(narrow.deep_view()==Set::<Name>::empty());
            assert(result.deep_view()==Seq::<Set<Name>>::empty());
            assert(levels.deep_view().take(0)==Seq::<Set<Name>>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                it.remaining().len()<=levels.len(), it.remaining()==levels@.skip(levels.len()-it.remaining().len()),
                anchored(foundation.deep_view(),anchor),
                separate(levels.deep_view()),compacted(done(levels.deep_view()),foundation.deep_view(),anchor_name(anchor)),
                distinct_pack((result.deep_view(),narrow.deep_view())),
                done(result.deep_view()).union(narrow.deep_view())==
                    expanded(done(levels.deep_view().take(levels.len()-it.remaining().len())),foundation.deep_view(),anchor_name(anchor)),
                packed::<T>((result.deep_view(),narrow.deep_view()),it.remaining(),foundation.deep_view(),anchor_name(anchor),workers)
                    ==packed::<T>((Seq::empty(),Set::empty()),levels@,foundation.deep_view(),anchor_name(anchor),workers),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(int, Layers, Set<Name>)> = verus_exec_expr!(Ghost((
                levels.len() - it.remaining().len(),
                result.deep_view(),
                narrow.deep_view()
            )));
            let Some(ready) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! {distinct_flush((result.deep_view(),narrow.deep_view()));flushed_keys(result.deep_view(),narrow.deep_view());assert(levels.deep_view().take(prev@.0)==levels.deep_view());}
                flush::<T>(&mut result, &mut narrow);
                return result;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(levels@[prev@.0]==ready);
                next_distinct(levels.deep_view(),prev@.0,foundation.deep_view(),anchor_name(anchor));
            }
            group_level::<T>(&mut result, &mut narrow, ready, foundation, anchor, workers);
            #[cfg(verus_keep_ghost)]
            proof! {
                let i=prev@.0;
                let ls=levels.deep_view();
                let f=foundation.deep_view();
                let a=anchor_name(anchor);
                assert(levels@[i]==ready && ls[i]==ready.deep_view());
                assert(it.remaining()==levels@.skip(i+1));
                assert(ls.take(i+1)==ls.take(i).push(ready.deep_view()));
                assert(ls.take(i+1).drop_last()==ls.take(i));
                assert(done(ls.take(i+1))==done(ls.take(i)).union(ready.deep_view()));
                vstd::assert_sets_equal!(expanded(done(ls.take(i+1)),f,a),expanded(done(ls.take(i)),f,a).union(expanded(ready.deep_view(),f,a)));
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires sel.cold.deep_view().subset_of(parents.deep_view().dom()),
        ensures grouped::<T,V>(sel,parents,workers,out),
            out is Ok ==> *final(diagnostic)==*old(diagnostic),
            out is Ok ==> separate(out->Ok_0.deep_view()) && done(out->Ok_0.deep_view())==sel.cold.deep_view()
                && one_owner(out->Ok_0.deep_view(),sel.cold.deep_view()),
    ))]
    fn groups<T: ScheduleOps, V>(
        sel: &Selection<V>,
        parents: &Graph,
        workers: usize,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> ScheduleResult<Vec<Names>> {
        let foundation = T::intersect(&sel.foundation, &sel.cold);
        let anchor = T::first(&foundation);
        let edges = edges::<T>(&sel.cold, parents, &foundation, anchor);
        let levels = fronts::<T>(&edges, diagnostic);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(result_for(edges.deep_view(),levels));
            expand_fold(sel.cold.deep_view(),foundation.deep_view(),anchor);
            compact_image(sel.cold.deep_view(),foundation.deep_view(),anchor);
            if levels is Ok {distinct_levels(edges.deep_view(),levels->Ok_0.deep_view());}
        }
        let result = pack::<T>(levels?, &foundation, anchor, workers);
        #[cfg(verus_keep_ghost)]
        proof! {ownership(result.deep_view());}
        Ok(result)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn byte_at(bytes:Seq<u8>, j:int)->u8 {
        if 0 <= j < bytes.len() {bytes[j]} else {0}
    }

    spec fn flag(i:usize)->u8 { 1u8 << (i%8) }
    }

    #[derive(Default)]
    pub(crate) struct Mask(pub(crate) Vec<u8>);
    #[cfg_attr(verus_keep_ghost, verus_verify)]
    impl Mask {
        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            final(self).0.len() == if old(self).0.len() < len {len} else {old(self).0.len()},
            forall|j:int| 0<=j<final(self).0.len() ==> (#[trigger] final(self).0@[j]) == byte_at(old(self).0@,j),
        ))]
        fn grow(&mut self, len: usize) {
            if self.0.len() < len {
                self.0.resize(len, 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert forall|j:int| 0<=j<self.0.len() implies (#[trigger] self.0@[j]) == byte_at(old(self).0@,j) by {
                        if j<old(self).0.len() {assert(self.0@.take(old(self).0.len() as int)[j] == self.0@[j]);}
                    }
                }
            }
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            final(self).0.len() == if old(self).0.len() <= i/8 {i/8+1} else {old(self).0.len() as int},
            forall |j:int| 0<=j<final(self).0.len() ==> (#[trigger] final(self).0@[j]) ==
                if j==i/8 {byte_at(old(self).0@,j) | flag(i)} else {byte_at(old(self).0@,j)},
        ))]
        fn add(&mut self, i: usize) {
            self.grow(i / 8 + 1);
            self.0[i / 8] |= 1u8 << (i % 8);
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(present => ensures
            present == (i/8<self.0.len() && self.0@[(i/8) as int] & flag(i) != 0),
        ))]
        fn contains(&self, i: usize) -> bool {
            i / 8 < self.0.len() && self.0[i / 8] & (1u8 << (i % 8)) != 0
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(out =>
            requires i/8<old(self).0.len(),
            ensures final(self).0@==old(self).0@.update((i/8) as int,old(self).0@[(i/8) as int] & !flag(i)),
        ))]
        fn clear(&mut self, i: usize) {
            self.0[i / 8] &= !(1u8 << (i % 8));
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            final(self).0.len() == if old(self).0.len() < other.0.len() {other.0.len()} else {old(self).0.len()},
            forall |j:int| 0<=j<final(self).0.len() ==> (#[trigger] final(self).0@[j]) ==
                if j<other.0.len() {byte_at(old(self).0@,j) | other.0@[j]} else {old(self).0@[j]},
        ))]
        fn merge(&mut self, other: &Self) {
            self.grow(other.0.len());
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant i<=other.0.len()<=self.0.len(),
                    self.0.len() == if old(self).0.len() < other.0.len() {other.0.len()} else {old(self).0.len()},
                    forall |j:int| 0<=j<self.0.len() ==> (#[trigger] self.0@[j]) ==
                        if j<i {byte_at(old(self).0@,j) | other.0@[j]} else {byte_at(old(self).0@,j)},
                decreases other.0.len()-i,
            ))]
            while i < other.0.len() {
                self.0[i] |= other.0[i];
                i += 1;
            }
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            final(self).0.len()<=old(self).0.len(),
            final(self).0@ == old(self).0@.take(final(self).0.len() as int),
            final(self).0.len()>0 ==> final(self).0@.last()!=0,
            forall|j:int| final(self).0.len()<=j<old(self).0.len() ==> (#[trigger] old(self).0@[j])==0,
        ))]
        fn trim(&mut self) {
            #[cfg_attr(verus_keep_ghost,verus_spec(
                invariant self.0.len()<=old(self).0.len(),
                    self.0@ == old(self).0@.take(self.0.len() as int),
                    forall|j:int| self.0.len()<=j<old(self).0.len() ==> (#[trigger] old(self).0@[j])==0,
                decreases self.0.len(),
            ))]
            while !self.0.is_empty() && self.0[self.0.len() - 1] == 0 {
                self.0.pop();
            }
        }

        #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
            exists |bytes:Seq<u8>| bytes.len()<=self.0.len() && bytes==self.0@.take(bytes.len() as int)
                && (bytes.len()>0 ==> bytes.last()!=0)
                && (forall|j:int| bytes.len()<=j<self.0.len() ==> self.0@[j]==0)
                && #[trigger] V::compressed(bytes)==out,
        ))]
        fn encode<V: PlanValue>(mut self) -> std::result::Result<String, V::Fault> {
            self.trim();
            let value = V::compress(self.0.as_slice());
            #[cfg(verus_keep_ghost)]
            proof! {assert(V::compressed(self.0@)==value);}
            value
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    pub(crate) trait PlanValue: Sized {
        type Ops: ScheduleOps;
        type Fault;
        type Fields;
        spec fn basis_digest(names:Set<Name>,ids:Map<Name,Name>)->Result<String,Self::Fault>;
        fn basis_fingerprint(foundation:&Names,ids:&Identities)->(r:Result<String,Self::Fault>)
            requires foundation.deep_view().subset_of(ids.deep_view().dom()),
            ensures r==Self::basis_digest(foundation.deep_view(),ids.deep_view());
        spec fn message(text:Name)->Self::Fault;
        spec fn encoded_identity(targets:&Self::Fields,name:Name,archive:Option<&str>,deps:Set<Name>,ids:Map<Name,Name>)->Result<String,Self::Fault>;
        fn fault(message:&'static str)->(r:Self::Fault)
            ensures r==Self::message(message@);
        fn node_fingerprint(targets:&Self::Fields,n:&String,archive:Option<&str>,deps:&Names,ids:&Identities)->(r:Result<String,Self::Fault>)
            requires Self::field_names(targets).contains(n@),deps.deep_view().subset_of(ids.deep_view().dom()),
            ensures r==Self::encoded_identity(targets,n@,archive,deps.deep_view(),ids.deep_view());
        spec fn object_view(&self)->Option<&Self::Fields>;
        spec fn at(&self,key:Name)->&Self;
        spec fn item(&self,key:Name)->Option<&Self>;
        spec fn as_text(&self)->Option<&str>;
        spec fn array_size(&self)->Option<usize>;
        spec fn field_names(targets:&Self::Fields)->Set<Name>;
        spec fn string_key(targets:&Self::Fields,n:Name)->bool;
        spec fn module_at(modules:&BTreeMap<String,Self>,name:Name)->Option<&Self>;
        fn object(&self) -> (r: Option<&Self::Fields>)
            ensures r==self.object_view();
        fn field<'a>(&'a self,key:&str) -> (r: &'a Self)
            ensures r==self.at(key@);
        fn lookup<'a>(&'a self,key:&str) -> (r: Option<&'a Self>)
            ensures r==self.item(key@);
        fn text(&self) -> (r: Option<&str>)
            ensures r==self.as_text();
        fn array_len(&self) -> (r: Option<usize>)
            ensures r==self.array_size();
        fn same_names(targets:&Self::Fields,graph:&Graph) -> (r: bool)
            ensures r==(Self::field_names(targets)==graph.deep_view().dom());
        fn key_is_string(targets:&Self::Fields,n:&String) -> (r: bool)
            requires Self::field_names(targets).contains(n@), ensures r==Self::string_key(targets,n@);
        fn module<'a>(modules:&'a BTreeMap<String,Self>,name:&String) -> (r: Option<&'a Self>)
            ensures r==Self::module_at(modules,name@);
        spec fn rank(&self)->Option<u64>;
        spec fn with_rank(&self,rank:u64,next:Set<Name>)->Self;
        fn successor_rank(units:&BTreeMap<String,Self>,key:&String) -> (r: Option<u64>)
            requires records(units).contains_key(key@), ensures r==records(units)[key@].rank();
        fn unit_mut<'a>(units:&'a mut BTreeMap<String,Self>,key:&String) -> (r: Option<&'a mut Self>)
            ensures match r {Some(v) => records(old(units)).contains_key(key@) && *v==records(old(units))[key@] && records(final(units))==records(old(units)).insert(key@,*final(v)), None => !records(old(units)).contains_key(key@) && records(final(units))==records(old(units))};
        fn assign_rank(&mut self,rank:u64,next:Names) -> (r: ())
            ensures *final(self)==old(self).with_rank(rank,next.deep_view()), final(self).rank()==Some(rank);
        spec fn selection_result(&self)->Result<Selection<Self>,Self::Fault>;
        spec fn modules_result(&self)->Result<BTreeMap<String,Self>,Self::Fault>;
        spec fn input_map<'a>(members:Set<Name>,targets:&'a Self::Fields)->BTreeMap<&'a String,&'a Self>;
        spec fn context_of(members:Set<Name>,ids:Map<Name,Name>,basis:Option<&String>)->Result<String,Self::Fault>;
        spec fn address(mathlib:Name,inputs:BTreeMap<&String,&Self>,context:Name)->Result<String,Self::Fault>;
        spec fn compressed(bytes:Seq<u8>)->Result<String,Self::Fault>;
        spec fn unit_data(key:Name,members:Set<Name>,context:Name,restore:Name,deps:Set<Name>,roots:Set<Name>)->Self;
        spec fn catalog_data(inputs:BTreeMap<&String,&Self>,context:Name,deps:Set<Name>)->Self;
        spec fn checkpoint_data(mathlib:Name,rows:Map<Name,Self>)->Self;
        spec fn plan_output(names:Seq<&String>,units:Map<Name,Self>,seeds:Self,catalog:Option<Self>)->Self;
        fn decode_selection(self) -> (r: std::result::Result<Selection<Self>,Self::Fault>)
            ensures r==self.selection_result();
        fn decode_modules(&self) -> (r: std::result::Result<BTreeMap<String,Self>,Self::Fault>)
            ensures r==self.modules_result();
        fn input_keys<'a>(members:&'a Names,targets:&'a Self::Fields) -> (r: BTreeMap<&'a String,&'a Self>)
            requires members.deep_view().subset_of(Self::field_names(targets)), ensures r==Self::input_map(members.deep_view(),targets);
        fn context_digest(members:&Names,identities:&Identities,basis:Option<&String>) -> (r: std::result::Result<String,Self::Fault>)
            requires members.deep_view().subset_of(identities.deep_view().dom()), ensures r==Self::context_of(members.deep_view(),identities.deep_view(),basis);
        fn unit_digest(mathlib:&str,inputs:&BTreeMap<&String,&Self>,context:&String) -> (r: std::result::Result<String,Self::Fault>)
            ensures r==Self::address(mathlib@,*inputs,context@);
        fn compress(bytes:&[u8]) -> (r: std::result::Result<String,Self::Fault>)
            ensures r==Self::compressed(bytes@);
        fn unit_row(key:&String,members:&Names,context:&String,restore:String,deps:&Names,roots:Names) -> (r: Self)
            ensures r.rank() is None, r==Self::unit_data(key@,members.deep_view(),context@,restore@,deps.deep_view(),roots.deep_view());
        fn catalog_row(inputs:BTreeMap<&String,&Self>,context:String,deps:Names) -> (r: Self)
            ensures r==Self::catalog_data(inputs,context@,deps.deep_view());
        fn store(rows:&mut BTreeMap<String,Self>,key:&String,row:Self) -> (r: ())
            ensures records(final(rows))==records(old(rows)).insert(key@,row);
        fn checkpoint(mathlib:&str,catalog:BTreeMap<String,Self>) -> (r: Self)
            ensures r==Self::checkpoint_data(mathlib@,records(&catalog));
        fn output(names:Vec<&String>,units:BTreeMap<String,Self>,seeds:&Self,catalog:Option<Self>) -> (r: Self)
            ensures r==Self::plan_output(names@,records(&units),*seeds,catalog);
        fn empty(rows:&BTreeMap<String,Self>) -> (r: bool)
            ensures r==records(rows).dom().is_empty();
    }
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) trait PlanValue: Sized {
        type Ops: ScheduleOps;
        type Fault;
        type Fields;
        fn basis_fingerprint(
            foundation: &Names,
            ids: &Identities,
        ) -> std::result::Result<String, Self::Fault>;
        fn fault(message: &'static str) -> Self::Fault;
        fn node_fingerprint(
            targets: &Self::Fields,
            n: &String,
            archive: Option<&str>,
            deps: &Names,
            ids: &Identities,
        ) -> std::result::Result<String, Self::Fault>;
        fn object(&self) -> Option<&Self::Fields>;
        fn field<'a>(&'a self, key: &str) -> &'a Self;
        fn lookup<'a>(&'a self, key: &str) -> Option<&'a Self>;
        fn text(&self) -> Option<&str>;
        fn array_len(&self) -> Option<usize>;
        fn same_names(targets: &Self::Fields, graph: &Graph) -> bool;
        fn key_is_string(targets: &Self::Fields, n: &String) -> bool;
        fn module<'a>(modules: &'a BTreeMap<String, Self>, name: &String) -> Option<&'a Self>;
        fn successor_rank(units: &BTreeMap<String, Self>, key: &String) -> Option<u64>;
        fn unit_mut<'a>(
            units: &'a mut BTreeMap<String, Self>,
            key: &String,
        ) -> Option<&'a mut Self>;
        fn assign_rank(&mut self, rank: u64, next: Names) -> ();
        fn decode_selection(self) -> std::result::Result<Selection<Self>, Self::Fault>;
        fn decode_modules(&self) -> std::result::Result<BTreeMap<String, Self>, Self::Fault>;
        fn input_keys<'a>(
            members: &'a Names,
            targets: &'a Self::Fields,
        ) -> BTreeMap<&'a String, &'a Self>;
        fn context_digest(
            members: &Names,
            identities: &Identities,
            basis: Option<&String>,
        ) -> std::result::Result<String, Self::Fault>;
        fn unit_digest(
            mathlib: &str,
            inputs: &BTreeMap<&String, &Self>,
            context: &String,
        ) -> std::result::Result<String, Self::Fault>;
        fn compress(bytes: &[u8]) -> std::result::Result<String, Self::Fault>;
        fn unit_row(
            key: &String,
            members: &Names,
            context: &String,
            restore: String,
            deps: &Names,
            roots: Names,
        ) -> Self;
        fn catalog_row(inputs: BTreeMap<&String, &Self>, context: String, deps: Names) -> Self;
        fn store(rows: &mut BTreeMap<String, Self>, key: &String, row: Self) -> ();
        fn checkpoint(mathlib: &str, catalog: BTreeMap<String, Self>) -> Self;
        fn output(
            names: Vec<&String>,
            units: BTreeMap<String, Self>,
            seeds: &Self,
            catalog: Option<Self>,
        ) -> Self;
        fn empty(rows: &BTreeMap<String, Self>) -> bool;
    }

    #[cfg(not(verus_keep_ghost))]
    impl PlanValue for Value {
        type Ops = Graph;
        type Fields = serde_json::Map<String, Value>;
        type Fault = Box<dyn Error>;
        // verus-boundary 71e8d762ac8715cd47028e08ca5c7f11e3696b3fcca9aa3b44b6e0ff2cfe67c3 Serialize the original ordered name and identity pairs with serde_json and invoke the existing fingerprint codec.
        fn basis_fingerprint(foundation: &Names, ids: &Identities) -> Result<String> {
            fingerprint(&json!(
                foundation.iter().map(|n| (n, &ids[n])).collect::<Vec<_>>()
            ))
        }
        // verus-boundary 5e25ec1f228cdd4a4c66ef9c9a8d76bec18ad6fb4547344045469459f4afd975 Convert the fixed schedule diagnostic to the existing boxed std error.
        fn fault(message: &'static str) -> Self::Fault {
            message.into()
        }
        // verus-boundary 3953fde9c798c11745ef74a153be9e492aa06954782a54130887e8d02e7e6ff9 Encode the target key, optional archive and ordered dependency identity pairs with serde_json and invoke the original fingerprint codec.
        fn node_fingerprint(
            targets: &Self::Fields,
            n: &String,
            archive: Option<&str>,
            deps: &Names,
            ids: &Identities,
        ) -> Result<String> {
            let inputs: Vec<_> = deps.iter().map(|d| (d, &ids[d])).collect();
            fingerprint(&json!([targets[n]["key"], archive, inputs]))
        }
        // verus-boundary 92bb66e0b8425d6cb983d6b03b80061fc8d85c3f75d4b2227daedc0bac98ea51 Observe serde_json object access, returning None for any other JSON type.
        fn object(&self) -> Option<&Self::Fields> {
            self.as_object()
        }
        // verus-boundary 3fda317d82ca64cc3f51543a1659a0a958101109a76228b56d96f22318253150 Use serde_json string indexing, which projects a missing field to JSON null.
        fn field<'a>(&'a self, key: &str) -> &'a Self {
            &self[key]
        }
        // verus-boundary 9d8408f5632942a05efd489bc805c256f52da9ccc8cd83fdd4f9d4f94a32f835 Observe serde_json get, distinguishing missing fields from an explicit JSON null.
        fn lookup<'a>(&'a self, key: &str) -> Option<&'a Self> {
            self.get(key)
        }
        // verus-boundary 1f5b57213b2f67e600a05d87a866be48001338d1fa65887283ab8ac22de3f865 Borrow a JSON string with serde_json as_str without converting any other type.
        fn text(&self) -> Option<&str> {
            self.as_str()
        }
        // verus-boundary 64e55daf673d287ac801be34869197f6c284646e9c508f9c3401c11c70d7a345 Observe the length of a serde_json array, preserving None on other input types.
        fn array_len(&self) -> Option<usize> {
            self.as_array().map(Vec::len)
        }
        // verus-boundary be9dea17b39728b9d53e1f8d0f6dabf48b3ddb0a8c99daf95b178252893381d8 Compare ordered keys using std Iterator::eq. The locked serde_json Map and BTreeMap both use String key order.
        fn same_names(targets: &Self::Fields, graph: &Graph) -> bool {
            targets.keys().eq(graph.keys())
        }
        // verus-boundary 98705cf590eb521199336a19235688e79def9c7749ee9be3d79f9fb9eda29819 Observe the serde_json type of the key field at a previously checked target name.
        fn key_is_string(targets: &Self::Fields, n: &String) -> bool {
            targets[n]["key"].is_string()
        }
        // verus-boundary 5b3f283bd3d759c8cd552848ab20d6ea4cbac01ab3ee74a50e3253f44041487e Return the optional std BTreeMap entry by exact String value.
        fn module<'a>(modules: &'a BTreeMap<String, Self>, name: &String) -> Option<&'a Self> {
            modules.get(name)
        }
        // verus-boundary 2fba17c3ab87d47a9a6130b1f9df371db650bf7acb3ce234cd2ccfe11bbbcab4 Read the checked successor row through std indexing and observe its optional serde_json u64 rank.
        fn successor_rank(units: &BTreeMap<String, Self>, key: &String) -> Option<u64> {
            units[key]["rank"].as_u64()
        }
        // verus-boundary 02f3f61ee3cd80b17db1490da1de1914eea507bc624c0b917461563eda353524 Borrow the original std BTreeMap entry by String key, exposing the optional mutable reference.
        fn unit_mut<'a>(
            units: &'a mut BTreeMap<String, Self>,
            key: &String,
        ) -> Option<&'a mut Self> {
            units.get_mut(key)
        }
        // verus-boundary 7719d6c2d365802b07d6f2b371794a0694f31232b0424c86f9d7a5a1758a1022 Store the already computed rank and ordered successor set through serde_json field indexing.
        fn assign_rank(&mut self, rank: u64, next: Names) -> () {
            self["rank"] = json!(rank);
            self["next"] = json!(next);
        }
        // verus-boundary 4b9f18756c5d921156bfe757815936856b81189c52c78fa5158db14f455c1e5f Deserialize the original selection object with serde_json and box any decoding error.
        fn decode_selection(self) -> std::result::Result<Selection<Self>, Self::Fault> {
            Ok(serde_json::from_value(self)?)
        }
        // verus-boundary c1488e91089f56d45a289c4349e6106fce8a163fcf76f7182751fc3a1b126176 Clone and decode the original serde_json object into the std module map, retaining decoding errors.
        fn decode_modules(&self) -> std::result::Result<BTreeMap<String, Self>, Self::Fault> {
            Ok(serde_json::from_value(self.clone())?)
        }
        // verus-boundary 33e4add778d192780ad96f48033b36f352a3eeb78a381c119df0face80b2662d Collect the already checked target key projections as an ordered std BTreeMap of borrowed values.
        fn input_keys<'a>(
            members: &'a Names,
            targets: &'a Self::Fields,
        ) -> BTreeMap<&'a String, &'a Self> {
            members.iter().map(|n| (n, &targets[n]["key"])).collect()
        }
        // verus-boundary 5fc8434fe35661cbd6dca1d78fef35874b75472d998df3df3061bb3e6da5ea7f Encode the ordered member identities and caller-selected optional basis with serde_json and the existing fingerprint codec.
        fn context_digest(
            members: &Names,
            identities: &Identities,
            basis: Option<&String>,
        ) -> std::result::Result<String, Self::Fault> {
            fingerprint(&json!([
                members
                    .iter()
                    .map(|n| (n, &identities[n]))
                    .collect::<Vec<_>>(),
                basis
            ]))
        }
        // verus-boundary 5a93ea1fcadbbc806172b89896a7a0d53f6cec244ab003a021164be029831a2b Encode the v3 unit tuple using serde_json and the existing fingerprint codec.
        fn unit_digest(
            mathlib: &str,
            inputs: &BTreeMap<&String, &Self>,
            context: &String,
        ) -> std::result::Result<String, Self::Fault> {
            fingerprint(&json!([
                "lean-compiler-unit-v3",
                mathlib,
                inputs.iter().collect::<Vec<_>>(),
                context
            ]))
        }
        // verus-boundary 4603c86d8762547ff42b2b5dd7e2620d66626a26b79d3ed73d9edec93d47e5b5 Compress already trimmed bytes with flate2 fast zlib and standard base64, retaining I/O errors.
        fn compress(bytes: &[u8]) -> std::result::Result<String, Self::Fault> {
            let mut z = ZlibEncoder::new(Vec::new(), Compression::fast());
            z.write_all(bytes)?;
            Ok(STANDARD.encode(z.finish()?))
        }
        // verus-boundary 7573fca371b80f38d1924c7649b9b0e3b16726f1b7d35227748933aee82aa6d3 Format the archive name and encode the supplied unranked unit fields in the original serde_json shape.
        fn unit_row(
            key: &String,
            members: &Names,
            context: &String,
            restore: String,
            deps: &Names,
            roots: Names,
        ) -> Self {
            let asset = format!("compiler-unit-{key}.tar.gz");
            json!({"key":asset,"asset":asset,"fingerprint":key,"members":members,"artifact_kind":"compiler","context":context,"restore":restore,"deps":deps,"roots":roots})
        }
        // verus-boundary a41169d5783ff4ddddd692ce7576d43ceaa0896a0d412a97acbcca73b7e1a31b Encode the supplied inputs, context and direct dependencies as the original serde_json catalog row.
        fn catalog_row(inputs: BTreeMap<&String, &Self>, context: String, deps: Names) -> Self {
            json!({"inputs":inputs,"context":context,"deps":deps})
        }
        // verus-boundary 1302e0963dfa450c8c47c6c4cd1eacb989387954572c559ed8e2621070f2129f Insert one supplied value under a cloned String key in the std BTreeMap.
        fn store(rows: &mut BTreeMap<String, Self>, key: &String, row: Self) -> () {
            rows.insert(key.clone(), row);
        }
        // verus-boundary af74675d3a43a30e8197da0bf93fc91f6b45f30f1c1a646b35e142b9ed600974 Serialize the nonempty v3 checkpoint and the supplied mathlib and catalog with serde_json.
        fn checkpoint(mathlib: &str, catalog: BTreeMap<String, Self>) -> Self {
            json!({"format":"compiler-checkpoints-v3","mathlib":mathlib,"units":catalog})
        }
        // verus-boundary c2ed6c83a71875a645b28cc986ada89df2a008850bc10b2f84fd844972d9f306 Serialize the coherent schedule and caller-selected optional checkpoint using the original serde_json fields.
        fn output(
            names: Vec<&String>,
            units: BTreeMap<String, Self>,
            seeds: &Self,
            catalog: Option<Self>,
        ) -> Self {
            json!({"coherent":true,"names":names,"units":units,"seeds":seeds,"catalog":catalog})
        }
        // verus-boundary 175833ce18732f1c6be54a1476ed5705c661a59c6857bb97272231866cb4bd55 Observe std BTreeMap emptiness before choosing the optional checkpoint.
        fn empty(rows: &BTreeMap<String, Self>) -> bool {
            rows.is_empty()
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn archive_value<V:PlanValue>(seeds:&V,key:Name)->ScheduleResult<Option<&str>> {
        match seeds.at("owners"@).item(key) {
            None=>Ok(None),
            Some(owner)=>match owner.as_text() {
                None=>Err("invalid seed address"),
                Some(addr)=>match seeds.at("rows"@).at(addr@).at("sha256"@).as_text() {
                    None=>Err("missing seed archive digest"),
                    Some(digest)=>Ok(Some(digest)),
                }
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures out==archive_value(seeds,key@)))]
    fn seed_archive<'a, V: PlanValue>(
        seeds: &'a V,
        key: &String,
    ) -> ScheduleResult<Option<&'a str>> {
        if let Some(addr) = seeds.field("owners").lookup(key.as_str()) {
            let Some(addr) = addr.text() else {
                return Err("invalid seed address");
            };
            let Some(sha) = seeds.field("rows").field(addr).field("sha256").text() else {
                return Err("missing seed archive digest");
            };
            Ok(Some(sha))
        } else {
            Ok(None)
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn module_ok<V:PlanValue>(targets:&V::Fields,modules:&BTreeMap<String,V>,name:Name)->bool {
        V::module_at(modules,name) is Some && V::string_key(targets,name)
    }
    spec fn modules_ok<V:PlanValue>(targets:&V::Fields,modules:&BTreeMap<String,V>,names:Set<Name>)->bool {
        forall |k:Name| #[trigger] names.contains(k) ==> module_ok::<V>(targets,modules,k)
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok =>
        requires names_of(names@)==V::field_names(targets),
        ensures ok==modules_ok::<V>(targets,modules,names_of(names@)),
    ))]
    fn modules_valid<V: PlanValue>(
        names: &[&String],
        targets: &V::Fields,
        modules: &BTreeMap<String, V>,
    ) -> bool {
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {assert(names@.skip(0)==names@);}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=names.len(),
                names_of(names@)==V::field_names(targets),
                names_of(names@.skip(i as int)).subset_of(names_of(names@)),
                modules_ok::<V>(targets,modules,names_of(names@))==modules_ok::<V>(targets,modules,names_of(names@.skip(i as int))),
            decreases names.len()-i,
        ))]
        while i < names.len() {
            let n = names[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                let prev=names@.skip(i as int);
                let rest=names@.skip(i+1);
                assert(prev[0]==n && prev.drop_first()==rest);
                assert(names_of(prev)==names_of(rest).insert(n@));
                assert(names_of(prev).contains(n@));
                assert(names_of(rest).subset_of(names_of(prev)));
                assert(modules_ok::<V>(targets,modules,names_of(prev)) ==
                    (module_ok::<V>(targets,modules,n@) && modules_ok::<V>(targets,modules,names_of(rest)))) by {
                    if module_ok::<V>(targets,modules,n@) && modules_ok::<V>(targets,modules,names_of(rest)) {
                        assert forall |k:Name| #[trigger] names_of(prev).contains(k) implies module_ok::<V>(targets,modules,k) by {
                            if k!=n@ {assert(names_of(rest).contains(k));}
                        }
                    }
                }
            }
            if V::module(modules, n).is_none() || !V::key_is_string(targets, n) {
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok =>
        ensures ok==cold.deep_view().subset_of(graph.deep_view().dom()),
    ))]
    fn cold_known<T: ScheduleOps>(cold: &Names, graph: &Graph) -> bool {
        let mut it = T::keys(cold);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                cold.deep_view().subset_of(graph.deep_view().dom())==names_of(it.remaining()).subset_of(graph.deep_view().dom()),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
            let Some(n) = it.next() else {
                return true;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let xs=names_of(before@);
                let rest=names_of(it.remaining());
                let all=graph.deep_view().dom();
                assert(xs==rest.insert(n@));
                assert(xs.contains(n@));
                assert(xs.subset_of(all)==(all.contains(n@) && rest.subset_of(all)));
            }
            if !T::has(graph, n) {
                return false;
            }
        }
    }

    type Inputs<'a, V> = (&'a <V as PlanValue>::Fields, &'a str, Vec<&'a String>);

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn accepted<V:PlanValue>(sel:&Selection<V>,modules:&BTreeMap<String,V>,workers:usize,targets:&V::Fields)->bool {
        &&& workers>0
        &&& (sel.plan.at("kind"@).as_text() matches Some(text) && text@=="compiler"@)
        &&& V::field_names(targets)==sel.graph.deep_view().dom()
        &&& modules_ok::<V>(targets,modules,sel.graph.deep_view().dom())
        &&& sel.basis.deep_view().subset_of(sel.foundation.deep_view())
        &&& sel.cold.deep_view().subset_of(sel.graph.deep_view().dom())
    }

    spec fn input_result<T:ScheduleOps,V:PlanValue>(sel:&Selection<V>,modules:&BTreeMap<String,V>,workers:usize,
        out:ScheduleResult<Inputs<V>>)->bool {
        match sel.plan.at("targets"@).object_view() {
            None=>out==Err::<Inputs<V>,&str>("missing compiler targets"),
            Some(targets)=>match sel.plan.at("mathlib"@).as_text() {
                None=>out==Err::<Inputs<V>,&str>("missing mathlib"),
                Some(mathlib)=>if accepted::<V>(sel,modules,workers,targets) {
                    out is Ok && out->Ok_0.0==targets && out->Ok_0.1==mathlib &&
                    out->Ok_0.2@==T::graph_names(&sel.graph) && unique(out->Ok_0.2@) && names_of(out->Ok_0.2@)==sel.graph.deep_view().dom()
                } else {out==Err::<Inputs<V>,&str>("invalid compiler schedule inputs")}
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        ensures input_result::<T,V>(sel,modules,workers,out),
            out is Ok ==> sel.cold.deep_view().subset_of(sel.graph.deep_view().dom()),
    ))]
    fn inputs<'a, T: ScheduleOps, V: PlanValue>(
        sel: &'a Selection<V>,
        modules: &BTreeMap<String, V>,
        workers: usize,
    ) -> ScheduleResult<Inputs<'a, V>> {
        let Some(targets) = sel.plan.field("targets").object() else {
            return Err("missing compiler targets");
        };
        let Some(mathlib) = sel.plan.field("mathlib").text() else {
            return Err("missing mathlib");
        };
        let names = T::sorted_names(&sel.graph);
        if workers == 0
            || !matches!(sel.plan.field("kind").text(), Some(kind) if kind == "compiler")
            || !V::same_names(targets, &sel.graph)
            || !modules_valid::<V>(&names, targets, modules)
            || !T::subset(&sel.basis, &sel.foundation)
            || !cold_known::<T>(&sel.cold, &sel.graph)
        {
            return Err("invalid compiler schedule inputs");
        }
        Ok((targets, mathlib, names))
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn has_extra<V:PlanValue>(modules:&BTreeMap<String,V>,n:Name)->bool {
        let m=V::module_at(modules,n);
        m is Some && (m->Some_0.at("extra_builds"@).array_size() matches Some(k) && k>0)
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires forall|n:Name| #[trigger] members.deep_view().contains(n) ==> V::module_at(modules,n) is Some,
        ensures out == (exists|n:Name| #[trigger] members.deep_view().contains(n) && has_extra::<V>(modules,n)),
    ))]
    fn extra_builds<T: ScheduleOps, V: PlanValue>(
        members: &Names,
        modules: &BTreeMap<String, V>,
    ) -> bool {
        let mut it = T::keys(members);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                names_of(it.remaining()).subset_of(members.deep_view()),
                forall|n:Name| #[trigger] members.deep_view().contains(n) ==> V::module_at(modules,n) is Some,
                forall|n:Name| #[trigger] members.deep_view().contains(n) && has_extra::<V>(modules,n) ==> names_of(it.remaining()).contains(n),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
            let Some(n) = it.next() else {
                return false;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(before@)==names_of(it.remaining()).insert(n@));
                assert(names_of(before@).contains(n@));
                assert(members.deep_view().contains(n@));
            }
            if let Some(len) = V::module(modules, n)
                .unwrap()
                .field("extra_builds")
                .array_len()
            {
                if len > 0 {
                    return true;
                }
            }
        }
    }

    type Closures = BTreeMap<String, Mask>;
    type Identities = BTreeMap<String, String>;

    #[cfg(verus_keep_ghost)]
    verus! {
    impl DeepView for Mask {
        type V=Seq<u8>;
        closed spec fn deep_view(&self)->Seq<u8> {self.0@}
    }

    type Masks=Map<Name,Seq<u8>>;
    spec fn merged(a:Seq<u8>,b:Seq<u8>)->Seq<u8>{
        Seq::new(if a.len()>b.len() {a.len()} else {b.len()}, |i:int|
            if i<b.len() {byte_at(a,i) | b[i]} else {a[i]})
    }

    spec fn covered(deps:Seq<&String>,closure:Masks,parents:Edges,cold:Set<Name>,bytes:Seq<u8>,row:Set<Name>)->(Seq<u8>,Set<Name>)
        decreases deps.len()
    {
        if deps.len()==0 {(bytes,row)}
        else {
            let d=deps[0]@;
            let updated=if cold.contains(d) {row.insert(d)} else {row.union(parents[d])};
            covered(deps.drop_first(),closure,parents,cold,merged(bytes,closure[d]),updated)
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(row =>
        requires deps.deep_view().subset_of(closure.deep_view().dom()), deps.deep_view().subset_of(parents.deep_view().dom()),
        ensures
            (final(mask).0@,row.deep_view())==covered(T::ordered(deps),closure.deep_view(),parents.deep_view(),cold.deep_view(),old(mask).0@,Set::empty()),
            final(mask).0.len()>=old(mask).0.len(),
    ))]
    fn propagate<T: ScheduleOps>(
        deps: &Names,
        closure: &Closures,
        parents: &Graph,
        cold: &Names,
        mask: &mut Mask,
    ) -> Names {
        let mut row = Names::new();
        let mut it = T::keys(deps);
        #[cfg(verus_keep_ghost)]
        proof! { vstd::assert_sets_equal!(row.deep_view(),Set::<Name>::empty()); }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                names_of(it.remaining()).subset_of(closure.deep_view().dom()),
                names_of(it.remaining()).subset_of(parents.deep_view().dom()),
                mask.0.len()>=old(mask).0.len(),
                covered(it.remaining(),closure.deep_view(),parents.deep_view(),cold.deep_view(),mask.0@,row.deep_view())==
                  covered(T::ordered(deps),closure.deep_view(),parents.deep_view(),cold.deep_view(),old(mask).0@,Set::empty()),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Seq<&String>, Seq<u8>, Set<Name>)> =
                verus_exec_expr!(Ghost((it.remaining(),mask.0@,row.deep_view())));
            let Some(d) = it.next() else {
                return row;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(before@.0)==names_of(it.remaining()).insert(d@));
                assert(names_of(before@.0).contains(d@));
                assert(closure.deep_view().contains_key(d@));
                assert(parents.deep_view().contains_key(d@));
            }
            mask.merge(T::mask(closure, d));
            if T::contains(cold, d) {
                T::insert(&mut row, d);
            } else {
                T::borrowed_extend(&mut row, T::parents(parents, d));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(mask.0@,merged(before@.1,closure.deep_view()[d@]));
                assert(covered(before@.0,closure.deep_view(),parents.deep_view(),cold.deep_view(),before@.1,before@.2)==
                       covered(it.remaining(),closure.deep_view(),parents.deep_view(),cold.deep_view(),mask.0@,row.deep_view()));
            }
        }
    }

    struct Resolved {
        closure: Closures,
        parents: Graph,
        identities: Identities,
        scope: Mask,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn addressable(closure:Masks,ordinal:Degrees)->bool {
        forall |n:Name| #[trigger] closure.contains_key(n) ==> ordinal.contains_key(n) && ordinal[n]/8<closure[n].len()
    }

    spec fn domains(state:&Resolved,names:Set<Name>)->bool {
        &&& state.closure.deep_view().dom()==names
        &&& state.parents.deep_view().dom()==names
        &&& state.identities.deep_view().dom()==names
    }

    spec fn singleton_mask(i:usize)->Seq<u8> {
        Seq::new((i/8+1) as nat, |j:int| if j==i/8 {flag(i)} else {0u8})
    }

    spec fn inserted<T:ScheduleOps,V:PlanValue>(sel:&Selection<V>,ordinal:Degrees,n:Name,before:&Resolved,after:&Resolved)->bool {
        exists |deps:&Names| deps.deep_view()==sel.graph.deep_view()[n] &&
            ({
                let row=covered(#[trigger] T::ordered(deps),before.closure.deep_view(),before.parents.deep_view(),
                    sel.cold.deep_view(),singleton_mask(ordinal[n]),Set::empty());
                after.closure.deep_view()==before.closure.deep_view().insert(n,row.0) &&
                after.parents.deep_view()==before.parents.deep_view().insert(n,row.1)
            })
    }

    spec fn identity_of<V:PlanValue>(sel:&Selection<V>,targets:&V::Fields,key:Name,state:&Resolved)->Result<String,V::Fault> {
        match archive_value(&sel.seeds,key) {
            Err(e)=>Err(V::message(e@)),
            Ok(archive)=>V::encoded_identity(targets,key,archive,sel.graph.deep_view()[key],state.identities.deep_view()),
        }
    }

    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires
            V::field_names(targets).contains(n@),ordinal.deep_view().contains_key(n@),
            sel.graph.deep_view().contains_key(n@),
            domains(old(state),old(state).parents.deep_view().dom()),
            addressable(old(state).closure.deep_view(),ordinal.deep_view()),
            sel.graph.deep_view()[n@].subset_of(old(state).parents.deep_view().dom()),
        ensures
            match identity_of::<V>(sel,targets,n@,old(state)) {
                Err(e)=>out==Err::<(),V::Fault>(e) && *final(state)==*old(state),
                Ok(id)=>out is Ok &&
                    domains(&*final(state),old(state).parents.deep_view().dom().insert(n@)) &&
                    inserted::<T,V>(sel,ordinal.deep_view(),n@,old(state),&*final(state)) &&
                    addressable(final(state).closure.deep_view(),ordinal.deep_view()) &&
                    final(state).identities.deep_view()==old(state).identities.deep_view().insert(n@,id@) &&
                    final(state).scope.0@==if sel.basis.deep_view().contains(n@) {
                        merged(old(state).scope.0@,final(state).closure.deep_view()[n@])
                    } else {old(state).scope.0@},
            },
    ))]
    fn resolve_node<T: ScheduleOps, V: PlanValue>(
        sel: &Selection<V>,
        targets: &V::Fields,
        ordinal: &Counts,
        n: String,
        state: &mut Resolved,
    ) -> std::result::Result<(), V::Fault> {
        let mut mask = Mask(Vec::new());
        mask.add(T::ordinal(ordinal, &n));
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_seqs_equal!(mask.0@,singleton_mask(ordinal.deep_view()[n@]),i=>{
                if i==ordinal.deep_view()[n@]/8 {
                    let bit=flag(ordinal.deep_view()[n@]);
                    assert(0u8|bit==bit) by(bit_vector);
                }
            });
        }
        let deps = T::parents(&sel.graph, &n);
        let cold = propagate::<T>(deps, &state.closure, &state.parents, &sel.cold, &mut mask);
        let archive = match seed_archive(&sel.seeds, &n) {
            Err(e) => return Err(V::fault(e)),
            Ok(value) => value,
        };
        let identity = V::node_fingerprint(targets, &n, archive, deps, &state.identities)?;
        T::save_identity(&mut state.identities, &n, identity);
        if T::contains(&sel.basis, &n) {
            state.scope.merge(&mask);
            #[cfg(verus_keep_ghost)]
            proof! { vstd::assert_seqs_equal!(state.scope.0@,merged(old(state).scope.0@,mask.0@)); }
        }
        T::save_mask(&mut state.closure, &n, mask);
        T::save_parents(&mut state.parents, n, cold);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(inserted::<T,V>(sel,ordinal.deep_view(),n@,old(state),state));
            let masks=state.closure.deep_view();
            let ord=ordinal.deep_view();
            assert forall |k:Name| #[trigger] masks.contains_key(k) implies ord.contains_key(k) && ord[k]/8<masks[k].len() by {
                if k!=n@ {assert(old(state).closure.deep_view().contains_key(k));}
            }
            let seen=old(state).parents.deep_view().dom().insert(n@);
            vstd::assert_sets_equal!(state.closure.deep_view().dom(),seen);
            vstd::assert_sets_equal!(state.parents.deep_view().dom(),seen);
            vstd::assert_sets_equal!(state.identities.deep_view().dom(),seen);
        }
        Ok(())
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires
            V::field_names(targets)==sel.graph.deep_view().dom(), ordinal.deep_view().dom()==sel.graph.deep_view().dom(),
            domains(old(state),old(state).parents.deep_view().dom()),
            addressable(old(state).closure.deep_view(),ordinal.deep_view()),
            forall|n:Name| #[trigger] level.deep_view().contains(n) ==>
                sel.graph.deep_view().contains_key(n) &&
                sel.graph.deep_view()[n].subset_of(old(state).parents.deep_view().dom()),
        ensures out is Ok ==> addressable(final(state).closure.deep_view(),ordinal.deep_view()),
            out is Ok ==> domains(&*final(state),old(state).parents.deep_view().dom().union(level.deep_view())),
            out is Err ==> exists |n:Name,prior:Resolved| level.deep_view().contains(n) &&
               #[trigger] identity_of::<V>(sel,targets,n,&prior)==Err::<String,V::Fault>(out->Err_0),
    ))]
    fn resolve_level<T: ScheduleOps, V: PlanValue>(
        sel: &Selection<V>,
        targets: &V::Fields,
        ordinal: &Counts,
        level: Names,
        state: &mut Resolved,
    ) -> std::result::Result<(), V::Fault> {
        let mut it = T::into_keys(level);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                V::field_names(targets)==sel.graph.deep_view().dom(),
                ordinal.deep_view().dom()==sel.graph.deep_view().dom(),
                T::rest(&it).to_set().subset_of(level.deep_view()),
                forall|n:Name| #[trigger] level.deep_view().contains(n) ==>
                    sel.graph.deep_view().contains_key(n) &&
                    sel.graph.deep_view()[n].subset_of(old(state).parents.deep_view().dom()),
                domains(state,state.parents.deep_view().dom()),
                addressable(state.closure.deep_view(),ordinal.deep_view()),
                old(state).parents.deep_view().dom().subset_of(state.parents.deep_view().dom()),
                state.parents.deep_view().dom().union(T::rest(&it).to_set())==old(state).parents.deep_view().dom().union(level.deep_view()),
            decreases T::rest(&it).len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<Name>, Resolved)> =
                verus_exec_expr!(Ghost((T::rest(&it), *state)));
            let Some(n) = T::next_name(&mut it) else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    vstd::assert_sets_equal!(state.parents.deep_view().dom().union(prev@.0.to_set()),state.parents.deep_view().dom());
                }
                return Ok(());
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(prev@.0.contains(n@));
                assert(level.deep_view().contains(n@));
                assert(sel.graph.deep_view().contains_key(n@));
                vstd::assert_sets_equal!(prev@.0.to_set(),T::rest(&it).to_set().insert(n@), k=>{
                    if prev@.0.contains(k) {
                        let i=choose|i:int| 0<=i<prev@.0.len() && #[trigger] prev@.0[i]==k;
                        if i>0 {assert(T::rest(&it)[i-1]==k);}
                    }
                    if T::rest(&it).contains(k) {
                        let i=choose|i:int| 0<=i<T::rest(&it).len() && #[trigger] T::rest(&it)[i]==k;
                        assert(prev@.0[i+1]==k);
                    }
                });
                assert(sel.graph.deep_view()[n@].subset_of(state.parents.deep_view().dom()));
            }
            if let Err(e) = resolve_node::<T, V>(sel, targets, ordinal, n, state) {
                #[cfg(verus_keep_ghost)]
                proof! {assert(identity_of::<V>(sel,targets,n@,&prev@.1)==Err::<String,V::Fault>(e));}
                return Err(e);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(state.parents.deep_view().dom().union(T::rest(&it).to_set()),
                       prev@.1.parents.deep_view().dom().union(prev@.0.to_set()));
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    proof fn prefix(g:Edges,levels:Layers,n:int)
        requires layered(g,levels),0<=n<levels.len(),
        ensures levels[n]==frontier(g,done(levels.take(n))),
            done(levels.take(n+1))==done(levels.take(n)).union(levels[n]),
        decreases levels.len(),
    {
        if n+1<levels.len() {
            assert(levels.drop_last()[n]==levels[n]);
            assert(levels.drop_last().take(n)==levels.take(n));
            assert(levels.drop_last().take(n+1)==levels.take(n+1));
            prefix(g,levels.drop_last(),n);
        } else {
            assert(levels.take(n+1)==levels);
            assert(levels.take(n)==levels.drop_last());
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires
            V::field_names(targets)==sel.graph.deep_view().dom(),ordinal.deep_view().dom()==sel.graph.deep_view().dom(),
            layered(sel.graph.deep_view(),levels.deep_view()),done(levels.deep_view())==sel.graph.deep_view().dom(),
        ensures out is Ok ==> domains(&out->Ok_0,sel.graph.deep_view().dom()),
            out is Ok ==> addressable(out->Ok_0.closure.deep_view(),ordinal.deep_view()),
            out is Err ==> exists |n:Name,prior:Resolved| sel.graph.deep_view().contains_key(n) &&
                #[trigger] identity_of::<V>(sel,targets,n,&prior)==Err::<String,V::Fault>(out->Err_0),
    ))]
    fn resolve<T: ScheduleOps, V: PlanValue>(
        sel: &Selection<V>,
        targets: &V::Fields,
        ordinal: &Counts,
        levels: Vec<Names>,
    ) -> std::result::Result<Resolved, V::Fault> {
        let mut state = Resolved {
            closure: Closures::new(),
            parents: Graph::new(),
            identities: Identities::new(),
            scope: Mask(Vec::new()),
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(state.closure);
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(state.parents);
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(state.identities);
            vstd::assert_sets_equal!(state.closure.deep_view().dom(),Set::<Name>::empty());
            vstd::assert_sets_equal!(state.parents.deep_view().dom(),Set::<Name>::empty());
            vstd::assert_sets_equal!(state.identities.deep_view().dom(),Set::<Name>::empty());
            assert(domains(&state,Set::empty()));
        }
        let mut it = levels.into_iter();
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                V::field_names(targets)==sel.graph.deep_view().dom(), ordinal.deep_view().dom()==sel.graph.deep_view().dom(),
                layered(sel.graph.deep_view(),levels.deep_view()),done(levels.deep_view())==sel.graph.deep_view().dom(),
                it.remaining().len()<=levels.len(),it.remaining()==levels@.skip(levels.len()-it.remaining().len()),
                addressable(state.closure.deep_view(),ordinal.deep_view()),
                domains(&state,done(levels.deep_view().take(levels.len()-it.remaining().len()))),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let index: Ghost<int> = verus_exec_expr!(Ghost(levels.len() - it.remaining().len()));
            let Some(level) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! {assert(levels.deep_view().take(index@)==levels.deep_view());}
                return Ok(state);
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(levels@[index@]==level);
                assert(it.remaining()==levels@.skip(index@+1));
                assert(levels.deep_view()[index@]==level.deep_view());
                prefix(sel.graph.deep_view(),levels.deep_view(),index@);
                assert(level.deep_view()==frontier(sel.graph.deep_view(),state.parents.deep_view().dom()));
            }
            if let Err(e) = resolve_level::<T, V>(sel, targets, ordinal, level, &mut state) {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let (n,prior)=choose |n:Name,prior:Resolved| level.deep_view().contains(n) &&
                        #[trigger] identity_of::<V>(sel,targets,n,&prior)==Err::<String,V::Fault>(e);
                    assert(sel.graph.deep_view().contains_key(n));
                }
                return Err(e);
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn basis_members(names:Set<Name>,ordinal:Degrees,bytes:Seq<u8>)->Set<Name> {
        names.filter(|n:Name| {
            let j=ordinal[n];
            j/8<bytes.len() && bytes[(j/8) as int] & flag(j) !=0
        })
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires names_of(names@).subset_of(ordinal.deep_view().dom()),
        ensures out.deep_view()==basis_members(names_of(names@),ordinal.deep_view(),scope.0@),
    ))]
    fn foundation_of<T: ScheduleOps>(names: &[&String], ordinal: &Counts, scope: &Mask) -> Names {
        let mut result = Names::new();
        let mut i = 0;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(names@.skip(0)==names@);
            vstd::assert_sets_equal!(result.deep_view(),Set::<Name>::empty());
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant i<=names.len(),
                names_of(names@.skip(i as int)).subset_of(ordinal.deep_view().dom()),
                result.deep_view().union(basis_members(names_of(names@.skip(i as int)),ordinal.deep_view(),scope.0@))
                  ==basis_members(names_of(names@),ordinal.deep_view(),scope.0@),
            decreases names.len()-i,
        ))]
        while i < names.len() {
            let n = names[i];
            #[cfg(verus_keep_ghost)]
            let old_set: Ghost<Set<Name>> = verus_exec_expr!(Ghost(result.deep_view()));
            #[cfg(verus_keep_ghost)]
            proof! {
                let xs=names@.skip(i as int);
                assert(xs[0]==n && xs.drop_first()==names@.skip(i+1));
                assert(names_of(xs)==names_of(names@.skip(i+1)).insert(n@));
                assert(names_of(xs).contains(n@));
                assert(ordinal.deep_view().contains_key(n@));
            }
            if scope.contains(T::ordinal(ordinal, n)) {
                T::insert(&mut result, n);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(
                    result.deep_view().union(basis_members(names_of(names@.skip(i+1)),ordinal.deep_view(),scope.0@)),
                    old_set@.union(basis_members(names_of(names@.skip(i as int)),ordinal.deep_view(),scope.0@)));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_sets_equal!(basis_members(names_of(names@.skip(i as int)),ordinal.deep_view(),scope.0@),Set::<Name>::empty());
            vstd::assert_sets_equal!(result.deep_view(),result.deep_view().union(Set::<Name>::empty()));
        }
        result
    }

    struct Prepared<'a, V: PlanValue> {
        targets: &'a V::Fields,
        mathlib: &'a str,
        names: Vec<&'a String>,
        ordinal: Counts<'a>,
        state: Resolved,
        basis_context: String,
        groups: Vec<Names>,
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn expected_shape<T:ScheduleOps,V:PlanValue>(sel:&Selection<V>,modules:&BTreeMap<String,V>,workers:usize,prepared:&Prepared<V>)->bool {
        let state=&prepared.state;
        let names=sel.graph.deep_view().dom();
        &&& input_result::<T,V>(sel,modules,workers,Ok((prepared.targets,prepared.mathlib,prepared.names)))
        &&& domains(state,names)
        &&& addressable(state.closure.deep_view(),prepared.ordinal.deep_view())
        &&& done(prepared.groups.deep_view())==sel.cold.deep_view() && one_owner(prepared.groups.deep_view(),sel.cold.deep_view())
        &&& prepared.ordinal.deep_view().dom()==names
        &&& forall|i:int| 0<=i<prepared.names.len() ==> prepared.ordinal.deep_view()[#[trigger] prepared.names@[i]@]==i
        &&& basis_members(names,prepared.ordinal.deep_view(),state.scope.0@)==sel.foundation.deep_view()
        &&& V::basis_digest(sel.foundation.deep_view(),state.identities.deep_view())==Ok::<String,V::Fault>(prepared.basis_context)
        &&& grouped::<T,V>(sel,&state.parents,workers,Ok(prepared.groups))
    }
    spec fn prepared_result<T:ScheduleOps,V:PlanValue>(sel:&Selection<V>,modules:&BTreeMap<String,V>,workers:usize,
        out:Result<Prepared<V>,V::Fault>)->bool {
        &&& forall |e:&'static str| #[trigger] input_result::<T,V>(sel,modules,workers,Err::<Inputs<V>,&str>(e)) ==>
            out==Err::<Prepared<V>,V::Fault>(V::message(e@))
        &&& (out matches Ok(p) ==> expected_shape::<T,V>(sel,modules,workers,&p))
        &&& (out matches Err(error) ==> (
            (exists |e:&'static str| #[trigger] input_result::<T,V>(sel,modules,workers,Err::<Inputs<V>,&str>(e)) && error==V::message(e@))
            || (exists |e:&'static str| #[trigger] result_for(sel.graph.deep_view(),Err::<Vec<Names>,&str>(e)) && error==V::message(e@))
            || (exists |n:Name,prior:Resolved,targets:&V::Fields| sel.plan.at("targets"@).object_view()==Some(targets) &&
                   sel.graph.deep_view().contains_key(n) && #[trigger] identity_of::<V>(sel,targets,n,&prior)==Err::<String,V::Fault>(error))
            || error==V::message("compiler foundation differs from closure"@)
            || (exists|ids:Map<Name,Name>| #[trigger] V::basis_digest(sel.foundation.deep_view(),ids)==Err::<String,V::Fault>(error))
            || (exists|g:Graph,e:&'static str| #[trigger] grouped::<T,V>(sel,&g,workers,Err::<Vec<Names>,&str>(e)) && error==V::message(e@))
        ))
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        ensures prepared_result::<T,V>(sel,modules,workers,out),
            out is Ok ==> *final(diagnostic)==*old(diagnostic),
    ))]
    fn prepare<'a, T: ScheduleOps, V: PlanValue>(
        sel: &'a Selection<V>,
        modules: &BTreeMap<String, V>,
        workers: usize,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> std::result::Result<Prepared<'a, V>, V::Fault> {
        let (targets, mathlib, names) = match inputs::<T, V>(sel, modules, workers) {
            Err(e) => return Err(V::fault(e)),
            Ok(value) => value,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(accepted::<V>(sel,modules,workers,targets));
            assert forall |e:&'static str| !#[trigger] input_result::<T,V>(sel,modules,workers,Err::<Inputs<V>,&str>(e)) by {}
        }
        let ordinal = T::ordinals(&names);
        let levels = match fronts::<T>(&sel.graph, diagnostic) {
            Err(e) => return Err(V::fault(e)),
            Ok(value) => value,
        };
        let state = match resolve::<T, V>(sel, targets, &ordinal, levels) {
            Ok(state) => state,
            Err(error) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let (n,prior)=choose|n:Name,prior:Resolved| sel.graph.deep_view().contains_key(n) &&
                      #[trigger] identity_of::<V>(sel,targets,n,&prior)==Err::<String,V::Fault>(error);
                    assert(identity_of::<V>(sel,targets,n,&prior)==Err::<String,V::Fault>(error));
                }
                return Err(error);
            }
        };
        let foundation = foundation_of::<T>(&names, &ordinal, &state.scope);
        if !T::same_set(&foundation, &sel.foundation) {
            return Err(V::fault("compiler foundation differs from closure"));
        }
        let basis_context = V::basis_fingerprint(&foundation, &state.identities)?;
        let groups = match groups::<T, V>(sel, &state.parents, workers, diagnostic) {
            Ok(value) => value,
            Err(e) => return Err(V::fault(e)),
        };
        Ok(Prepared {
            targets,
            mathlib,
            names,
            ordinal,
            state,
            basis_context,
            groups,
        })
    }

    type Candidates = BTreeSet<usize>;

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn restored(names:Seq<&String>,masks:Masks,g:Edges,extra:bool,bytes:Seq<u8>,roots:Set<Name>)->(Seq<u8>,Set<Name>)
        decreases names.len()
    {
        if names.len()==0 {(bytes,roots)}
        else {
            let k=names[0]@;
            let kept=if extra {roots} else {roots.difference(g[k])};
            restored(names.drop_first(),masks,g,extra,merged(bytes,masks[k]),kept)
        }
    }

    spec fn bounded_owners(ids:Degrees,i:usize)->bool {
        forall |n:Name| #[trigger] ids.contains_key(n) ==> ids[n] <= i
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires members.deep_view().subset_of(graph.deep_view().dom()),
            members.deep_view().subset_of(closure.deep_view().dom()), bounded_owners(old(owners).deep_view(),i),
        ensures
            (final(restore).0@,out.deep_view())==restored(T::ordered(members),closure.deep_view(),graph.deep_view(),extra,old(restore).0@,members.deep_view()),
            final(owners).deep_view().dom()==old(owners).deep_view().dom().union(members.deep_view()),
            bounded_owners(final(owners).deep_view(),i),
            forall|n:Name| #[trigger] members.deep_view().contains(n) ==>
               final(owners).deep_view()[n]==i && final(restore).0.len()>=closure.deep_view()[n].len(),
            forall|n:Name| #[trigger] old(owners).deep_view().contains_key(n) && !members.deep_view().contains(n) ==>
               final(owners).deep_view()[n]==old(owners).deep_view()[n],
    ))]
    fn roots_for<'a, T: ScheduleOps>(
        members: &'a Names,
        graph: &Graph,
        closure: &Closures,
        extra: bool,
        i: usize,
        owners: &mut Counts<'a>,
        restore: &mut Mask,
    ) -> Names {
        let mut roots = T::copy(members);
        let mut it = T::keys(members);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                members.deep_view().subset_of(graph.deep_view().dom()),
                members.deep_view().subset_of(closure.deep_view().dom()),
                names_of(it.remaining()).subset_of(members.deep_view()),
                restored(it.remaining(),closure.deep_view(),graph.deep_view(),extra,restore.0@,roots.deep_view())
                  ==restored(T::ordered(members),closure.deep_view(),graph.deep_view(),extra,old(restore).0@,members.deep_view()),
                bounded_owners(owners.deep_view(),i),
                owners.deep_view().dom().subset_of(old(owners).deep_view().dom().union(members.deep_view())),
                forall|n:Name| #[trigger] members.deep_view().contains(n) && !names_of(it.remaining()).contains(n) ==>
                    owners.deep_view().contains_key(n) && owners.deep_view()[n]==i && restore.0.len()>=closure.deep_view()[n].len(),
                forall|n:Name| #[trigger] old(owners).deep_view().contains_key(n) && !members.deep_view().contains(n) ==>
                    owners.deep_view().contains_key(n) && owners.deep_view()[n]==old(owners).deep_view()[n],
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&String>, Seq<u8>, Set<Name>, Degrees)> = verus_exec_expr!(Ghost((it.remaining(),restore.0@,roots.deep_view(),owners.deep_view())));
            let Some(n) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    vstd::assert_sets_equal!(owners.deep_view().dom(),old(owners).deep_view().dom().union(members.deep_view()));
                }
                return roots;
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(prev@.0)==names_of(it.remaining()).insert(n@));
                assert(names_of(prev@.0).contains(n@));
                assert(members.deep_view().contains(n@));
            }
            T::set_count(owners, n, i);
            restore.merge(T::mask(closure, n));
            if !extra {
                unroot::<T>(&mut roots, T::parents(graph, n));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(restore.0@,merged(prev@.1,closure.deep_view()[n@]));
                assert(restored(prev@.0,closure.deep_view(),graph.deep_view(),extra,prev@.1,prev@.2)==
                     restored(it.remaining(),closure.deep_view(),graph.deep_view(),extra,restore.0@,roots.deep_view()));
                assert forall|k:Name| #[trigger] owners.deep_view().contains_key(k) implies owners.deep_view()[k]<=i by {
                    if k!=n@ {assert(prev@.3.contains_key(k));}
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        final(roots).deep_view()==old(roots).deep_view().difference(deps.deep_view()),
    ))]
    fn unroot<T: ScheduleOps>(roots: &mut Names, deps: &Names) {
        let mut it = T::keys(deps);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant roots.deep_view().difference(names_of(it.remaining()))==old(roots).deep_view().difference(deps.deep_view()),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&String>, Set<Name>)> =
                verus_exec_expr!(Ghost((it.remaining(), roots.deep_view())));
            let Some(n) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_sets_equal!(roots.deep_view(),roots.deep_view().difference(names_of(prev@.0)));}
                return;
            };
            T::remove(roots, n);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(prev@.0)==names_of(it.remaining()).insert(n@));
                vstd::assert_sets_equal!(roots.deep_view().difference(names_of(it.remaining())),prev@.1.difference(names_of(prev@.0)));
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn indices(deps:Set<Name>,owners:Degrees)->Set<usize> {
        deps.map(|n:Name| owners[n])
    }
    spec fn numbers_in(ids:Set<usize>,i:usize)->bool {forall |d:usize| #[trigger] ids.contains(d) ==> d<=i}
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires bounded_owners(owners.deep_view(),_i),numbers_in(old(candidates)@,_i),
        ensures out.is_ok()==deps.deep_view().subset_of(owners.deep_view().dom()),
            out.is_ok() ==> final(candidates)@==old(candidates)@.union(indices(deps.deep_view(),owners.deep_view())),
            out.is_err() ==> out==Err::<(),&str>("compiler prerequisite scheduled too late"),
            numbers_in(final(candidates)@,_i),
    ))]
    fn collect_parents<T: ScheduleOps>(
        deps: &Names,
        owners: &Counts,
        candidates: &mut Candidates,
        _i: usize,
    ) -> ScheduleResult<()> {
        let mut it = T::keys(deps);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant bounded_owners(owners.deep_view(),_i), numbers_in(candidates@,_i),
                deps.deep_view().subset_of(owners.deep_view().dom())==names_of(it.remaining()).subset_of(owners.deep_view().dom()),
                candidates@.union(indices(names_of(it.remaining()),owners.deep_view()))==
                    old(candidates)@.union(indices(deps.deep_view(),owners.deep_view())),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&String>, Set<usize>)> =
                verus_exec_expr!(Ghost((it.remaining(),candidates@)));
            let Some(n) = it.next() else {
                #[cfg(verus_keep_ghost)]
                proof! {
                    broadcast use Set::lemma_map_contains;
                    vstd::assert_sets_equal!(candidates@.union(indices(names_of(prev@.0),owners.deep_view())),candidates@);
                }
                return Ok(());
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                let all=owners.deep_view().dom();
                assert(names_of(prev@.0)==names_of(it.remaining()).insert(n@));
                assert(names_of(prev@.0).contains(n@));
                assert(names_of(prev@.0).subset_of(all)==(all.contains(n@) && names_of(it.remaining()).subset_of(all)));
            }
            let Some(index) = T::owner_index(owners, n) else {
                return Err("compiler prerequisite scheduled too late");
            };
            T::candidate(candidates, index);
            #[cfg(verus_keep_ghost)]
            proof! {
                broadcast use Set::lemma_set_map_insert_commute;
                assert(index<=_i);
                assert(indices(names_of(prev@.0),owners.deep_view())==indices(names_of(it.remaining()),owners.deep_view()).insert(index));
                vstd::assert_sets_equal!(prev@.1.union(indices(names_of(prev@.0),owners.deep_view())),
                    candidates@.union(indices(names_of(it.remaining()),owners.deep_view())));
            }
        }
    }
    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn cleared(m:Seq<u8>,i:usize)->Seq<u8> {
        m.update((i/8) as int,m[(i/8) as int] & !flag(i))
    }
    spec fn captured(xs:Seq<&String>,ord:Degrees,parents:Edges,owners:Degrees,m:Seq<u8>,ids:Set<usize>)->ScheduleResult<(Seq<u8>,Set<usize>)>
        decreases xs.len()
    {
        if xs.len()==0 {Ok((m,ids))}
        else {
            let key=xs[0]@;
            let deps=parents[key];
            if !deps.subset_of(owners.dom()) {Err("compiler prerequisite scheduled too late")}
            else {captured(xs.drop_first(),ord,parents,owners,cleared(m,ord[key]),ids.union(indices(deps,owners)))}
        }
    }
    spec fn available(members:Set<Name>,parents:Edges,owners:Set<Name>)->bool {
        forall|n:Name| #[trigger] members.contains(n) ==> parents[n].subset_of(owners)
    }

    proof fn captured_ok(xs:Seq<&String>,ord:Degrees,parents:Edges,owners:Degrees,m:Seq<u8>,ids:Set<usize>)
        ensures (captured(xs,ord,parents,owners,m,ids) is Ok)==available(names_of(xs),parents,owners.dom()),
        decreases xs.len(),
    {
        if xs.len()>0 {
            let key=xs[0]@;
            let deps=parents[key];
            let rest=names_of(xs.drop_first());
            assert(names_of(xs)==rest.insert(key));
            assert(names_of(xs).contains(key));
            if deps.subset_of(owners.dom()) {
                captured_ok(xs.drop_first(),ord,parents,owners,cleared(m,ord[key]),ids.union(indices(deps,owners)));
                if available(rest,parents,owners.dom()) {
                    assert forall|n:Name| #[trigger] names_of(xs).contains(n) implies parents[n].subset_of(owners.dom()) by {
                        if n!=key {assert(rest.contains(n));}
                    }
                }
                if available(names_of(xs),parents,owners.dom()) {
                    assert forall |n:Name| #[trigger] rest.contains(n) implies parents[n].subset_of(owners.dom()) by {
                        assert(names_of(xs).contains(n));
                    }
                }
            }
        }
    }

    // A cold prerequisite can be compiled inside the same unit. Only
    // dependencies in earlier units can become external dependency edges.
    spec fn closed_prefix(groups:Layers,parents:Edges,count:int)->bool {
        forall|j:int| 0<=j<count ==> available(#[trigger] groups[j],parents,done(groups.take(j+1)))
    }

    spec fn first_unavailable(groups:Layers,parents:Edges,i:int)->bool {
        0<=i<groups.len() && closed_prefix(groups,parents,i)
            && !available(groups[i],parents,done(groups.take(i+1)))
    }

    proof fn extend_prefix(groups:Layers,parents:Edges,i:int)
        requires 0<=i<groups.len(),closed_prefix(groups,parents,i),
            available(groups[i],parents,done(groups.take(i)).union(groups[i])),
        ensures closed_prefix(groups,parents,i+1),done(groups.take(i+1))==done(groups.take(i)).union(groups[i]),
    {
        assert(groups.take(i+1).drop_last()==groups.take(i));
        assert(groups.take(i+1).last()==groups[i]);
        assert forall|j:int| 0<=j<i+1 implies available(#[trigger] groups[j],parents,done(groups.take(j+1))) by {
            if j!=i {assert(j<i);}
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires bounded_owners(owners.deep_view(),i),
            members.deep_view().subset_of(parents.deep_view().dom()),
            forall|n:Name| #[trigger] members.deep_view().contains(n) ==>
               ordinal.deep_view().contains_key(n) && ordinal.deep_view()[n]/8<old(restore).0.len(),
        ensures out.is_ok()==available(members.deep_view(),parents.deep_view(),owners.deep_view().dom()),
            match out {
                Ok(ids)=>numbers_in(ids@,i) &&
                    captured(T::ordered(members),ordinal.deep_view(),parents.deep_view(),owners.deep_view(),old(restore).0@,Set::empty())==
                       Ok::<(Seq<u8>,Set<usize>),&str>((final(restore).0@,ids@)),
                Err(e)=>e=="compiler prerequisite scheduled too late" &&
                    captured(T::ordered(members),ordinal.deep_view(),parents.deep_view(),owners.deep_view(),old(restore).0@,Set::empty())==
                       Err::<(Seq<u8>,Set<usize>),&str>(e),
            }
    ))]
    fn candidates<T: ScheduleOps>(
        members: &Names,
        ordinal: &Counts,
        parents: &Graph,
        owners: &Counts,
        i: usize,
        restore: &mut Mask,
    ) -> ScheduleResult<Candidates> {
        let mut ids = Candidates::new();
        let mut it = T::keys(members);
        #[cfg(verus_keep_ghost)]
        proof! {
            vstd::assert_sets_equal!(ids@,Set::<usize>::empty());
            captured_ok(it.remaining(),ordinal.deep_view(),parents.deep_view(),owners.deep_view(),restore.0@,ids@);
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant bounded_owners(owners.deep_view(),i),numbers_in(ids@,i),
                members.deep_view().subset_of(parents.deep_view().dom()),
                (captured(T::ordered(members),ordinal.deep_view(),parents.deep_view(),owners.deep_view(),old(restore).0@,Set::empty()) is Ok)
                    ==available(members.deep_view(),parents.deep_view(),owners.deep_view().dom()),
                names_of(it.remaining()).subset_of(members.deep_view()),
                forall|n:Name| #[trigger] members.deep_view().contains(n) ==>
                  ordinal.deep_view().contains_key(n) && ordinal.deep_view()[n]/8<restore.0.len(),
                captured(it.remaining(),ordinal.deep_view(),parents.deep_view(),owners.deep_view(),restore.0@,ids@)==
                    captured(T::ordered(members),ordinal.deep_view(),parents.deep_view(),owners.deep_view(),old(restore).0@,Set::empty()),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&String>, Seq<u8>, Set<usize>)> =
                verus_exec_expr!(Ghost((it.remaining(),restore.0@,ids@)));
            let Some(n) = it.next() else {
                return Ok(ids);
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(prev@.0)==names_of(it.remaining()).insert(n@));
                assert(names_of(prev@.0).contains(n@));
                assert(members.deep_view().contains(n@));
            }
            let j = T::ordinal(ordinal, n);
            restore.clear(j);
            collect_parents::<T>(T::parents(parents, n), owners, &mut ids, i)?;
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn predecessors(xs:Seq<usize>,i:usize,prior:Seq<Seq<u8>>,m:Seq<u8>)->Seq<u8>
        decreases xs.len()
    {
        if xs.len()==0 {m}
        else {predecessors(xs.drop_first(),i,prior,if xs[0]==i {m} else {merged(m,prior[xs[0] as int])})}
    }
    spec fn marked(m:Seq<u8>,d:usize)->Seq<u8> {
        Seq::new(if m.len()<=d/8 {(d/8+1) as nat} else {m.len()},|j:int|
            if j==d/8 {byte_at(m,j) | flag(d)} else {byte_at(m,j)})
    }
    spec fn lineage(xs:Seq<usize>,i:usize,m:Seq<u8>)->Seq<u8>
        decreases xs.len()
    {
        if xs.len()==0 {m}
        else {lineage(xs.drop_first(),i,if xs[0]==i {m} else {marked(m,xs[0])})}
    }
    spec fn needed(d:usize,i:usize,m:Seq<u8>)->bool {
        d!=i && !(d/8<m.len() && m[(d/8) as int] & flag(d)!=0)
    }
    spec fn connected(xs:Seq<usize>,i:usize,m:Seq<u8>,keys:Seq<Name>,key:Name,deps:Set<Name>,next:Layers)->(Set<Name>,Layers)
        decreases xs.len()
    {
        if xs.len()==0 {(deps,next)}
        else {
            let j=xs[0] as int;
            if needed(xs[0],i,m) {
                connected(xs.drop_first(),i,m,keys,key,deps.insert(keys[j]),next.update(j,next[j].insert(key)))
            } else {connected(xs.drop_first(),i,m,keys,key,deps,next)}
        }
    }
    proof fn step(before:Seq<&usize>,after:Seq<&usize>,d:usize,i:usize)
        requires before.len()>0,*before[0]==d,before.drop_first()==after,numbers_in(before.unref().to_set(),i),
        ensures before.unref().len()>0,before.unref()[0]==d,before.unref().drop_first()==after.unref(),
            d<=i,numbers_in(after.unref().to_set(),i),
    {
        vstd::assert_seqs_equal!(before.unref().drop_first(),after.unref());
        assert(before.unref().len()>0);
        assert(before.unref()[0]==d);
        assert(before.unref().contains(d));
        assert(before.unref().to_set().contains(d));
        assert forall|k:usize| #[trigger] after.unref().to_set().contains(k) implies k<=i by {
            let j=choose|j:int| 0<=j<after.unref().len() && after.unref()[j]==k;
            assert(before.unref()[j+1]==k);
            assert(before.unref().to_set().contains(k));
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires numbers_in(ids@,i),ancestors.len()==i,
        ensures out.0@==predecessors(T::positions_of(ids@),i,ancestors.deep_view(),Seq::empty()),
    ))]
    fn inherited<T: ScheduleOps>(ids: &Candidates, i: usize, ancestors: &Vec<Mask>) -> Mask {
        let mut indirect = Mask(Vec::new());
        let mut it = T::positions(ids);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant numbers_in(it.remaining().unref().to_set(),i),ancestors.len()==i,
                predecessors(it.remaining().unref(),i,ancestors.deep_view(),indirect.0@)
                   ==predecessors(T::positions_of(ids@),i,ancestors.deep_view(),Seq::empty()),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&usize>, Seq<u8>)> =
                verus_exec_expr!(Ghost((it.remaining(),indirect.0@)));
            let Some(&d) = it.next() else { return indirect };
            #[cfg(verus_keep_ghost)]
            proof! {step(prev@.0,it.remaining(),d,i);}
            if d != i {
                indirect.merge(&ancestors[d]);
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(indirect.0@,merged(prev@.1,ancestors[d as int].0@));}
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires numbers_in(ids@,i),keys.len()==i,old(successors).len()>=i,
        ensures final(successors).len()==old(successors).len(),
            forall |j:int| 0<=j<final(successors).len() ==> #[trigger] final(successors).deep_view()[j].subset_of(old(successors).deep_view()[j].insert(key@)),
            (out.deep_view(),final(successors).deep_view())==
                connected(T::positions_of(ids@),i,indirect.0@,keys.deep_view(),key@,Set::empty(),old(successors).deep_view()),
    ))]
    fn connect_units<T: ScheduleOps>(
        ids: &Candidates,
        i: usize,
        indirect: &Mask,
        keys: &Vec<String>,
        key: &String,
        successors: &mut Vec<Names>,
    ) -> Names {
        let mut deps = Names::new();
        let mut it = T::positions(ids);
        #[cfg(verus_keep_ghost)]
        proof! {vstd::assert_sets_equal!(deps.deep_view(),Set::<Name>::empty());}
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant numbers_in(it.remaining().unref().to_set(),i),keys.len()==i,
                successors.len()==old(successors).len()>=i,
                forall |j:int| 0<=j<successors.len() ==> #[trigger] successors.deep_view()[j].subset_of(old(successors).deep_view()[j].insert(key@)),
                connected(it.remaining().unref(),i,indirect.0@,keys.deep_view(),key@,deps.deep_view(),successors.deep_view())
                  ==connected(T::positions_of(ids@),i,indirect.0@,keys.deep_view(),key@,Set::empty(),old(successors).deep_view()),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&usize>, Layers)> =
                verus_exec_expr!(Ghost((it.remaining(), successors.deep_view())));
            let Some(&d) = it.next() else { return deps };
            #[cfg(verus_keep_ghost)]
            proof! {step(prev@.0,it.remaining(),d,i);}
            if direct_edge(d == i, indirect.contains(d)) {
                T::insert(&mut deps, &keys[d]);
                T::insert(&mut successors[d], key);
                #[cfg(verus_keep_ghost)]
                proof! {
                    vstd::assert_seqs_equal!(successors.deep_view(),prev@.1.update(d as int,prev@.1[d as int].insert(key@)));
                    assert forall |j:int| 0<=j<successors.len() implies #[trigger] successors.deep_view()[j].subset_of(old(successors).deep_view()[j].insert(key@)) by {
                        assert(prev@.1[j].subset_of(old(successors).deep_view()[j].insert(key@)));
                    }
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        final(indirect).0@==lineage(T::positions_of(ids@),i,old(indirect).0@),
    ))]
    fn record_parents<T: ScheduleOps>(ids: &Candidates, i: usize, indirect: &mut Mask) {
        let mut it = T::positions(ids);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant lineage(it.remaining().unref(),i,indirect.0@)==lineage(T::positions_of(ids@),i,old(indirect).0@),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Seq<&usize>, Seq<u8>)> =
                verus_exec_expr!(Ghost((it.remaining(),indirect.0@)));
            let Some(&d) = it.next() else { return };
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(prev@.0.unref().drop_first(),it.remaining().unref());
                assert(prev@.0.unref()[0]==d);
            }
            if d != i {
                indirect.add(d);
                #[cfg(verus_keep_ghost)]
                proof! {vstd::assert_seqs_equal!(indirect.0@,marked(prev@.1,d));}
            }
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    // As for compiler_matrix::indexed, use the content of each std String as its map key.
    pub(crate) closed spec fn records<V>(rows:&BTreeMap<String,V>)->Map<Name,V> {
        Map::new(rows@.dom().map(|k:String| k@), |n:Name| {
            let k=choose|k:String| rows@.contains_key(k) && #[trigger] k@==n;
            rows@[k]
        })
    }
    spec fn ranked_below<V:PlanValue>(rows:Map<Name,V>,limit:int)->bool {
        forall|k:Name| #[trigger] rows.contains_key(k) ==> (rows[k].rank() matches Some(r) ==> r<=limit)
    }
    spec fn successors_known(next:Seq<Names>,scope:Set<Name>)->bool {
        forall|j:int| 0<=j<next.len() ==> #[trigger] next[j].deep_view().subset_of(scope)
    }
    spec fn maximum<V:PlanValue>(names:Seq<&String>,rows:Map<Name,V>,best:u64)->u64
        decreases names.len()
    {
        if names.len()==0 {best}
        else {
            let value=rows[names[0]@].rank();
            maximum(names.drop_first(),rows,if value is Some && value->Some_0>best {value->Some_0} else {best})
        }
    }

    spec fn ranked<T:ScheduleOps,V:PlanValue>(keys:Seq<Name>,next:Seq<Names>,rows:Map<Name,V>)->ScheduleResult<Map<Name,V>>
        decreases keys.len()
    {
        if keys.len()==0 {Ok(rows)}
        else {
            let key=keys.last();
            let top=maximum(T::ordered(&next.last()),rows,0);
            if !rows.contains_key(key) {Err("missing compiler unit")}
            else {
                let value=rows[key].with_rank((top+1) as u64,next.last().deep_view());
                ranked::<T,V>(keys.drop_last(),next.drop_last(),rows.insert(key,value))
            }
        }
    }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires next.deep_view().subset_of(records(units).dom()),
        ensures out==maximum(T::ordered(next),records(units),0),
            out==0 || exists |n:Name| #[trigger] next.deep_view().contains(n) && records(units)[n].rank()==Some(out),
            forall |n:Name| #[trigger] next.deep_view().contains(n) ==> (records(units)[n].rank() matches Some(r) ==> r<=out),
    ))]
    fn highest<T: ScheduleOps, V: PlanValue>(units: &BTreeMap<String, V>, next: &Names) -> u64 {
        let mut best = 0u64;
        let mut it = T::keys(next);
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant next.deep_view().subset_of(records(units).dom()),
                names_of(it.remaining()).subset_of(next.deep_view()),
                maximum(it.remaining(),records(units),best)==maximum(T::ordered(next),records(units),0),
                best==0 || exists |n:Name| #[trigger] next.deep_view().contains(n) && records(units)[n].rank()==Some(best),
                forall |n:Name| #[trigger] next.deep_view().contains(n) && !names_of(it.remaining()).contains(n)
                    ==> (records(units)[n].rank() matches Some(r) ==> r<=best),
            decreases it.remaining().len(),
        ))]
        loop {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(it.remaining()));
            let Some(k) = it.next() else { return best };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(names_of(before@)==names_of(it.remaining()).insert(k@));
                assert(names_of(before@).contains(k@));
                assert(next.deep_view().contains(k@));
            }
            if let Some(r) = V::successor_rank(units, k) {
                if r > best {
                    best = r;
                }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out =>
        requires keys.len()==successors.len(),successors_known(successors@,records(old(units)).dom()),
            ranked_below(records(old(units)),0),
        ensures match out {
            Ok(())=>ranked::<T,V>(keys.deep_view(),successors@,records(old(units)))==Ok::<Map<Name,V>,&str>(records(final(units))) &&
                records(final(units)).dom()==records(old(units)).dom() && ranked_below(records(final(units)),keys.len() as int),
            Err(e)=>!keys.deep_view().to_set().subset_of(records(old(units)).dom()) && e=="missing compiler unit" && ranked::<T,V>(keys.deep_view(),successors@,records(old(units)))==Err::<Map<Name,V>,&str>(e),
        },
    ))]
    fn rank_units<T: ScheduleOps, V: PlanValue>(
        units: &mut BTreeMap<String, V>,
        keys: Vec<String>,
        successors: Vec<Names>,
    ) -> ScheduleResult<()> {
        // Consume the same paired rows as keys.into_iter().zip(successors).rev().
        let mut remaining = keys;
        let mut rest = successors;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant remaining.len()==rest.len()<=keys.len(), keys.len()<=u64::MAX,
                successors_known(rest@,records(units).dom()),
                records(units).dom()==records(old(units)).dom(),
                ranked_below(records(units),keys.len()-remaining.len()),
                keys.deep_view().to_set().subset_of(records(old(units)).dom()) ==>
                    remaining.deep_view().to_set().subset_of(records(units).dom()),
                ranked::<T,V>(remaining.deep_view(),rest@,records(units))==ranked::<T,V>(keys.deep_view(),successors@,records(old(units))),
            decreases remaining.len(),
        ))]
        while !remaining.is_empty() {
            #[cfg(verus_keep_ghost)]
            let before: Ghost<(Seq<Name>, Seq<Names>, Map<Name, V>)> =
                verus_exec_expr!(Ghost((remaining.deep_view(),rest@,records(units))));
            let key = remaining.pop().unwrap();
            let next = rest.pop().unwrap();
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(before@.0.last()==key@);
                assert(before@.0[before@.0.len()-1]==key@);
                assert(before@.0.to_set().contains(key@));
                assert forall |k:Name| #[trigger] before@.0.drop_last().to_set().contains(k) implies before@.0.to_set().contains(k) by {
                    let j=choose|j:int| 0<=j<before@.0.drop_last().len() && before@.0.drop_last()[j]==k;
                    assert(before@.0[j]==k);
                }
                vstd::assert_seqs_equal!(remaining.deep_view(),before@.0.drop_last());
                assert(next.deep_view().subset_of(records(units).dom()));
                assert(successors_known(rest@,records(units).dom()));
            }
            let top = highest::<T, V>(units, &next);
            #[cfg(verus_keep_ghost)]
            proof! {
                if top>0 {
                    let n=choose|n:Name| #[trigger] next.deep_view().contains(n) && records(units)[n].rank()==Some(top);
                    assert(records(units).contains_key(n));
                }
            }
            let rank = 1 + top;
            let Some(unit) = V::unit_mut(units, &key) else {
                return Err("missing compiler unit");
            };
            unit.assign_rank(rank, next);
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_sets_equal!(records(units).dom(),before@.2.dom());
                assert forall|k:Name| #[trigger] records(units).contains_key(k) implies (records(units)[k].rank() matches Some(r) ==> r<=keys.len()-remaining.len()) by {
                    if k!=key@ {assert(before@.2.contains_key(k));}
                }
            }
        }
        Ok(())
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    proof fn group_included(xs:Layers,j:int)
        requires 0<=j<xs.len(), ensures xs[j].subset_of(done(xs)),
        decreases xs.len(),
    {
        if j+1<xs.len() { group_included(xs.drop_last(),j); }
    }
    // Digest collisions must still follow BTreeMap replacement, so do not
    // assume that distinct positions have distinct addresses.
    spec fn keyed<V:PlanValue>(s:&Selection<V>,p:&Prepared<V>,i:int,key:Name,ctx:Name)->bool {
        let members=p.groups.deep_view()[i];
        let basis=if s.basis.deep_view().disjoint(members) {None} else {Some(&p.basis_context)};
        let context=V::context_of(members,p.state.identities.deep_view(),basis);
        let address=V::address(p.mathlib@,V::input_map(members,p.targets),ctx);
        &&& context is Ok && context->Ok_0@==ctx
        &&& address is Ok && address->Ok_0@==key
    }

    spec fn row_matches<V:PlanValue>(s:&Selection<V>,p:&Prepared<V>,i:int,key:Name,unit:V,entry:V)->bool {
        let members=p.groups.deep_view()[i];
        exists |ctx:Name,restore:Name,deps:Set<Name>,roots:Set<Name>|
            keyed(s,p,i,key,ctx) &&
            unit==#[trigger] V::unit_data(key,members,ctx,restore,deps,roots) &&
            entry==V::catalog_data(V::input_map(members,p.targets),ctx,deps)
    }

    spec fn paired<V:PlanValue>(s:&Selection<V>,p:&Prepared<V>,keys:Seq<Name>,rows:Map<Name,V>,catalog:Map<Name,V>)->bool {
        &&& keys.len()<=p.groups.len()
        &&& keys.to_set()==rows.dom()
        &&& rows.dom()==catalog.dom()
        &&& forall|i:int| 0<=i<keys.len() && !(exists|j:int| i<j<keys.len() && #[trigger] keys[j]==keys[i])
            ==> #[trigger] row_matches(s,p,i,keys[i],rows[keys[i]],catalog[keys[i]])
    }

    proof fn paired_push<V:PlanValue>(s:&Selection<V>,p:&Prepared<V>,keys:Seq<Name>,rows:Map<Name,V>,catalog:Map<Name,V>,key:Name,row:V,entry:V)
        requires paired(s,p,keys,rows,catalog),keys.len()<p.groups.len(),
            row_matches(s,p,keys.len() as int,key,row,entry),
        ensures paired(s,p,keys.push(key),rows.insert(key,row),catalog.insert(key,entry)),
    {
        let later=keys.push(key);
        let added=rows.insert(key,row);
        let updated=catalog.insert(key,entry);
        vstd::assert_sets_equal!(later.to_set(),added.dom(),n=>{
            vstd::seq_lib::lemma_seq_contains_after_push(keys,key,n);
        });
        assert forall|i:int| 0<=i<later.len() && !(exists|j:int| i<j<later.len() && #[trigger] later[j]==later[i])
            implies #[trigger] row_matches(s,p,i,later[i],added[later[i]],updated[later[i]]) by {
            if i<keys.len() {
                assert(later[keys.len() as int]==key);
                assert(key!=later[i]);
                assert forall|j:int| i<j<keys.len() implies #[trigger] keys[j]!=keys[i] by {assert(later[j]==keys[j]);}
                assert(row_matches(s,p,i,keys[i],rows[keys[i]],catalog[keys[i]]));
            }
        }
    }

    spec fn assembled<V:PlanValue>(req:&Request<V>,p:&Prepared<V>,result:V)->bool {
        exists |keys:Seq<Name>,next:Seq<Names>,before:Map<Name,V>,after:Map<Name,V>,catalog:Map<Name,V>|
            keys.len()==p.groups.len() && next.len()==keys.len() &&
            paired(&req.selection,p,keys,before,catalog) &&
            closed_prefix(p.groups.deep_view(),p.state.parents.deep_view(),keys.len() as int) &&
            before.dom()==#[trigger] catalog.dom() && before.dom()==#[trigger] after.dom() &&
            (catalog.dom().is_empty()==(keys.len()==0)) && successors_known(next,before.dom()) &&
            ranked_below(before,0) && ranked_below(after,keys.len() as int) &&
            #[trigger] ranked::<V::Ops,V>(keys,next,before)==Ok::<Map<Name,V>,&str>(after) &&
            result==V::plan_output(p.names@,after,req.selection.seeds,
                if keys.len()==0 {None} else {Some(V::checkpoint_data(p.mathlib@,catalog))})
    }
    spec fn schedule_result<V:PlanValue>(req:&Request<V>,out:Result<V,V::Fault>)->bool {
        let s=&req.selection;
        let m=&req.modules;
        let w=req.workers;
        &&& forall |e:&'static str| #[trigger] input_result::<V::Ops,V>(s,m,w,Err::<Inputs<V>,&str>(e)) ==>
            out==Err::<V,V::Fault>(V::message(e@))
        &&& match out {
            Ok(result)=>exists|p:Prepared<V>| #[trigger] expected_shape::<V::Ops,V>(s,m,w,&p) && assembled(req,&p,result),
            Err(error)=>prepared_result::<V::Ops,V>(s,m,w,Err::<Prepared<V>,V::Fault>(error))
                || (exists|p:Prepared<V>| #[trigger] expected_shape::<V::Ops,V>(s,m,w,&p) && (
                    (error==V::message("compiler prerequisite scheduled too late"@) &&
                        exists |i:int| #[trigger] first_unavailable(p.groups.deep_view(),p.state.parents.deep_view(),i)) ||
                    (exists|b:Seq<u8>| #[trigger] V::compressed(b)==Err::<String,V::Fault>(error)) ||
                    (exists|j:int,basis:Option<&String>| 0<=j<p.groups.len() &&
                        #[trigger] V::context_of(p.groups.deep_view()[j],p.state.identities.deep_view(),basis)==Err::<String,V::Fault>(error)) ||
                    (exists|inputs:BTreeMap<&String,&V>,context:Name|
                        #[trigger] V::address(p.mathlib@,inputs,context)==Err::<String,V::Fault>(error)))),
        }
    }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    pub(crate) closed spec fn decoded<E,V:PlanValue<Fault=E>>(selection:V,modules:&V,workers:usize,out:Result<V,E>)->bool {
        match selection.selection_result() {
            Err(e)=>out==Err::<V,E>(e),
            Ok(sel)=>match modules.modules_result() {
                Err(e)=>out==Err::<V,E>(e),
                Ok(rows)=>schedule_result(&Request{selection:sel,modules:rows,workers},out),
            },
        }
    }
    }
    #[cfg(not(verus_keep_ghost))]
    // verus-boundary ac3ebfb4b341e5300a1089e2d4c1babc3ca57f4d28f7909262bbdecda995f90b Use the original checked scheduler with one request-local diagnostic and attach it to the preserved native failure.
    pub(crate) fn scheduled(
        selection: Value,
        modules: &Value,
        workers: usize,
    ) -> Result<Value> {
        let mut diagnostic = None;
        let result = scheduled_with_diagnostic(selection, modules, workers, &mut diagnostic);
        crate::graph_summary::runtime::attach(result, diagnostic)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        decoded(selection,modules,workers,out),
        out is Ok ==> *final(diagnostic)==*old(diagnostic),
    ))]
    pub(crate) fn scheduled_with_diagnostic<E, V: PlanValue<Fault = E>>(
        selection: V,
        modules: &V,
        workers: usize,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> std::result::Result<V, E> {
        schedule_with_diagnostic(Request {
            selection: selection.decode_selection()?,
            modules: modules.decode_modules()?,
            workers,
        }, diagnostic)
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(out => ensures
        schedule_result(&req,out),
        out is Ok ==> *final(diagnostic)==*old(diagnostic),
    ))]
    fn schedule_with_diagnostic<V: PlanValue>(
        req: Request<V>,
        diagnostic: &mut Option<GraphDiagnostic>,
    ) -> std::result::Result<V, V::Fault> {
        let sel = &req.selection;
        let modules = &req.modules;
        let p = prepare::<V::Ops, V>(sel, modules, req.workers, diagnostic)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(expected_shape::<V::Ops,V>(sel,modules,req.workers,&p));
            assert(accepted::<V>(sel,modules,req.workers,p.targets));
            assert forall|e:&'static str| !#[trigger] input_result::<V::Ops,V>(sel,modules,req.workers,Err::<Inputs<V>,&str>(e)) by {}
        }
        let mut units = BTreeMap::<String, V>::new();
        let mut catalog = BTreeMap::<String, V>::new();
        let mut keys = Vec::<String>::new();
        let mut owners = BTreeMap::<&String, usize>::new();
        let mut ancestors = Vec::<Mask>::new();
        let mut successors = V::Ops::successors(p.groups.len());
        let mut i = 0usize;
        #[cfg(verus_keep_ghost)]
        proof! {
            broadcast use Set::lemma_map_contains;
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(owners);
            vstd::assert_sets_equal!(records(&units).dom(),Set::<Name>::empty());
            vstd::assert_sets_equal!(keys.deep_view().to_set(),Set::<Name>::empty());
            vstd::assert_sets_equal!(records(&catalog).dom(),Set::<Name>::empty());
            assert(successors_known(successors@,records(&units).dom()));
            assert(p.groups.deep_view().take(0)==Seq::<Set<Name>>::empty());
            vstd::assert_sets_equal!(owners.deep_view().dom(),done(p.groups.deep_view().take(0)));
        }
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant
                sel==&req.selection,modules==&req.modules,
                expected_shape::<V::Ops,V>(sel,modules,req.workers,&p),
                accepted::<V>(sel,modules,req.workers,p.targets),
                forall|e:&'static str| !#[trigger] input_result::<V::Ops,V>(sel,modules,req.workers,Err::<Inputs<V>,&str>(e)),
                i<=p.groups.len()==successors.len(),
                keys.len()==i, ancestors.len()==i,
                paired(sel,&p,keys.deep_view(),records(&units),records(&catalog)),
                records(&catalog).dom().is_empty()==(i==0),
                ranked_below(records(&units),0),
                successors_known(successors@,records(&units).dom()),
                bounded_owners(owners.deep_view(),i),
                owners.deep_view().dom()==done(p.groups.deep_view().take(i as int)),
                closed_prefix(p.groups.deep_view(),p.state.parents.deep_view(),i as int),
            decreases p.groups.len()-i,
        ))]
        while i < p.groups.len() {
            let members = &p.groups[i];
            #[cfg(verus_keep_ghost)]
            proof! {
                group_included(p.groups.deep_view(),i as int);
                assert(members.deep_view().subset_of(sel.graph.deep_view().dom()));
                assert forall|n:Name| #[trigger] members.deep_view().contains(n) implies V::module_at(modules,n) is Some by {
                    assert(sel.graph.deep_view().contains_key(n));
                    assert(module_ok::<V>(p.targets,modules,n));
                }
            }
            let include_basis = !V::Ops::disjoint(&sel.basis, members);
            let inputs = V::input_keys(members, p.targets);
            let basis = if include_basis {
                Some(&p.basis_context)
            } else {
                None
            };
            let context = V::context_digest(members, &p.state.identities, basis)?;
            let key = V::unit_digest(p.mathlib, &inputs, &context)?;
            let mut restore = Mask(Vec::new());
            if include_basis {
                restore.merge(&p.state.scope);
            }
            let extra = extra_builds::<V::Ops, _>(members, modules);
            let roots = roots_for::<V::Ops>(
                members,
                &sel.graph,
                &p.state.closure,
                extra,
                i,
                &mut owners,
                &mut restore,
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|n:Name| #[trigger] members.deep_view().contains(n) implies
                  p.ordinal.deep_view().contains_key(n) && p.ordinal.deep_view()[n]/8<restore.0.len() by {
                    assert(p.state.closure.deep_view().contains_key(n));
                }
            }
            let candidates = match candidates::<V::Ops>(
                members,
                &p.ordinal,
                &p.state.parents,
                &owners,
                i,
                &mut restore,
            ) {
                Ok(ids) => ids,
                Err(e) => {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        let groups=p.groups.deep_view();
                        assert(groups.take(i+1).drop_last()==groups.take(i as int));
                        assert(groups.take(i+1).last()==members.deep_view());
                        assert(done(groups.take(i+1))==owners.deep_view().dom());
                        assert(first_unavailable(groups,p.state.parents.deep_view(),i as int));
                    }
                    return Err(V::fault(e));
                }
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                extend_prefix(p.groups.deep_view(),p.state.parents.deep_view(),i as int);
            }
            let mut indirect = inherited::<V::Ops>(&candidates, i, &ancestors);
            #[cfg(verus_keep_ghost)]
            let prev: Ghost<(Layers, Set<Name>)> =
                verus_exec_expr!(Ghost((successors.deep_view(), records(&units).dom())));
            let deps =
                connect_units::<V::Ops>(&candidates, i, &indirect, &keys, &key, &mut successors);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall |j:int| 0<=j<successors.len() implies #[trigger] successors@[j].deep_view().subset_of(prev@.1.insert(key@)) by {
                    assert(prev@.0[j].subset_of(prev@.1));
                    assert(successors.deep_view()[j].subset_of(prev@.0[j].insert(key@)));
                }
            }
            record_parents::<V::Ops>(&candidates, i, &mut indirect);
            ancestors.push(indirect);
            let encoded = restore.encode::<V>()?;
            let row = V::unit_row(&key, members, &context, encoded, &deps, roots);
            #[cfg(verus_keep_ghost)]
            let before: Ghost<Map<Name, V>> = verus_exec_expr!(Ghost(records(&units)));
            V::store(&mut units, &key, row);
            let entry = V::catalog_row(inputs, context, deps);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(keyed(sel,&p,i as int,key@,context@));
                assert(row_matches(sel,&p,i as int,key@,row,entry));
                paired_push(sel,&p,keys.deep_view(),before@,records(&catalog),key@,row,entry);
            }
            V::store(&mut catalog, &key, entry);
            #[cfg(verus_keep_ghost)]
            let prior_keys: Ghost<Seq<Name>> = verus_exec_expr!(Ghost(keys.deep_view()));
            keys.push(key);
            #[cfg(verus_keep_ghost)]
            proof! {
                vstd::assert_seqs_equal!(keys.deep_view(),prior_keys@.push(key@));
                assert(records(&catalog).contains_key(key@));
                assert(!records(&catalog).dom().is_empty());
                vstd::assert_sets_equal!(records(&units).dom(),prev@.1.insert(key@));
                assert(successors_known(successors@,records(&units).dom()));
            }
            i += 1;
        }
        if let Err(e) = rank_units::<V::Ops, _>(&mut units, keys, successors) {
            return Err(V::fault(e));
        }
        let checkpoint = if V::empty(&catalog) {
            None
        } else {
            Some(V::checkpoint(p.mathlib, catalog))
        };
        let result = V::output(p.names, units, &req.selection.seeds, checkpoint);
        #[cfg(verus_keep_ghost)]
        proof! {assert(assembled(&req,&p,result));}
        Ok(result)
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Console<V,E> {
        spec fn writes(&self)->Seq<Result<V,E>>;
        fn stdout(&mut self,plan:V)
            ensures final(self).writes()==old(self).writes().push(Ok(plan));
        fn stderr(&mut self,error:E)
            ensures final(self).writes()==old(self).writes().push(Err(error));
    }
    }

    #[cfg(not(verus_keep_ghost))]
    trait Console<V, E> {
        fn stdout(&mut self, plan: V);
        fn stderr(&mut self, error: E);
    }

    #[cfg(not(verus_keep_ghost))]
    impl Console<Value, Box<dyn Error>> for () {
        // verus-boundary 95f2fdc3e3d8f044a8c287de1b4d7033a59edb4ee81d0d2516ab12bade146a2d Display the original serde_json value on stdout followed by one newline.
        fn stdout(&mut self, plan: Value) {
            println!("{plan}");
        }
        // verus-boundary 1035fe9f34d02c9bb278792b540723514a66e001560dd7a0962e77a18c24720b Print the original schedule stderr and append evidence only from the same failure.
        fn stderr(&mut self, error: Box<dyn Error>) {
            eprintln!("compiler schedule: {error}");
            crate::graph_summary::runtime::record_failure(error.as_ref());
        }
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(code => ensures
        final(console).writes()==old(console).writes().push(result),
        code==if result is Ok {0u8} else {1u8},
    ))]
    fn emit<V, E, C: Console<V, E>>(result: std::result::Result<V, E>, console: &mut C) -> u8 {
        match result {
            Ok(plan) => {
                console.stdout(plan);
                0
            }
            Err(error) => {
                console.stderr(error);
                1
            }
        }
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary 2abe795c2359cf247d32421ca0f6a80c62480f0d8ee56418e33892e27b6e381d Read the request file and decode the original serde_json Request, retaining OS and decoding errors.
    fn read(path: &OsStr) -> Result<Request<Value>> {
        Ok(serde_json::from_slice(&fs::read(path)?)?)
    }

    #[cfg(not(verus_keep_ghost))]
    // verus-boundary ccd52ab24ba29aa5fe117cea664fa4ecf65d8c8f75e2856b9389f97aa1e2a297 Keep the original read and emit order and attach the checked scheduler diagnostic to its error.
    pub fn run(path: &OsStr) -> ExitCode {
        let result = read(path).and_then(|request| {
            let mut diagnostic = None;
            let result = schedule_with_diagnostic(request, &mut diagnostic);
            crate::graph_summary::runtime::attach(result, diagnostic)
        });
        ExitCode::from(emit(result, &mut ()))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::io::Read;

        #[test]
        fn warm_chains_retain_the_first_cold_parents_and_every_restore_bit() {
            let graph = json!({"A":[],"B":[],"C":["A"],"D":["B","C"],"E":["D"],"F":["A","E"]});
            let mut modules = json!({});
            let mut targets = json!({});
            for name in graph.as_object().unwrap().keys() {
                modules[name] = json!({});
                targets[name] = json!({"key":name});
            }
            let selection = json!({
                "plan":{"kind":"compiler","targets":targets,"mathlib":"m"},
                "graph":graph,"seeds":{"owners":{},"rows":{}},
                "cold":["A","B","F"],"basis":[],"foundation":[]
            });
            let result = scheduled(selection, &modules, 2).unwrap();
            let units = result["units"].as_object().unwrap();
            assert_eq!(units.len(), 3);
            let at = |name: &str| {
                units
                    .iter()
                    .find(|(_, u)| u["members"] == json!([name]))
                    .unwrap()
            };
            let (f, row) = at("F");
            let mut parents = [at("A").0, at("B").0];
            parents.sort();
            assert_eq!(row["deps"], json!(parents));
            for name in ["A", "B"] {
                let u = at(name).1;
                assert_eq!(u["next"], json!([f]));
                assert_eq!(u["rank"], 2);
            }
            assert_eq!(row["rank"], 1);
            let wire = STANDARD.decode(row["restore"].as_str().unwrap()).unwrap();
            let mut mask = Vec::new();
            flate2::read::ZlibDecoder::new(wire.as_slice())
                .read_to_end(&mut mask)
                .unwrap();
            assert_eq!(mask, [0b11111]);
        }

        #[test]
        fn candidate_collection_clears_only_visited_bits_and_stops_at_a_missing_owner() {
            let members = names(&["A", "B", "C"]);
            let graph: Graph =
                serde_json::from_value(json!({"A":[],"B":["A","late"],"C":["A"]})).unwrap();
            let ordinal = Counts::from([
                (members.get("A").unwrap(), 7),
                (members.get("B").unwrap(), 8),
                (members.get("C").unwrap(), 9),
            ]);
            let closure = Closures::from([
                ("A".into(), Mask(vec![128])),
                ("B".into(), Mask(vec![128, 1])),
                ("C".into(), Mask(vec![128, 2])),
            ]);
            let mut owners = Counts::new();
            let mut restore = Mask(vec![1, 4]);
            let roots = roots_for::<Graph>(
                &members,
                &graph,
                &closure,
                false,
                1,
                &mut owners,
                &mut restore,
            );
            assert_eq!(roots, names(&["B", "C"]));
            assert_eq!(restore.0, [129, 7]);
            assert_eq!(owners.len(), 3);
            assert_eq!(
                candidates::<Graph>(&members, &ordinal, &graph, &owners, 1, &mut restore),
                Err("compiler prerequisite scheduled too late")
            );
            assert_eq!(restore.0, [1, 6]); // C was not visited.
            let late = "late".to_owned();
            owners.insert(&late, 0);
            restore = Mask(vec![129, 7]);
            assert_eq!(
                candidates::<Graph>(&members, &ordinal, &graph, &owners, 1, &mut restore).unwrap(),
                Candidates::from([0, 1])
            );
            assert_eq!(restore.0, [1, 4]);
        }

        #[test]
        fn only_direct_earlier_groups_receive_successors_before_recording_ancestors() {
            let ids = Candidates::from([0, 1, 8, 9]);
            let mut ancestors: Vec<_> = (0..9).map(|_| Mask::default()).collect();
            ancestors[1].add(0);
            ancestors[8].add(7);
            let mut indirect = inherited::<Graph>(&ids, 9, &ancestors);
            assert_eq!(indirect.0, [129]);
            let keys = (0..9).map(|i| format!("K{i}")).collect();
            let mut next = vec![Names::new(); 10];
            next[0].insert("K1".into());
            next[1].insert("K2".into());
            let deps = connect_units::<Graph>(&ids, 9, &indirect, &keys, &"K9".into(), &mut next);
            assert_eq!(deps, names(&["K1", "K8"]));
            assert_eq!(next[0], names(&["K1"]));
            assert_eq!(next[1], names(&["K2", "K9"]));
            assert_eq!(next[8], names(&["K9"]));
            assert!(next[9].is_empty());
            record_parents::<Graph>(&ids, 9, &mut indirect);
            assert_eq!(indirect.0, [131, 1]);
        }

        #[test]
        fn reverse_ranking_uses_the_highest_numeric_successor_and_stops_on_missing_unit() {
            let mut rows = Rows::from([
                ("A".into(), json!({"key":"a"})),
                ("B".into(), json!({})),
                ("C".into(), json!({})),
                ("D".into(), json!({})),
            ]);
            let keys = vec!["A".into(), "B".into(), "C".into(), "D".into()];
            let next = vec![
                names(&["B", "C", "D"]),
                names(&["C"]),
                names(&["D"]),
                Names::new(),
            ];
            rank_units::<Graph, _>(&mut rows, keys, next).unwrap();
            assert_eq!(rows["A"], json!({"key":"a","rank":4,"next":["B","C","D"]}));
            assert_eq!(rows["B"]["rank"], 3);
            assert_eq!(rows["C"]["rank"], 2);
            assert_eq!(rows["D"], json!({"rank":1,"next":[]}));
            rows.get_mut("B").unwrap()["rank"] = json!("10");
            rows.get_mut("D").unwrap()["rank"] = json!(-1);
            assert_eq!(highest::<Graph, _>(&rows, &names(&["B", "C", "D"])), 2);
            let mut partial = Rows::from([("A".into(), json!({})), ("C".into(), json!({}))]);
            assert_eq!(
                rank_units::<Graph, _>(
                    &mut partial,
                    vec!["A".into(), "B".into(), "C".into()],
                    vec![Names::new(), names(&["C"]), Names::new()]
                ),
                Err("missing compiler unit")
            );
            assert_eq!(partial["A"], json!({}));
            assert_eq!(partial["C"], json!({"rank":1,"next":[]}));
        }

        fn fixture() -> (Value, Value) {
            (
                json!({
                    "plan":{"kind":"compiler","targets":{"A":{"key":"A"},"B":{"key":"B"}},"mathlib":"m"},
                    "graph":{"A":[],"B":["A"]},"seeds":{"owners":{},"rows":{}},
                    "cold":["A","B"],"basis":[],"foundation":[]
                }),
                json!({"A":{},"B":{"extra_builds":[]}}),
            )
        }

        #[test]
        fn catalog_and_unit_share_the_v3_address_context_and_basis_choice() {
            use sha2::{Digest, Sha256};
            let digest = |v: Value| format!("{:x}", Sha256::digest(v.to_string()));
            let (mut sel, modules) = fixture();
            let a = digest(json!(["A", null, []]));
            let b = digest(json!(["B", null, [["A", a]]]));
            let identities = json!([["A", a], ["B", b]]);
            for include in [false, true] {
                let basis = if include {
                    sel["basis"] = json!(["B"]);
                    sel["foundation"] = json!(["A", "B"]);
                    Some(digest(identities.clone()))
                } else {
                    None
                };
                let context = digest(json!([identities, basis]));
                let key = digest(json!([
                    "lean-compiler-unit-v3",
                    "m",
                    [["A", "A"], ["B", "B"]],
                    context
                ]));
                let plan = scheduled(sel.clone(), &modules, 1).unwrap();
                assert_eq!(
                    plan["catalog"],
                    json!({"format":"compiler-checkpoints-v3","mathlib":"m","units":{
                        key.clone():{"inputs":{"A":"A","B":"B"},"context":context,"deps":[]}
                    }})
                );
                let asset = format!("compiler-unit-{key}.tar.gz");
                let restore = &plan["units"][&key]["restore"];
                let wire = STANDARD.decode(restore.as_str().unwrap()).unwrap();
                let mut mask = Vec::new();
                flate2::read::ZlibDecoder::new(wire.as_slice())
                    .read_to_end(&mut mask)
                    .unwrap();
                assert!(mask.is_empty());
                assert_eq!(
                    plan["units"],
                    json!({key.clone():{"key":asset,"asset":asset,"fingerprint":key,
                    "members":["A","B"],"artifact_kind":"compiler","context":context,"restore":restore,
                    "deps":[],"roots":["B"],"rank":1,"next":[]}})
                );
            }
            sel["cold"] = json!([]);
            assert_eq!(
                scheduled(sel.clone(), &modules, 1).unwrap(),
                json!({"coherent":true,"names":["A","B"],"units":{},"seeds":sel["seeds"],"catalog":null})
            );
            assert!(
                scheduled(sel, &Value::Null, 0)
                    .unwrap_err()
                    .to_string()
                    .contains("invalid type: null")
            );
        }

        #[test]
        fn success_emits_only_the_plan_and_failure_only_the_original_error() {
            #[derive(Default)]
            struct Capture(Vec<Value>, Vec<String>);
            impl Console<Value, Box<dyn Error>> for Capture {
                fn stdout(&mut self, plan: Value) {
                    self.0.push(plan);
                }
                fn stderr(&mut self, error: Box<dyn Error>) {
                    self.1.push(error.to_string());
                }
            }
            let (sel, modules) = fixture();
            let mut console = Capture::default();
            let bad = scheduled(json!({"unexpected":true}), &Value::Null, 1);
            let first = bad.unwrap_err().to_string();
            assert!(first.contains("unexpected"));
            assert_eq!(
                emit(
                    scheduled(json!({"unexpected":true}), &Value::Null, 1),
                    &mut console
                ),
                1
            );
            assert_eq!(emit(scheduled(sel.clone(), &modules, 0), &mut console), 1);
            assert!(console.0.is_empty());
            assert_eq!(
                console.1,
                [first, "invalid compiler schedule inputs".to_owned()]
            );
            let expected = scheduled(sel.clone(), &modules, 1).unwrap();
            assert_eq!(emit(scheduled(sel, &modules, 1), &mut console), 0);
            assert_eq!(console.0, [expected]);
            assert_eq!(console.1.len(), 2);
        }

        #[test]
        fn validate_inputs_before_edges_and_preserve_first_error() {
            let (sel, modules) = fixture();
            let invalid = "invalid compiler schedule inputs";
            for (path, v, why) in [
                ("/plan/targets", json!(null), "missing compiler targets"),
                ("/plan/mathlib", json!(0), "missing mathlib"),
                ("/plan/kind", json!("report"), invalid),
                (
                    "/plan/targets",
                    json!({"A":{"key":"A"},"C":{"key":"C"}}),
                    invalid,
                ),
                ("/plan/targets/B/key", json!(42), invalid),
                ("/basis", json!(["A"]), invalid),
                ("/cold", json!(["A", "C"]), invalid),
                (
                    "/foundation",
                    json!(["A"]),
                    "compiler foundation differs from closure",
                ),
            ] {
                let mut bad = sel.clone();
                *bad.pointer_mut(path).unwrap() = v;
                if why == invalid {
                    bad["graph"]["A"] = json!(["unknown"]);
                }
                let mut diagnostic = None;
                assert_eq!(scheduled(bad.clone(), &modules, 1).unwrap_err().to_string(), why, "{path}");
                assert_eq!(
                    scheduled_with_diagnostic(bad, &modules, 1, &mut diagnostic)
                        .unwrap_err().to_string(),
                    why,
                    "{path}"
                );
                assert_eq!(diagnostic, None, "{path}");
            }
            assert_eq!(
                scheduled(sel.clone(), &json!({"A":{}}), 1)
                    .unwrap_err()
                    .to_string(),
                invalid
            );
            assert_eq!(
                scheduled(sel.clone(), &modules, 0).unwrap_err().to_string(),
                invalid
            );
            let mut bad = sel;
            bad["plan"] = json!({});
            assert_eq!(
                scheduled(bad, &modules, 0).unwrap_err().to_string(),
                "missing compiler targets"
            );
        }

        #[test]
        fn seed_errors_follow_graph_validation_and_change_the_dependent_key() {
            let (mut sel, modules) = fixture();
            sel["cold"] = json!(["B"]);
            let key = |s: &Value| {
                let plan = scheduled(s.clone(), &modules, 1).unwrap();
                let units = plan["units"].as_object().unwrap();
                assert_eq!(units.len(), 1);
                let (key, u) = units.iter().next().unwrap();
                assert_eq!(u["members"], json!(["B"]));
                assert_eq!(u["deps"], json!([]));
                key.clone()
            };
            let empty = key(&sel);
            sel["seeds"]["owners"]["A"] = json!(false);
            let mut bad = sel.clone();
            bad["graph"]["A"] = json!(["B"]);
            let mut diagnostic = None;
            assert_eq!(scheduled(bad.clone(), &modules, 1).unwrap_err().to_string(), "cyclic compiler schedule");
            assert_eq!(
                scheduled_with_diagnostic(bad, &modules, 1, &mut diagnostic).unwrap_err().to_string(),
                "cyclic compiler schedule"
            );
            assert_eq!(diagnostic, Some(GraphDiagnostic::Cycle {
                path: ["A", "B", "A"].map(String::from).to_vec(),
            }));
            diagnostic = None;
            assert_eq!(scheduled(sel.clone(), &modules, 1).unwrap_err().to_string(), "invalid seed address");
            assert_eq!(
                scheduled_with_diagnostic(sel.clone(), &modules, 1, &mut diagnostic)
                    .unwrap_err().to_string(),
                "invalid seed address"
            );
            assert_eq!(diagnostic, None);
            sel["seeds"]["owners"]["A"] = json!("r");
            assert_eq!(
                scheduled(sel.clone(), &modules, 1).unwrap_err().to_string(),
                "missing seed archive digest"
            );
            sel["seeds"]["rows"]["r"] = json!({"sha256":"a".repeat(64)});
            let first = key(&sel);
            assert_ne!(first, empty);
            assert_eq!(first, key(&sel));
            sel["seeds"]["rows"]["r"]["sha256"] = json!("b".repeat(64));
            assert_ne!(first, key(&sel));
        }

        #[test]
        fn only_nonempty_extra_builds_keep_every_member_as_a_root() {
            let (sel, mut modules) = fixture();
            for (extra, roots) in [
                (json!([]), json!(["B"])),
                (json!(true), json!(["B"])),
                (json!(["x"]), json!(["A", "B"])),
            ] {
                modules["A"]["extra_builds"] = extra;
                let plan = scheduled(sel.clone(), &modules, 1).unwrap();
                let units = plan["units"].as_object().unwrap();
                assert_eq!(units.len(), 1);
                let u = units.values().next().unwrap();
                assert_eq!(u["members"], json!(["A", "B"]));
                assert_eq!(u["roots"], roots);
            }
        }

        fn names(xs: &[&str]) -> Names {
            xs.iter().map(|s| s.to_string()).collect()
        }

        fn layers(rows: Value) -> std::result::Result<Vec<Names>, String> {
            let graph: Graph = serde_json::from_value(rows).unwrap();
            fronts::<Graph>(&graph, &mut None).map_err(|e| e.to_string())
        }

        #[test]
        fn missing_edges_win_over_cycles_and_levels_wait_for_every_parent() {
            assert_eq!(layers(json!({})), Ok(vec![]));
            assert_eq!(
                layers(json!({"C":["A","B","A"],"A":[],"B":["A"],"D":[]})),
                Ok(vec![names(&["A", "D"]), names(&["B"]), names(&["C"])])
            );
            for g in [json!({"A":["A"]}), json!({"A":[],"B":["C"],"C":["B"]})] {
                assert_eq!(layers(g).unwrap_err(), "cyclic compiler schedule");
            }
            assert_eq!(
                layers(json!({"A":["A"],"B":["missing"]})).unwrap_err(),
                "unknown compiler dependency"
            );
            let mut graph: Graph = serde_json::from_value(json!({
                "A":["B"],"B":["C"],"C":["B"],"D":[],"Y":["other"],"Z":["aMissing","zMissing"]
            })).unwrap();
            let mut diagnostic = None;
            assert_eq!(fronts::<Graph>(&graph, &mut diagnostic), Err("unknown compiler dependency"));
            assert_eq!(diagnostic, Some(GraphDiagnostic::MissingEdge {
                importer: "Y".into(), dependency: "other".into(),
            }));
            graph.remove("Y");
            diagnostic = None;
            assert_eq!(fronts::<Graph>(&graph, &mut diagnostic), Err("unknown compiler dependency"));
            assert_eq!(diagnostic, Some(GraphDiagnostic::MissingEdge {
                importer: "Z".into(), dependency: "aMissing".into(),
            }));
            graph.remove("Z");
            diagnostic = None;
            assert_eq!(fronts::<Graph>(&graph, &mut diagnostic), Err("cyclic compiler schedule"));
            assert_eq!(diagnostic, Some(GraphDiagnostic::Cycle {
                path: ["B", "C", "B"].map(String::from).to_vec(),
            }));
            graph.insert("C".into(), Names::new());
            diagnostic = None;
            assert_eq!(fronts::<Graph>(&graph, &mut diagnostic), Ok(vec![
                names(&["C", "D"]), names(&["B"]), names(&["A"]),
            ]));
            assert_eq!(diagnostic, None);
        }

        fn grouped(parents: &Graph, foundation: Names, workers: usize) -> Vec<Names> {
            let sel = Selection {
                plan: Value::Null,
                graph: Graph::new(),
                cold: parents.keys().cloned().collect(),
                seeds: Value::Null,
                foundation,
                basis: Names::new(),
            };
            groups::<Graph, _>(&sel, parents, workers, &mut None).unwrap()
        }

        #[test]
        fn a_reserved_front_removes_only_its_anchor_and_rebalances_the_rest() {
            let parents: Graph = serde_json::from_value(
                json!({"F":[],"G":["F"],"A":[],"B":[],"C":[],"D":[],"E":[],"Z":["G","E"]}),
            )
            .unwrap();
            let foundation = names(&["F", "G", "warm"]);
            assert_eq!(
                grouped(&parents, foundation.clone(), 3),
                [
                    names(&["F", "G"]),
                    names(&["A", "B", "C"]),
                    names(&["D", "E"]),
                    names(&["Z"])
                ]
            );
            assert_eq!(
                grouped(&parents, foundation, 1),
                [
                    names(&["F", "G"]),
                    names(&["A", "B", "C", "D", "E"]),
                    names(&["Z"])
                ]
            );
        }

        #[test]
        fn narrow_runs_flush_before_parallel_work_and_at_32() {
            let mut parents = Graph::new();
            let mut prev = Names::new();
            for i in 0..33 {
                let key = format!("M{i:02}");
                parents.insert(key.clone(), prev);
                prev = Names::from([key]);
            }
            parents.insert("X".into(), prev.clone());
            parents.insert("Y".into(), prev);
            assert_eq!(
                grouped(&parents, Names::new(), 2),
                [
                    (0..32).map(|i| format!("M{i:02}")).collect(),
                    names(&["M32"]),
                    names(&["X"]),
                    names(&["Y"])
                ]
            );
        }

        #[test]
        fn wide_fronts_split_in_key_order_even_with_one_worker() {
            let rows: Graph = (0..65)
                .map(|i| (format!("M{i:02}"), Names::new()))
                .collect();
            assert_eq!(
                grouped(&rows, Names::new(), 1),
                [0..22, 22..44, 44..65].map(|r| r.map(|i| format!("M{i:02}")).collect::<Names>())
            );
            assert_eq!(grouped(&rows, Names::new(), usize::MAX).len(), 65);
            assert_eq!(
                grouped(&rows, rows.keys().cloned().collect(), 4),
                [rows.keys().cloned().collect::<Names>()]
            );
        }

        #[test]
        fn masks_preserve_all_other_bits_and_strip_only_trailing_zero_bytes() {
            let mut mask = Mask::default();
            for i in [0, 7, 8, 31, 32, 64, 7] {
                mask.add(i);
            }
            assert_eq!(mask.0, [129, 1, 0, 128, 1, 0, 0, 0, 1]);
            for i in 0..80 {
                assert_eq!(mask.contains(i), [0, 7, 8, 31, 32, 64].contains(&i));
            }
            assert!(!mask.contains(usize::MAX));
            let mut other = Mask(vec![2, 4, 0]);
            other.merge(&mask);
            mask.merge(&other);
            assert_eq!(mask.0, [131, 5, 0, 128, 1, 0, 0, 0, 1]);
            assert_eq!(mask.0, other.0);
            mask.0.extend([0, 0]);
            let wire = STANDARD.decode(mask.encode::<Value>().unwrap()).unwrap();
            let mut restored = Vec::new();
            flate2::read::ZlibDecoder::new(wire.as_slice())
                .read_to_end(&mut restored)
                .unwrap();
            assert_eq!(restored, other.0);
            assert_eq!(
                Mask(vec![0; 8]).encode::<Value>().unwrap(),
                Mask::default().encode::<Value>().unwrap()
            );
        }
    }
}
