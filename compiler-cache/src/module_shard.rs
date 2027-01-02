//! Exact compiler branch of compiled-judge-runtime #839.from.641
//! (e4453739), lean_module_cache.py and lean_module_remote.py (46ede580).
//! Copyright 2026 The Omega Institute. Apache-2.0.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::compiler_keys::runtime::KeyGraph;
use std::collections::BTreeSet;

#[cfg(verus_keep_ghost)]
use crate::compiler_keys::runtime::refs;

// The ordinary closure intentionally intersects its roots with the graph.
// An addressed compiler restore must account for every explicit root first.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.is_none() == roots.deep_view().subset_of(graph.imports().dom()),
    out matches Some(name) ==> roots.deep_view().contains(name@)
        && !graph.imports().contains_key(name@),
))]
fn first_missing_root<'a, G: KeyGraph>(graph: &G, roots: &'a BTreeSet<String>) -> Option<&'a String> {
    let mut remaining = G::roots(roots);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant refs(G::remaining(&remaining)).to_set().difference(graph.imports().dom())
            == roots.deep_view().difference(graph.imports().dom()),
        decreases G::remaining(&remaining).len(),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        let before: Ghost<Seq<&String>> = verus_exec_expr!(Ghost(G::remaining(&remaining)));
        let Some(name) = G::next_root(&mut remaining) else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(refs(before@).len() == 0);
                assert(refs(before@).to_set() == Set::<Seq<char>>::empty());
                assert(roots.deep_view().difference(graph.imports().dom())
                    == refs(before@).to_set().difference(graph.imports().dom()));
                assert forall|key: Seq<char>| #[trigger] roots.deep_view().contains(key)
                    implies graph.imports().dom().contains(key) by {
                    if !graph.imports().dom().contains(key) {
                        assert(roots.deep_view().difference(graph.imports().dom()).contains(key));
                        assert(!refs(before@).to_set().contains(key));
                    }
                }
                assert(roots.deep_view().subset_of(graph.imports().dom()));
            }
            return None;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let tail = refs(G::remaining(&remaining));
            assert(refs(before@).drop_first() == tail);
            assert(refs(before@)[0] == name@);
            assert(refs(before@) == seq![name@] + tail);
            broadcast use vstd::seq_lib::lemma_seq_concat_contains_all_elements;
            vstd::assert_sets_equal!(refs(before@).to_set(), tail.to_set().insert(name@));
        }
        if !graph.contains(name) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(refs(before@).to_set().contains(name@));
                assert(refs(before@).to_set().difference(graph.imports().dom()).contains(name@));
                assert(roots.deep_view().difference(graph.imports().dom()).contains(name@));
                assert(roots.deep_view().contains(name@));
                assert(!roots.deep_view().subset_of(graph.imports().dom()));
            }
            return Some(name);
        }
    }
}

pub enum ShardTargets {
    Skip,
    File,
    Inline,
    Default,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == ShardTargets::Skip) <==> (file && empty_file),
    (route == ShardTargets::File) <==> (file && !empty_file),
    (route == ShardTargets::Inline) <==> (!file && inline),
    (route == ShardTargets::Default) <==> (!file && !inline),
))]
pub fn module_shard_forward(file: bool, empty_file: bool, inline: bool) -> ShardTargets {
    match (file, empty_file, inline) {
        (true, true, _) => ShardTargets::Skip,
        (true, false, _) => ShardTargets::File,
        (false, _, true) => ShardTargets::Inline,
        (false, _, false) => ShardTargets::Default,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (known_kind && known_mode && (!staged || (addressed && explicit_kind))),
))]
pub fn module_shard_valid(
    staged: bool,
    addressed: bool,
    explicit_kind: bool,
    known_kind: bool,
    known_mode: bool,
) -> bool {
    known_kind && known_mode && (!staged || (addressed && explicit_kind))
}

#[cfg_attr(verus_keep_ghost,verus_spec(parsed => ensures
    (parsed == Ok(true)) == (value@ == "true"@),
    (parsed == Ok(false)) == (value@ == "false"@),
    (parsed is Err) == (value@ != "true"@ && value@ != "false"@),
))]
fn boolean(value: &str) -> Result<bool, &'static str> {
    if value == "true" {
        Ok(true)
    } else if value == "false" {
        Ok(false)
    } else {
        Err("expected true or false")
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (entry@ == "restore"@ && kind@ == "compiler"@ && addressed && mode@ == "targets-file"@),
))]
fn exact_inputs(entry: &str, kind: &str, staged: bool, addressed: bool, mode: &str) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! { reveal_strlit("compiler"); }
    entry == "restore"
        && addressed
        && module_shard_valid(
            staged,
            addressed,
            !kind.is_empty(),
            kind == "compiler",
            mode == "targets-file",
        )
}

#[cfg_attr(verus_keep_ghost,verus_spec(use_saved => ensures
    use_saved == (dag && environment_matches),
))]
fn snapshot_available(dag: bool, environment_matches: bool) -> bool {
    dag && environment_matches
}

#[cfg_attr(verus_keep_ghost, verus_spec(kind => ensures
    (kind == 2) == v2,
    (kind == 1) == (!v2 && !verified && v1),
    (kind == 0) == (!v2 && (verified || !v1)),
))]
fn compiler_plan(v2: bool, verified: bool, v1: bool) -> u8 {
    if v2 {
        2
    } else if !verified && v1 {
        1
    } else {
        0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (explicit_compiler && checkout@ == source@),
))]
fn same_checkout(explicit_compiler: bool, checkout: &[u8], source: &[u8]) -> bool {
    explicit_compiler && crate::publication_policy::equal_bytes(checkout, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (schema && kind && source && version && mathlib),
))]
fn checked_plan(schema: bool, kind: bool, source: bool, version: bool, mathlib: bool) -> bool {
    schema && kind && source && version && mathlib
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    code == if requested == restored { 0u8 } else { 1u8 },
))]
fn exact_status(requested: usize, restored: usize) -> u8 {
    if requested == restored { 0 } else { 1 }
}

// The original reader selects one index, validates the checkout and tries
// the same-source snapshot before fresh keys. No error becomes a cache miss.
// The proof records actual I/O observations, including the index handed to
// the installer and the counts returned by that installation.
#[cfg(verus_keep_ghost)]
verus! {
pub enum Read<T,E> {
    Index(bool, Result<Option<T>,E>),
    Checkout(T, Result<(String,bool),E>),
    Plan(T, Result<Option<T>,E>),
    Keys(Result<T,E>),
    Install(T,String,T,Result<(usize,usize),E>),
}
pub trait Reader {
    type Data;
    type Error;
    spec fn calls(&self) -> Seq<Read<Self::Data,Self::Error>>;
    spec fn unavailable(&self) -> Seq<Seq<char>>;
    fn staged(&mut self) -> (r:Result<Option<Self::Data>,Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Read::Index(true,r)),
            final(self).unavailable() == old(self).unavailable(),
            final(self).observes() == old(self).observes();
    fn published(&mut self) -> (r:Result<Option<Self::Data>,Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Read::Index(false,r)),
            final(self).unavailable() == old(self).unavailable(),
            final(self).observes() == old(self).observes();
    fn checkout(&mut self, index:&Self::Data) -> (r:Result<(String,bool),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Read::Checkout(*index,r)),
            final(self).unavailable() == old(self).unavailable();
    fn snapshot(&mut self, index:&Self::Data) -> (r:Result<Option<Self::Data>,Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Read::Plan(*index,r)),
            final(self).unavailable() == old(self).unavailable();
    fn keys(&mut self) -> (r:Result<Self::Data,Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Read::Keys(r)),
            final(self).unavailable() == old(self).unavailable();
    fn install(&mut self, index:&Self::Data, head:String, data:Self::Data) -> (r:Result<(usize,usize),Self::Error>)
        ensures final(self).calls() == old(self).calls().push(Read::Install(*index,head,data,r)),
            final(self).unavailable() == old(self).unavailable();
    spec fn observes(&self) -> bool;
    fn observing(&self) -> (r:bool) ensures r == self.observes();
    fn note_unavailable(&mut self, name:&str)
        ensures final(self).calls() == old(self).calls(),
            final(self).unavailable() == old(self).unavailable().push(name@);
}

spec fn unavailable_names(names:Seq<&str>) -> Seq<Seq<char>> {
    names.map_values(|name:&str| name@)
}

pub open spec fn installed<T,E>(calls:Seq<Read<T,E>>, i:int, idx:T, head:String, data:T, out:Result<u8,E>) -> bool {
    calls.len() == i+1 && match calls[i] {
        Read::Install(a,h,d,r) => a == idx && h == head && data == d && out == match r {
            Err(e) => Err(e),
            Ok((wanted,got)) => Ok(if wanted == got { 0u8 } else { 1u8 }),
        },
        _ => false,
    }
}
pub open spec fn local<T,E>(calls:Seq<Read<T,E>>, i:int, idx:T, head:String, out:Result<u8,E>) -> bool {
    calls.len() > i && match calls[i] {
        Read::Keys(Err(e)) => calls.len() == i+1 && out == Err(e),
        Read::Keys(Ok(data)) => installed(calls, i+1, idx, head, data, out),
        _ => false,
    }
}
pub open spec fn recovery<T,E>(calls:Seq<Read<T,E>>, i:int, staged:bool, out:Result<u8,E>) -> bool {
    calls.len() > i && match calls[i] {
        Read::Index(flag,r) => flag == staged && match r {
            Err(e) => calls.len() == i+1 && out == Err(e),
            Ok(None) => calls.len() == i+1 && out == Ok(3u8),
            Ok(Some(idx)) => calls.len() > i+1 && match calls[i+1] {
                Read::Checkout(a,seen) => a == idx && match seen {
                    Err(e) => calls.len() == i+2 && out == Err(e),
                    Ok((head,false)) => local(calls,i+2,idx,head,out),
                    Ok((head,true)) => calls.len() > i+2 && match calls[i+2] {
                        Read::Plan(b,saved) => b == idx && match saved {
                            Err(e) => calls.len() == i+3 && out == Err(e),
                            Ok(None) => local(calls,i+3,idx,head,out),
                            Ok(Some(data)) => installed(calls,i+3,idx,head,data,out),
                        },
                        _ => false,
                    }
                },
                _ => false,
            }
        },
        _ => false,
    }
}
}

#[cfg(not(verus_keep_ghost))]
pub trait Reader {
    type Data;
    type Error;
    fn staged(&mut self) -> Result<Option<Self::Data>, Self::Error>;
    fn published(&mut self) -> Result<Option<Self::Data>, Self::Error>;
    fn checkout(&mut self, index: &Self::Data) -> Result<(String, bool), Self::Error>;
    fn snapshot(&mut self, index: &Self::Data) -> Result<Option<Self::Data>, Self::Error>;
    fn keys(&mut self) -> Result<Self::Data, Self::Error>;
    fn install(
        &mut self,
        index: &Self::Data,
        head: String,
        data: Self::Data,
    ) -> Result<(usize, usize), Self::Error>;
    fn observing(&self) -> bool;
    fn note_unavailable(&mut self, name: &str);
}

#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    final(io).calls() == old(io).calls(),
    final(io).unavailable() == old(io).unavailable() + unavailable_names(names@),
))]
fn report_unavailable_roots<R: Reader>(io: &mut R, names: &[&str]) {
    let mut at = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        vstd::assert_seqs_equal!(unavailable_names(names@.take(0)), Seq::<Seq<char>>::empty());
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            at <= names.len(),
            io.calls() == old(io).calls(),
            io.unavailable() == old(io).unavailable() + unavailable_names(names@.take(at as int)),
        decreases names.len() - at,
    ))]
    while at < names.len() {
        io.note_unavailable(names[at]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(unavailable_names(names@.take(at as int + 1))
                == unavailable_names(names@.take(at as int)).push(names@[at as int]@)) by {
                vstd::assert_seqs_equal!(
                    unavailable_names(names@.take(at as int + 1)),
                    unavailable_names(names@.take(at as int)).push(names@[at as int]@));
            }
            vstd::assert_seqs_equal!(io.unavailable(),
                old(io).unavailable() + unavailable_names(names@.take(at as int + 1)));
        }
        at += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(names@.take(at as int) == names@); }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    recovery(final(io).calls(), old(io).calls().len() as int, staged, out),
    if out == Ok::<u8, R::Error>(3) && old(io).observes() {
        final(io).unavailable() == old(io).unavailable() + unavailable_names(notice_roots@)
    } else {
        final(io).unavailable() == old(io).unavailable()
    },
))]
fn restore_published<R: Reader>(
    io: &mut R, staged: bool, notice_roots: &[&str],
) -> Result<u8, R::Error> {
    let selected = if staged {
        io.staged()?
    } else {
        io.published()?
    };
    let Some(index) = selected else {
        if io.observing() {
            report_unavailable_roots(io, notice_roots);
        }
        return Ok(3);
    };
    let (head, same) = io.checkout(&index)?;
    let snapshot = if same { io.snapshot(&index)? } else { None };
    let checkout = match snapshot {
        Some(saved) => saved,
        None => io.keys()?,
    };
    let (wanted, restored) = io.install(&index, head, checkout)?;
    Ok(exact_status(wanted, restored))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_keys::runtime::{
        current_environment, dependency_order, import_closure, targets,
    };
    use crate::compiler_workers::runtime::checked_modules;
    use crate::module_promotion::{
        missing_plan,
        runtime::{
            assets, check_index_identity, check_source, compiler_observing, field, published,
            read_bytes, restore_head, select_checkout, validate_base, validate_compiler_owners,
            write_compiler_member,
        },
    };
    use crate::staged_compiler::finish_published;
    use crate::staged_compiler::runtime::{Observer, digest, staged_index, truthy};
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsString,
        fs,
        path::Path,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // lean_module_remote.published accepts only a promoted Release. Keep
    // #631's label, marker, historical ref and source checks. The index cache
    // carries bytes only and never supplies the authoritative digest.
    // verus-boundary 7aa16d741d9c1bb4b2e46c0c5f0e0e8622deaed28807b4a2037108087cfe19e8 Retain the digest used by Observer::index after authenticating the promoted index and its coordinates.
    fn published_index(
        observer: &Observer,
        tag: &str,
        published_digest: &mut Option<String>,
    ) -> Result<Option<Value>> {
        let source = tag
            .get(13..53)
            .filter(|s| crate::publication_policy::compiler_tag(tag.as_bytes(), s.as_bytes()))
            .ok_or("invalid module version")?;
        let Some(release) = published(source, false)? else {
            return Ok(None);
        };
        check_source(&release, tag, source)?;
        let catalog = assets(&release)?;
        let asset = catalog.get("index.json").ok_or("missing published index")?;
        let address = digest(asset).ok_or("invalid module index metadata")?;
        let index = observer.index(tag, asset, address)?;
        check_index_identity(&index, tag, source, "compiler")?;
        *published_digest = Some(address.to_owned());
        Ok(Some(index))
    }

    // verus-boundary cc1cce1f1459d6eab68aa747eef8cf8b0ca887a97ec36c9e6f414bddb688d1a8 Map optional Release metadata and JSON size to the original missing_plan predicate.
    fn present(asset: Option<&Value>) -> bool {
        !missing_plan(
            asset.is_some(),
            asset.is_some_and(|a| a["state"] == "starter"),
            asset.and_then(|a| a["size"].as_u64()).unwrap_or(u64::MAX),
        )
    }

    // lean_module_cache.checked_compiler_plan. A damaged v2 is an error,
    // never a reason to admit a legacy plan.
    // verus-boundary 7f10feb2479d3b853991eb15f8bb3844ad1e6c970514edcf82484619d1087912 Read Release metadata and plan JSON, using compiler_plan for the selected asset and checked_plan for the five publication fields.
    fn checked_compiler_plan(observer: &mut Observer, index: &Value) -> Result<Option<Value>> {
        let catalog = observer.catalog(field(index, "version")?)?;
        let v2 = catalog.get("compiler-plan-v2.json");
        let v1 = catalog.get("compiler-plan-v1.json");
        let asset = match compiler_plan(
            present(v2),
            truthy(&index["compiler_imports_verified"]),
            present(v1),
        ) {
            2 => v2,
            1 => v1,
            _ => return Ok(None),
        }
        .ok_or("missing compiler plan")?;
        let plan: Value = serde_json::from_slice(&read_bytes(asset)?)?;
        if !checked_plan(
            plan["schema"] == index["schema"],
            plan["kind"] == index["kind"],
            plan["source"] == index["source"],
            plan["version"] == index["version"],
            plan["mathlib"] == index["mathlib"],
        ) {
            return Err("compiler restore plan differs from publication".into());
        }
        Ok(Some(plan))
    }

    struct Recovery<'a> {
        observer: Observer<'a>,
        published_digest: Option<String>,
        tag: &'a str,
        staged: bool,
        roots: &'a [OsString],
    }
    impl Reader for Recovery<'_> {
        type Data = Value;
        type Error = Box<dyn std::error::Error>;
        // verus-boundary 68d16e008d38c4f8dcf13b11e4cd7e1b7fc3f3f1c580577dd57dcd87cb66b555 Delegate to the #668 Release observer, including its optional Actions bytes and GitHub digest output.
        fn staged(&mut self) -> Result<Option<Value>> {
            staged_index(&mut self.observer, self.tag)
        }
        // verus-boundary 887e64c998a8be8f572a216765141ecb7eb11c54f3b8864620b96c65d8ef647b Pass the bound tag and Release observer to the published index adapter.
        fn published(&mut self) -> Result<Option<Value>> {
            published_index(&self.observer, self.tag, &mut self.published_digest)
        }

        // verus-boundary a6f6f880dd44d9cb59ad8f5b159cd5972b66bb5b554a3fa9c2cdcf7d71acb15c Forward the process observation setting to the exact reader.
        fn observing(&self) -> bool {
            compiler_observing()
        }

        // verus-boundary ea0770b7749e1f4e053a8cbf7a316c49f8a527a7124b43cd7e49e4b7ac40f088 Render an unavailable root on stderr using the compiler member encoder.
        fn note_unavailable(&mut self, name: &str) {
            write_compiler_member(name, "publication-unavailable");
        }

        // verus-boundary 81bb17512ebe65d9c30eb30f800e43d0a09bd0a97a3cf46c8b0995c789ab3ca4 Verify index identity and ownership of its physical shards before reading the checkout.
        fn checkout(&mut self, index: &Value) -> Result<(String, bool)> {
            validate_base(index, "compiler")?;
            validate_compiler_owners(index)?;
            let head = restore_head()?;
            let same = same_checkout(
                index["kind"] == "compiler",
                head.as_bytes(),
                field(index, "source")?.as_bytes(),
            );
            Ok((head, same))
        }

        // verus-boundary f1085f96cba9c2a777ecbef7c8ff2250b19fad110cfa78d5f3ce051d514d493b Read plan bytes, local toolchain and manifest, then decode the worker tuple and verify recorded files only for snapshot_available.
        fn snapshot(&mut self, index: &Value) -> Result<Option<Value>> {
            let Some(mut saved) = checked_compiler_plan(&mut self.observer, index)? else {
                return Ok(None);
            };
            let dag = &saved["compiler_dag"];
            let present = truthy(dag);
            let compatible = present
                && dag
                    .get("environment")
                    .ok_or("missing compiler environment")?
                    == &json!(current_environment()?);
            if !snapshot_available(present, compatible) {
                return Ok(None);
            }
            let modules = checked_modules(dag)?;
            saved["modules"] = modules;
            Ok(Some(saved))
        }

        // verus-boundary a1f824dc82de4ce288f49cb1055515c1aa0311e56c77b1495debf04e92fa959c Read local source headers via the checkout key reader for the supplied OS root names.
        fn keys(&mut self) -> Result<Value> {
            targets(self.roots)
        }

        // verus-boundary 90354f139c8cf7283e05536824b624b3a5f3c86517ac4588fc2d459775422b2e Decode dependency rows, pass the deduplicated requested roots to first_missing_root and use the existing closure and installer for the validated scope. Format the missing-root error and emit the existing JSON counts.
        fn install(
            &mut self,
            index: &Value,
            head: String,
            mut checkout: Value,
        ) -> Result<(usize, usize)> {
            let rows = checkout["targets"]
                .as_object_mut()
                .ok_or("missing compiler targets")?;
            let graph = rows
                .iter()
                .map(|(name, row)| Ok((name.clone(), serde_json::from_value(row["deps"].clone())?)))
                .collect::<Result<BTreeMap<String, Vec<String>>>>()?;
            dependency_order(&graph)?;
            let requested: BTreeSet<_> = self
                .roots
                .iter()
                .map(|s| s.to_string_lossy().into_owned())
                .collect();
            if let Some(name) = first_missing_root(&graph, &requested) {
                return Err(format!("unknown Lean module: {name}").into());
            }
            let wanted = import_closure(&graph, &requested);
            rows.retain(|name, _| wanted.contains(name));
            let source = field(index, "source")?;
            let exact = crate::module_promotion::runtime::exact_count(index, &checkout)?;
            let checkout = crate::compiler_alias::prefer_exact(
                self.staged, head == source, checkout, exact, wanted.len(), || {
                    let mut other = crate::compiler_keys::runtime::replay_targets(self.roots, source)?;
                    let rows = other["targets"].as_object_mut()?;
                    rows.retain(|name, _| wanted.contains(name));
                    let count = crate::module_promotion::runtime::exact_count(index, &other).ok()?;
                    Some((other, count))
                },
            );
            let outcome = select_checkout(
                index, &checkout, Some(head), false, false, None, Some(self.observer.deadline()),
            )?;
            let compiled: BTreeSet<String> = serde_json::from_value(outcome["restored"].clone())?;
            let exact = wanted.intersection(&compiled).count();
            println!(
                "{}",
                json!({"requested":wanted.len(),"restored":exact,
            "compiler_restored":exact,"source":index["source"]})
            );
            Ok((wanted.len(), exact))
        }
    }

    // verus-boundary 1d763fc7bd1c8d423159113e22484c45c90e74c8612b5cdc9895f72d84638c5a Decode OS inputs, open the bound observer and pass its published index address and the exact recovery status to finish_published.
    fn command(args: &[OsString]) -> Result<u8> {
        let [entry, kind, staged, version, mode, file] = args else {
            return Err("expected restore KIND STAGED VERSION MODE TARGETS".into());
        };
        let staged = boolean(staged.to_str().unwrap_or_default())?;
        if !exact_inputs(
            entry.to_str().unwrap_or_default(),
            kind.to_str().unwrap_or_default(),
            staged,
            !version.is_empty(),
            mode.to_str().unwrap_or_default(),
        ) {
            return Err("invalid module shard restore inputs".into());
        }
        let names = fs::read_to_string(file)?;
        if matches!(
            module_shard_forward(true, names.trim().is_empty(), false),
            ShardTargets::Skip
        ) {
            return Ok(0);
        }
        let notice_roots: Vec<_> = names.split_whitespace()
            .collect::<BTreeSet<_>>().into_iter().collect();
        let roots: Vec<_> = names.split_whitespace().map(OsString::from).collect();
        let tag = version.to_str().ok_or("invalid module version")?;
        crate::publication_policy::check_compiler_workspace_address(tag)?;
        let mut io = Recovery {
            observer: Observer::start(Path::new("."))?,
            published_digest: None,
            tag,
            staged,
            roots: &roots,
        };
        let code = restore_published(&mut io, staged, &notice_roots)?;
        finish_published(
            &io.observer,
            code,
            std::env::var("LEAN_MODULE_READ_TRACE").as_deref() == Ok("1"),
            io.published_digest.as_deref(),
        )
    }

    // verus-boundary 9b8b1d204a9eb483733f125b929eb23dbaa2e282a2fef702a90996a48f775db0 Write the CLI diagnostic to stderr and expose the reader status as a process exit code.
    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        match command(args) {
            Ok(code) => ExitCode::from(code),
            Err(err) => {
                eprintln!("module-shard-recovery restore: {err}");
                ExitCode::FAILURE
            }
        }
    }
}
