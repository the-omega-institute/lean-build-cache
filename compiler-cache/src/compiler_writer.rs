//! Persist a compiler plan only for the protected publisher and its clean checkout.
use crate::publication_policy::{PLAN_ASSET, addressed_tag, release_metadata_size};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg(verus_keep_ghost)]
verus! {
spec fn compiler_address(tag: Seq<u8>, source: Seq<u8>) -> bool {
    let prefix = "lean-modules-".spec_bytes();
    tag.len() == 53 && source.len() == 40 && tag == prefix + source &&
        forall|i: int| 0 <= i < 40 ==> ('0' as u8) <= (#[trigger] source[i]) <= ('9' as u8)
            || ('a' as u8) <= source[i] <= ('f' as u8)
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (protected && compiler && coherent && compiler_address(tag@, source@))
))]
fn allowed(protected: bool, compiler: bool, coherent: bool, tag: &[u8], source: &[u8]) -> bool {
    let ok = protected
        && compiler
        && coherent
        && tag.len() == 53
        && source.len() == 40
        && addressed_tag(tag, source, false);
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("lean-modules-");
        reveal_strlit("");
        vstd::string::is_ascii_spec_bytes("lean-modules-");
        vstd::string::is_ascii_spec_bytes("");
        let prefix = "lean-modules-".spec_bytes();
        if ok {
            vstd::assert_seqs_equal!(tag@.subrange(13, 53).subrange(0, 40), tag@.subrange(13, 53));
            vstd::assert_seqs_equal!(tag@, prefix + source@);
        } else if compiler_address(tag@, source@) {
            vstd::assert_seqs_equal!(tag@.subrange(0, 13), prefix);
            vstd::assert_seqs_equal!(tag@.subrange(13, 53).subrange(0, 40), source@);
            vstd::assert_seqs_equal!(tag@.subrange(13, 53).subrange(40, 40), "".spec_bytes());
        }
    }
    ok
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (0 < size <= 134217728)
))]
fn metadata_size(size: usize) -> bool {
    size > 0 && size <= 134217728
}

// The size applies to the encoded asset. The checkout's LF is not on the wire.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out.is_ok() == crate::publication_policy::metadata_fits(name, data.len() as u64),
    out.is_ok() ==> out->Ok_0 == data,
    out.is_err() ==> out == Err::<Vec<u8>,&str>("invalid compiler metadata size"),
))]
fn encode(name: &str, data: Vec<u8>) -> Result<Vec<u8>, &'static str> {
    if !release_metadata_size(name, data.len() as u64) {
        return Err("invalid compiler metadata size");
    }
    Ok(data)
}

#[cfg(test)]
#[cfg(not(verus_keep_ghost))]
#[test]
fn compiler_plan_limit_does_not_expand_layout_or_catalog() {
    const OLD: usize = 134_217_728;
    const MAX: u64 = 1_073_741_824;
    assert_eq!(PLAN_ASSET, "compiler-plan-v2.json");
    for n in [0, 1, OLD as u64, OLD as u64 + 1, MAX, MAX + 1, u64::MAX] {
        assert_eq!(release_metadata_size(PLAN_ASSET, n), (1..=MAX).contains(&n));
        for name in [
            "publication-layout.json",
            "compiler-plan-v1.json",
            "compiler-plan-v2.json.tmp",
        ] {
            assert_eq!(
                release_metadata_size(name, n),
                (1..=OLD as u64).contains(&n)
            );
        }
    }
    assert!(metadata_size(OLD));
    assert!(!metadata_size(OLD + 1));
    assert!(encode(PLAN_ASSET, Vec::new()).is_err());
    let payload = b" { } ";
    assert_eq!(encode(PLAN_ASSET, payload.to_vec()).unwrap(), payload);
}

#[cfg_attr(verus_keep_ghost,verus_spec(write => ensures
    write == (!finished && !resumed)
))]
fn write_layout(finished: bool, resumed: bool) -> bool {
    !finished && !resumed
}

// A catalog-only publication still has to recheck the source after a PUT.
// For a full publication the Release receives the exact bytes checked here.
struct Header<'a> {
    source: &'a str,
    tag: &'a str,
    repository: bool,
    compiler: bool,
    schema: bool,
    coherent: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
enum Step<'a, E> {
    Header(Result<Header<'a>, E>),
    Checkout(Seq<char>, Result<(), E>),
    Encode(Result<Vec<u8>, E>),
    Catalog(Result<Option<Vec<u8>>, E>),
    Put(Seq<u8>, Result<(), E>),
    Store(Option<Seq<u8>>, Seq<u8>, Result<(), E>),
}

spec fn contents(layout: Option<&[u8]>) -> Option<Seq<u8>> {
    match layout { Some(v) => Some(v@), None => None }
}

trait Writer<'a> {
    type Error;
    spec fn log(&self) -> Seq<Step<'a, Self::Error>>;
    fn header(&mut self) -> (r: Result<Header<'a>, Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Header(r));
    fn verify(&mut self, source: &str) -> (r: Result<(), Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Checkout(source@, r));
    fn serialize(&mut self) -> (r: Result<Vec<u8>, Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Encode(r));
    fn catalog(&mut self) -> (r: Result<Option<Vec<u8>>, Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Catalog(r));
    fn put(&mut self, data: &[u8]) -> (r: Result<(), Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Put(data@, r));
    fn store(&mut self, layout: Option<&[u8]>, plan: &[u8]) -> (r: Result<(), Self::Error>)
        ensures final(self).log() == old(self).log().push(Step::Store(contents(layout), plan@, r));
    fn error(&self, message: &'static str) -> Self::Error;
}

spec fn released<E>(log: Seq<Step<E>>, i: int, layout: Option<&[u8]>, plan: Option<Vec<u8>>,
    out: Result<Option<Vec<u8>>, E>) -> bool {
    match plan {
        None => log.len() == i && out == Ok(None),
        Some(bytes) => log.len() == i + 1 && match log[i] {
            Step::Store(l, p, result) => l == contents(layout) && p == bytes@ &&
                match result { Err(e) => out == Err(e), Ok(()) => out == Ok(plan) },
            _ => false,
        },
    }
}

spec fn catalogued<E>(log: Seq<Step<E>>, i: int, source: &str, layout: Option<&[u8]>,
    plan: Option<Vec<u8>>, out: Result<Option<Vec<u8>>, E>) -> bool {
    let n = log.len() - i;
    n > 0 && match log[i] {
        Step::Catalog(Err(e)) => n == 1 && out == Err(e),
        Step::Catalog(Ok(None)) => released(log, i+1, layout, plan, out),
        Step::Catalog(Ok(Some(data))) =>
            if !(0 < data.len() <= 134217728) { n == 1 && out is Err }
            else { n >= 2 && match log[i+1] {
                Step::Put(p, r) => p == data@ && match r {
                    Err(e) => n == 2 && out == Err(e),
                    Ok(()) => n >= 3 && match log[i+2] {
                        Step::Checkout(s, check) => s == source@ && match check {
                            Err(e) => n == 3 && out == Err(e),
                            Ok(()) => released(log, i+3, layout, plan, out),
                        },
                        _ => false,
                    },
                },
                _ => false,
            }},
        _ => false,
    }
}

spec fn persisted<E>(log: Seq<Step<E>>, i: int, admission: Result<(), E>, layout: Option<&[u8]>,
    full: bool, out: Result<Option<Vec<u8>>, E>) -> bool {
    let n = log.len() - i;
    match admission {
        Err(e) => n == 0 && out == Err(e),
        Ok(()) => n > 0 && match log[i] {
            Step::Header(Err(e)) => n == 1 && out == Err(e),
            Step::Header(Ok(h)) => if !(h.repository && h.compiler && h.schema && h.coherent
                    && compiler_address(h.tag.spec_bytes(), h.source.spec_bytes())) {
                n == 1 && out is Err
            } else { n >= 2 && match log[i+1] {
                Step::Checkout(s, r) => s == h.source@ && match r {
                    Err(e) => n == 2 && out == Err(e),
                    Ok(()) => if !full { catalogued(log, i+2, h.source, layout, None, out) }
                        else { n >= 3 && match log[i+2] {
                            Step::Encode(Err(e)) => n == 3 && out == Err(e),
                            Step::Encode(Ok(bytes)) => if 0 < bytes.len() <= 1_073_741_824 {
                                catalogued(log, i+3, h.source, layout, Some(bytes), out)
                            } else { n == 3 && out is Err },
                            _ => false,
                        }},
                },
                _ => false,
            }},
            _ => false,
        },
    }
}
}

#[cfg(not(verus_keep_ghost))]
trait Writer<'a> {
    type Error;
    fn header(&mut self) -> Result<Header<'a>, Self::Error>;
    fn verify(&mut self, source: &str) -> Result<(), Self::Error>;
    fn serialize(&mut self) -> Result<Vec<u8>, Self::Error>;
    fn catalog(&mut self) -> Result<Option<Vec<u8>>, Self::Error>;
    fn put(&mut self, data: &[u8]) -> Result<(), Self::Error>;
    fn store(&mut self, layout: Option<&[u8]>, plan: &[u8]) -> Result<(), Self::Error>;
    fn error(&self, message: &'static str) -> Self::Error;
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    catalogued(final(io).log(), old(io).log().len() as int, source, layout, plan, out),
    final(io).log().take(old(io).log().len() as int) == old(io).log(),
    out is Ok ==> out == Ok::<Option<Vec<u8>>, I::Error>(plan),
))]
fn publish_catalog<'a, I: Writer<'a>>(
    io: &mut I,
    source: &str,
    layout: Option<&[u8]>,
    plan: Option<Vec<u8>>,
) -> Result<Option<Vec<u8>>, I::Error> {
    if let Some(data) = io.catalog()? {
        if !metadata_size(data.len()) {
            return Err(io.error("invalid compiler catalog size"));
        }
        io.put(data.as_slice())?;
        io.verify(source)?;
    }
    if let Some(data) = &plan {
        io.store(layout, data.as_slice())?;
    }
    Ok(plan)
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    persisted(final(io).log(), old(io).log().len() as int, admission, layout, full, out),
    out is Ok ==> out->Ok_0.is_some() == full,
))]
fn persist_plan<'a, I: Writer<'a>>(
    io: &mut I,
    admission: Result<(), I::Error>,
    layout: Option<&[u8]>,
    full: bool,
) -> Result<Option<Vec<u8>>, I::Error> {
    admission?;
    let h = io.header()?;
    if !allowed(
        h.repository,
        h.compiler && h.schema,
        h.coherent,
        h.tag.as_bytes(),
        h.source.as_bytes(),
    ) {
        return Err(io.error("unexpected compiler publisher or plan"));
    }
    io.verify(h.source)?;
    #[cfg(verus_keep_ghost)]
    proof! { crate::publication_policy::compiler_plan_limit(); }
    let plan = if full {
        match encode(PLAN_ASSET, io.serialize()?) {
            Ok(bytes) => Some(bytes),
            Err(e) => return Err(io.error(e)),
        }
    } else {
        None
    };
    #[cfg(verus_keep_ghost)]
    let prefix: Ghost<Seq<Step<'a, I::Error>>> = verus_exec_expr!(Ghost(io.log()));
    let out = publish_catalog(io, h.source, layout, plan);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| 0 <= j < prefix@.len() implies #[trigger] io.log()[j] == prefix@[j] by {
            assert(io.log().take(prefix@.len() as int)[j] == io.log()[j]);
        }
    }
    out
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{Physical, select};
    use crate::compiler_recovery::runtime::units;
    use crate::module_promotion::runtime::{put_catalog, verify_checkout};
    use crate::staged_compiler::runtime::wire_json;
    use serde_json::{Map, Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn catalog(plan: &Value) -> Result<Option<Vec<u8>>> {
        let mut rows = Map::new();
        let mut seen = BTreeSet::new();
        let mathlib = plan["mathlib"].as_str().ok_or("missing compiler mathlib")?;
        let targets = plan["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        for (key, unit) in plan["compiler_dag"]["units"]
            .as_object()
            .ok_or("missing compiler units")?
        {
            let mut inputs = Map::new();
            for member in unit["members"]
                .as_array()
                .ok_or("missing compiler members")?
            {
                let name = member.as_str().ok_or("invalid compiler member")?;
                if !seen.insert(name) {
                    return Err("repeated compiler member".into());
                }
                let target = targets.get(name).ok_or("unknown compiler member")?;
                inputs.insert(
                    name.to_owned(),
                    json!(target["key"].as_str().ok_or("missing compiler input")?),
                );
            }
            if inputs.is_empty() {
                return Err("empty compiler unit".into());
            }
            rows.insert(
                key.clone(),
                json!({"inputs":inputs,"context":unit["context"],"deps":unit["deps"]}),
            );
        }
        if rows.is_empty() {
            return Ok(None);
        }
        let catalog = json!({"format":"compiler-checkpoints-v3","mathlib":mathlib,"units":rows});
        // The reader recomputes each content address. Walk its dependency graph
        // with an empty cache to reject cycles and unknown prerequisites.
        let checked = json!({"compiler_dag":{"units":units(&catalog,true)?}});
        select(&checked, &BTreeMap::new(), &Physical::default())?;
        Ok(Some(wire_json(&catalog)?.into_bytes()))
    }

    pub(crate) fn compose(mut req: Value) -> Result<(Value, Option<Vec<u8>>)> {
        use crate::module_promotion::runtime::validate_layout;
        use crate::shard_plan::runtime::distribute;
        use crate::staged_compiler::runtime::fingerprint;
        use std::cmp::Reverse;
        let mut plan = req["plan"].take();
        let finished = req["finished"]
            .as_bool()
            .ok_or("missing publication state")?;
        let resumed = req["resumed"].as_bool().ok_or("missing checkpoint state")?;
        let fresh = write_layout(finished, resumed);
        if plan["source_only"] != !fresh || req["base"]["version"] != plan["base_version"] {
            return Err("inconsistent compiler base or publication state".into());
        }
        let mut dag = req["schedule"].take();
        dag.as_object_mut()
            .ok_or("missing compiler schedule")?
            .remove("catalog");
        let targets = plan["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        if !dag["modules"]
            .as_object()
            .ok_or("missing worker metadata")?
            .keys()
            .eq(targets.keys())
            || !dag["files"].is_object()
            || !dag["environment"].is_array()
            || !dag["seeds"].is_object()
        {
            return Err("incomplete compiler worker snapshot".into());
        }
        let workers = usize::try_from(req["workers"].as_u64().ok_or("missing workers")?)?;
        let mut groups = Map::new();
        let mut missing = Vec::new();
        let mut partials = Map::new();
        let shards = plan["shards"]
            .as_object()
            .ok_or("missing compiler shards")?;
        let existing = plan["inherited"]
            .as_object()
            .ok_or("missing compiler receipts")?;
        if existing.keys().any(|n| !shards.contains_key(n)) {
            return Err("unknown inherited group".into());
        }
        for (name, shard) in shards {
            let mut weight = 0u64;
            for member in shard["members"].as_array().ok_or("missing shard members")? {
                let n = member.as_str().ok_or("invalid shard member")?;
                if plan["targets"][n]["shard"] != name.as_str() {
                    return Err("wrong compiler shard owner".into());
                }
                weight = weight
                    .checked_add(req["sizes"][n].as_u64().ok_or("missing compiler size")?)
                    .ok_or("compiler weight overflow")?;
            }
            groups.insert(name.clone(), shard["members"].clone());
            if let Some(row) = existing.get(name) {
                if req["base"]["shards"][name] != *row {
                    partials.insert(name.clone(), row.clone());
                }
            } else {
                missing.push((Reverse(weight), name.clone()));
            }
        }
        let lanes = distribute(missing, workers)?;
        let inputs = targets
            .iter()
            .map(|(n, t)| json!([n, t["key"]]))
            .collect::<Vec<_>>();
        let fp = fingerprint(&json!([
            ["lean-module-shards-v1", "compiler"],
            plan["mathlib"],
            inputs
        ]))?;
        let mut layout = json!({"version":plan["version"],"mathlib_version":plan["mathlib_version"],
            "base_version":plan["base_version"],"kind":"compiler","capacity":plan["capacity"],
            "partials":partials,"groups":groups,"fingerprint":fp});
        if !lanes.is_empty() && req["legacy"].as_object().is_some_and(|obj| !obj.is_empty()) {
            layout["legacy"] = req["legacy"].clone();
            plan["legacy"] = req["legacy"].clone();
        }
        validate_layout(
            &layout,
            &plan,
            plan["version"].as_str().ok_or("missing compiler tag")?,
        )?;
        plan["lanes"] = json!(lanes);
        plan["source_only"] = json!(true);
        plan["compiler_dag"] = dag;
        let layout = if fresh {
            Some(encode(
                "publication-layout.json",
                wire_json(&layout)?.into_bytes(),
            )?)
        } else {
            None
        };
        Ok((plan, layout))
    }

    struct Plan<'a>(&'a Value);

    impl<'a> Writer<'a> for Plan<'a> {
        type Error = Box<dyn std::error::Error>;

        // verus-boundary 6783088dd12973812deb3285d15a49a63efd2ef3ea282f0914712550ac006c23 Project the repository environment and the source, tag, kind, schema and coherence JSON fields for persist_plan.
        fn header(&mut self) -> Result<Header<'a>> {
            let plan = self.0;
            Ok(Header {
                source: plan["source"].as_str().ok_or("missing compiler source")?,
                tag: plan["version"].as_str().ok_or("missing compiler version")?,
                repository: env::var("GITHUB_REPOSITORY")? == crate::publication_policy::REPO,
                compiler: plan["kind"] == "compiler",
                schema: plan["schema"] == "lean-module-shards-v1",
                coherent: plan["compiler_dag"]["coherent"] == true,
            })
        }

        // verus-boundary 67fe4eb51382fd96281ad0379b03f576f0834d0e87d08137739c4231135106f9 Forward the pinned source to the Git checkout reader and return its result.
        fn verify(&mut self, source: &str) -> Result<()> {
            verify_checkout(source)
        }

        // verus-boundary 336f63cc9a79c8bb2df2005f185a89fd1b56602c388d1642e9828d39950706ad Obtain the original plan's wire JSON without a trailing newline.
        fn serialize(&mut self) -> Result<Vec<u8>> {
            Ok(wire_json(self.0)?.into_bytes())
        }

        // verus-boundary 713a2c75e347418498173e738da32d0d6756f5164c545d5f695b7985b354e900 Pass the same immutable serde value to runtime::catalog. Its graph construction is outside the persistence proof.
        fn catalog(&mut self) -> Result<Option<Vec<u8>>> {
            catalog(self.0)
        }

        // verus-boundary ed06d605314c6f58932060568c215adda963ee33b81d2053340cd9a353610b95 Forward the catalog bytes to the checkpoint transport including its readback result.
        fn put(&mut self, data: &[u8]) -> Result<()> {
            put_catalog(data)
        }

        // verus-boundary 239f87aae3670a65ef97c91b77f821a0439b63c074fe4b07cbdbb356e3b57266 Hand the original plan, layout and byte slice to the Release metadata store.
        fn store(&mut self, layout: Option<&[u8]>, data: &[u8]) -> Result<()> {
            crate::module_promotion::runtime::store_compiler_metadata(self.0, layout, data)
        }

        // verus-boundary b024095c53276ff83830ce79771091f3a5f47337d8eb89122dc9436a127f9b3b Box the static CLI diagnostic for std::error::Error.
        fn error(&self, message: &'static str) -> Self::Error {
            message.into()
        }
    }

    // verus-boundary 5b450705bd76f051c2086eed23884da60d3307a54e1251ddc14841a7d508e839 Feed the publication admission result and the borrowed JSON adapter to persist_plan.
    pub(crate) fn persist(
        plan: &Value,
        layout: Option<&[u8]>,
        full: bool,
    ) -> Result<Option<Vec<u8>>> {
        let admission = crate::module_publication::runtime::admit_compiler_plan();
        persist_plan(&mut Plan(plan), admission, layout, full)
    }
    pub fn run(path: &OsStr, full: bool) -> ExitCode {
        let request = || -> Result<()> {
            use std::io::Write;
            let input = serde_json::from_slice(&fs::read(path)?)?;
            let (plan, layout) = if full { compose(input)? } else { (input, None) };
            if let Some(data) = persist(&plan, layout.as_deref(), full)? {
                std::io::stdout().lock().write_all(&data)?;
            }
            Ok(())
        };
        match request() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("compiler catalog: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
