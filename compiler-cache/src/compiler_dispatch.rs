//! Plan a compiler dispatch wave, route its payload and reconcile failed children.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n <= requested, n <= cap, requested <= cap ==> n == requested,
    requested > cap ==> n == cap
))]
fn bounded(requested: usize, cap: usize) -> usize {
    if requested <= cap { requested } else { cap }
}

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    active >= maximum ==> n == 0,
    active < maximum ==> n + active == maximum
))]
fn free_slots(maximum: usize, active: usize) -> usize {
    if active < maximum {
        maximum - active
    } else {
        0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(again => ensures
    again == (slots > count && (if matrix { count == 256 } else { count == 1 && sent < 19 }))
))]
fn continue_wave(matrix: bool, sent: usize, count: usize, slots: usize) -> bool {
    count < slots
        && if matrix {
            count == 256
        } else {
            count == 1 && sent < 19
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (fresh || (matrix && previous && !affected))
))]
fn keep_receipt(matrix: bool, previous: bool, affected: bool, fresh: bool) -> bool {
    fresh || (previous && matrix && !affected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    retry == (!received && !running)
))]
fn needs_unit(received: bool, running: bool) -> bool {
    !received && !running
}

#[cfg_attr(verus_keep_ghost, verus_spec(stop => ensures stop == (attempts >= 3)))]
fn exhausted(attempts: usize) -> bool {
    attempts >= 3
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (bytes + spaces <= limit && bytes + spaces <= 65535)
))]
fn fits(bytes: usize, spaces: usize, limit: usize) -> bool {
    let ceiling = bounded(limit, 65_535);
    bytes <= ceiling && spaces <= ceiling - bytes
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (kind && version && source@.len() == 40 &&
         forall|i:int| 0 <= i < source@.len() ==>
           (('0' as u8) <= (#[trigger] source@[i]) <= ('9' as u8) || ('a' as u8) <= source@[i] <= ('f' as u8)))
))]
fn release(kind: bool, version: bool, source: &[u8]) -> bool {
    kind && version && crate::publication_policy::lowercase_hex(source, 40)
}

// Account for the HTTP client's spaces in the outer object and its
// inputs map. No valid envelope can fit more than this many fields.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==(bytes + 4 + 2*fields <= limit && bytes + 4 + 2*fields <= 65535),
))]
fn wire_size(bytes: usize, fields: usize, limit: usize) -> bool {
    fields <= (65_535 - 4) / 2 && fits(bytes, 4 + 2 * fields, limit)
}

#[derive(Debug, PartialEq, Eq)]
struct Limits {
    unit_size: usize,
    shard_size: usize,
    slots: usize,
    limit: usize,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    (out is Some) == (graph && sent<=serial && (matrix||sent<20)),
    match out {
        Some(window)=>window.unit_size==(if units<940{units}else{940})
            && window.shard_size==(if shards<4000{shards}else{4000})
            && window.slots==(if active>=maximum{0int}else{maximum-active})
            && window.limit==(if matrix{256usize}else{1usize}),
        None=>true,
    },
))]
fn limits(
    graph: bool,
    matrix: bool,
    sent: usize,
    serial: usize,
    active: usize,
    maximum: usize,
    units: usize,
    shards: usize,
) -> Option<Limits> {
    if sent > serial || (!matrix && sent >= 20) || !graph {
        return None;
    }
    Some(Limits {
        unit_size: bounded(units, 940),
        shard_size: bounded(shards, 4000),
        slots: free_slots(maximum, active),
        limit: if matrix { 256 } else { 1 },
    })
}

#[derive(Debug, PartialEq, Eq)]
struct Counters {
    serial: usize,
    sent: usize,
    wait: bool,
    again: bool,
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>requires sent<=serial,
    ensures match out {
        Ok(c)=> (count>0||active>0) && c.serial==serial+count && c.sent==sent+count
            && c.sent<=c.serial && c.wait==(matrix||sent+count<20)
            && c.again==(slots>count && (if matrix{count==256}else{count==1 && sent<19})),
        Err(e)=> if count==0 && active==0 {e@=="compiler dependencies do not admit a ready batch"@}
            else{serial+count>usize::MAX && e@=="batch id overflow"@},
    },
))]
fn counters(
    matrix: bool,
    slots: usize,
    active: usize,
    serial: usize,
    sent: usize,
    count: usize,
) -> Result<Counters, &'static str> {
    if count == 0 && active == 0 {
        return Err("compiler dependencies do not admit a ready batch");
    }
    let Some(next) = serial.checked_add(count) else {
        return Err("batch id overflow");
    };
    Ok(Counters {
        serial: next,
        sent: sent + count,
        wait: matrix || sent + count < 20,
        again: continue_wave(matrix, sent, count, slots),
    })
}

#[derive(Debug, PartialEq, Eq)]
enum WaveError<E> {
    Invalid,
    Ready(E),
    Progress(&'static str),
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires forall|window:Limits| ready.requires((window,)),
    ensures match out{
        Err(WaveError::Invalid)=> !graph || sent>serial || (!matrix && sent>=20),
        Err(WaveError::Ready(e))=> graph && sent<=serial && (matrix || sent<20) && active<maximum
            && (exists|window:Limits| #![auto] window.slots+active==maximum && ready.ensures((window,),Err(e))),
        Err(WaveError::Progress(e))=> graph && sent<=serial && (matrix||sent<20) &&
            (e@=="compiler dependencies do not admit a ready batch"@ && active==0 || e@=="batch id overflow"@),
        Ok((rows,c))=>graph && sent<=serial && (matrix || sent<20)
            && (active>=maximum ==> rows.len()==0)
            && (active<maximum ==> exists|window:Limits| #![auto] ready.ensures((window,),Ok(rows)) && window.slots+active==maximum
                && window.unit_size==(if units<940{units}else{940})
                && window.shard_size==(if shards<4000{shards}else{4000})
                && window.limit==(if matrix{256usize}else{1usize}))
            && (active>0 || rows.len()>0) && c.serial==serial+rows.len() && c.sent==sent+rows.len()
            && c.wait==(matrix||c.sent<20) && c.again==(maximum>active+rows.len() &&
                (if matrix{rows.len()==256}else{rows.len()==1 && sent<19})),
    },
))]
fn plan_wave<T, E, F: FnOnce(Limits) -> Result<Vec<T>, E>>(
    graph: bool,
    matrix: bool,
    sent: usize,
    serial: usize,
    active: usize,
    maximum: usize,
    units: usize,
    shards: usize,
    ready: F,
) -> Result<(Vec<T>, Counters), WaveError<E>> {
    let Some(window) = limits(graph, matrix, sent, serial, active, maximum, units, shards) else {
        return Err(WaveError::Invalid);
    };
    let slots = window.slots;
    let groups = if slots == 0 {
        Vec::new()
    } else {
        match ready(window) {
            Ok(g) => g,
            Err(e) => return Err(WaveError::Ready(e)),
        }
    };
    match counters(matrix, slots, active, serial, sent, groups.len()) {
        Ok(c) => Ok((groups, c)),
        Err(e) => Err(WaveError::Progress(e)),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use base64::{Engine, engine::general_purpose::STANDARD};
    use flate2::{Compression, write::GzEncoder};
    use serde::{Deserialize, Serialize};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsString,
        fs::{self, File},
        io,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Keys = BTreeSet<String>;
    type Lanes = BTreeSet<usize>;

    // verus-boundary b293469b7308109388e00701448e6c187592c9087a8d05919cbdd5bda5f0879c Read the serde fields and compare the wire tag with the formatted tag. The verified release predicate decides acceptance.
    fn check(data: Value) -> Result<Value> {
        let source = data["source"].as_str().ok_or("missing compiler source")?;
        if !release(
            data["kind"] == "compiler",
            data["version"] == format!("lean-modules-{source}"),
            source.as_bytes(),
        ) {
            return Err("invalid pinned compiler release".into());
        }
        Ok(json!(source))
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Wave {
        matrix: bool,
        active: usize,
        maximum: Option<usize>,
        unit_size: usize,
        shard_size: usize,
        sent: usize,
        serial: usize,
        graph: Value,
    }

    // verus-boundary 42ebcc2070a4ea577ecea3e06415ee0c4a992a156e75ea864e6a71b017f68ada Decode graph values and serialize the response. The verified plan_wave controls admission, group selection via compiler_ready dispatch, and progress.
    fn plan(w: Wave) -> Result<Value> {
        let mut graph = w.graph;
        let (groups, counts) = match plan_wave(
            graph.is_object(),
            w.matrix,
            w.sent,
            w.serial,
            w.active,
            w.maximum.unwrap_or(usize::MAX),
            w.unit_size,
            w.shard_size,
            |window| {
                graph["mode"] = json!("dispatch");
                graph["unit_size"] = json!(window.unit_size);
                graph["shard_size"] = json!(window.shard_size);
                graph["slots"] = json!(window.slots);
                graph["limit"] = json!(window.limit);
                crate::compiler_ready::runtime::dispatch(graph)
            },
        ) {
            Ok(result) => result,
            Err(WaveError::Invalid) => return Err("invalid dispatch wave".into()),
            Err(WaveError::Ready(error)) => return Err(error),
            Err(WaveError::Progress(message)) => return Err(message.into()),
        };
        Ok(
            json!({"groups":groups,"serial":counts.serial,"sent":counts.sent,
            "wait":counts.wait,"again":counts.again}),
        )
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Dispatch {
        parent_run: String,
        parent_attempt: String,
        source: String,
        batch: u64,
        phase: String,
        assignment: Vec<Value>,
        #[serde(default)]
        dispatch_limit: Option<usize>,
        #[serde(default)]
        inline_limit: Option<usize>,
    }

    // verus-boundary 20fb8b51beb45ce5ef4ee29619db0b8479666919d1313a4d266eefb23754988a Obtain the input count and compact byte length from serde_json. The verified wire_size accounts for separators and both limits.
    fn envelope_fits(payload: &Value, limit: usize) -> Result<bool> {
        // The HTTP client uses json.dumps defaults. Both objects have ASCII scalar
        // fields, so add one space for each colon and comma outside the strings.
        let n = payload["inputs"]
            .as_object()
            .ok_or("missing dispatch inputs")?
            .len();
        Ok(wire_size(serde_json::to_vec(payload)?.len(), n, limit))
    }

    fn encode(request: Dispatch, path: &OsString) -> Result<Value> {
        let Dispatch {
            parent_run,
            parent_attempt,
            source,
            batch,
            phase,
            assignment,
            dispatch_limit,
            inline_limit,
        } = request;
        let matrix = phase == "matrix";
        if !crate::publication_policy::lowercase_hex(source.as_bytes(), 40)
            || parent_run.parse::<u64>()? == 0
            || parent_attempt.parse::<u64>()? == 0
        {
            return Err("invalid compiler dispatch identity".into());
        }
        crate::compiler_matrix::runtime::validate_dispatch(batch, &phase, &assignment)?;
        let assignment = serde_json::to_string(&assignment)?;
        if !assignment.is_ascii() {
            return Err("invalid dispatch encoding".into());
        }
        let mut payload = json!({"ref":crate::publication_policy::BRANCH,"return_run_details":true,
            "inputs":{"parent_run":parent_run,"parent_attempt":parent_attempt,"source":source,
            "batch":batch.to_string(),"phase":phase,"assignment":assignment}});
        let limit = dispatch_limit.unwrap_or(65_535);
        let mut file = File::open(path)?;
        let inline = bounded(inline_limit.unwrap_or(usize::MAX), 64 * 1024 * 1024);
        let key = if matrix { "bundle" } else { "receipts" };
        if file.metadata()?.len() <= inline as u64 {
            let mut gzip = GzEncoder::new(
                Vec::new(),
                if matrix {
                    Compression::fast()
                } else {
                    Compression::default()
                },
            );
            io::copy(&mut file, &mut gzip)?;
            let packed = gzip.finish()?;
            if packed.len() <= 65_535 {
                payload["inputs"][key] = json!(STANDARD.encode(packed));
                if envelope_fits(&payload, limit)? {
                    return Ok(json!({"payload":payload,"digest":null}));
                }
                payload["inputs"].as_object_mut().unwrap().remove(key);
            }
            io::Seek::rewind(&mut file)?;
        }
        let mut sha = Sha256::new();
        io::copy(&mut file, &mut sha)?;
        let digest = format!("{:x}", sha.finalize());
        if matrix {
            payload["inputs"]["bundle"] = json!(format!("sha256:{digest}"));
        } else {
            payload["inputs"]["receipt_digest"] = json!(digest);
        }
        if !envelope_fits(&payload, limit)? {
            return Err(if matrix {
                "compiler matrix exceeds the workflow dispatch limit"
            } else {
                "compiler assignment exceeds the workflow dispatch limit"
            }
            .into());
        }
        Ok(json!({"payload":payload,"digest":digest}))
    }

    #[derive(Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
    #[serde(untagged)]
    enum Input {
        Unit(String),
        Lane(usize),
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Recovery {
        matrix: bool,
        required: Keys,
        received: Keys,
        running: Keys,
        waiting: Keys,
        lanes: Lanes,
        finished: Lanes,
        affected: Keys,
        fresh: Option<Keys>,
        pending: Option<Lanes>,
        attempts: BTreeMap<String, Vec<u64>>,
        failed: Vec<(u64, u64, String, Vec<Input>, String)>,
    }

    fn recover(mut r: Recovery) -> Result<Value> {
        if r.failed.is_empty()
            || !r.running.is_disjoint(&r.waiting)
            || !r.finished.is_disjoint(&r.lanes)
        {
            return Err("invalid compiler recovery state".into());
        }
        if let Some(fresh) = r.fresh {
            // A listing can lag successful siblings. Only invalidate stale prerequisites
            // inside the failed matrix assignments' publisher-selected receipt scopes.
            r.received = r
                .received
                .union(&fresh)
                .filter(|key| {
                    keep_receipt(
                        r.matrix,
                        r.received.contains(*key),
                        r.affected.contains(*key),
                        fresh.contains(*key),
                    )
                })
                .cloned()
                .collect();
            r.waiting = r
                .required
                .into_iter()
                .filter(|key| needs_unit(r.received.contains(key), r.running.contains(key)))
                .collect();
        }
        let mut counts = Vec::new();
        let mut error = None;
        let mut batches = BTreeSet::new();
        for (run, batch, phase, inputs, conclusion) in r.failed {
            if run == 0 || batch == 0 || !batches.insert(batch) || inputs.is_empty() {
                return Err("invalid failed compiler child".into());
            }
            let mut remaining = BTreeSet::new();
            for input in inputs {
                match (&input, phase.as_str()) {
                    (Input::Unit(key), "units") => {
                        if needs_unit(r.received.contains(key), r.running.contains(key)) {
                            r.waiting.insert(key.clone());
                            remaining.insert(input);
                        }
                    }
                    (Input::Lane(lane), "shards") => {
                        if r.pending
                            .as_ref()
                            .is_none_or(|pending| pending.contains(lane))
                        {
                            r.lanes.insert(*lane);
                            remaining.insert(input);
                        } else {
                            r.finished.insert(*lane);
                        }
                    }
                    _ => return Err("invalid failed compiler assignment".into()),
                }
            }
            counts.push(remaining.len());
            for item in &remaining {
                let key = match item {
                    Input::Unit(key) => format!("units/{key}"),
                    Input::Lane(lane) => format!("shards/{lane}"),
                };
                let attempts = r.attempts.entry(key).or_default();
                attempts.push(run);
                if exhausted(attempts.len()) && error.is_none() {
                    error = Some(format!(
                        "compiler {phase} batch {batch} ended {conclusion}; child runs {attempts:?}; remaining inputs {}",
                        json!(remaining)
                    ));
                }
            }
        }
        Ok(
            json!({"received":r.received,"waiting":r.waiting,"lanes":r.lanes,"finished":r.finished,
            "attempts":r.attempts,"counts":counts,"error":error}),
        )
    }

    fn execute(args: &[OsString]) -> Result<Value> {
        let input = fs::read(&args[1])?;
        match args[0].to_str() {
            Some("check-compiler-release") => check(serde_json::from_slice(&input)?),
            Some("plan-compiler-dispatch") => plan(serde_json::from_slice(&input)?),
            Some("encode-compiler-dispatch") => encode(serde_json::from_slice(&input)?, &args[2]),
            Some("recover-compiler-dispatch") => recover(serde_json::from_slice(&input)?),
            _ => Err("unknown compiler dispatch operation".into()),
        }
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match execute(args) {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn pin_requires_the_exact_kind_and_source_version() {
            for (source, kind, version, ok) in [
                ("abc123ef".repeat(5), "compiler", true, true),
                ("abc123ef".repeat(5), "report", true, false),
                ("a".repeat(40), "compiler", false, false),
                ("f".repeat(39), "compiler", true, false),
                ("a".repeat(41), "compiler", true, false),
                ("A".repeat(40), "compiler", true, false),
                ("g".repeat(40), "compiler", true, false),
            ] {
                let tag = if version {
                    format!("lean-modules-{source}")
                } else {
                    source.clone()
                };
                let value = check(json!({"source":source,"kind":kind,"version":tag}));
                if ok {
                    assert_eq!(value.unwrap(), source);
                } else {
                    assert_eq!(
                        value.unwrap_err().to_string(),
                        "invalid pinned compiler release"
                    );
                }
            }
            assert_eq!(
                check(json!({})).unwrap_err().to_string(),
                "missing compiler source"
            );
        }

        #[test]
        fn matrix_capacity_and_reentry() {
            let wave = |active| {
                plan_wave(
                    true,
                    true,
                    30,
                    31,
                    active,
                    300,
                    usize::MAX,
                    usize::MAX,
                    |window| {
                        assert_eq!(
                            window,
                            Limits {
                                unit_size: 940,
                                shard_size: 4000,
                                slots: 300 - active,
                                limit: 256
                            }
                        );
                        Ok::<_, ()>((0..256).collect())
                    },
                )
                .unwrap()
            };
            let (rows, c) = wave(43);
            assert_eq!(rows, (0..256).collect::<Vec<_>>());
            assert_eq!(
                c,
                Counters {
                    serial: 287,
                    sent: 286,
                    wait: true,
                    again: true
                }
            );
            assert!(!wave(44).1.again);
        }

        #[test]
        fn serial_budget_and_invalid_inputs_precede_ready() {
            for (sent, wait, again) in [(18, true, true), (19, false, false)] {
                let (_, c) = plan_wave(true, false, sent, 35, 1, 3, 8, 4, |window| {
                    assert_eq!(
                        window,
                        Limits {
                            unit_size: 8,
                            shard_size: 4,
                            slots: 2,
                            limit: 1
                        }
                    );
                    Ok::<_, ()>(vec![0])
                })
                .unwrap();
                assert_eq!(
                    c,
                    Counters {
                        serial: 36,
                        sent: sent + 1,
                        wait,
                        again
                    }
                );
            }
            for (graph, matrix, sent, serial) in [
                (true, false, 20, 20),
                (true, true, 9, 8),
                (false, true, 0, 0),
            ] {
                assert_eq!(
                    plan_wave(
                        graph,
                        matrix,
                        sent,
                        serial,
                        0,
                        1,
                        8,
                        4,
                        |_| -> std::result::Result<Vec<()>, ()> { panic!("unexpected graph call") }
                    ),
                    Err(WaveError::Invalid)
                );
            }
        }

        #[test]
        fn zero_slots_empty_graph_and_overflow_are_distinct() {
            let wave = |active, maximum| {
                plan_wave(
                    true,
                    true,
                    0,
                    0,
                    active,
                    maximum,
                    8,
                    4,
                    |_| -> std::result::Result<Vec<u8>, ()> { panic!("no free slots") },
                )
            };
            assert_eq!(
                wave(2, 1).unwrap(),
                (
                    vec![],
                    Counters {
                        serial: 0,
                        sent: 0,
                        wait: true,
                        again: false
                    }
                )
            );
            assert_eq!(
                wave(0, 0),
                Err(WaveError::Progress(
                    "compiler dependencies do not admit a ready batch"
                ))
            );
            assert_eq!(
                plan_wave(true, true, 0, 0, 0, 1, 8, 4, |_| Err::<Vec<u8>, _>(
                    "bad graph"
                )),
                Err(WaveError::Ready("bad graph"))
            );
            assert_eq!(
                plan_wave(true, true, usize::MAX, usize::MAX, 0, 1, 8, 4, |_| Ok::<
                    _,
                    (),
                >(
                    vec![
                    1
                ]
                )),
                Err(WaveError::Progress("batch id overflow"))
            );
        }

        #[test]
        fn envelope_exact_boundary_accounts_for_separators() {
            let payload = json!({"ref":"main","return_run_details":true,"inputs":{"phase":"matrix","bundle":"a,b:c"}});
            let on_wire = r#"{"ref": "main", "return_run_details": true, "inputs": {"phase": "matrix", "bundle": "a,b:c"}}"#;
            assert!(envelope_fits(&payload, on_wire.len()).unwrap());
            assert!(!envelope_fits(&payload, on_wire.len() - 1).unwrap());
            assert!(envelope_fits(&json!({"inputs":[]}), usize::MAX).is_err());
            assert!(wire_size(65517, 7, usize::MAX));
            assert!(!wire_size(65518, 7, usize::MAX));
            assert!(!wire_size(0, usize::MAX, usize::MAX));
        }
    }
}
