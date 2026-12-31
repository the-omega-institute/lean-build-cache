//! The publisher and coordinator must compute the same v3 worker address.
//! Apache-2.0, extracted from compiler_receipts.rs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Both loops use the original sequence: member order for the target map,
// sorted dependency order for checkpoint triples. No input may be skipped.
#[cfg(verus_keep_ghost)]
verus! {
    #[verifier::prophetic]
    pub(super) open spec fn folded<'a, T, E, F: Fn(T, &'a str) -> Result<T,E>>(
        step: F, names: Seq<&'a str>, states: Seq<T>, count: nat,
    ) -> bool {
        states.len() == count + 1 && forall|j:int| 0 <= j < count ==>
            step.ensures((states[j], names[j]), Ok(#[trigger] states[j+1]))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires forall|prior:T, name: &str| #[trigger] step.requires((prior,name)),
    ensures out matches Ok(value) ==> exists|states:Seq<T>|
        #[trigger] folded::<T,E,F>(step, names@, states, names@.len()) &&
        states[0] == initial && states[names.len() as int] == value,
        out matches Err(e) ==> exists|states:Seq<T>, j:nat| j < names.len() &&
            #[trigger] folded::<T,E,F>(step, names@, states, j) && states[0] == initial &&
            step.ensures((states[j as int],names@[j as int]), Err(e)),
))]
pub(super) fn collect_inputs<'a, T, E, F>(names: &[&'a str], initial: T, step: F) -> Result<T, E>
where
    F: Fn(T, &'a str) -> Result<T, E>,
{
    #[cfg(verus_keep_ghost)]
    proof! { assert(folded::<T,E,F>(step, names@, seq![initial], 0)); }
    let mut rows = initial;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(),
            forall|prior:T, name: &str| #[trigger] step.requires((prior,name)),
            exists|states:Seq<T>| #[trigger] folded::<T,E,F>(step, names@, states, i as nat) &&
                states[0] == initial && states[i as int] == rows,
        decreases names.len() - i,
    ))]
    while i < names.len() {
        let next = step(rows, names[i])?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let states = choose|s:Seq<T>| #[trigger] folded::<T,E,F>(step, names@, s, i as nat) &&
                s[0] == initial && s[i as int] == rows;
            assert(step.ensures((rows, names@[i as int]), Ok(next)));
            assert(folded::<T,E,F>(step, names@, states.push(next), i as nat + 1));
        }
        rows = next;
        i += 1;
    }
    Ok(rows)
}

#[cfg(not(verus_keep_ghost))]
pub(super) mod runtime {
    use super::collect_inputs;
    use serde_json::{Value, json};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // verus-boundary e1086b6f3552a3ff3156772a00305605dff7c1a874d4288e8ec8693c4bf33158 Borrow a named string from a serde JSON receipt or report its decoding error.
    pub(crate) fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("invalid compiler {key}").into())
    }
    // verus-boundary ba3d957b51af49d865697d686e9252bbf2c02077ed0277e998e89822e9a92354 Decode the serde member array into borrowed string slices, preserving order and decoding errors.
    pub(crate) fn strings(v: &Value) -> Result<Vec<&str>> {
        v.as_array()
            .ok_or("missing compiler members")?
            .iter()
            .map(|s| s.as_str().ok_or_else(|| "invalid compiler member".into()))
            .collect()
    }
    // verus-boundary cebf0d56cab1586796801acde5dc28b26cad113a8ce95f204fc52219be23ac8a Sort borrowed dependency names and serialize the original parent triples in the order checked by collect_inputs, then call fingerprint.
    pub(crate) fn checkpoint<'a>(
        unit: &Value,
        key: &str,
        parent: impl Fn(&str) -> Option<&'a Value>,
        fingerprint: impl FnOnce(&Value) -> Result<String>,
    ) -> Result<String> {
        let mut deps = strings(&unit["deps"])?;
        deps.sort_unstable();
        let parents = collect_inputs(&deps, Vec::new(), |mut parents, dep| -> Result<_> {
            let parent = parent(dep).ok_or("missing compiler prerequisite receipt")?;
            parents.push(json!([
                dep,
                field(parent, "cache_id")?,
                field(parent, "sha256")?
            ]));
            Ok(parents)
        })?;
        fingerprint(&json!(["lean-compiler-checkpoint-v3", key, parents]))
    }
}
