//! Compiler checkpoint addresses and GET retries.
//! Copyright 2026 The Omega Institute. Apache-2.0.
//! Adapted from compiler-cache/src/module_promotion.rs at
//! da8716313f1d27c0ddf4d7dee3299e275fb01a2f. The command and file operations
//! are isolated so the original timeout and exit handling can be verified.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures
    120 <= seconds <= 1800,
    seconds == if size / 524288 >= 1680 { 1800 } else { 120 + size / 524288 }
))]
pub fn cache_get_seconds(size: u64) -> u64 {
    let blocks = size / 524288;
    if blocks >= 1680 { 1800 } else { 120 + blocks }
}

#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    retry == (attempt == 0 && time_left)
))]
pub fn retry_cache_timeout(attempt: u8, time_left: bool) -> bool {
    attempt == 0 && time_left
}

// Keep the original per-attempt directory, clock and command at the I/O
// boundary. Every attempt owns its payload until rename or cleanup.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
use super::Observation;

verus! {

/// Raw effects of a checkpoint GET. The caller supplies one overall deadline.
/// Each wait uses a fresh get-{attempt}/payload and the earlier of that
/// deadline and the single-attempt timeout. Drop any uncommitted payload.
pub trait WaitGet {
    fn wait_get(&mut self, attempt: u8, per_attempt: u64) -> Observation;
    fn time_left(&self) -> bool;
    fn is_file(&self) -> Result<bool, Vec<u8>>;
    fn rename(&mut self) -> Result<(), Vec<u8>>;
}

fn finish_get<G: WaitGet>(command: &mut G, status: Observation)
    -> (result: Result<bool, Observation>)
    ensures
        result == Ok(false) <==> matches!(status, Observation::Exited(Some(4), _, _)),
        result == Ok(true) ==> matches!(status, Observation::Exited(Some(0), _, _)),
        !matches!(status, Observation::Exited(Some(0), _, _) | Observation::Exited(Some(4), _, _))
            ==> result == Err(status),
        matches!(status, Observation::Exited(Some(0), _, _)) && result is Err
            ==> result->Err_0 is Io,
{
    match status {
        Observation::Exited(Some(4), _, _) => Ok(false),
        Observation::Exited(Some(0), _, _) => {
            match command.is_file() {
                Err(error) => return Err(Observation::Io(error)),
                Ok(false) => {
                    let message = "invalid compiler cache payload".as_bytes();
                    let mut error = Vec::new();
                    while error.len() < message.len()
                        invariant error@ == message@.take(error.len() as int),
                        decreases message.len() - error.len(),
                    {
                        error.push(message[error.len()]);
                    }
                    return Err(Observation::Io(error));
                }
                Ok(true) => (),
            }
            match command.rename() {
                Ok(()) => Ok(true),
                Err(error) => Err(Observation::Io(error)),
            }
        },
        error => Err(error),
    }
}

/// Only a timeout can consume the second attempt. Exit 4 is a miss.
/// Success transfers the file to the caller for its digest and size checks.
pub fn get_with_retry<G: WaitGet>(command: &mut G, size: u64)
    -> (result: Result<bool, Observation>)
    ensures
        match result {
            Err(Observation::Exited(code, _, _)) => code != Some(4i64) && code != Some(0i64),
            _ => true,
        },
{
    let per_attempt = cache_get_seconds(size);
    let mut attempt = 0u8;
    loop
        invariant attempt <= 1,
        decreases 1 - attempt,
    {
        let status = command.wait_get(attempt, per_attempt);
        if let Observation::Timeout = status {
            if retry_cache_timeout(attempt, command.time_left()) {
                attempt += 1;
                continue;
            }
            return Err(Observation::Timeout);
        }
        return finish_get(command, status);
    }
}

}

// Translated from lean-cache-shards/run.mjs at 22368a348c494f2659568ee1ad264788e1609cbf.
// Keep the compiler child flag, cache-version paths and the JS safe integer limit.
use super::admission::{PublisherEnv, PublisherRefs, require_publisher};
#[cfg(verus_keep_ghost)]
use super::admission::permitted;

verus! {

/// The action requires the publisher even for compiler-cache-list and GET.
/// The worker can access unit checkpoints only.
pub fn compiler_checkpoint(
    refs: &PublisherRefs, env: &PublisherEnv, kind: &str,
) -> (result: Result<(&'static str, &'static str), &'static str>)
    ensures
        result == if !permitted(refs, env, Some("compiler"), kind@ == "unit"@) {
            Err("shared cache writes require the protected Release publisher")
        } else if kind@ == "unit"@ {
            Ok(("lean-compiler-unit-v1-", "build/lean-cache/shards/compiler-checkpoints/unit"))
        } else if kind@ == "catalog"@ {
            Ok(("lean-compiler-catalog-v1-", "build/lean-cache/shards/compiler-checkpoints/catalog"))
        } else {
            Err("invalid compiler checkpoint kind")
        },
{
    if require_publisher(refs, env, Some("compiler"), kind == "unit").is_err() {
        return Err("shared cache writes require the protected Release publisher");
    }
    if kind == "unit" {
        Ok(("lean-compiler-unit-v1-", "build/lean-cache/shards/compiler-checkpoints/unit"))
    } else if kind == "catalog" {
        Ok(("lean-compiler-catalog-v1-", "build/lean-cache/shards/compiler-checkpoints/catalog"))
    } else {
        Err("invalid compiler checkpoint kind")
    }
}

/// A prefix lookup can also see the default branch. Compare the event's
/// default branch name against the full protected ref supplied by the host.
pub fn compiler_lookup_in_dev(refs: &PublisherRefs, default_branch: Option<&str>) -> (probe: bool)
    ensures
        probe == (default_branch is Some
            && refs.branch@ == "refs/heads/"@ + default_branch->Some_0@),
{
    let Some(branch) = default_branch else { return false; };
    let mut reference = String::new();
    reference.push_str("refs/heads/");
    reference.push_str(branch);
    refs.branch == reference.as_str()
}

pub open spec fn decimal_prefix(bytes: Seq<u8>, count: nat) -> Option<int>
    recommends count <= bytes.len()
    decreases count,
{
    if count == 0 {
        Some(0)
    } else {
        let digit = bytes[count as int - 1] as int - 48;
        match decimal_prefix(bytes, (count - 1) as nat) {
            Some(previous) if 0 <= digit <= 9 && previous * 10 + digit <= 9007199254740991 =>
                Some(previous * 10 + digit),
            _ => None,
        }
    }
}

/// The original checkpoint address requires [1-9][0-9]* and Number.isSafeInteger.
pub fn checkpoint_bytes(raw: &[u8]) -> (size: Option<u64>)
    ensures
        size is Some ==> 1 <= size->Some_0 <= 9007199254740991,
        match decimal_prefix(raw@, raw.len() as nat) {
            Some(n) if raw.len() > 0 && raw@[0] != 48 =>
                size is Some && size->Some_0 as int == n,
            _ => size is None,
        },
{
    if raw.len() == 0 || raw[0] == b'0' {
        return None;
    }
    let mut i = 0;
    let mut parsed = Some(0u64);
    while i < raw.len()
        invariant
            raw.len() > 0,
            raw@[0] != 48,
            i <= raw.len(),
            parsed is Some ==> parsed->Some_0 <= 9007199254740991,
            parsed is Some && i > 0 ==> parsed->Some_0 > 0,
            (parsed is Some) == (decimal_prefix(raw@, i as nat) is Some),
            parsed is Some ==> parsed->Some_0 as int == decimal_prefix(raw@, i as nat)->Some_0,
        decreases raw.len() - i,
    {
        let digit = raw[i];
        parsed = match parsed {
            Some(previous) if b'0' <= digit && digit <= b'9' => {
                let value = previous * 10 + (digit - b'0') as u64;
                if value <= 9007199254740991 { Some(value) } else { None }
            },
            _ => None,
        };
        proof {
            reveal_with_fuel(decimal_prefix, 2);
            assert((i + 1) - 1 == i);
        }
        i += 1;
    }
    parsed
}

}

// lean-cache-shards/run.mjs:567–583, 632–686. The SDK key is opaque.
// Only compiler checkpoints may recover an alternate reservation.
use super::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {

pub open spec fn hexadecimal(s: Seq<u8>, width: int) -> bool {
    s.len() == width && forall|i: int| 0 <= i < s.len() ==>
        (48 <= (#[trigger] s[i]) <= 57 || 97 <= s[i] <= 102)
}

pub open spec fn retry_suffix(s: Seq<u8>) -> bool {
    s.len() == 23 && s.subrange(0, 7) == "-retry-".spec_bytes()
        && hexadecimal(s.subrange(7, 23), 16)
}

fn is_retry_suffix(s: &[u8]) -> (ok: bool)
    ensures ok == retry_suffix(s@),
{
    s.len() == 23 && equal_bytes(&s[0..7], "-retry-".as_bytes()) && lowercase_hex(&s[7..23], 16)
}

pub fn matches_key(key: &[u8], candidate: &[u8], recover_compiler: bool) -> (ok: bool)
    ensures
        ok == (candidate@ == key@ || (
            recover_compiler && key.len() <= candidate.len()
            && candidate@.take(key.len() as int) == key@
            && retry_suffix(candidate@.skip(key.len() as int)))),
{
    equal_bytes(candidate, key) || (recover_compiler && key.len() <= candidate.len()
        && equal_bytes(&candidate[0..key.len()], key)
        && is_retry_suffix(&candidate[key.len()..candidate.len()]))
}

/// The inventory and lookup expressions have the same digest and size suffix.
/// Inventory skips malformed rows. A malformed lookup hit fails the operation.
fn checkpoint_fields(s: &[u8]) -> (fields: Option<(&[u8], u64)>)
    ensures
        fields is Some ==> (
            s.len() >= 66 && s@[64] == 45
            && fields->Some_0.0@ == s@.take(64)
            && hexadecimal(fields->Some_0.0@, 64)
            && 1 <= fields->Some_0.1 <= 9007199254740991
        ),
{
    if s.len() < 66 || s[64] != b'-' || !lowercase_hex(&s[0..64], 64) {
        return None;
    }
    let end = if s.len() >= 66 + 23 && is_retry_suffix(&s[s.len() - 23..s.len()]) {
        s.len() - 23
    } else {
        s.len()
    };
    let bytes = checkpoint_bytes(&s[65..end])?;
    Some((&s[0..64], bytes))
}

pub open spec fn checkpoint_address(kind: &str, key: Seq<u8>, id: Seq<u8>, sha: Seq<u8>) -> bool {
    let prefix = if kind@ == "unit"@ { "lean-compiler-unit-v1-".spec_bytes() }
                 else { "lean-compiler-catalog-v1-".spec_bytes() };
    let start = prefix.len() as int;
    &&& key.len() >= start + 131
    &&& key.take(start) == prefix
    &&& key.subrange(start, start + 64) == id
    &&& key[start + 64] == 45
    &&& key.subrange(start + 65, start + 129) == sha
    &&& key[start + 129] == 45
}

fn parse_checkpoint<'a>(kind: &str, key: &'a [u8]) -> (row: Option<(&'a [u8], &'a [u8], u64)>)
    ensures row is Some ==> (
        (kind@ == "unit"@ || kind@ == "catalog"@)
        && hexadecimal(row->Some_0.0@, 64)
        && hexadecimal(row->Some_0.1@, 64)
        && 1 <= row->Some_0.2 <= 9007199254740991
        && (kind@ == "catalog"@ ==> row->Some_0.0@ == row->Some_0.1@)
        && checkpoint_address(kind, key@, row->Some_0.0@, row->Some_0.1@)
    ),
{
    let prefix = if kind == "unit" {
        "lean-compiler-unit-v1-"
    } else if kind == "catalog" {
        "lean-compiler-catalog-v1-"
    } else {
        return None;
    };
    let start = prefix.as_bytes().len();
    if key.len() < start || key.len() - start < 65 || !equal_bytes(&key[0..start], prefix.as_bytes())
        || key[start + 64] != b'-' {
        return None;
    }
    let id = &key[start..start + 64];
    let (sha, bytes) = checkpoint_fields(&key[start + 65..key.len()])?;
    if !lowercase_hex(id, 64) || (kind == "catalog" && !equal_bytes(id, sha)) {
        return None;
    }
    proof {
        let p = start as int;
        assert(key@.take(p) =~= prefix.spec_bytes());
        assert(key@.subrange(p + 65, p + 129) =~= sha@);
        assert(key@[p + 129] == 45);
        assert(checkpoint_address(kind, key@, id@, sha@));
    }
    Some((id, sha, bytes))
}

pub fn compiler_lookup<'a>(id: &[u8], matched: &'a [u8]) -> (row: Option<(&'a [u8], u64)>)
    ensures
        row is Some ==> (
            hexadecimal(id@, 64)
            && checkpoint_address("unit", matched@, id@, row->Some_0.0@)
            && hexadecimal(row->Some_0.0@,64)
            && 1 <= row->Some_0.1 <= 9007199254740991
        ),
{
    let (candidate, digest, bytes) = parse_checkpoint("unit", matched)?;
    if !equal_bytes(candidate, id) { return None; }
    Some((digest, bytes))
}

/// Filter a single GitHub cache inventory row. The listing command provides
/// the requested prefix and version for this literal checkpoint path.
pub fn compiler_entry<'a>(
    refs: &PublisherRefs, kind: &str, version: &str,
    entry_ref: &str, entry_version: &str, key: &'a [u8],
) -> (row: Option<(&'a [u8], &'a [u8], u64)>)
    ensures
        row is Some ==> (
            entry_ref@ == refs.branch@ && entry_version@ == version@
            && (kind@ == "unit"@ || kind@ == "catalog"@)
            && hexadecimal(row->Some_0.0@, 64)
            && hexadecimal(row->Some_0.1@, 64)
            && 1 <= row->Some_0.2 <= 9007199254740991
            && checkpoint_address(kind, key@, row->Some_0.0@, row->Some_0.1@)
            && (kind@ == "catalog"@ ==> row->Some_0.0@ == row->Some_0.1@)
        ),
{
    if entry_ref != refs.branch || entry_version != version {
        return None;
    }
    parse_checkpoint(kind, key)
}

}
