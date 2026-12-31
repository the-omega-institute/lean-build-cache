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
use super::admission::{PublisherEnv, PublisherRefs, require_compiler_dispatch, require_publisher};
#[cfg(verus_keep_ghost)]
use super::admission::{compiler_child, permitted};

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

// run.mjs:374–410, 567–585, 672–737. The cache methods below observe
// checkpointRequest at its existing boundary, including its reservation
// options. The SDK archive and file effects do not attest to their contents.
use super::pin_selection::matches_bytes;

verus! {

#[derive(Debug, PartialEq, Eq, Copy, Clone)]
pub enum CacheError {
    Address,
    Publisher,
    Io,
    NoServiceUrl,
    Copy,
    UnexpectedKey,
    Miss,
    Corrupt,
    Checksum,
    Unpublished,
}

impl CacheError {
    pub fn exit_code(&self) -> (code: u8)
        ensures code == match self {
            CacheError::Miss => 4u8,
            CacheError::Corrupt => 5u8,
            _ => 1u8,
        },
    {
        match self {
            CacheError::Miss => 4,
            CacheError::Corrupt => 5,
            _ => 1,
        }
    }
}

/// The same inputs as restoreCache([path], key, prefixes, {lookupOnly})
/// and saveCache([path], key). A compiler invocation has its own temporary
/// workspace. Digest observations are lowercase SHA-256 over the file.
pub trait Cache {
    fn prepare(&mut self, path: &str, temporary: bool) -> Result<(), CacheError>;
    fn cleanup(&mut self, path: &str) -> Result<(), CacheError>;
    fn same_file(&self, a: &str, b: &str) -> bool;
    fn remove(&mut self, path: &str) -> Result<(), CacheError>;
    fn copy(&mut self, from: &str, to: &str) -> Result<(), CacheError>;
    fn digest(&self, file: &str) -> Result<Vec<u8>, CacheError>;
    fn size(&self, file: &str) -> Result<u64, CacheError>;
    fn delay(&mut self, ms: u64);
    fn random_hex(&mut self) -> Result<String, CacheError>;
    fn restore(
        &mut self, path: &str, key: &str, prefix: Option<&str>, lookup_only: bool,
        catalog_restore: Option<&str>,
    ) -> Result<Option<String>, CacheError>;
    fn save(
        &mut self, path: &str, key: &str, verify_reservation: bool, preserve_failed_receipt: bool,
    ) -> Result<i64, CacheError>;
}

fn restore_checkpoint<C: Cache>(
    cache: &mut C, path: &str, key: &str, wait: bool, recover: bool, catalog: Option<&str>,
) -> (result: Result<Option<String>, CacheError>)
    ensures
        result is Ok && result->Ok_0 is Some ==> {
            let k = key.spec_bytes();
            let s = vstd::utf8::encode_utf8(result->Ok_0->Some_0@);
            s == k || (recover && k.len() <= s.len() && s.take(k.len() as int) == k
                && retry_suffix(s.skip(k.len() as int)))
        },
{
    let mut prefix = String::new();
    prefix.push_str(key);
    prefix.push_str("-retry-");
    let restore = if recover { Some(prefix.as_str()) } else { None };
    let delays = [0u64, 1000, 2000, 4000, 8000, 16000];
    let end = if wait { 6usize } else { 1usize };
    let mut i = 0usize;
    while i < end
        invariant i <= end, end <= 6,
        decreases end - i,
    {
        if delays[i] != 0 {
            cache.delay(delays[i]);
        }
        if catalog.is_some() {
            cache.remove(path)?;
        }
        if let Some(matched) = cache.restore(path, key, restore, false, catalog)? {
            if matches_key(key.as_bytes(), matched.as_str().as_bytes(), recover) {
                return Ok(Some(matched));
            }
            return Err(CacheError::UnexpectedKey);
        }
        i += 1;
    }
    Ok(None)
}

fn check_digest<C: Cache>(cache: &C, path: &str, digest: &str, read: bool)
    -> (result: Result<(), CacheError>)
    ensures result is Ok ==> hexadecimal(digest.spec_bytes(), 64),
{
    let observed = cache.digest(path)?;
    if lowercase_hex(digest.as_bytes(), 64) && equal_bytes(digest.as_bytes(), &observed) {
        Ok(())
    } else if read {
        Err(CacheError::Corrupt)
    } else {
        Err(CacheError::Checksum)
    }
}

/// compiler-assigned is the receipt fetch inside the admitted child dispatch.
/// Only compiler-receipts-put can return immediately on a finalized save.
pub fn generation_index<C: Cache>(
    cache: &mut C, refs: &PublisherRefs, env: &PublisherEnv,
    operation: &str, digest: &str, file: &str,
) -> (result: Result<(), CacheError>)
    ensures
        result is Ok ==> (
            hexadecimal(digest.spec_bytes(), 64) && file.spec_bytes().len() > 0
            && (operation@ == "generation-get"@
                || (operation@ == "compiler-assigned"@ && permitted(refs, env, Some("compiler"), true)
                    && compiler_child(refs, env))
                || (operation@ == "generation-put"@ && permitted(refs, env, None, false))
                || (operation@ == "compiler-receipts-put"@ && permitted(refs, env, Some("compiler"), false)))
        ),
{
    if !lowercase_hex(digest.as_bytes(), 64) || file.as_bytes().len() == 0 {
        return Err(CacheError::Address);
    }
    let put = operation == "generation-put" || operation == "compiler-receipts-put";
    let receipt = operation == "compiler-receipts-put" || operation == "compiler-assigned";
    if put {
        let kind = if receipt { Some("compiler") } else { None };
        if require_publisher(refs, env, kind, false).is_err() {
            return Err(CacheError::Publisher);
        }
        check_digest(cache, file, digest, false)?;
    } else if operation == "compiler-assigned" {
        if require_compiler_dispatch(refs, env, true).is_err() {
            return Err(CacheError::Publisher);
        }
    } else if operation != "generation-get" {
        return Err(CacheError::Address);
    }
    let path = "build/lean-cache/generation/index.json";
    let mut key = String::new();
    key.push_str("lean-generation-v1-");
    key.push_str(digest);
    cache.prepare(path, false)?;
    let same = cache.same_file(file, path);
    if !put || !same {
        cache.remove(path)?;
    }
    let mut restored = restore_checkpoint(cache, path, key.as_str(), receipt && !put, false, None)?;
    if put && restored.is_none() {
        if !same {
            cache.copy(file, path)?;
        }
        check_digest(cache, path, digest, false)?;
        let id = cache.save(path, key.as_str(), true, false)?;
        if receipt && id > 0 && id <= 9007199254740991 {
            return Ok(());
        }
        cache.remove(path)?;
        restored = restore_checkpoint(cache, path, key.as_str(), receipt, false, None)?;
    }
    if restored.is_none() {
        return Err(if put { CacheError::Unpublished } else { CacheError::Miss });
    }
    check_digest(cache, path, digest, !put)?;
    if !put && !same {
        cache.copy(path, file)?;
    }
    Ok(())
}

}

verus! {

pub open spec fn key_units(s: Seq<u8>, n: nat) -> int
    recommends n <= s.len()
    decreases n,
{
    if n == 0 {
        0
    } else {
        let byte = s[n as int - 1];
        key_units(s, (n - 1) as nat)
            + if byte >= 240 { 2int } else if 128 <= byte < 192 { 0int } else { 1int }
    }
}

pub open spec fn valid_key(s: Seq<u8>) -> bool {
    &&& s.len() > 0
    &&& key_units(s, s.len()) <= 512
    &&& forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]) != 44 && s[j] != 10 && s[j] != 13
}

fn module_key(s: &[u8]) -> (valid: bool)
    ensures valid == valid_key(s@),
{
    let mut i = 0usize;
    let mut units = 0u128;
    while i < s.len()
        invariant
            i <= s.len(), units <= 2 * i, units == key_units(s@, i as nat),
            forall|j: int| 0 <= j < i ==> (#[trigger] s@[j]) != 44 && s@[j] != 10 && s@[j] != 13,
        decreases s.len() - i,
    {
        let byte = s[i];
        if byte == b',' || byte == 10 || byte == 13 {
            return false;
        }
        if byte >= 240 {
            units += 2;
        } else if byte < 128 || byte >= 192 {
            units += 1;
        }
        proof {
            reveal_with_fuel(key_units, 2);
            assert((i + 1) - 1 == i);
        }
        i += 1;
    }
    s.len() > 0 && units <= 512
}

fn module_payload<C: Cache>(
    cache: &mut C, put: bool, key: &str, digest: &str, file: &str, path: &str,
) -> (result: Result<(), CacheError>)
    ensures
        result is Ok ==> hexadecimal(digest.spec_bytes(), 64),
{
    if put {
        let hit = cache.restore(path, key, None, true, None)?;
        if match hit { Some(matched) => matched.as_str() != key, None => true } {
            check_digest(cache, file, digest, false)?;
            cache.copy(file, path)?;
            cache.save(path, key, false, true)?;
        }
    }
    cache.remove(path)?;
    if restore_checkpoint(cache, path, key, put, false, None)?.is_none() {
        return Err(CacheError::Miss);
    }
    check_digest(cache, path, digest, true)?;
    if !put && cache.copy(path, file).is_err() {
        return Err(CacheError::Copy);
    }
    Ok(())
}

/// Only the original compiler path enters this library. Host overlay, run
/// artifacts and report publication have their own authority in the host.
pub fn module_cache_entry<C: Cache>(
    cache: &mut C, refs: &PublisherRefs, env: &PublisherEnv, operation: &str,
    key: &str, digest: &str, file: &str,
) -> (result: Result<(), CacheError>)
    ensures result is Ok ==> (
        valid_key(key.spec_bytes()) && hexadecimal(digest.spec_bytes(), 64)
        && file.spec_bytes().len() > 0
        && (operation@ == "module-get"@
            || (operation@ == "module-put"@ && permitted(refs, env, Some("compiler"), true)
                && (key.spec_bytes().len() < 7
                    || key.spec_bytes().skip(key.spec_bytes().len() as int - 7) != "-report".spec_bytes())))
    ),
{
    let put = operation == "module-put";
    let bytes = key.as_bytes();
    if put {
        let report = bytes.len() >= 7
            && equal_bytes(&bytes[bytes.len() - 7..bytes.len()], "-report".as_bytes());
        let kind = if report { "report" } else { "compiler" };
        if require_publisher(refs, env, Some(kind), true).is_err() {
            return Err(CacheError::Publisher);
        }
    } else if operation != "module-get" {
        return Err(CacheError::Address);
    }
    if !module_key(bytes) || !lowercase_hex(digest.as_bytes(), 64) || file.as_bytes().len() == 0 {
        return Err(CacheError::Address);
    }
    let mut path = String::new();
    path.push_str("build/lean-cache/modules/");
    path.push_str(digest);
    path.push_str("/payload");
    cache.prepare(path.as_str(), false)?;
    let result = module_payload(cache, put, key, digest, file, path.as_str());
    cache.remove(path.as_str())?;
    result
}

}

verus! {

fn verify_checkpoint<C: Cache>(cache: &C, path: &str, digest: &str, bytes: u64)
    -> (result: Result<(u64, Vec<u8>), CacheError>)
    ensures result is Ok ==> (
        result->Ok_0.0 == bytes && result->Ok_0.1@ == digest.spec_bytes()
    ),
{
    let size = cache.size(path)?;
    if size != bytes {
        return Err(CacheError::Checksum);
    }
    let observed = cache.digest(path)?;
    if !matches_bytes(bytes, size, digest.as_bytes(), &observed) {
        return Err(CacheError::Checksum);
    }
    Ok((size, observed))
}

fn transfer<C: Cache>(
    cache: &mut C, put: bool, catalog: bool, key: &str, path: &str, file: &str, digest: &str, bytes: u64,
) -> (result: Result<(u64, Vec<u8>), CacheError>)
    ensures result is Ok ==> (
        result->Ok_0.0 == bytes && result->Ok_0.1@ == digest.spec_bytes()
    ),
{
    let context = if !catalog { None }
        else if put { Some("compiler-cache-put catalog readback") }
        else { Some("compiler-cache-get catalog restore") };
    if put {
        cache.copy(file, path)?;
        let checked = verify_checkpoint(cache, path, digest, bytes)?;
        let receipt = cache.save(path, key, true, false)?;
        if receipt > 0 {
            return Ok(checked);
        }
        cache.remove(path)?;
        if restore_checkpoint(cache, path, key, true, true, context)?.is_some() {
            return verify_checkpoint(cache, path, digest, bytes);
        }
        // A save-only action reports finalization without the entry ID. Its
        // original address must be recovered, never reserved a second time.
        if receipt == 0 {
            return Err(CacheError::Unpublished);
        }
        let suffix = cache.random_hex()?;
        if !lowercase_hex(suffix.as_str().as_bytes(), 16) {
            return Err(CacheError::Address);
        }
        let mut retry = String::new();
        retry.push_str(key);
        retry.push_str("-retry-");
        retry.push_str(suffix.as_str());
        cache.copy(file, path)?;
        verify_checkpoint(cache, path, digest, bytes)?;
        cache.save(path, retry.as_str(), true, false)?;
        cache.remove(path)?;
        if restore_checkpoint(cache, path, retry.as_str(), true, false, context)?.is_none() {
            return Err(CacheError::Unpublished);
        }
        return verify_checkpoint(cache, path, digest, bytes);
    }
    if restore_checkpoint(cache, path, key, false, true, context)?.is_none() {
        return Err(CacheError::Miss);
    }
    let checked = verify_checkpoint(cache, path, digest, bytes)?;
    cache.copy(path, file)?;
    Ok(checked)
}

/// compiler-cache-put and compiler-cache-get, after the argument count check.
/// A catalog address has a single digest, repeated in the key. The original
/// action runs on Linux and requires an absolute input or output filename.
pub fn compiler_transfer<C: Cache>(
    cache: &mut C, refs: &PublisherRefs, env: &PublisherEnv, put: bool,
    kind: &str, id: &str, digest: &str, raw: &str, file: &str,
) -> (result: Result<(), CacheError>)
    ensures result is Ok ==> (
        permitted(refs, env, Some("compiler"), kind@ == "unit"@)
        && (kind@ == "unit"@ || (kind@ == "catalog"@ && id@ == digest@))
        && hexadecimal(id.spec_bytes(), 64) && hexadecimal(digest.spec_bytes(), 64)
        && raw.spec_bytes().len() > 0 && raw.spec_bytes()[0] != 48
        && decimal_prefix(raw.spec_bytes(), raw.spec_bytes().len()) is Some
        && file.spec_bytes().len() > 0 && file.spec_bytes()[0] == 47
    ),
{
    let (prefix, path) = match compiler_checkpoint(refs, env, kind) {
        Ok(address) => address,
        Err(_) => return Err(CacheError::Publisher),
    };
    let catalog = kind == "catalog";
    let filename = file.as_bytes();
    if filename.len() == 0 || filename[0] != b'/' || !lowercase_hex(id.as_bytes(), 64)
        || !lowercase_hex(digest.as_bytes(), 64) || (catalog && id != digest) {
        return Err(CacheError::Address);
    }
    let Some(bytes) = checkpoint_bytes(raw.as_bytes()) else { return Err(CacheError::Address); };
    let mut key = String::new();
    key.push_str(prefix);
    key.push_str(id);
    key.push_str("-");
    key.push_str(digest);
    key.push_str("-");
    key.push_str(raw);
    cache.prepare(path, true)?;
    let result = transfer(cache, put, catalog, key.as_str(), path, file, digest, bytes);
    cache.cleanup(path)?;
    result?;
    Ok(())
}

}
