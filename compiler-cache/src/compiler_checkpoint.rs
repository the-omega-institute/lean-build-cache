//! Compiler checkpoints from trureturing 22368a348c494f2659568ee1ad264788e1609cbf,
//! .github/actions/lean-cache-shards/run.mjs:586–681. Version inputs follow
//! @actions/cache 5.3.0 (MIT), lib/internal/cacheUtils.js. The original SDK
//! selects gzip only when the zstd version probe produces no nonblank text.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (attempt < 3 && (throttled || forbidden && (after || exhausted)))
))]
fn retry_inventory(
    attempt: u8,
    throttled: bool,
    forbidden: bool,
    after: bool,
    exhausted: bool,
) -> bool {
    attempt < 3 && (throttled || forbidden && (after || exhausted))
}

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures
    seconds >= 1,
    seconds >= requested,
    seconds >= reset,
    seconds == 1 || seconds == requested || seconds == reset
))]
fn inventory_delay(requested: u64, reset: u64) -> u64 {
    if requested > reset {
        requested
    } else if reset > 0 {
        reset
    } else {
        1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures next == (received >= 100)))]
fn another_page(received: usize) -> bool {
    received >= 100
}

#[cfg_attr(verus_keep_ghost, verus_spec(zstd => ensures zstd == (stdout || stderr)))]
fn use_zstd(stdout: bool, stderr: bool) -> bool {
    stdout || stderr
}

// Admission and URL encoding use the same fixed repository/ref as the worker.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (actual@ == bound@)))]
fn bound_repository(actual: &str, bound: &str) -> bool {
    actual == bound
}

#[cfg_attr(verus_keep_ghost, verus_spec(method => ensures
    (zstd ==> method@ == "zstd-without-long"@),
    (!zstd ==> method@ == "gzip"@)
))]
fn compression(zstd: bool) -> &'static str {
    if zstd { "zstd-without-long" } else { "gzip" }
}

// URLSearchParams encodes UTF-8 bytes using the form alphabet.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn hex_digit(n:u8) -> u8 {
        if n < 10 { (n+48) as u8 } else { (n+55) as u8 }
    }
    spec fn encoded_prefix(bytes: Seq<u8>, count:nat) -> Seq<u8>
        decreases count
    {
        if count==0 { Seq::empty() }
        else {
            let prev=encoded_prefix(bytes,(count-1) as nat);
            let b=bytes[count-1];
            if (65 <= b <= 90) || (97 <= b <= 122) || (48 <= b <= 57)
                || b==42 || b==45 || b==46 || b==95 {prev.push(b)}
            else if b==32 {prev.push(43)}
            else {prev.push(37).push(hex_digit(b/16)).push(hex_digit(b%16))}
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(digit => requires n < 16, ensures digit == hex_digit(n)))]
fn hex(n: u8) -> u8 {
    if n < 10 { n + 48 } else { n + 55 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result@ == encoded_prefix(bytes@,bytes@.len())
))]
fn encoded(bytes: &[u8]) -> Vec<u8> {
    let mut result = Vec::new();
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes@.len(), result@ == encoded_prefix(bytes@,i as nat),
        decreases bytes.len()-i
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'*' | b'-' | b'.' | b'_' => result.push(b),
            b' ' => result.push(b'+'),
            _ => {
                result.push(b'%');
                result.push(hex(b / 16));
                result.push(hex(b % 16));
            }
        }
        i += 1;
    }
    result
}

#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    (wait is Some) == (attempt < 3 && (throttled || (forbidden && (after || exhausted)))),
    wait is Some ==> wait->Some_0 >= 1,
    wait is Some && requested is Some ==> wait->Some_0 >= requested->Some_0,
    wait is Some && exhausted ==> wait->Some_0 >= reset,
    wait is Some && requested is None ==> wait->Some_0 >=
        (if attempt == 0 {60u64} else if attempt == 1 {120u64} else {240u64})
))]
fn inventory_wait(
    attempt: u8,
    throttled: bool,
    forbidden: bool,
    after: bool,
    exhausted: bool,
    requested: Option<u64>,
    reset: u64,
) -> Option<u64> {
    if !retry_inventory(attempt, throttled, forbidden, after, exhausted) {
        return None;
    }
    let seconds = match requested {
        Some(n) => n,
        None => match attempt {
            0 => 60,
            1 => 120,
            _ => 240,
        },
    };
    Some(inventory_delay(seconds, if exhausted { reset } else { 0 }))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (stdout <= 16777216 && stderr <= 16777216)
))]
fn within_page_limit(stdout: usize, stderr: usize) -> bool {
    stdout <= 16 * 1024 * 1024 && stderr <= 16 * 1024 * 1024
}

// Page exhaustion terminates the listing. A wrapped page must never
// masquerade as an empty inventory.
#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    (next is Ok && next->Ok_0 is None) == (received < 100),
    (next is Err) == (received >= 100 && page == u64::MAX),
    next is Ok && next->Ok_0 is Some ==> next->Ok_0->Some_0 == page + 1
))]
fn next_page(received: usize, page: u64) -> Result<Option<u64>, ()> {
    if !another_page(received) {
        return Ok(None);
    }
    if page == u64::MAX {
        return Err(());
    }
    Ok(Some(page + 1))
}

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures
    seconds == if reset == u64::MAX {u64::MAX-now}
        else if reset >= now {reset+1-now} else {0int}
))]
fn reset_wait(reset: u64, now: u64) -> u64 {
    reset.saturating_add(1).saturating_sub(now)
}

#[cfg_attr(verus_keep_ghost, verus_spec(row => ensures
    (row is Ok && row->Ok_0 is Some) == (!null && expected_ref@ == actual_ref@ && expected_version@ == version@ && key is Some),
    (row is Ok && row->Ok_0 is None) == (!null && (expected_ref@ != actual_ref@ || expected_version@ != version@)),
    row is Ok && row->Ok_0 is Some ==> row->Ok_0 == key,
    row is Err ==> null || key is None
))]
fn inventory_key<'a>(
    null: bool,
    actual_ref: &str,
    expected_ref: &str,
    version: &str,
    expected_version: &str,
    key: Option<&'a str>,
) -> Result<Option<&'a str>, &'static str> {
    if null {
        return Err("invalid compiler inventory entry");
    }
    if actual_ref != expected_ref || version != expected_version {
        return Ok(None);
    }
    if key.is_none() {
        return Err("missing compiler inventory key");
    }
    Ok(key)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::publication_policy::{BRANCH, REPO};
    use lean_build_cache::{
        admission::{PublisherEnv, PublisherRefs},
        transport::{compiler_checkpoint, compiler_entry},
    };
    use process_control::{ChildExt, Control};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        env,
        process::{Command, Stdio},
        time::{Duration, SystemTime, UNIX_EPOCH},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // verus-boundary 1dfc12a1f2038672fde6e2a3fafdfa016955ea1fca6d9dcba1326a3020d0c068 Bind the two installed workflow names and the protected ref to the admission crate's PublisherRefs.
    pub(crate) fn publisher(branch: &str) -> PublisherRefs<'_> {
        PublisherRefs {
            branch,
            publisher: "cache-release-publish.yml",
            child: "ci-lean-generation-compile.yml",
        }
    }

    // verus-boundary 07a8b7ce64e378e997ab687dd4c5378b977c281715713c5f8670deb1327ea200 Read GitHub job environment strings and forward them to admission after bound_repository checks the installed identity.
    pub(crate) fn with_job<T>(run: impl FnOnce(&PublisherEnv) -> T) -> Result<T> {
        let repo = env::var("GITHUB_REPOSITORY")?;
        if !bound_repository(&repo, REPO) {
            return Err("unexpected compiler repository".into());
        }
        let job = PublisherEnv {
            repository: &repo,
            event: &env::var("GITHUB_EVENT_NAME").unwrap_or_default(),
            git_ref: &env::var("GITHUB_REF").unwrap_or_default(),
            workflow_ref: &env::var("GITHUB_WORKFLOW_REF").unwrap_or_default(),
            ref_protected: &env::var("GITHUB_REF_PROTECTED").unwrap_or_default(),
            cache_writes: &env::var("STRATALINT_CACHE_WRITES").unwrap_or_default(),
        };
        Ok(run(&job))
    }

    // verus-boundary 428e06ab173c2ea9e39db7a67042bd209cfb61ee8604070dd7917a3a61da2bcf Run the zstd probe and hash the SDK wire fields with sha2 using the verified compression selection.
    pub(crate) fn cache_version(path: &str) -> String {
        let output = Command::new("zstd").args(["--quiet", "--version"]).output();
        let nonblank = |s: &[u8]| !String::from_utf8_lossy(s).trim().is_empty();
        let zstd = output.is_ok_and(|v| use_zstd(nonblank(&v.stdout), nonblank(&v.stderr)));
        let method = compression(zstd);
        let platform = if cfg!(windows) { "|windows-only" } else { "" };
        format!(
            "{:x}",
            Sha256::digest(format!("{path}|{method}{platform}|1.0"))
        )
    }

    // verus-boundary 6c8c7d54bbee770b70a96682a94dcd0efa04a02aeb194ef6169beeacd7f7bc0c Decode a case-insensitive HTTP header from gh output using the standard line and string codecs.
    fn header<'a>(headers: &'a str, key: &str) -> Option<&'a str> {
        headers
            .lines()
            .filter_map(|l| l.split_once(':'))
            .find_map(|(name, v)| name.eq_ignore_ascii_case(key).then(|| v.trim()))
    }

    // verus-boundary 1b6c875ae8c2284d7582c1488eab5ad8046f33dcd60f1297aa26927449177216 Extract status and numeric headers from gh diagnostics and read the clock for reset_wait and inventory_wait.
    fn delay(headers: &str, stderr: &str, attempt: u8) -> Option<u64> {
        let error = stderr.to_ascii_lowercase();
        let after = header(headers, "retry-after");
        let exhausted = header(headers, "x-ratelimit-remaining") == Some("0");
        let reset = header(headers, "x-ratelimit-reset")
            .and_then(|v| v.parse::<u64>().ok())
            .map_or(0, |t| {
                let now = SystemTime::now()
                    .duration_since(UNIX_EPOCH)
                    .unwrap_or_default()
                    .as_secs();
                reset_wait(t, now)
            });
        inventory_wait(
            attempt,
            error.contains("http 429") || error.contains("rate limit"),
            stderr.contains("HTTP 403"),
            after.is_some(),
            exhausted,
            after.and_then(|x| x.parse::<u64>().ok()),
            reset,
        )
    }

    // verus-boundary 00ef2b2a5f116f1edda22642a1e20890316d990e62fe5d0317f08df1c5c918a5 Wait for gh, decode its headers and JSON, and sleep only for the delay chosen by inventory_wait.
    fn page(endpoint: &str, n: u64) -> Result<Vec<Value>> {
        for attempt in 0..=3 {
            let out = super::super::runtime::gh()
                .args(["api", "--include", endpoint])
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()?
                .controlled_with_output()
                .time_limit(Duration::from_secs(120))
                .terminate_for_timeout()
                .wait()?
                .ok_or("compiler inventory request timed out")?;
            if !within_page_limit(out.stdout.len(), out.stderr.len()) {
                return Err("compiler inventory response too large".into());
            }
            let response = String::from_utf8_lossy(&out.stdout);
            let (headers, body) = response
                .split_once("\r\n\r\n")
                .or_else(|| response.split_once("\n\n"))
                .map_or((response.as_ref(), None), |(h, b)| (h, Some(b)));
            if !out.status.success() {
                let detail = String::from_utf8_lossy(&out.stderr);
                let Some(seconds) = delay(headers, &detail, attempt) else {
                    return Err(format!(
                        "compiler inventory page {n} failed: {:?}: {detail}",
                        out.status.code()
                    )
                    .into());
                };
                eprintln!("Compiler inventory page {n} rate limited. Retrying in {seconds}s.");
                std::thread::sleep(Duration::from_secs(seconds));
                continue;
            }
            let mut doc: Value =
                serde_json::from_str(body.ok_or("missing compiler inventory response headers")?)?;
            let Some(Value::Array(rows)) = doc.get_mut("actions_caches").map(Value::take) else {
                return Err("invalid compiler inventory page".into());
            };
            return Ok(rows);
        }
        Err("compiler inventory failed".into())
    }

    // verus-boundary a8bf5b51b23f197bd03876c6fcba4ebd82ee6d448aad859d675f23c00b6e071e Read paged GitHub JSON and emit the entries selected by inventory_key, transport::compiler_entry and next_page.
    pub(crate) fn compiler_entries(kind: &str) -> Result<Value> {
        let branch = format!("refs/heads/{BRANCH}");
        let refs = publisher(&branch);
        let (prefix, path) = with_job(|job| compiler_checkpoint(&refs, job, kind))??;
        let version = cache_version(path);
        let query = format!(
            "repos/{REPO}/actions/caches?sort=created_at&direction=asc&ref={}&per_page=100&key={prefix}",
            String::from_utf8(encoded(branch.as_bytes()))?
        );
        let mut entries = Vec::new();
        let mut n = 1u64;
        loop {
            let rows = page(&format!("{query}&page={n}"), n)?;
            let count = rows.len();
            for row in rows {
                let entry_ref = row["ref"].as_str().unwrap_or_default();
                let entry_version = row["version"].as_str().unwrap_or_default();
                let Some(key) = inventory_key(
                    row.is_null(),
                    entry_ref,
                    &branch,
                    entry_version,
                    &version,
                    row["key"].as_str(),
                )?
                else {
                    continue;
                };
                if let Some((id, digest, bytes)) = compiler_entry(
                    &refs,
                    kind,
                    &version,
                    entry_ref,
                    entry_version,
                    key.as_bytes(),
                ) {
                    entries.push(json!({"id":std::str::from_utf8(id)?,"sha256":std::str::from_utf8(digest)?,"bytes":bytes}));
                }
            }
            match next_page(count, n).map_err(|_| "invalid compiler inventory page")? {
                Some(page) => n = page,
                None => return Ok(Value::Array(entries)),
            }
        }
    }
}
