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

    pub(crate) fn publisher(branch: &str) -> PublisherRefs<'_> {
        PublisherRefs {
            branch,
            publisher: "cache-release-publish.yml",
            child: "ci-lean-generation-compile.yml",
        }
    }

    pub(crate) fn with_job<T>(run: impl FnOnce(&PublisherEnv) -> T) -> Result<T> {
        let repo = env::var("GITHUB_REPOSITORY")?;
        if repo != REPO {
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

    pub(crate) fn cache_version(path: &str) -> String {
        let output = Command::new("zstd").args(["--quiet", "--version"]).output();
        let nonblank = |s: &[u8]| !String::from_utf8_lossy(s).trim().is_empty();
        let zstd = output.is_ok_and(|v| use_zstd(nonblank(&v.stdout), nonblank(&v.stderr)));
        let method = if zstd { "zstd-without-long" } else { "gzip" };
        let platform = if cfg!(windows) { "|windows-only" } else { "" };
        format!(
            "{:x}",
            Sha256::digest(format!("{path}|{method}{platform}|1.0"))
        )
    }

    // URLSearchParams uses the application/x-www-form-urlencoded alphabet.
    fn encoded(value: &str) -> String {
        use std::fmt::Write;
        let mut result = String::new();
        for b in value.bytes() {
            match b {
                b'A'..=b'Z' | b'a'..=b'z' | b'0'..=b'9' | b'*' | b'-' | b'.' | b'_' => {
                    result.push(b as char)
                }
                b' ' => result.push('+'),
                _ => write!(&mut result, "%{b:02X}").unwrap(),
            }
        }
        result
    }

    fn header<'a>(headers: &'a str, key: &str) -> Option<&'a str> {
        headers
            .lines()
            .filter_map(|l| l.split_once(':'))
            .find_map(|(name, v)| name.eq_ignore_ascii_case(key).then(|| v.trim()))
    }

    fn delay(headers: &str, stderr: &str, attempt: u8) -> Option<u64> {
        let error = stderr.to_ascii_lowercase();
        let after = header(headers, "retry-after");
        let exhausted = header(headers, "x-ratelimit-remaining") == Some("0");
        if !retry_inventory(
            attempt,
            error.contains("http 429") || error.contains("rate limit"),
            stderr.contains("HTTP 403"),
            after.is_some(),
            exhausted,
        ) {
            return None;
        }
        let requested = after
            .and_then(|x| x.parse::<u64>().ok())
            .unwrap_or(60 << attempt);
        let reset = if exhausted {
            let now = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_secs();
            header(headers, "x-ratelimit-reset")
                .and_then(|v| v.parse::<u64>().ok())
                .map(|t| t.saturating_add(1).saturating_sub(now))
                .unwrap_or(0)
        } else {
            0
        };
        Some(inventory_delay(requested, reset))
    }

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
            if out.stdout.len() > 16 * 1024 * 1024 || out.stderr.len() > 16 * 1024 * 1024 {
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

    pub(crate) fn compiler_entries(kind: &str) -> Result<Value> {
        let branch = format!("refs/heads/{BRANCH}");
        let refs = publisher(&branch);
        let (prefix, path) = with_job(|job| compiler_checkpoint(&refs, job, kind))??;
        let version = cache_version(path);
        let query = format!(
            "repos/{REPO}/actions/caches?sort=created_at&direction=asc&ref={}&per_page=100&key={prefix}",
            encoded(&branch)
        );
        let mut entries = Vec::new();
        let mut n = 1u64;
        loop {
            let rows = page(&format!("{query}&page={n}"), n)?;
            let next = another_page(rows.len());
            for row in rows {
                if row.is_null() {
                    return Err("invalid compiler inventory entry".into());
                }
                let entry_ref = row["ref"].as_str().unwrap_or_default();
                let entry_version = row["version"].as_str().unwrap_or_default();
                if entry_ref != branch || entry_version != version {
                    continue;
                }
                let key = row["key"]
                    .as_str()
                    .ok_or("missing compiler inventory key")?;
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
            if !next {
                return Ok(Value::Array(entries));
            }
            n = n.checked_add(1).ok_or("invalid compiler inventory page")?;
        }
    }
}
