//! Original checkpointRequest and generationIndex from run.mjs, 22368a34.
//! External action: actions/cache@3edfce9056124e459a23f683a21433670d47daca.
//! The action uses @actions/cache 6.2.0. The original called 5.3.0 directly.
//! save-only does not export the numeric entry ID, so use the original readback.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (catalog && !retried && count == 1 && !other && !rejected && !matched && in_budget)
))]
fn retry_empty(
    catalog: bool,
    retried: bool,
    count: usize,
    other: bool,
    rejected: bool,
    matched: bool,
    in_budget: bool,
) -> bool {
    catalog && !retried && count == 1 && !other && !rejected && !matched && in_budget
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (success && primary && diagnostic && !matched && !retried && !failure)
))]
fn cache_miss(
    success: bool,
    primary: bool,
    diagnostic: bool,
    matched: bool,
    retried: bool,
    failure: bool,
) -> bool {
    success && primary && diagnostic && !matched && !retried && !failure
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (success && !denied && saved && finalized)
))]
fn save_observed(success: bool, denied: bool, saved: bool, finalized: bool) -> bool {
    success && !denied && saved && finalized
}

// run.mjs:441,548. Only module-put passes preserveFailedReceipt. A refused
// upload can be followed by verification of a competing entry, never a retry
// of the refused write or an assertion that this writer finalized it.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (save && preserve && completed && !saved && !finalized)
))]
fn verify_after_failure(
    save: bool,
    preserve: bool,
    completed: bool,
    saved: bool,
    finalized: bool,
) -> bool {
    save && preserve && completed && !saved && !finalized
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!(lookup && prefix) && in_budget && !(retried && terminal))
))]
fn retry_diagnostic(
    lookup: bool,
    prefix: bool,
    in_budget: bool,
    retried: bool,
    terminal: bool,
) -> bool {
    !(lookup && prefix) && in_budget && !(retried && terminal)
}

// The paired save requires a v2 finalization signal and permission to read it back.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (readable && (!save || (writable && v2 && results && token)))
))]
fn can_run(
    save: bool,
    readable: bool,
    writable: bool,
    v2: bool,
    results: bool,
    token: bool,
) -> bool {
    readable && (!save || (writable && v2 && results && token))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!save && success && primary && !miss && nonempty && hit_agrees)
))]
fn matched_receipt(
    save: bool,
    success: bool,
    primary: bool,
    miss: bool,
    nonempty: bool,
    hit_agrees: bool,
) -> bool {
    !save && success && primary && !miss && nonempty && hit_agrees
}

#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    wait >= seconds,
    wait >= 1,
    wait == seconds || wait == 1 || wait == 2 || wait == 4 || wait == 8 || wait == 16,
    attempt >= 4 ==> wait >= 16
))]
fn backoff(attempt: u32, seconds: u64) -> u64 {
    let step = match attempt {
        0 => 1,
        1 => 2,
        2 => 4,
        3 => 8,
        _ => 16,
    };
    if step > seconds { step } else { seconds }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::compiler_checkpoint::runtime::{
        cache_version, publisher, with_job,
    };
    use crate::module_promotion::runtime::Scratch;
    use crate::publication_policy::BRANCH;
    use lean_build_cache::transport::{self, Cache, CacheError};
    use process_control::{ChildExt, Control};
    use sha2::{Digest, Sha256};
    use std::{
        env,
        ffi::OsString,
        fs,
        io::{self, Read},
        path::{Path, PathBuf},
        process::{Command, ExitCode, Stdio},
        time::{Duration, Instant},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Effect<T> = std::result::Result<T, CacheError>;

    #[cfg(test)]
    mod tests {
        use super::*;

        fn restore() -> Request<'static> {
            Request {
                path: "build/lean-cache/shards/compiler-checkpoints/catalog",
                key: "k",
                prefix: Some("k-retry-"),
                lookup: false,
                save: false,
                preserve: false,
                catalog: Some("compiler-cache-get catalog restore"),
            }
        }
        const PRIMARY: &str = "cache-primary-key<<ghadelimiter\nk\nghadelimiter\n";
        const MISS: &str = "Cache not found for input keys: k, k-retry-";
        const EMPTY: &str = "::warning::Failed to restore: ";
        const BUSY: &str = "::warning::HTTP 503 Service Unavailable";
        const THROTTLED: &str = "::warning::Failed to GetCacheEntryDownloadURL: Rate limited: Failed request: (429) Too Many Requests: previous response was HTTP 403";
        const DENIED: &str = "::error::Failed to restore: Failed to GetCacheEntryDownloadURL: Received non-retryable error: Failed request: (403) Forbidden: scope lookup returned 503";

        fn reply(
            request: &Request,
            stdout: &str,
            stderr: &str,
            fields: &str,
            repeat: bool,
        ) -> Result<Response> {
            request.response(
                true,
                stdout,
                stderr,
                fields,
                0,
                repeat,
                Instant::now() + Duration::from_secs(75),
            )
        }

        // test-generation.mjs:638–779. A past HTTP status in a 429 explanation
        // is not a new denial. A current denial dominates even a separate 503.
        #[test]
        fn catalog_diagnostics_follow_the_current_response() {
            let r = restore();
            assert!(
                matches!(reply(&r,EMPTY,"",PRIMARY,false),Ok(Response::Retry(delay,true)) if (250..500).contains(&delay.as_millis()))
            );
            for message in [BUSY, THROTTLED] {
                assert!(
                    matches!(
                        reply(&r, message, "", PRIMARY, true),
                        Ok(Response::Retry(_, false))
                    ),
                    "{message}"
                );
                assert!(reply(&r, EMPTY, message, PRIMARY, false).is_err());
            }
            for denied in [
                DENIED,
                "::warning::Failed to restore: HTTP/2.0 403 Forbidden",
                "::error::Failed to restore: cache read denied: scope lookup returned 503",
                "::error::Failed to restore: HTTP 401: scope lookup returned 503",
            ] {
                assert!(
                    reply(&r, &format!("{BUSY}\n{denied}"), THROTTLED, PRIMARY, false).is_err()
                );
            }
            assert!(reply(&r, EMPTY, "", PRIMARY, true).is_err());
            assert!(reply(&r, MISS, "", PRIMARY, true).is_err());
            assert!(reply(&r, EMPTY, EMPTY, PRIMARY, false).is_err());
            assert!(reply(&r, "::warning::Failed to restore:", "", PRIMARY, false).is_err());
            let unit = Request {
                catalog: None,
                ..restore()
            };
            assert!(reply(&unit, EMPTY, "", PRIMARY, false).is_err());
            let lookup = Request {
                lookup: true,
                ..unit
            };
            assert!(reply(&lookup, THROTTLED, "", PRIMARY, false).is_err());
            assert!(reply(&lookup, EMPTY, "", PRIMARY, false).is_err());
        }

        #[test]
        fn sdk_restore_requires_the_matching_output_and_no_denial() {
            let r = restore();
            let fields = format!("{PRIMARY}cache-matched-key<<x\nk\nx\ncache-hit<<y\ntrue\ny\n");
            assert!(matches!(reply(&r,"","",&fields,false),Ok(Response::Match(k)) if k=="k"));
            let lookup = Request {
                lookup: true,
                catalog: None,
                prefix: Some("k"),
                ..restore()
            };
            let partial = fields
                .replace("x\nk\nx", "x\nk-found\nx")
                .replace("true", "false");
            assert!(
                matches!(reply(&lookup,"Lookup only - skipping download","",&partial,false),Ok(Response::Match(k)) if k=="k-found")
            );
            assert!(reply(&r, "", DENIED, &fields, false).is_err());
            assert!(reply(&r, MISS, "", &fields, false).is_err());
            assert!(reply(&r, "", "", &fields.replace("true", "false"), false).is_err());
            assert!(reply(&r, "", "", &fields.repeat(2), false).is_err());
            assert!(reply(&r, "", "", "", false).is_err());
            assert!(reply(&r, MISS, "", "", false).is_err());
            assert!(matches!(
                reply(&r, MISS, "", PRIMARY, false),
                Ok(Response::Miss)
            ));
            assert!(
                r.response(false, MISS, "", PRIMARY, 0, false, Instant::now())
                    .is_err()
            );
            assert!(
                reply(
                    &r,
                    MISS,
                    "::warning::Failed to restore: rejected",
                    PRIMARY,
                    false
                )
                .is_err()
            );
            assert!(reply(&r,MISS,"Cache restore skipped: the effective cache-mode 'write-only' does not permit reads.",PRIMARY,false).is_err());
        }

        #[test]
        fn sdk_save_needs_finalize_and_the_original_key() {
            let r = Request {
                prefix: None,
                save: true,
                catalog: None,
                ..restore()
            };
            let done = "::debug::FinalizeCacheEntryUploadResponse: true\nCache saved with key: k";
            assert!(matches!(
                reply(&r, done, "", "", false),
                Ok(Response::Saved)
            ));
            assert!(reply(&r, "Cache saved with key: k", "", "", false).is_err());
            assert!(
                reply(
                    &r,
                    done,
                    "::warning::Cache write denied: your cache is now read-only",
                    "",
                    false
                )
                .is_err()
            );
            assert!(reply(&r, &done.replace("key: k", "key: x"), "", "", false).is_err());
            assert!(reply(&r, "::debug::Cache was not saved.", "", "", false).is_err());
            let conflict = "Failed to save: Unable to reserve cache with key k, another job may be creating this cache.";
            assert!(matches!(
                reply(&r, conflict, "", "", false),
                Ok(Response::Reserved)
            ));
            assert!(
                reply(
                    &r,
                    conflict,
                    "::debug::Failed to reserve cache: Error: Failed request: (403) Forbidden",
                    "",
                    false
                )
                .is_err()
            );
        }
    }

    const SAVE: &str = "144f233f8773871a72904b6ec115f6a7e0835c636c4a127593483d3d4d9908dc";
    const RESTORE: &str = "1a6b6fb8cbf928183ca3164862171b5eb7eb3d395cc9601bff115f4741c48ad3";
    const PACKAGE: &str = "3ca9d4afd21425087cf31893b8f9f63c81b0b8408db5e343ca76e5f8aa26ab9a";

    fn hash(file: &Path) -> io::Result<String> {
        let mut hasher = Sha256::new();
        io::copy(&mut fs::File::open(file)?, &mut hasher)?;
        Ok(format!("{:x}", hasher.finalize()))
    }

    fn sdk(save: bool) -> Result<PathBuf> {
        let root = PathBuf::from(
            env::var_os("LEAN_CACHE_ACTION_PATH").ok_or("missing LEAN_CACHE_ACTION_PATH")?,
        );
        if !root.is_absolute() {
            return Err("expected absolute cache action directory".into());
        }
        let dir = root.join(if save {
            "dist/save-only"
        } else {
            "dist/restore-only"
        });
        let program = dir.join("index.js");
        let package = dir.join("package.json");
        if !fs::symlink_metadata(&program)?.is_file()
            || !fs::symlink_metadata(&package)?.is_file()
            || hash(&program)? != (if save { SAVE } else { RESTORE })
            || hash(&package)? != PACKAGE
        {
            return Err("cache action differs from the pinned distribution".into());
        }
        Ok(program)
    }

    fn random() -> io::Result<u64> {
        let mut bytes = [0u8; 8];
        fs::File::open("/dev/urandom")?.read_exact(&mut bytes)?;
        Ok(u64::from_be_bytes(bytes))
    }

    fn io_error(error: impl std::fmt::Display) -> CacheError {
        eprintln!("compiler checkpoint: {error}");
        CacheError::Io
    }

    // @actions/core writes delimiter-delimited fields, including for plain strings.
    fn outputs(data: &str) -> Result<std::collections::BTreeMap<&str, &str>> {
        let mut values = std::collections::BTreeMap::new();
        let mut lines = data.lines();
        while let Some(line) = lines.next() {
            let (name, end) = line.split_once("<<").ok_or("invalid cache output field")?;
            let value = lines.next().ok_or("missing cache output value")?;
            if end.is_empty() || lines.next() != Some(end) || values.insert(name, value).is_some() {
                return Err("invalid cache output delimiter or duplicate field".into());
            }
        }
        Ok(values)
    }

    enum Response {
        Match(String),
        Miss,
        NoServiceUrl,
        Unconfirmed,
        Saved,
        Reserved,
        Retry(Duration, bool),
    }

    // run.mjs:32–34. Match the status of the current request, never an
    // earlier response quoted in a throttle diagnostic.
    fn denied_response(text: &str) -> bool {
        if [
            "cache read denied:",
            "cache write denied:",
            "your cache is now read-only",
            "your cache is now read only",
        ]
        .iter()
        .any(|v| text.contains(v))
        {
            return true;
        }
        let mut msg = text;
        for prefix in [
            "failed to restore: ",
            "failed to getcacheentrydownloadurl: ",
            "failed to createcacheentry: ",
            "received non-retryable error: ",
        ] {
            msg = msg.strip_prefix(prefix).unwrap_or(msg);
        }
        if let Some((attempts, tail)) = msg
            .strip_prefix("failed to make request after ")
            .and_then(|rest| rest.split_once(" attempts: "))
        {
            if !attempts.is_empty() && attempts.bytes().all(|c| c.is_ascii_digit()) {
                msg = tail;
            }
        }
        let starts = |s: &str, p: &str| {
            s.strip_prefix(p).is_some_and(|rest| {
                rest.chars()
                    .next()
                    .is_none_or(|c| !c.is_ascii_alphanumeric() && c != '_')
            })
        };
        if starts(msg, "401 unauthorized") || starts(msg, "403 forbidden") {
            return true;
        }
        let status = msg
            .strip_prefix("http ")
            .or_else(|| msg.strip_prefix("cache service responded with "))
            .or_else(|| msg.strip_prefix("failed request: ("))
            .or_else(|| {
                msg.strip_prefix("http/")?
                    .split_once(' ')
                    .and_then(|(version, s)| {
                        (!version.is_empty()
                            && version.bytes().all(|c| c == b'.' || c.is_ascii_digit()))
                        .then_some(s)
                    })
            });
        status.is_some_and(|s| starts(s, "401") || starts(s, "403"))
    }

    fn retry_seconds(message: &str) -> Option<u64> {
        if let Some((_, rest)) = message.split_once("rate limit will reset in ") {
            if let Some((seconds, unit)) = rest.split_once(' ') {
                if unit.starts_with("second") {
                    return seconds.parse().ok();
                }
            }
        }
        if message.contains("rate limited") || message.contains("too many requests") {
            return Some(2);
        }
        if message.contains("the server is busy") {
            return Some(1);
        }
        for word in message.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            match word {
                "429" => return Some(2),
                "502" | "503" | "504" | "econnreset" | "etimedout" | "eai_again" => return Some(1),
                _ => (),
            }
        }
        None
    }

    struct Request<'a> {
        path: &'a str,
        key: &'a str,
        prefix: Option<&'a str>,
        lookup: bool,
        save: bool,
        preserve: bool,
        catalog: Option<&'a str>,
    }

    impl Request<'_> {
        fn response(
            &self,
            success: bool,
            stdout: &str,
            stderr: &str,
            output: &str,
            attempt: u32,
            retried: bool,
            deadline: Instant,
        ) -> Result<Response> {
            let mut empty = 0;
            let mut rate = None;
            let mut terminal = None;
            let mut denied = false;
            let mut reserved = false;
            let mut finalized = false;
            let mut saved = false;
            let mut missing = false;
            let expected_save = format!("Cache saved with key: {}", self.key);
            let keys = if let Some(prefix) = self.prefix {
                format!("{}, {prefix}", self.key)
            } else {
                self.key.to_owned()
            };
            let expected_miss = format!("Cache not found for input keys: {keys}");
            for line in stdout.lines().chain(stderr.lines()) {
                if line.starts_with("Cache restore skipped: the effective cache-mode")
                    || line.starts_with("Cache save skipped: the effective cache-mode")
                {
                    denied = true;
                    continue;
                }
                // The v2 SDK masks a failed reservation as a possible race.
                // Do not create a second reservation after an explicit denial.
                if let Some(detail) = line.strip_prefix("::debug::Failed to reserve cache: ") {
                    denied |= denied_response(
                        &detail
                            .strip_prefix("Error: ")
                            .unwrap_or(detail)
                            .to_ascii_lowercase(),
                    );
                    continue;
                }
                if line == expected_save {
                    saved = true;
                    continue;
                }
                if line == "::debug::FinalizeCacheEntryUploadResponse: true" {
                    finalized = true;
                    continue;
                }
                if line == expected_miss {
                    missing = true;
                    continue;
                }
                let msg = if line.starts_with("::warning") || line.starts_with("::error") {
                    line[2..].split_once("::").map_or(line, |(_, v)| v)
                } else if line.starts_with("Failed to save: ") {
                    line
                } else {
                    continue;
                };
                if self.catalog.is_some() && msg == "Failed to restore: " {
                    empty += 1;
                    continue;
                }
                let text = msg.to_ascii_lowercase();
                if denied_response(&text) {
                    denied = true;
                } else if let Some(seconds) = retry_seconds(&text) {
                    if rate.is_none() || text.contains("rate limit will reset in ") {
                        rate = Some(seconds)
                    }
                } else if self.save
                    && [
                        "already exists",
                        "another job may be creating",
                        "another job may be finalizing",
                        "already reserv",
                    ]
                    .iter()
                    .any(|v| text.contains(v))
                {
                    reserved = true;
                } else {
                    terminal = Some(msg);
                }
            }
            let can_restore =
                verify_after_failure(self.save, self.preserve, success, saved, finalized);
            if denied {
                if can_restore {
                    return Ok(Response::Unconfirmed);
                }
                return Err("Actions Cache access denied".into());
            }
            let values = outputs(output)?;
            let matched = values.get("cache-matched-key").copied();
            if empty > 0 {
                let wait = Duration::from_millis(250 + random()? % 250);
                if retry_empty(
                    self.catalog.is_some(),
                    retried,
                    empty,
                    terminal.is_some() || rate.is_some(),
                    !success,
                    matched.is_some(),
                    Instant::now() + wait < deadline,
                ) {
                    return Ok(Response::Retry(wait, true));
                }
                return Err("empty Actions Cache restore diagnostic".into());
            }
            if self.save && save_observed(success, denied, saved, finalized) {
                return Ok(Response::Saved);
            }
            if saved || finalized {
                return Err("inconsistent Actions Cache save receipt".into());
            }
            let primary = values.get("cache-primary-key").copied() == Some(self.key);
            if let Some(key) = matched {
                if !matched_receipt(
                    self.save,
                    success,
                    primary,
                    missing,
                    !key.is_empty(),
                    values.get("cache-hit").copied()
                        == Some(if key == self.key { "true" } else { "false" }),
                ) {
                    return Err("invalid Actions Cache restore receipt".into());
                }
                return Ok(Response::Match(key.into()));
            }
            if let Some(secs) = rate {
                let wait = Duration::from_secs(backoff(attempt, secs))
                    .saturating_add(Duration::from_millis(random()? % 2000));
                if retry_diagnostic(
                    self.lookup,
                    self.prefix.is_some(),
                    wait < deadline.saturating_duration_since(Instant::now()),
                    retried,
                    terminal.is_some(),
                ) {
                    return Ok(Response::Retry(wait, false));
                }
                if can_restore {
                    return Ok(Response::Unconfirmed);
                }
                return Err("Actions Cache retry budget exhausted".into());
            }
            if let Some(msg) = terminal {
                if can_restore {
                    return Ok(Response::Unconfirmed);
                }
                if !self.save
                    && msg
                        .to_ascii_lowercase()
                        .contains("cache service url not found")
                {
                    return Ok(Response::NoServiceUrl);
                }
                return Err("Actions Cache SDK reported a failure".into());
            }
            if success && reserved {
                return Ok(Response::Reserved);
            }
            if !self.save
                && cache_miss(
                    success,
                    primary,
                    missing,
                    matched.is_some(),
                    retried,
                    values.contains_key("cache-hit"),
                )
            {
                return Ok(Response::Miss);
            }
            Err(format!("invalid Actions Cache response (success={success})").into())
        }
    }

    struct Sdk {
        scratch: Scratch,
        deadline: Option<Instant>,
        timed_out: bool,
    }

    impl Sdk {
        fn new(deadline: Option<Instant>) -> Result<Self> {
            let parent = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
            if !parent.is_absolute() {
                return Err("expected absolute RUNNER_TEMP".into());
            }
            let scratch = Scratch::named(&parent, "compiler-checkpoint")?;
            Ok(Self {
                scratch,
                deadline,
                timed_out: false,
            })
        }

        fn run(&mut self, request: Request<'_>) -> Result<Response> {
            let mode = env::var("ACTIONS_CACHE_MODE")
                .unwrap_or_default()
                .trim()
                .to_ascii_lowercase();
            let present = |key| env::var_os(key).is_some_and(|s| !s.is_empty());
            if !can_run(
                request.save,
                !matches!(mode.as_str(), "none" | "write-only"),
                !matches!(mode.as_str(), "none" | "read"),
                present("ACTIONS_CACHE_SERVICE_V2"),
                present("ACTIONS_RESULTS_URL"),
                present("ACTIONS_RUNTIME_TOKEN"),
            ) {
                return Err(
                    "Actions Cache must permit reads and, for saves, provide a writable v2 runtime"
                        .into(),
                );
            }
            // @actions/core trims inputs, so refuse an altered key before any request.
            if request.key.trim() != request.key {
                return Err("SDK would trim cache key".into());
            }
            if request.save {
                sdk(false)?;
            }
            let program = sdk(request.save)?;
            let budget = Instant::now()
                + Duration::from_secs(if request.lookup && request.prefix.is_some() {
                    0
                } else {
                    75
                });
            let mut retried = false;
            let mut attempt = 0;
            loop {
                if request.catalog.is_some() {
                    self.remove(request.path)
                        .map_err(|_| "failed to clear catalog")?;
                }
                let dir = &self.scratch.0;
                let output = dir.join("output");
                for file in ["output", "state", "environment", "path", "summary"] {
                    fs::write(dir.join(file), b"")?;
                }
                let mut cmd = Command::new("node");
                cmd.arg(&program)
                    .current_dir(dir)
                    .env("GITHUB_WORKSPACE", dir)
                    .env("RUNNER_TEMP", dir)
                    .env("TMPDIR", dir)
                    .env("GITHUB_OUTPUT", &output)
                    .env("GITHUB_STATE", dir.join("state"))
                    .env("GITHUB_ENV", dir.join("environment"))
                    .env("GITHUB_PATH", dir.join("path"))
                    .env("GITHUB_STEP_SUMMARY", dir.join("summary"))
                    .env_remove("NODE_OPTIONS")
                    .env_remove("NODE_PATH")
                    .env("INPUT_PATH", request.path)
                    .env("INPUT_KEY", request.key)
                    .env("INPUT_RESTORE-KEYS", request.prefix.unwrap_or(""))
                    .env("INPUT_LOOKUP-ONLY", request.lookup.to_string())
                    .env("INPUT_FAIL-ON-CACHE-MISS", "false")
                    .env("INPUT_ENABLECROSSOSARCHIVE", "false")
                    .env_remove("INPUT_UPLOAD-CHUNK-SIZE")
                    .stdin(Stdio::null())
                    .stdout(Stdio::piped())
                    .stderr(Stdio::piped());
                let (success, stdout, stderr) = if let Some(end) = self.deadline {
                    let remaining = end.saturating_duration_since(Instant::now());
                    let out = if remaining.is_zero() {
                        None
                    } else {
                        cmd.spawn()?
                            .controlled_with_output()
                            .time_limit(remaining)
                            .terminate_for_timeout()
                            .wait()?
                    };
                    let Some(out) = out else {
                        self.timed_out = true;
                        return Err("compiler cache GET timed out".into());
                    };
                    (out.status.success(), out.stdout, out.stderr)
                } else {
                    let out = cmd.output()?;
                    (out.status.success(), out.stdout, out.stderr)
                };
                let reply = request.response(
                    success,
                    &String::from_utf8_lossy(&stdout),
                    &String::from_utf8_lossy(&stderr),
                    &fs::read_to_string(&output)?,
                    attempt,
                    retried,
                    budget,
                )?;
                match reply {
                    Response::Retry(wait, empty) => {
                        if empty {
                            retried = true;
                        } else {
                            attempt += 1;
                        }
                        eprintln!("Retrying Actions Cache request in {}ms", wait.as_millis());
                        self.pause(wait);
                    }
                    result => return Ok(result),
                }
            }
        }

        fn pause(&self, delay: Duration) {
            std::thread::sleep(self.deadline.map_or(delay, |d| {
                delay.min(d.saturating_duration_since(Instant::now()))
            }));
        }
    }

    impl Cache for Sdk {
        fn prepare(&mut self, path: &str, _: bool) -> Effect<()> {
            fs::create_dir_all(
                self.scratch
                    .0
                    .join(path)
                    .parent()
                    .ok_or(CacheError::Address)?,
            )
            .map_err(io_error)
        }
        fn cleanup(&mut self, _: &str) -> Effect<()> {
            Ok(())
        } // Scratch owns the entire workspace.
        fn same_file(&self, a: &str, b: &str) -> bool {
            self.scratch.0.join(a) == self.scratch.0.join(b)
        }
        fn remove(&mut self, path: &str) -> Effect<()> {
            match fs::remove_file(self.scratch.0.join(path)) {
                Ok(()) => Ok(()),
                Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
                Err(e) => Err(io_error(e)),
            }
        }
        fn copy(&mut self, from: &str, to: &str) -> Effect<()> {
            fs::copy(self.scratch.0.join(from), self.scratch.0.join(to))
                .map(|_| ())
                .map_err(io_error)
        }
        fn digest(&self, file: &str) -> Effect<Vec<u8>> {
            hash(&self.scratch.0.join(file))
                .map(String::into_bytes)
                .map_err(io_error)
        }
        fn size(&self, path: &str) -> Effect<u64> {
            fs::metadata(self.scratch.0.join(path))
                .map(|m| m.len())
                .map_err(io_error)
        }
        fn delay(&mut self, ms: u64) {
            self.pause(Duration::from_millis(ms))
        }
        fn random_hex(&mut self) -> Effect<String> {
            random().map(|r| format!("{r:016x}")).map_err(io_error)
        }
        fn restore(
            &mut self,
            path: &str,
            key: &str,
            prefix: Option<&str>,
            lookup_only: bool,
            catalog_restore: Option<&str>,
        ) -> Effect<Option<String>> {
            let request = Request {
                path,
                key,
                prefix,
                lookup: lookup_only,
                save: false,
                preserve: false,
                catalog: catalog_restore,
            };
            match self.run(request).map_err(io_error)? {
                Response::Match(key) => Ok(Some(key)),
                Response::Miss => Ok(None),
                Response::NoServiceUrl => Err(CacheError::NoServiceUrl),
                _ => Err(CacheError::Io),
            }
        }
        fn save(&mut self, path: &str, key: &str, _: bool, preserve: bool) -> Effect<i64> {
            match self
                .run(Request {
                    path,
                    key,
                    prefix: None,
                    lookup: false,
                    save: true,
                    preserve,
                    catalog: None,
                })
                .map_err(io_error)?
            {
                Response::Saved => Ok(0), // No numeric ID exported. Verify by restoring the original key.
                Response::Reserved => Ok(-1),
                Response::Unconfirmed if preserve => Ok(-1),
                _ => Err(CacheError::Io),
            }
        }
    }

    fn filename(path: &Path) -> Result<&str> {
        path.to_str()
            .filter(|p| !p.is_empty())
            .ok_or_else(|| "invalid compiler checkpoint path".into())
    }

    pub(crate) fn compiler_lookup_in_dev() -> Result<bool> {
        let Some(file) = env::var_os("GITHUB_EVENT_PATH").filter(|f| !f.is_empty()) else {
            return Ok(false);
        };
        let event: serde_json::Value = serde_json::from_slice(&fs::read(file)?)?;
        let branch = format!("refs/heads/{BRANCH}");
        Ok(transport::compiler_lookup_in_dev(
            &publisher(&branch),
            event["repository"]["default_branch"].as_str(),
        ))
    }

    pub(crate) fn lookup(id: &str) -> Result<Option<serde_json::Value>> {
        let branch = format!("refs/heads/{BRANCH}");
        let refs = publisher(&branch);
        let (prefix, path) = with_job(|job| transport::compiler_checkpoint(&refs, job, "unit"))??;
        if !crate::publication_policy::lowercase_hex(id.as_bytes(), 64) {
            return Err("invalid compiler checkpoint lookup".into());
        }
        if !compiler_lookup_in_dev()? {
            return Ok(None);
        }
        let address = format!("{prefix}{id}-");
        let mut sdk = Sdk::new(None)?;
        let Some(key) = sdk
            .restore(path, &address, Some(&address), true, None)
            .map_err(|_| "compiler cache lookup failed")?
        else {
            return Ok(None);
        };
        let (digest, bytes) = transport::compiler_lookup(id.as_bytes(), key.as_bytes())
            .ok_or("unexpected compiler checkpoint address")?;
        Ok(Some(
            serde_json::json!({"sha256":std::str::from_utf8(digest)?,"bytes":bytes}),
        ))
    }

    pub(crate) fn put(kind: &str, id: &str, digest: &str, bytes: u64, file: &Path) -> Result<()> {
        let branch = format!("refs/heads/{BRANCH}");
        let refs = publisher(&branch);
        let file = filename(file)?;
        let mut sdk = Sdk::new(None)?;
        with_job(|job| {
            transport::compiler_transfer(
                &mut sdk,
                &refs,
                job,
                true,
                kind,
                id,
                digest,
                &bytes.to_string(),
                file,
            )
        })?
        .map_err(|error| format!("compiler cache PUT failed: {error:?}").into())
    }

    // None is the original wait_get timeout. A miss is a completed request.
    pub(crate) fn get(
        kind: &str,
        id: &str,
        digest: &str,
        bytes: u64,
        file: &Path,
        until: Instant,
    ) -> Result<Option<bool>> {
        let branch = format!("refs/heads/{BRANCH}");
        let refs = publisher(&branch);
        let file = filename(file)?;
        let mut sdk = Sdk::new(Some(until))?;
        match with_job(|job| {
            transport::compiler_transfer(
                &mut sdk,
                &refs,
                job,
                false,
                kind,
                id,
                digest,
                &bytes.to_string(),
                file,
            )
        })? {
            Ok(()) => Ok(Some(true)),
            Err(CacheError::Miss) => Ok(Some(false)),
            Err(_) if sdk.timed_out => Ok(None),
            Err(error) => Err(format!("compiler cache GET failed: {error:?}").into()),
        }
    }

    fn module_entry(
        operation: &str,
        key: &str,
        digest: &str,
        file: &Path,
        deadline: Option<Instant>,
    ) -> Result<()> {
        let start = Instant::now();
        if file.as_os_str().is_empty() {
            return Err("invalid module cache address".into());
        }
        let file = std::path::absolute(file)?;
        let file = filename(&file)?;
        let branch = format!("refs/heads/{BRANCH}");
        let refs = publisher(&branch);
        let mut sdk = Sdk::new(deadline)?;
        let result = with_job(|job| {
            transport::module_cache_entry(&mut sdk, &refs, job, operation, key, digest, file)
        })?;
        if operation == "module-get" && env::var("LEAN_MODULE_READ_TRACE").as_deref() == Ok("1") {
            let outcome = match result {
                Ok(()) => "verified",
                Err(CacheError::Miss) => "miss",
                Err(CacheError::Corrupt) => "checksum-mismatch",
                Err(CacheError::NoServiceUrl) => "no-service-url",
                Err(CacheError::Copy) => "copy-error",
                _ => "read-error",
            };
            let version = cache_version(&format!("build/lean-cache/modules/{digest}/payload"));
            eprintln!(
                "MODULE_CACHE_READ {}",
                serde_json::json!({"key":key,"version":version,"digest":digest,"result":outcome,"delivered":result.is_ok(),"ms":start.elapsed().as_millis()})
            );
        }
        result.map_err(|error| format!("module cache {operation}: {error:?}").into())
    }

    pub(crate) fn module_get(key: &str, digest: &str, file: &Path) -> Result<()> {
        module_entry("module-get", key, digest, file, None)
    }

    pub(crate) fn module_get_until(
        key: &str,
        digest: &str,
        file: &Path,
        deadline: Instant,
    ) -> Result<()> {
        module_entry("module-get", key, digest, file, Some(deadline))
    }

    pub(crate) fn module_put(key: &str, digest: &str, file: &Path) -> Result<()> {
        module_entry("module-put", key, digest, file, None)
    }

    fn generation(operation: &str, digest: &str, file: &Path) -> Result<Effect<()>> {
        if file.as_os_str().is_empty() {
            return Err("missing generation index filename".into());
        }
        let absolute = std::path::absolute(file)?;
        let file = filename(&absolute)?;
        let branch = format!("refs/heads/{BRANCH}");
        let refs = publisher(&branch);
        let mut sdk = Sdk::new(None)?;
        with_job(|job| transport::generation_index(&mut sdk, &refs, job, operation, digest, file))
    }

    // Used by matrixAssignment and the direct compiler-assigned receipt branch.
    pub(crate) fn assigned_receipts(digest: &str, file: &Path) -> Result<Effect<()>> {
        generation("compiler-assigned", digest, file)
    }

    pub(crate) fn generation_command(args: &[OsString]) -> ExitCode {
        let [operation, digest, file] = args else {
            eprintln!("expected compiler-receipts-put or generation-get DIGEST FILE");
            return ExitCode::FAILURE;
        };
        let (Some(operation @ ("compiler-receipts-put" | "generation-get")), Some(digest)) =
            (operation.to_str(), digest.to_str())
        else {
            return ExitCode::FAILURE;
        };
        match generation(operation, digest, Path::new(file)) {
            Ok(Ok(())) => ExitCode::SUCCESS,
            Ok(Err(error)) => {
                match error {
                    CacheError::Miss => eprintln!("missing Actions generation index {digest}"),
                    CacheError::Corrupt => eprintln!("corrupt Actions generation index {digest}"),
                    _ => eprintln!("Actions generation index {operation}: {error:?}"),
                }
                ExitCode::from(error.exit_code())
            }
            Err(error) => {
                eprintln!("Actions generation index {operation}: {error}");
                ExitCode::FAILURE
            }
        }
    }
}
