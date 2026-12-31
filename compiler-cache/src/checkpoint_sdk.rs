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
    ok == (!lookup_prefix && in_budget && !(retried && terminal))
))]
fn retry_diagnostic(lookup_prefix: bool, in_budget: bool, retried: bool, terminal: bool) -> bool {
    !lookup_prefix && in_budget && !(retried && terminal)
}

// The paired save requires a v2 finalization signal and permission to read it back.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (mode@ != "none"@ && mode@ != "write-only"@ && (!save || (mode@ != "read"@ && v2 && results && token)))
))]
fn can_run(save: bool, mode: &str, v2: bool, results: bool, token: bool) -> bool {
    mode != "none" && mode != "write-only" && (!save || (mode != "read" && v2 && results && token))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!save && success && primary && !miss && matched@.len() > 0
        && ((matched@ == key@ && hit@ == "true"@) || (matched@ != key@ && hit@ == "false"@)))
))]
fn matched_receipt(
    save: bool,
    success: bool,
    primary: bool,
    miss: bool,
    matched: &str,
    key: &str,
    hit: &str,
) -> bool {
    !save
        && success
        && primary
        && !miss
        && !matched.is_empty()
        && hit == if matched == key { "true" } else { "false" }
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.0 == (if empty || attempt==u32::MAX {attempt as int} else {attempt+1}),
    next.1 == (empty || retried)
))]
fn advance(attempt: u32, retried: bool, empty: bool) -> (u32, bool) {
    if empty {
        (attempt, true)
    } else {
        (attempt.saturating_add(1), retried)
    }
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

const SAVE: &str = "144f233f8773871a72904b6ec115f6a7e0835c636c4a127593483d3d4d9908dc";
const RESTORE: &str = "1a6b6fb8cbf928183ca3164862171b5eb7eb3d395cc9601bff115f4741c48ad3";
const PACKAGE: &str = "3ca9d4afd21425087cf31893b8f9f63c81b0b8408db5e343ca76e5f8aa26ab9a";

// A single SDK diagnostic can quote multiple HTTP statuses. Explicit denial
// applies to the entire request. A reset hint replaces a previous fallback.
struct Diagnostics {
    denied: bool,
    empty: usize,
    rate: Option<u64>,
    terminal: Option<bool>, // Whether the last terminal error lacked a service URL.
    reserved: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.denied == (prior.denied || !empty && denied),
    next.empty == (if empty && prior.empty<usize::MAX {prior.empty+1} else {prior.empty as int}),
    next.reserved == (prior.reserved || !empty && !denied && wait is None && reservation),
    next.rate == if !empty && !denied && wait is Some && (reset || prior.rate is None) {wait} else {prior.rate},
    next.terminal == if !empty && !denied && wait is None && !reservation {Some(missing_url)} else {prior.terminal}
))]
fn record(
    mut prior: Diagnostics,
    empty: bool,
    denied: bool,
    wait: Option<u64>,
    reset: bool,
    reservation: bool,
    missing_url: bool,
) -> Diagnostics {
    if empty {
        prior.empty = prior.empty.saturating_add(1);
    } else if denied {
        prior.denied = true;
    } else if wait.is_some() {
        if prior.rate.is_none() || reset {
            prior.rate = wait;
        }
    } else if reservation {
        prior.reserved = true;
    } else {
        prior.terminal = Some(missing_url);
    }
    prior
}

#[cfg_attr(verus_keep_ghost, verus_spec(value => ensures
    (value is Some) == (!denied && (empty > 0 || (!saved && !finalized && !matched && rate is Some))),
    value is Some && empty > 0 ==> value->Some_0 == 0,
    value is Some && empty == 0 ==> value->Some_0 >= 1 && value->Some_0 >= rate->Some_0
))]
fn jitter_base(
    denied: bool,
    empty: usize,
    saved: bool,
    finalized: bool,
    matched: bool,
    rate: Option<u64>,
    attempt: u32,
) -> Option<u64> {
    if denied {
        return None;
    }
    if empty > 0 {
        return Some(0);
    }
    if saved || finalized || matched {
        return None;
    }
    match rate {
        Some(seconds) => Some(backoff(attempt, seconds)),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(path => ensures
    (save ==> path@ == "dist/save-only"@),
    (!save ==> path@ == "dist/restore-only"@)
))]
fn action_directory(save: bool) -> &'static str {
    if save {
        "dist/save-only"
    } else {
        "dist/restore-only"
    }
}

// run.mjs:486-564. The external action emits text, command files and a process
// status. Keep the order of the original checkpointRequest decisions explicit.
struct Observation<'a> {
    save: bool,
    preserve: bool,
    lookup_prefix: bool,
    catalog: bool,
    success: bool,
    retried: bool,
    denied: bool,
    empty: usize,
    saved: bool,
    finalized: bool,
    key: &'a str,
    primary: Option<&'a str>,
    matched: Option<&'a str>,
    hit: Option<&'a str>,
    missing: bool,
    rate: bool,
    terminal: bool,
    no_service: bool,
    reserved: bool,
}

enum Decision {
    Denied,
    Verify,
    RetryEmpty,
    EmptyError,
    Saved,
    InvalidSave,
    Match,
    InvalidRestore,
    Retry,
    Exhausted,
    NoService,
    Failure,
    Reserved,
    Miss,
    Invalid,
}

#[cfg_attr(verus_keep_ghost, verus_spec(d => ensures
    o.denied ==> (d is Denied || d is Verify),
    d is Verify ==> o.save && o.preserve && o.success && !o.saved && !o.finalized,
    d is RetryEmpty ==> !o.denied && o.catalog && o.empty == 1 && !o.terminal && !o.rate
        && !o.retried && o.matched is None && o.success && in_budget,
    d is Saved ==> o.save && o.success && !o.denied && o.saved && o.finalized && o.empty == 0,
    d is Match ==> !o.save && o.success && !o.denied && o.empty == 0 && !o.missing
        && !o.saved && !o.finalized && o.primary is Some && o.primary->Some_0@ == o.key@ && o.matched is Some && o.matched->Some_0@.len() > 0 && o.hit is Some
        && ((o.matched->Some_0@ == o.key@ && o.hit->Some_0@ == "true"@) || (o.matched->Some_0@ != o.key@ && o.hit->Some_0@ == "false"@)),
    d is Retry ==> !o.denied && !o.lookup_prefix && o.matched is None && !o.saved && !o.finalized
        && o.empty == 0 && o.rate && in_budget && !(o.retried && o.terminal),
    d is Reserved ==> o.save && o.success && o.reserved && !o.denied && !o.saved && !o.finalized
        && !o.terminal && !o.rate && o.matched is None && o.empty == 0,
    d is Miss ==> !o.save && o.success && o.primary is Some && o.primary->Some_0@ == o.key@ && o.missing && o.matched is None && o.hit is None
        && !o.denied && !o.retried && !o.rate && !o.terminal && o.empty == 0,
    d is NoService ==> !o.save && o.terminal && o.no_service && !o.denied,
    o.empty > 0 && !o.denied ==> (d is RetryEmpty || d is EmptyError)
))]
fn decide(o: &Observation<'_>, in_budget: bool) -> Decision {
    let verify = verify_after_failure(o.save, o.preserve, o.success, o.saved, o.finalized);
    if o.denied {
        return if verify {
            Decision::Verify
        } else {
            Decision::Denied
        };
    }
    if o.empty > 0 {
        return if retry_empty(
            o.catalog,
            o.retried,
            o.empty,
            o.terminal || o.rate,
            !o.success,
            o.matched.is_some(),
            in_budget,
        ) {
            Decision::RetryEmpty
        } else {
            Decision::EmptyError
        };
    }
    if o.save && save_observed(o.success, o.denied, o.saved, o.finalized) {
        return Decision::Saved;
    }
    if o.saved || o.finalized {
        return Decision::InvalidSave;
    }
    let primary = if let Some(key) = o.primary {
        key == o.key
    } else {
        false
    };
    if let Some(observed_key) = o.matched {
        return if matched_receipt(
            o.save,
            o.success,
            primary,
            o.missing,
            observed_key,
            o.key,
            if let Some(hit) = o.hit { hit } else { "" },
        ) {
            Decision::Match
        } else {
            Decision::InvalidRestore
        };
    }
    if o.rate {
        if retry_diagnostic(o.lookup_prefix, in_budget, o.retried, o.terminal) {
            return Decision::Retry;
        }
        return if verify {
            Decision::Verify
        } else {
            Decision::Exhausted
        };
    }
    if o.terminal {
        if verify {
            return Decision::Verify;
        }
        return if !o.save && o.no_service {
            Decision::NoService
        } else {
            Decision::Failure
        };
    }
    if o.save && o.success && o.reserved {
        return Decision::Reserved;
    }
    if !o.save
        && cache_miss(
            o.success,
            primary,
            o.missing,
            o.matched.is_some(),
            o.retried,
            o.hit.is_some(),
        )
    {
        return Decision::Miss;
    }
    Decision::Invalid
}

#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    reset is Some ==> wait == reset,
    reset is None && throttle ==> wait == Some(2u64),
    reset is None && !throttle && transient ==> wait == Some(1u64),
    (wait is None) == (reset is None && !throttle && !transient)
))]
fn retry_hint(reset: Option<u64>, throttle: bool, transient: bool) -> Option<u64> {
    if reset.is_some() {
        reset
    } else if throttle {
        Some(2)
    } else if transient {
        Some(1)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(value => ensures
    value == (explicit || status == 401 || status == 403)
))]
fn auth_denied(explicit: bool, status: u16) -> bool {
    explicit || status == 401 || status == 403
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (delimiter@.len() != 0 && delimiter@ == end@ && !duplicate)
))]
fn valid_field(delimiter: &str, end: &str, duplicate: bool) -> bool {
    !delimiter.is_empty() && end == delimiter && !duplicate
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (program_file && package_file && package@ == PACKAGE@
        && ((save && program@ == SAVE@) || (!save && program@ == RESTORE@)))
))]
fn pinned_sdk(
    save: bool,
    program_file: bool,
    package_file: bool,
    program: &str,
    package: &str,
) -> bool {
    program_file
        && package_file
        && package == PACKAGE
        && program == (if save { SAVE } else { RESTORE })
}

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures
    seconds == (if prefix_lookup {0int} else {75int})
))]
fn retry_budget(prefix_lookup: bool) -> u64 {
    if prefix_lookup { 0 } else { 75 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (op@ == "compiler-receipts-put"@ || op@ == "generation-get"@)
))]
fn generation_operation(op: &str) -> bool {
    op == "compiler-receipts-put" || op == "generation-get"
}

// run.mjs:479-564. Only successful Retry observations may cause another
// invocation. The absolute monotonic deadline is checked by decide. Sleeping
// consumes at least one millisecond of this same budget on every continuation.
enum Response {
    Match(String),
    Miss,
    NoServiceUrl,
    Unconfirmed,
    Saved,
    Reserved,
    Retry(u64, bool),
}

#[cfg(verus_keep_ghost)]
verus! {
trait RequestIo {
    type Error;
    spec fn calls(&self) -> Seq<(u32,bool,Result<Response,Self::Error>)>;
    spec fn sleeps(&self) -> Seq<u64>;
    fn execute(&mut self, attempt:u32, retried:bool) -> (r: Result<Response,Self::Error>)
        ensures final(self).calls() == old(self).calls().push((attempt,retried,r)),
            final(self).sleeps() == old(self).sleeps();
    fn wait(&mut self, delay:u64)
        ensures final(self).sleeps() == old(self).sleeps().push(delay),
            final(self).calls() == old(self).calls();
}
}

#[cfg(not(verus_keep_ghost))]
trait RequestIo {
    type Error;
    fn execute(&mut self, attempt: u32, retried: bool) -> Result<Response, Self::Error>;
    fn wait(&mut self, delay: u64);
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    final(io).calls().len() > old(io).calls().len(),
    final(io).calls().len() - old(io).calls().len() == 1 + final(io).sleeps().len() - old(io).sleeps().len(),
    budget == 0 ==> final(io).sleeps() == old(io).sleeps(),
    out == final(io).calls().last().2 || (out == Err(invalid)
        && final(io).calls().last().2 matches Ok(Response::Retry(..))),
    forall|i:int| old(io).calls().len() <= i < final(io).calls().len()-1 ==>
        match #[trigger] final(io).calls()[i] {
            (_,already,Ok(Response::Retry(ms,empty))) => ms > 0 && ms < budget && (!empty || !already),
            _ => false,
        },
    out matches Ok(value) ==> !(value is Retry),
))]
fn checkpoint_request<I: RequestIo>(
    io: &mut I,
    budget: u64,
    invalid: I::Error,
) -> Result<Response, I::Error> {
    let mut remaining = budget;
    let mut retried = false;
    let mut attempt = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            remaining <= budget,
            io.calls().len() >= old(io).calls().len(),
            io.calls().len() - old(io).calls().len() == io.sleeps().len() - old(io).sleeps().len(),
            budget == 0 ==> io.sleeps() == old(io).sleeps(),
            forall|i:int| old(io).calls().len() <= i < io.calls().len() ==>
                match #[trigger] io.calls()[i] {
                    (_,already,Ok(Response::Retry(ms,empty))) => ms > 0 && ms < budget && (!empty || !already),
                    _ => false,
                },
        decreases remaining,
    ))]
    loop {
        match io.execute(attempt, retried)? {
            Response::Retry(wait, empty) => {
                if wait == 0 || wait >= remaining || (empty && retried) {
                    return Err(invalid);
                }
                let (next, used_empty) = advance(attempt, retried, empty);
                attempt = next;
                retried = used_empty;
                io.wait(wait);
                remaining -= wait;
            }
            result => return Ok(result),
        }
    }
}

// The external SDK trims inputs. A changed key cannot address a cache entry.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (key@ == trimmed@)))]
fn sdk_key(key: &str, trimmed: &str) -> bool {
    key == trimmed
}

#[cfg_attr(verus_keep_ghost, verus_spec(ready => ensures
    (ready is Ok) == (mode@ != "none"@ && mode@ != "write-only"@
        && (!save || (mode@ != "read"@ && v2 && results && token)) && key@ == trimmed@),
    ready matches Ok((check_reader, seconds)) ==> check_reader == save
        && seconds == if lookup && prefix {0int} else {75int},
))]
fn prepare_request(
    save: bool,
    mode: &str,
    v2: bool,
    results: bool,
    token: bool,
    key: &str,
    trimmed: &str,
    lookup: bool,
    prefix: bool,
) -> Result<(bool, u64), &'static str> {
    if !can_run(save, mode, v2, results, token) {
        return Err(
            "Actions Cache must permit reads and, for saves, provide a writable v2 runtime",
        );
    }
    if !sdk_key(key, trimmed) {
        return Err("SDK would trim cache key");
    }
    Ok((save, retry_budget(lookup && prefix)))
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.denied == (prior.denied || rejected),
    next.empty == prior.empty, next.rate == prior.rate,
    next.terminal == prior.terminal, next.reserved == prior.reserved,
))]
fn record_denial(mut prior: Diagnostics, rejected: bool) -> Diagnostics {
    prior.denied |= rejected;
    prior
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
            // run.mjs:503–506 examines all throttle indicators before transient 5xx.
            assert_eq!(retry_seconds("http 503 then 429").0, Some(2));
            assert_eq!(
                retry_seconds("too many requests: rate limit will reset in 7 seconds").0,
                Some(7)
            );
            assert_eq!(
                retry_seconds("http 429: rate limit will reset in +5 seconds").0,
                Some(2)
            );
            let observed = |messages: &[&str]| {
                messages
                    .iter()
                    .fold(
                        Diagnostics {
                            empty: 0,
                            rate: None,
                            denied: false,
                            reserved: false,
                            terminal: None,
                        },
                        |prior, message| {
                            let (wait, reset) = retry_seconds(message);
                            record(prior, false, false, wait, reset, false, false)
                        },
                    )
                    .rate
            };
            assert_eq!(observed(&["http 503 then 429"]), Some(2));
            assert_eq!(observed(&["http 503", "http 429"]), Some(1));
            assert_eq!(observed(&["http 429", "http 503"]), Some(2));
            assert_eq!(
                observed(&["http 503", "http 429: rate limit will reset in 7 seconds"]),
                Some(7)
            );
            assert_eq!(
                observed(&["http 503", "http 429: rate limit will reset in +5 seconds"]),
                Some(1)
            );
            let r = restore();
            assert!(
                matches!(reply(&r,EMPTY,"",PRIMARY,false),Ok(Response::Retry(delay,true)) if (250..500).contains(&delay))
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
        fn only_retry_receipts_continue_and_empty_restore_retries_once() {
            struct Script {
                attempts: Vec<(u32, bool)>,
                waits: Vec<u64>,
                results: std::vec::IntoIter<std::result::Result<Response, &'static str>>,
            }
            impl RequestIo for Script {
                type Error = &'static str;
                fn execute(
                    &mut self,
                    attempt: u32,
                    retried: bool,
                ) -> std::result::Result<Response, Self::Error> {
                    self.attempts.push((attempt, retried));
                    self.results.next().unwrap()
                }
                fn wait(&mut self, delay: u64) {
                    self.waits.push(delay);
                }
            }
            let script = |results: Vec<_>| Script {
                attempts: vec![],
                waits: vec![],
                results: results.into_iter(),
            };
            let mut io = script(vec![
                Ok(Response::Retry(250, true)),
                Ok(Response::Retry(1000, false)),
                Ok(Response::Saved),
            ]);
            assert!(matches!(
                checkpoint_request(&mut io, 75000, "budget"),
                Ok(Response::Saved)
            ));
            assert_eq!(io.waits, [250, 1000]);
            assert_eq!(io.attempts, [(0, false), (0, true), (1, true)]);
            for (ms, expected) in [(0, 0), (250, 0), (75000, 1)] {
                let mut io = script(vec![
                    Ok(Response::Retry(250, true)),
                    Ok(Response::Retry(250, true)),
                ]);
                assert!(matches!(
                    checkpoint_request(&mut io, ms, "budget"),
                    Err("budget")
                ));
                assert_eq!(io.waits.len(), expected);
            }
            let mut io = script(vec![Err("denied")]);
            assert!(matches!(
                checkpoint_request(&mut io, 75000, "budget"),
                Err("denied")
            ));
            assert!(io.waits.is_empty());
            assert!(!sdk_key(" x", "x"));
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

    // verus-boundary c289f4a30c92f04955456e1f45d82baca4c5013a57db0ad12b0aa57dc98e7b95 Stream a file into sha2 and format the external digest as lowercase hexadecimal.
    fn hash(file: &Path) -> io::Result<String> {
        let mut hasher = Sha256::new();
        io::copy(&mut fs::File::open(file)?, &mut hasher)?;
        Ok(format!("{:x}", hasher.finalize()))
    }

    // verus-boundary b2bf6c0c44d6e6f0e8e22afbe833397d9cb1f03793f37bae0d53e5ea535bfb5a Resolve the configured absolute action path, read regular file metadata and pass both file digests to pinned_sdk.
    fn sdk(save: bool) -> Result<PathBuf> {
        let root = PathBuf::from(
            env::var_os("LEAN_CACHE_ACTION_PATH").ok_or("missing LEAN_CACHE_ACTION_PATH")?,
        );
        if !root.is_absolute() {
            return Err("expected absolute cache action directory".into());
        }
        let dir = root.join(action_directory(save));
        let program = dir.join("index.js");
        let package = dir.join("package.json");
        let program_file = fs::symlink_metadata(&program)?.is_file();
        let package_file = fs::symlink_metadata(&package)?.is_file();
        let digest = |regular: bool, p: &Path| if regular { hash(p) } else { Ok(String::new()) };
        if !pinned_sdk(
            save,
            program_file,
            package_file,
            &digest(program_file, &program)?,
            &digest(package_file, &package)?,
        ) {
            return Err("cache action differs from the pinned distribution".into());
        }
        Ok(program)
    }

    // verus-boundary 9cd6a6098e7410578d41ea04e22a7db56feac025fd8f45c97d29892b57c06151 Read eight bytes from the host entropy source for SDK retry jitter and reservation suffixes.
    fn random() -> io::Result<u64> {
        let mut bytes = [0u8; 8];
        fs::File::open("/dev/urandom")?.read_exact(&mut bytes)?;
        Ok(u64::from_be_bytes(bytes))
    }

    // verus-boundary aaaacb9c2d91ebd3f2c9395f1aa17c0bcb53fc0b109a130aea56a275de83eb9c Report an external I/O diagnostic on stderr and convert it to the transport error type.
    fn io_error(error: impl std::fmt::Display) -> CacheError {
        eprintln!("compiler checkpoint: {error}");
        CacheError::Io
    }

    // @actions/core writes delimiter-delimited fields, including for plain strings.
    // verus-boundary 9a16122468e55274c8370e51d85102ff117c3a9f58cde91c4a9b4b3f16e99739 Decode the Actions command file into borrowed fields, passing delimiter and duplicate checks to valid_field.
    fn outputs(data: &str) -> Result<std::collections::BTreeMap<&str, &str>> {
        let mut values = std::collections::BTreeMap::new();
        let mut lines = data.lines();
        while let Some(line) = lines.next() {
            let (name, end) = line.split_once("<<").ok_or("invalid cache output field")?;
            let value = lines.next().ok_or("missing cache output value")?;
            if !valid_field(
                end,
                lines.next().unwrap_or(""),
                values.insert(name, value).is_some(),
            ) {
                return Err("invalid cache output delimiter or duplicate field".into());
            }
        }
        Ok(values)
    }

    // run.mjs:32–34. Match the status of the current request, never an
    // earlier response quoted in a throttle diagnostic.
    // verus-boundary f92cf8cf6a617b7bfdcd60c80d95d07c25b9a9dedfb37737674587e092a3c4b5 Decode the current status and explicit service-denial text from the SDK wire diagnostic for auth_denied.
    fn denied_response(text: &str) -> bool {
        let explicit = [
            "cache read denied:",
            "cache write denied:",
            "your cache is now read-only",
            "your cache is now read only",
        ]
        .iter()
        .any(|v| text.contains(v));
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
        let code = if starts(msg, "401 unauthorized") || status.is_some_and(|s| starts(s, "401")) {
            401
        } else if starts(msg, "403 forbidden") || status.is_some_and(|s| starts(s, "403")) {
            403
        } else {
            0
        };
        auth_denied(explicit, code)
    }

    // verus-boundary 8238fc35e0a679d6c71e0206d677df513a4dd22c2da7ad5dc07a0ab3f08ada9d Extract decimal reset seconds and status tokens from SDK text for retry_hint, retaining whether the reset actually parsed.
    fn retry_seconds(message: &str) -> (Option<u64>, bool) {
        let reset = message
            .match_indices("rate limit will reset in ")
            .find_map(|(i, phrase)| {
                let (seconds, unit) = message[i + phrase.len()..].split_once(' ')?;
                if unit.starts_with("second")
                    && !seconds.is_empty()
                    && seconds.bytes().all(|b| b.is_ascii_digit())
                {
                    // A reset larger than u64 also exceeds the original 75s budget.
                    return Some(seconds.parse().unwrap_or(u64::MAX));
                }
                None
            });
        let mut words = message.split(|c: char| !c.is_ascii_alphanumeric() && c != '_');
        let throttled = message.contains("rate limited")
            || message.contains("too many requests")
            || words.clone().any(|w| w == "429");
        let transient = message.contains("the server is busy")
            || words.any(|word| {
                matches!(
                    word,
                    "502" | "503" | "504" | "econnreset" | "etimedout" | "eai_again"
                )
            });
        (retry_hint(reset, throttled, transient), reset.is_some())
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
        // verus-boundary 4dd6b3dfdb55f0a0b0c95c1496db785157a316ad5f1992b9a3c419e4367ea4f0 Decode the SDK streams and command file, passing their observations and clock samples to record_denial, record and decide.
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
            let mut diagnostics = Diagnostics {
                empty: 0,
                rate: None,
                terminal: None,
                denied: false,
                reserved: false,
            };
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
                    diagnostics = record_denial(diagnostics, true);
                    continue;
                }
                // The v2 SDK masks a failed reservation as a possible race.
                // Do not create a second reservation after an explicit denial.
                if let Some(detail) = line.strip_prefix("::debug::Failed to reserve cache: ") {
                    diagnostics = record_denial(
                        diagnostics,
                        denied_response(
                            &detail
                                .strip_prefix("Error: ")
                                .unwrap_or(detail)
                                .to_ascii_lowercase(),
                        ),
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
                let text = msg.to_ascii_lowercase();
                let reservation = [
                    "already exists",
                    "another job may be creating",
                    "another job may be finalizing",
                    "already reserv",
                ]
                .iter()
                .any(|v| text.contains(v));
                let (wait, reset) = retry_seconds(&text);
                diagnostics = record(
                    diagnostics,
                    self.catalog.is_some() && msg == "Failed to restore: ",
                    denied_response(&text),
                    wait,
                    reset,
                    self.save && reservation,
                    text.contains("cache service url not found"),
                );
            }
            let Diagnostics {
                denied,
                empty,
                rate,
                terminal,
                reserved,
            } = diagnostics;
            // A denial takes precedence over malformed output or throttle messages.
            let values = if denied {
                Default::default()
            } else {
                outputs(output)?
            };
            let matched = values.get("cache-matched-key").copied();
            let hit = values.get("cache-hit").copied();
            let observed = Observation {
                save: self.save,
                preserve: self.preserve,
                lookup_prefix: self.lookup && self.prefix.is_some(),
                catalog: self.catalog.is_some(),
                success,
                retried,
                denied,
                empty,
                saved,
                finalized,
                key: self.key,
                primary: values.get("cache-primary-key").copied(),
                matched,
                hit,
                missing,
                rate: rate.is_some(),
                terminal: terminal.is_some(),
                no_service: terminal == Some(true),
                reserved,
            };
            let wait = match jitter_base(
                denied,
                empty,
                saved,
                finalized,
                matched.is_some(),
                rate,
                attempt,
            ) {
                Some(0) => Duration::from_millis(250 + random()? % 250),
                Some(secs) => Duration::from_secs(secs)
                    .saturating_add(Duration::from_millis(random()? % 2000)),
                None => Duration::ZERO,
            };
            match decide(
                &observed,
                wait < deadline.saturating_duration_since(Instant::now()),
            ) {
                Decision::Denied => Err("Actions Cache access denied".into()),
                Decision::Verify => Ok(Response::Unconfirmed),
                Decision::RetryEmpty => Ok(Response::Retry(wait.as_millis().try_into()?, true)),
                Decision::EmptyError => Err("empty Actions Cache restore diagnostic".into()),
                Decision::Saved => Ok(Response::Saved),
                Decision::InvalidSave => Err("inconsistent Actions Cache save receipt".into()),
                Decision::Match => Ok(Response::Match(
                    matched.ok_or("missing Actions Cache match")?.into(),
                )),
                Decision::InvalidRestore => Err("invalid Actions Cache restore receipt".into()),
                Decision::Retry => Ok(Response::Retry(wait.as_millis().try_into()?, false)),
                Decision::Exhausted => Err("Actions Cache retry budget exhausted".into()),
                Decision::NoService => Ok(Response::NoServiceUrl),
                Decision::Failure => Err("Actions Cache SDK reported a failure".into()),
                Decision::Reserved => Ok(Response::Reserved),
                Decision::Miss => Ok(Response::Miss),
                Decision::Invalid => {
                    Err(format!("invalid Actions Cache response (success={success})").into())
                }
            }
        }
    }

    struct Sdk {
        scratch: Scratch,
        deadline: Option<Instant>,
        timed_out: bool,
    }

    impl Sdk {
        // verus-boundary 5d975c092209529b352e53363eb5851d1b9c157717cd0b91e561c44812e87c22 Allocate a private absolute RUNNER_TEMP workspace owned by the transport scratch guard.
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

        // verus-boundary fae65eb4ba3609aef5da9a317456ca619176778f94107a1f27be0d6eecb20d0c Read the job environment, trim with the SDK string codec, check pinned dist files per prepare_request, then start the monotonic checkpoint_request budget.
        fn run(&mut self, request: Request<'_>) -> Result<Response> {
            let mode = env::var("ACTIONS_CACHE_MODE")
                .unwrap_or_default()
                .trim()
                .to_ascii_lowercase();
            let present = |key| env::var_os(key).is_some_and(|s| !s.is_empty());
            let (check_reader, seconds) = prepare_request(
                request.save,
                mode.as_str(),
                present("ACTIONS_CACHE_SERVICE_V2"),
                present("ACTIONS_RESULTS_URL"),
                present("ACTIONS_RUNTIME_TOKEN"),
                request.key,
                request.key.trim(),
                request.lookup,
                request.prefix.is_some(),
            )?;
            if check_reader {
                sdk(false)?;
            }
            let program = sdk(request.save)?;
            let budget = Instant::now() + Duration::from_secs(seconds);
            let mut io = Action {
                sdk: self,
                request,
                program,
                budget,
            };
            checkpoint_request(
                &mut io,
                seconds * 1000,
                "Actions Cache retry budget exhausted".into(),
            )
        }

        // verus-boundary f318c90f0608d5dc341081f2e7cb56ffd21abc95b7c7e29c2028b991a00cc590 Limit thread sleep to the remaining monotonic clock interval.
        fn pause(&self, delay: Duration) {
            std::thread::sleep(self.deadline.map_or(delay, |d| {
                delay.min(d.saturating_duration_since(Instant::now()))
            }));
        }
    }

    struct Action<'a, 'b> {
        sdk: &'a mut Sdk,
        request: Request<'b>,
        program: PathBuf,
        budget: Instant,
    }
    impl RequestIo for Action<'_, '_> {
        type Error = Box<dyn std::error::Error>;
        // verus-boundary fbfaeda88479219a03b245a6d7fb2c5f0682ca89a2d378c28b8a4efd41f9a112 Clear private output files, spawn and reap one Node action with isolated environment and GET deadline, and read its streams and command file.
        fn execute(&mut self, attempt: u32, retried: bool) -> Result<Response> {
            let request = &self.request;
            if request.catalog.is_some() {
                self.sdk
                    .remove(request.path)
                    .map_err(|_| "failed to clear catalog")?;
            }
            let dir = &self.sdk.scratch.0;
            let output = dir.join("output");
            for file in ["output", "state", "environment", "path", "summary"] {
                fs::write(dir.join(file), b"")?;
            }
            let mut cmd = Command::new("node");
            cmd.arg(&self.program)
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
            let (success, stdout, stderr) = if let Some(end) = self.sdk.deadline {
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
                    self.sdk.timed_out = true;
                    return Err("compiler cache GET timed out".into());
                };
                (out.status.success(), out.stdout, out.stderr)
            } else {
                let out = cmd.output()?;
                (out.status.success(), out.stdout, out.stderr)
            };
            request.response(
                success,
                &String::from_utf8_lossy(&stdout),
                &String::from_utf8_lossy(&stderr),
                &fs::read_to_string(&output)?,
                attempt,
                retried,
                self.budget,
            )
        }
        // verus-boundary 9a482de00ed2b5ed06454a5de074fe2ee202b6b4422b3320c6fc52e6a8f5aadc Report the requested milliseconds to stderr and pass them to the bounded OS sleep.
        fn wait(&mut self, delay: u64) {
            eprintln!("Retrying Actions Cache request in {delay}ms");
            self.sdk.pause(Duration::from_millis(delay));
        }
    }

    impl Cache for Sdk {
        // verus-boundary 8b05d8d6f0da3619d05c1a2602a3fb53b1c031c17bb2e95dae48e08979edfc3f Create parent directories beneath the private SDK workspace before copying the input.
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
        // verus-boundary a8ef2ded358f3d95638c261d4937704179366bcdd432255972909b3a7633c04e Acknowledge the transport cleanup hook while the Rust scratch guard owns recursive removal on drop.
        fn cleanup(&mut self, _: &str) -> Effect<()> {
            Ok(())
        } // Scratch owns the entire workspace.
        // verus-boundary 82a09db884e714673e2ec5d4bccb0e1cc6121604b7c94786d537306475cbba02 Resolve both operating-system paths against the same SDK workspace before comparing them.
        fn same_file(&self, a: &str, b: &str) -> bool {
            self.scratch.0.join(a) == self.scratch.0.join(b)
        }
        // verus-boundary e7fb65a73f038da45e3de4bdb86617447002bd30f3e6f5ce7f638af3eb565027 Remove a workspace file, accepting the OS not-found result for idempotent removal.
        fn remove(&mut self, path: &str) -> Effect<()> {
            match fs::remove_file(self.scratch.0.join(path)) {
                Ok(()) => Ok(()),
                Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
                Err(e) => Err(io_error(e)),
            }
        }
        // verus-boundary fa342efc9fd10b3b9a6f73e0ce8d35b4ebd7830672997b60260749e09f76d3ea Copy external input or restored bytes through the workspace path using the filesystem.
        fn copy(&mut self, from: &str, to: &str) -> Effect<()> {
            fs::copy(self.scratch.0.join(from), self.scratch.0.join(to))
                .map(|_| ())
                .map_err(io_error)
        }
        // verus-boundary cb9227db87b299c38208d286422ec549c2e749223d8fc47aec7108bcc94f12a3 Read the workspace digest through the streaming sha2 adapter and expose the formatted bytes to transport.
        fn digest(&self, file: &str) -> Effect<Vec<u8>> {
            hash(&self.scratch.0.join(file))
                .map(String::into_bytes)
                .map_err(io_error)
        }
        // verus-boundary 6c9329abaf5f17efa01dbedfcde4a47acc0e1ea477558364b637738f3033af49 Read the payload length from filesystem metadata for transport verification.
        fn size(&self, path: &str) -> Effect<u64> {
            fs::metadata(self.scratch.0.join(path))
                .map(|m| m.len())
                .map_err(io_error)
        }
        // verus-boundary d05d10d3d3a39d91eb880233f308377ace5bd1d7e350051b2bf56ceb7e1a1deb Translate milliseconds into a clock-bounded thread sleep.
        fn delay(&mut self, ms: u64) {
            self.pause(Duration::from_millis(ms))
        }
        // verus-boundary 94684b7e8b641826b3bc2365e69e2cebc110939c71eae5d3cbb22d72f409919a Format OS entropy as the fixed-width hexadecimal reservation suffix checked by transport.
        fn random_hex(&mut self) -> Effect<String> {
            random().map(|r| format!("{r:016x}")).map_err(io_error)
        }
        // verus-boundary ec471bf1b24995e0fb630d9149ee81a4211b0271142a3846446e93bcf9db72ea Bind the restore-only action inputs and transcribe the verified match, miss or service error into Cache results.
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
        // verus-boundary 1d8e64330a8a4d065053282d4df9dd5cc63aae154557c3defa1835a7677ecfac Invoke the pinned save action and forward its receipt without inventing a numeric SDK entry ID.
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

    // verus-boundary 53d8d2d339abbf60f88c25b374d1a2564a0bceb98b84350044796c6f60356981 Convert a nonempty OS path to the UTF-8 input required by the transport crate.
    fn filename(path: &Path) -> Result<&str> {
        path.to_str()
            .filter(|p| !p.is_empty())
            .ok_or_else(|| "invalid compiler checkpoint path".into())
    }

    // verus-boundary 779d2cb31e2101683dee05235055fca0b561ec6b50f8f96b4d9275dd073e9187 Read the optional Actions event file and pass its JSON default branch to the verified ref comparison.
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

    // verus-boundary 0c7511e511f91ac3ec35428fe4af447d26062e3992dfefdf0c3a89239c4e63bf Use the event and SDK lookup-only output with transport::compiler_lookup and serialize the verified address to JSON.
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

    // verus-boundary 82372c95c13d9a4f177beaf9e612bd8025602970987efa5266f30325604e44f6 Supply the current job, file and SDK workspace to the verified compiler_transfer write operation.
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
    // verus-boundary 863a95f6cee0bce42163c8931eede6776ac582a57782f3120c77dcfe316f2011 Supply a deadline and workspace to compiler_transfer and convert its result and OS timeout to the caller's wait outcome.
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

    // verus-boundary d9838516c3543e72f011606e366a2d2e909412d057a2f317ff48e937aee21fa6 Resolve the OS payload path, invoke transport::module_cache_entry and emit the optional JSON read trace.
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

    // verus-boundary eb13fa4135b559414cf523bddb108e3d06afdd09da5805d4a2833d75dca79416 Forward the OS path to the module-get file adapter without an observer deadline.
    pub(crate) fn module_get(key: &str, digest: &str, file: &Path) -> Result<()> {
        module_entry("module-get", key, digest, file, None)
    }

    // verus-boundary 911b89a81d3eaaa9edfcec46fbdbc192529a549042cc25214f73b7ef63b3b196 Pass the observer's monotonic deadline unchanged to the same module-get file adapter.
    pub(crate) fn module_get_until(
        key: &str,
        digest: &str,
        file: &Path,
        deadline: Instant,
    ) -> Result<()> {
        module_entry("module-get", key, digest, file, Some(deadline))
    }

    // verus-boundary 7ce6a06402dabf16170d9a8b6676226d3e2c3ef95b6b86332d89598c0f7d6d76 Forward the OS path to the module-put file adapter.
    pub(crate) fn module_put(key: &str, digest: &str, file: &Path) -> Result<()> {
        module_entry("module-put", key, digest, file, None)
    }

    // verus-boundary 03bdcffef5689ee6e966c3115958ea05d3eb91a952cb4f658c3663b4a3b95d08 Resolve the external file, read the job environment and connect the SDK workspace to transport::generation_index.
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
    // verus-boundary b74fee2d62607a9f45249f3de2c82d96454fd3400e060b60022baeabe4781695 Bind the admitted child file transfer to the compiler-assigned generation operation.
    pub(crate) fn assigned_receipts(digest: &str, file: &Path) -> Result<Effect<()>> {
        generation("compiler-assigned", digest, file)
    }

    // verus-boundary 04fea92ddc35eb1d32ad6b1a63c57af4119fac26fb0bbb3aa4d78d966b018d64 Decode the OS argument vector and forward the verified operation and transport exit status to the CLI.
    pub(crate) fn generation_command(args: &[OsString]) -> ExitCode {
        let [operation, digest, file] = args else {
            eprintln!("expected compiler-receipts-put or generation-get DIGEST FILE");
            return ExitCode::FAILURE;
        };
        let (Some(operation), Some(digest)) = (
            operation.to_str().filter(|v| generation_operation(v)),
            digest.to_str(),
        ) else {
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
