//! Cold verification checkpoint admission. The packaged Lake observer supplies
//! the historical layout, archive codec, and locked filesystem operations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
// verus-boundary 995c08ca4943bf2903e30ef7a6bb0786763dac94e90ef4a0abbd37410756de6c Embed the unchanged packaged checkpoint observer using include_str!.
fn observer() -> &'static str {
    include_str!("checkpoint.py")
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    protected && integration && scenario && writes && (push || dispatch)
)))]
pub fn authorize(
    protected: bool,
    integration: bool,
    scenario: bool,
    writes: bool,
    push: bool,
    dispatch: bool,
) -> bool {
    protected && integration && scenario && writes && (push || dispatch)
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    positive && owner && binding && nonempty && ((same_run && earlier) || (!same_run && dispatch))
)))]
pub fn predecessor(
    positive: bool,
    owner: bool,
    binding: bool,
    nonempty: bool,
    same_run: bool,
    earlier: bool,
    dispatch: bool,
) -> bool {
    positive && owner && binding && nonempty && ((same_run && earlier) || (!same_run && dispatch))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    authorized && index_matches && requested == verified && (restoring || requested > 0)
)))]
pub fn commit(
    authorized: bool,
    index_matches: bool,
    requested: usize,
    verified: usize,
    restoring: bool,
) -> bool {
    authorized && index_matches && requested == verified && (restoring || requested > 0)
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
use crate::publication_policy::{equal_bytes, lowercase_hex};

#[cfg(verus_keep_ghost)]
verus! {
spec fn ref_byte(c: u8) -> bool {
    48 <= c <= 57 || 65 <= c <= 90 || 97 <= c <= 122
        || c == 46 || c == 95 || c == 47 || c == 45
}

spec fn ref_pattern(b: Seq<u8>, prefix: Seq<u8>, suffix: Seq<u8>) -> bool {
    prefix.len() + suffix.len() < b.len()
        && b.take(prefix.len() as int) == prefix
        && b.skip(b.len() - suffix.len()) == suffix
        && forall|i:int| prefix.len() <= i < b.len() - suffix.len() ==> ref_byte(#[trigger] b[i])
}

spec fn positive(b: Seq<u8>) -> bool {
    b.len() > 0 && b[0] != 48 && forall|i:int| 0 <= i < b.len() ==> 48 <= #[trigger] b[i] <= 57
}

spec fn trimmed(b: Seq<u8>, start: int) -> bool {
    0 <= start <= b.len() && (start == b.len() || b[start] != 48)
        && forall|i:int| 0 <= i < start ==> #[trigger] b[i] == 48
}

spec fn first_nonzero(b: Seq<u8>) -> int {
    choose|start:int| #[trigger] trimmed(b, start)
}

proof fn unique_offset(b: Seq<u8>, i: int)
    requires trimmed(b, i),
    ensures first_nonzero(b) == i,
{
    assert(exists|start:int| #[trigger] trimmed(b, start));
    let j = first_nonzero(b);
    assert(trimmed(b, j));
    if i < j { assert(b[i] == 48); }
    if j < i { assert(b[j] == 48); }
}

spec fn precedes(a: Seq<u8>, b: Seq<u8>) -> bool {
    a.len() < b.len() || (a.len() == b.len() &&
        exists|i:int| 0 <= i < a.len() && (#[trigger] a[i]) < b[i]
            && forall|j:int| 0 <= j < i ==> (#[trigger] a[j]) == b[j])
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ref_pattern(value.spec_bytes(), prefix.spec_bytes(), suffix.spec_bytes()),
))]
fn branch_suffix(value: &str, prefix: &str, suffix: &str) -> bool {
    let bytes = value.as_bytes();
    let mut i = prefix.len();
    if i >= bytes.len() || bytes.len() - i <= suffix.len() {
        return false;
    }
    let end = bytes.len() - suffix.len();
    if !equal_bytes(&bytes[0..i], prefix.as_bytes())
        || !equal_bytes(&bytes[end..bytes.len()], suffix.as_bytes())
    {
        return false;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            bytes@ == value.spec_bytes(),
            prefix.len() < end, prefix.len() <= i <= end,
            end == bytes.len() - suffix.len(),
            bytes@.take(prefix.len() as int) == prefix.spec_bytes(),
            bytes@.skip(end as int) == suffix.spec_bytes(),
            forall|j:int| prefix.len() <= j < i ==> ref_byte(#[trigger] bytes@[j]),
        decreases end - i,
    ))]
    while i < end {
        let c = bytes[i];
        if !(b'0' <= c && c <= b'9' || b'A' <= c && c <= b'Z' || b'a' <= c && c <= b'z'
            || c == b'.' || c == b'_' || c == b'/' || c == b'-')
        {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!ref_pattern(bytes@, prefix.spec_bytes(), suffix.spec_bytes())); }
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (value.spec_bytes().len() == len && forall|i:int| 0 <= i < len ==>
        (48 <= #[trigger] value.spec_bytes()[i] <= 57 || 97 <= value.spec_bytes()[i] <= 102)),
))]
fn hex(value: &str, len: usize) -> bool {
    lowercase_hex(value.as_bytes(), len)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == positive(value.spec_bytes())))]
fn decimal(value: &str) -> bool {
    let bytes = value.as_bytes();
    if bytes.is_empty() || bytes[0] == b'0' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant bytes@ == value.spec_bytes(), i <= bytes.len(), bytes.len() > 0, bytes[0] != 48,
            forall|j:int| 0 <= j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if bytes[i] < b'0' || bytes[i] > b'9' {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!positive(bytes@)); }
            return false;
        }
        i += 1;
    }
    true
}

// Keep the original byte-length comparison. Neither identifier has a machine-word limit.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == precedes(a@, b@)))]
fn shorter_or_less(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return a.len() < b.len();
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= a.len() == b.len(),
            forall|j:int| 0 <= j < i ==> (#[trigger] a@[j]) == b@[j],
        decreases a.len() - i,
    ))]
    while i < a.len() {
        if a[i] != b[i] {
            #[cfg(verus_keep_ghost)]
            proof! {
                if a@[i as int] < b@[i as int] {
                    assert(precedes(a@, b@)) by {
                        assert(forall|j:int| 0 <= j < i ==> (#[trigger] a@[j]) == b@[j]);
                    }
                } else {
                    assert forall|k:int| 0 <= k < a.len() && (#[trigger] a@[k]) < b@[k]
                        implies !(forall|j:int| 0 <= j < k ==> (#[trigger] a@[j]) == b@[j]) by {
                        assert(k > i);
                    }
                }
            }
            return a[i] < b[i];
        }
        i += 1;
    }
    false
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == precedes(previous.spec_bytes(), current.spec_bytes().skip(first_nonzero(current.spec_bytes()))),
))]
fn earlier(previous: &str, current: &str) -> bool {
    let bytes = current.as_bytes();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant bytes@ == current.spec_bytes(), i <= bytes.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] bytes@[j] == 48,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() && bytes[i] == b'0' {
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { unique_offset(bytes@, i as int); }
    shorter_or_less(previous.as_bytes(), &bytes[i..bytes.len()])
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{authorize, branch_suffix, commit, decimal, earlier, hex, observer, predecessor};
    use crate::observer_io::{receive, send};
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsString;
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, ExitCode, Stdio};
    use std::{env, fs::OpenOptions};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn env(name: &str) -> String {
        env::var(name).unwrap_or_default()
    }

    fn manual() -> bool {
        let reference = env("STRATALINT_CACHE_SOURCE_REF");
        let source = env("STRATALINT_CACHE_SOURCE_COMMIT");
        env("GITHUB_EVENT_NAME") == "workflow_dispatch"
            && env("STRATALINT_CACHE_SOURCE_VALIDATED") == "true"
            && (reference == format!("refs/heads/{}", crate::publication_policy::BRANCH)
                || branch_suffix(&reference, "refs/heads/integration-", ""))
            && reference == env("GITHUB_REF")
            && hex(&source, 40)
            && source != "0".repeat(40)
            && source == env("STRATALINT_CACHE_CHECKED_OUT_SHA")
    }

    fn entries(record: &Value, restoring: bool) -> Result<BTreeMap<String, String>> {
        let mut selected: BTreeMap<String, String> =
            serde_json::from_value(record["entries"].clone())?;
        if selected.values().any(|value| !hex(value, 64)) {
            return Err("invalid checkpoint digest".into());
        }
        if restoring {
            selected.remove("report");
        }
        Ok(selected)
    }

    fn matches(record: &Value, binding: &Value, owner: &Value) -> bool {
        record["state"] == "resume" && &record["binding"] == binding && &record["owner"] == owner
    }

    fn sequence(
        reader: &mut impl BufRead,
        writer: &mut impl Write,
        restoring: bool,
    ) -> Result<usize> {
        let reference = env("GITHUB_REF");
        let scenario = env("STRATALINT_SHARD_VERIFICATION");
        let manual = manual();
        let dispatch = manual
            && env("GITHUB_WORKFLOW_REF")
                == format!(
                    "{}/.github/workflows/ci-publication-verify.yml@{}",
                    env("GITHUB_REPOSITORY"),
                    reference
                );
        let allowed = authorize(
            env("GITHUB_REF_PROTECTED") == "true",
            branch_suffix(&reference, "refs/heads/integration-ci-", "-tests"),
            matches!(scenario.as_str(), "release-none" | "release-partial"),
            env("STRATALINT_CACHE_WRITES") == "true",
            env("GITHUB_EVENT_NAME") == "push",
            dispatch,
        );
        if !allowed {
            return Err(
                "checkpoint artifacts require a protected cold Release verification run".into(),
            );
        }
        let request = receive(reader)?;
        let identity = &request["binding"];
        let owner = &request["owner"];
        let run = env("GITHUB_RUN_ID");
        let attempt = env("GITHUB_RUN_ATTEMPT");
        if identity["verification"] != json!({"scenario": scenario, "run": run})
            || owner["run"] != run
            || owner["attempt"] != attempt
            || owner["ref"] != reference
            || owner["commit"] != identity["source_commit"]
        {
            return Err("checkpoint source observation mismatch".into());
        }
        let prior = &request["previous"];
        if !prior.is_null() {
            let previous_run = request["previous_run"]
                .as_str()
                .ok_or("missing previous run")?;
            let previous_attempt = request["previous_attempt"]
                .as_str()
                .ok_or("missing previous attempt")?;
            let mut prior_binding = identity.clone();
            prior_binding["verification"]["run"] = json!(previous_run);
            let mut prior_owner = owner.clone();
            prior_owner["run"] = json!(previous_run);
            prior_owner["attempt"] = json!(previous_attempt);
            if !predecessor(
                decimal(previous_run) && decimal(previous_attempt),
                prior["owner"] == prior_owner,
                prior["state"] == "resume" && prior["binding"] == prior_binding,
                !entries(prior, false)?.is_empty(),
                previous_run == run,
                earlier(previous_attempt, &attempt),
                manual,
            ) {
                return Err("cold Release checkpoint has a different run or attempt".into());
            }
        } else if restoring || request["has_previous"] == true {
            return Err("cold Release checkpoint has a different run or attempt".into());
        }
        let selection = if restoring {
            entries(prior, true)?
        } else {
            BTreeMap::new()
        };
        send(writer, &json!({"command": "stage", "entries": selection}))?;
        let staged = receive(reader)?;
        let record = if restoring { prior } else { &staged["record"] };
        let expected = entries(record, restoring)?;
        let verified: BTreeMap<String, String> =
            serde_json::from_value(staged["verified"].clone())?;
        // Count only exact expected keys with authenticated compressed bytes.
        let count = expected
            .iter()
            .filter(|(key, digest)| verified.get(*key) == Some(*digest))
            .count();
        let matching = if restoring {
            expected == selection
        } else {
            matches(record, identity, owner)
        };
        if !commit(
            allowed,
            matching && verified.len() == expected.len(),
            expected.len(),
            count,
            restoring,
        ) {
            return Err(if restoring {
                "cold Release checkpoint artifact is missing verified shard material"
            } else {
                "cold Release checkpoint contains no verified shard material"
            }
            .into());
        }
        send(writer, &json!({"command": "commit"}))?;
        let done = receive(reader)?;
        if done["committed"] != true {
            return Err("checkpoint commit failed".into());
        }
        Ok(expected.values().collect::<BTreeSet<_>>().len())
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        let result = (|| -> Result<usize> {
            let restoring = args.first().is_some_and(|arg| arg == "checkpoint-restore");
            let binary = env::current_exe()?;
            let mut child = Command::new("python3")
                .args(["-I", "-B", "-c", observer()])
                .arg(binary)
                .args(args)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let mut reader = BufReader::new(child.stdout.take().unwrap());
            let mut writer = child.stdin.take().unwrap();
            let result = sequence(&mut reader, &mut writer, restoring);
            // Closing the command stream tells the observer to unwind its locks
            // and private extraction stage following any rejected observation.
            drop(writer);
            drop(reader);
            let status = child.wait()?;
            let count = result?;
            if !status.success() {
                return Err("checkpoint observer failed".into());
            }
            let output = format!("available={count}\n");
            if let Some(path) = env::var_os("GITHUB_OUTPUT").filter(|path| !path.is_empty()) {
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)?
                    .write_all(output.as_bytes())?;
            }
            print!("{output}");
            Ok(count)
        })();
        match result {
            Ok(_) => ExitCode::SUCCESS,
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
        fn reference_uses_one_nonempty_ascii_segment_between_fixed_parts() {
            for n in 0..=127u8 {
                let c = char::from(n);
                let expected = c.is_ascii_alphanumeric() || "._/-".contains(c);
                assert_eq!(branch_suffix(&format!("head-{c}"), "head-", ""), expected);
                assert_eq!(branch_suffix(&format!("head-{c}-tests"), "head-", "-tests"), expected);
            }
            assert!(branch_suffix("ci-a./Z-9_-tests", "ci-", "-tests"));
            for bad in ["ci-tests", "ci--tests", "ci-α-tests", "Ci-x-tests", "ci-x-test", "ci"] {
                assert!(!branch_suffix(bad, "ci-", "-tests"), "{bad}");
            }
            assert!(!branch_suffix("ci-", "ci-", ""));
        }

        #[test]
        fn digest_width_and_decimal_ids_keep_distinct_grammars() {
            for width in [40, 64] {
                let value = "01abcdef".repeat(width / 8);
                assert!(hex(&value, width));
                assert!(!hex(&value.to_uppercase(), width));
                assert!(!hex(&value, width + 1));
                assert!(!hex(&value, width - 1));
            }
            assert!(decimal(&"9".repeat(4096)));
            for bad in ["", "0", "01", "-1", "+1", "2a", "9 ", "３", "5\n"] {
                assert!(!decimal(bad), "{bad}");
            }
        }

        #[test]
        fn attempt_order_strips_only_current_leading_zeros_and_never_overflows() {
            let long = "9".repeat(4096);
            assert!(earlier(&long, &format!("0001{long}")));
            assert!(!earlier(&long, &format!("0{long}")));
            for previous in ["", "0", "1", "2", "9", "10", "02", "19", "20", "201", "β"] {
                for current in ["", "0", "0000", "0001", "0002", "10", "019", "20", "201", "α"] {
                    let trimmed = current.trim_start_matches('0');
                    let expected = (previous.len(), previous) < (trimmed.len(), trimmed);
                    assert_eq!(earlier(previous, current), expected, "{previous} vs {current}");
                }
            }
        }
    }
}
