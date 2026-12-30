//! Verify the binding between a preparation, its original workflow and its consumer.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (same_run && same_attempt && dispatched && same_workflow && same_sha && same_branch)))]
fn producer_matches(
    same_run: bool,
    same_attempt: bool,
    dispatched: bool,
    same_workflow: bool,
    same_sha: bool,
    same_branch: bool,
) -> bool {
    same_run && same_attempt && dispatched && same_workflow && same_sha && same_branch
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (same_id && same_name && live && same_run && same_sha)))]
fn artifact_matches(
    same_id: bool,
    same_name: bool,
    live: bool,
    same_run: bool,
    same_sha: bool,
) -> bool {
    same_id && same_name && live && same_run && same_sha
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 845a931fc752d7e80e0f6865ae75b2e777ea59cc6fd812f30e61fae8820e32e5 Embed the registered Python process source. Archive and transport behavior are outside this Rust proof.
fn transport() -> &'static str {
    include_str!("preparation_adopt.py")
}

pub mod runtime {
    #[cfg(not(verus_keep_ghost))]
    use super::transport;
    #[cfg(not(verus_keep_ghost))]
    use super::{artifact_matches, producer_matches};
    #[cfg(not(verus_keep_ghost))]
    use crate::pr_preparation::runtime::{check_source, same_id};
    #[cfg(not(verus_keep_ghost))]
    use crate::pr_preparation::{PrState, pr_state, source_attempt};
    use crate::publication_policy::{commit_id, lowercase_hex};
    #[cfg(not(verus_keep_ghost))]
    use serde_json::{Value, json};
    #[cfg(not(verus_keep_ghost))]
    use std::{
        env,
        error::Error,
        ffi::OsString,
        io::{BufRead, BufReader, Write},
        process::{Command, Stdio},
    };
    #[cfg(verus_keep_ghost)]
    use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
    #[cfg(not(verus_keep_ghost))]
    type Outcome<T> = Result<T, Box<dyn Error>>;
    const WORKFLOW: &str = ".github/workflows/lean-cache-publish.yml";

    type Check = Result<(), &'static str>;
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==if condition {Ok(())}else{Err(message)},))]
    fn require(condition: bool, message: &'static str) -> Check {
        if condition { Ok(()) } else { Err(message) }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    trait Frame:Sized{
        spec fn divided(s:&str,sep:char)->Option<(&str,&str)>;
        spec fn suffix<'a>(s:&'a str,prefix:&str)->Option<&'a str>;
        fn split(s:&str,sep:char)->(r:Option<(&str,&str)>) ensures r==Self::divided(s,sep);
        fn strip<'a>(s:&'a str,prefix:&str)->(r:Option<&'a str>) ensures r==Self::suffix(s,prefix);
        spec fn property(&self,key:Seq<char>)->Option<&str>;
        fn string<'a>(&'a self,key:&str)->(r:Option<&'a str>) ensures r==self.property(key@);
    }
    spec fn content<V:Frame>(value:&V,key:Seq<char>)->&str{
        match value.property(key){Some(s)=>s,None=>""}
    }
    }
    #[cfg(not(verus_keep_ghost))]
    trait Frame {
        fn split(s: &str, sep: char) -> Option<(&str, &str)>;
        fn strip<'a>(s: &'a str, prefix: &str) -> Option<&'a str>;
        fn string<'a>(&'a self, key: &str) -> Option<&'a str>;
    }
    #[cfg(not(verus_keep_ghost))]
    impl Frame for Value {
        // verus-boundary 95923c37e813ef53b2ba836711bb6b69862a607d782ca09a0bf111366d602426 Use the native string split at the first matching scalar, preserving both substrings.
        fn split(s: &str, sep: char) -> Option<(&str, &str)> {
            s.split_once(sep)
        }
        // verus-boundary 0dc2571382d8fa6034ffc2a9d3c2658d6478c8f346e1344c48ee1c193dbe023b Return the native suffix only when the entire given prefix matches.
        fn strip<'a>(s: &'a str, prefix: &str) -> Option<&'a str> {
            s.strip_prefix(prefix)
        }
        // verus-boundary 29ba0d44c2880831d7db839a08b1d5dbd83c65b0ba5bfbc0c917f6c5d9f071ba Use the native JSON string projection. Missing and non-string fields yield None.
        fn string<'a>(&'a self, key: &str) -> Option<&'a str> {
            self[key].as_str()
        }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(r=>ensures r==content(value,key@),))]
    fn text<'a, V: Frame>(value: &'a V, key: &str) -> &'a str {
        match value.string(key) {
            Some(s) => s,
            None => "",
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn positive(bytes:Seq<u8>)->bool{
        bytes.len()>0 && bytes[0]!=48 && forall|j:int|0<=j<bytes.len()==>48<=#[trigger]bytes[j]<=57
    }
    spec fn valid_part(bytes:Seq<u8>)->bool{
        bytes.len()>0 && forall|j:int|0<=j<bytes.len()==>
           (48<=#[trigger]bytes[j]<=57||97<=bytes[j]<=122||bytes[j]==95)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==positive(value.spec_bytes()),))]
    fn positive_id(value: &str) -> bool {
        let bytes = value.as_bytes();
        if bytes.is_empty() || bytes[0] == b'0' {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant bytes@==value.spec_bytes(),0<bytes.len(),bytes[0]!=48,i<=bytes.len(),
                forall|j:int|0<=j<i==>48<=#[trigger]bytes@[j]<=57,
            decreases bytes.len()-i,
        ))]
        while i < bytes.len() {
            if bytes[i] < b'0' || bytes[i] > b'9' {
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid_part(value.spec_bytes()),))]
    fn platform_part(value: &str) -> bool {
        let bytes = value.as_bytes();
        if bytes.is_empty() {
            return false;
        }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost,verus_spec(
            invariant bytes@==value.spec_bytes(),0<bytes.len(),i<=bytes.len(),
                forall|j:int|0<=j<i==>(48<=#[trigger]bytes@[j]<=57||97<=bytes@[j]<=122||bytes@[j]==95),
            decreases bytes.len()-i,
        ))]
        while i < bytes.len() {
            let b = bytes[i];
            if !(b'0' <= b && b <= b'9' || b'a' <= b && b <= b'z' || b == b'_') {
                return false;
            }
            i += 1;
        }
        true
    }

    #[cfg(verus_keep_ghost)]
    verus! {
    spec fn hex(bytes:Seq<u8>,size:int)->bool{
        bytes.len()==size && forall|j:int|0<=j<bytes.len()==>
           (48<=#[trigger]bytes[j]<=57||97<=bytes[j]<=102)
    }
    spec fn native<V:Frame>(value:&V)->bool{
        &&& V::divided(content(value,"partition"@),'/') matches Some((rev,part))
            && V::divided(part,'-') matches Some((os,arch))
            && hex(rev.spec_bytes(),40)
            && valid_part(os.spec_bytes()) && valid_part(arch.spec_bytes())
        &&& V::suffix(content(value,"elan_key"@),"elan-pinned-") matches Some(key)
            && V::divided(key,'-') matches Some((o,rest))
            && V::divided(rest,'-') matches Some((a,hash))
            && valid_part(o.spec_bytes()) && valid_part(a.spec_bytes()) && hex(hash.spec_bytes(),64)
    }
    }
    #[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==native(value),))]
    fn native_identity<V: Frame>(value: &V) -> bool {
        let Some((rev, part)) = V::split(text(value, "partition"), '/') else {
            return false;
        };
        let Some((os, arch)) = V::split(part, '-') else {
            return false;
        };
        let Some(key) = V::strip(text(value, "elan_key"), "elan-pinned-") else {
            return false;
        };
        let Some((o, rest)) = V::split(key, '-') else {
            return false;
        };
        let Some((a, hash)) = V::split(rest, '-') else {
            return false;
        };
        // The digest alphabet excludes any further delimiter.
        platform_part(o)
            && platform_part(a)
            && lowercase_hex(hash.as_bytes(), 64)
            && commit_id(rev.as_bytes())
            && platform_part(os)
            && platform_part(arch)
    }

    #[cfg(not(verus_keep_ghost))]
    fn identity(value: &Value, context: &Value) -> Outcome<()> {
        let keys = ["source", "runtime", "partition", "elan_key"];
        require(
            value
                .as_object()
                .is_some_and(|v| v.len() == 4 && keys.iter().all(|k| v.contains_key(*k))),
            "invalid preparation identity fields",
        )?;
        let source = &value["source"];
        check_source(source)?;
        require(
            ["repository", "pr", "head", "target_ref"]
                .iter()
                .all(|k| source[*k] == context[*k]),
            "preparation PR/head/target mismatch",
        )?;
        require(
            native_identity(value),
            "invalid preparation native identity",
        )?;
        let rt = &value["runtime"];
        let keys = [
            "ref",
            "sha",
            "workflow_ref",
            "workflow_sha",
            "run",
            "attempt",
        ];
        let workflow = format!(
            "{}/{}@{}",
            text(source, "repository"),
            WORKFLOW,
            text(source, "target_ref")
        );
        require(
            rt.as_object()
                .is_some_and(|v| v.len() == 6 && keys.iter().all(|k| v.contains_key(*k)))
                && rt["ref"] == source["target_ref"]
                && rt["sha"] == rt["workflow_sha"]
                && commit_id(text(rt, "sha").as_bytes())
                && positive_id(text(rt, "run"))
                && positive_id(text(rt, "attempt"))
                && rt["workflow_ref"] == workflow,
            "invalid producer runtime identity",
        )?;
        Ok(())
    }

    #[cfg(not(verus_keep_ghost))]
    fn admit(facts: &Value) -> Outcome<&'static str> {
        let source = &facts["source"];
        let rt = &facts["runtime"];
        let branch = text(source, "target_ref")
            .strip_prefix("refs/heads/")
            .unwrap_or("");
        match text(facts, "operation") {
            "identity" => identity(&facts["value"], &facts["context"])?,
            "producer" => {
                let run = &facts["producer"];
                require(
                    producer_matches(
                        same_id(&run["id"], text(rt, "run")),
                        same_id(&run["run_attempt"], text(rt, "attempt")),
                        run["event"] == "workflow_dispatch",
                        run["path"] == WORKFLOW,
                        run["head_sha"] == rt["sha"],
                        run["head_branch"] == branch,
                    ),
                    "preparation producer attempt identity differs",
                )?;
            }
            "artifact" => {
                let detail = &facts["detail"];
                let namespace = if facts["sharded"] == true {
                    "lean-pr-preparation-shards-v1"
                } else {
                    "lean-pr-preparation"
                };
                let name = format!(
                    "{namespace}-{}-{}",
                    text(source, "pr"),
                    text(source, "head")
                );
                require(
                    artifact_matches(
                        detail["id"].is_u64() && detail["id"] == facts["artifact"]["id"],
                        detail["name"] == name,
                        detail["expired"] == false,
                        same_id(&detail["workflow_run"]["id"], text(rt, "run")),
                        detail["workflow_run"]["head_sha"] == rt["sha"],
                    ),
                    "artifact is expired or does not bind the producer run",
                )?;
                if facts["producer"]["status"] != "completed"
                    || facts["producer"]["conclusion"] != "success"
                {
                    return Ok("not-ready");
                }
            }
            "pr" => {
                let pr = &facts["pr"];
                require(
                    source["repository"] == env::var("GITHUB_REPOSITORY")?,
                    "foreign source repository",
                )?;
                require(
                    pr["number"].is_u64() && same_id(&pr["number"], text(source, "pr")),
                    "source PR identity differs",
                )?;
                let state = pr_state(
                    pr["state"] == "open",
                    pr["merged"] == true,
                    facts["merged"] == true,
                    true,
                    pr["head"]["sha"] == source["head"],
                    pr["base"]["ref"] == branch,
                    pr["base"]["repo"]["full_name"] == source["repository"],
                );
                require(
                    matches!(state, PrState::Eligible),
                    "PR head or target changed, or PR is no longer open",
                )?;
            }
            "source-attempt" => {
                let src = &facts["attempt"];
                require(
                    source_attempt(
                        same_id(&src["id"], text(source, "source_run")),
                        same_id(&src["run_attempt"], text(source, "source_attempt")),
                        src["event"] == "pull_request",
                        src["head_sha"] == source["head"],
                        src["path"] == WORKFLOW,
                    ),
                    "source run does not bind the PR head and workflow",
                )?;
            }
            _ => return Err("unknown preparation observation".into()),
        }
        Ok("accepted")
    }

    #[cfg(not(verus_keep_ghost))]
    pub fn run(args: &[OsString]) -> Outcome<bool> {
        let mut child = Command::new("python3")
            .args(["-I", "-B", "-c", transport()])
            .arg(env::current_exe()?)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut input = child.stdin.take().unwrap();
        let output = child.stdout.take().unwrap();
        let exchange = (|| -> Outcome<()> {
            for line in BufReader::new(output).lines() {
                let frame: Value = serde_json::from_str(&line?)?;
                if let Some(log) = frame["log"].as_str() {
                    print!("{log}");
                    std::io::stdout().flush()?;
                    continue;
                }
                let facts = frame
                    .get("observation")
                    .ok_or("invalid preparation observation")?;
                let reply = match admit(facts) {
                    Ok(status) => json!({"status":status}),
                    Err(error) => json!({"error":error.to_string()}),
                };
                crate::observer_io::send(&mut input, &reply)?;
            }
            Ok(())
        })();
        drop(input);
        let completed = child.wait()?;
        exchange?;
        Ok(completed.success())
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn positive_identifiers_are_unbounded_ascii_decimals_without_a_leading_zero() {
            for good in ["1", "10", "900", "18446744073709551616"] {
                assert!(positive_id(good));
            }
            for bad in [
                "", "0", "00", "09", " 1", "+1", "1\n", "1２", "1.0", "1:", "/1",
            ] {
                assert!(!positive_id(bad));
            }
        }
        #[test]
        fn platform_fields_allow_lowercase_digits_and_underscores_only() {
            for good in ["0", "_", "z", "aarch64", "x86_64", "1_2_3"] {
                assert!(platform_part(good));
            }
            for bad in ["", "x86-64", "a/b", "A", "arm64 ", "é", "z.", "a\n"] {
                assert!(!platform_part(bad));
            }
        }
        #[test]
        fn text_keeps_strings_verbatim_and_uses_empty_only_for_absent_or_non_text_fields() {
            let fact = json!({"a":" 01 ","b":1,"c":true,"d":["d"],"e":null,"f":{}});
            assert_eq!(text(&fact, "a"), " 01 ");
            for key in ["b", "c", "d", "e", "f", "g"] {
                assert_eq!(text(&fact, key), "");
            }
            assert_eq!(text(&Value::Null, "x"), "");
        }
        #[test]
        fn required_observations_preserve_the_supplied_diagnostic() {
            assert_eq!(require(true, "not returned"), Ok(()));
            assert_eq!(require(false, "original cause\n"), Err("original cause\n"));
        }
        fn platform() -> Value {
            json!({"partition":format!("{}/linux-x86_64","0".repeat(40)),
                "elan_key":format!("elan-pinned-macos-arm64-{}","ab".repeat(32))})
        }
        #[test]
        fn native_identity_checks_both_shapes_without_requiring_identical_platforms() {
            let mut v = platform();
            assert!(native_identity(&v));
            for part in [
                "",
                "linux",
                "-arm64",
                "macOS-arm64",
                "a-b-c",
                "os-",
                "os-arch/other",
            ] {
                v["partition"] = json!(format!("{}/{part}", "a".repeat(40)));
                assert!(!native_identity(&v));
            }
            for rev in ["a".repeat(39), "a".repeat(41), "A".repeat(40)] {
                v["partition"] = json!(format!("{rev}/x-y"));
                assert!(!native_identity(&v));
            }
        }
        #[test]
        fn elan_key_needs_the_exact_prefix_two_components_and_one_lowercase_digest() {
            let mut v = platform();
            for prefix in [
                "elan-Pinned-a-b-",
                "elan-pinned-a-",
                "elan-pinned--b-",
                "elan-pinned-a--",
                "elan-pinned-a-b-c-",
                "elan-pinned-a-B-",
            ] {
                v["elan_key"] = json!(format!("{prefix}{}", "0".repeat(64)));
                assert!(!native_identity(&v));
            }
            for bad in [
                "a".repeat(63),
                "a".repeat(65),
                "0".repeat(63) + "-",
                "A".repeat(64),
                "a".repeat(64) + "-",
            ] {
                v["elan_key"] = json!(format!("elan-pinned-a-b-{bad}"));
                assert!(!native_identity(&v));
            }
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::{artifact_matches, producer_matches};

    #[test]
    fn an_artifact_and_its_producer_must_match_each_observation() {
        for index in 0..=6 {
            let [run, attempt, event, workflow, sha, branch] = std::array::from_fn(|i| i != index);
            assert_eq!(
                producer_matches(run, attempt, event, workflow, sha, branch),
                index == 6
            );
        }
        for index in 0..=5 {
            let [id, name, live, run, sha] = std::array::from_fn(|i| i != index);
            assert_eq!(artifact_matches(id, name, live, run, sha), index == 5);
        }
    }
}
