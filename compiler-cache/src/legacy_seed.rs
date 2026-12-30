//! Identify a complete legacy Actions seed before consulting its publisher and cache inventory.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
// verus-boundary aa5b82d1a2ef36504372040d437dd44605732535187588ae4a2904f7ea4cfd8b Embed the original index observer and its call with include_str! and concat!.
fn wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\nwrite_seed_wire(sys.argv[1])\n"
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 13ac4f5c7bd7a321bc83b04bf782e9314139793f3135ac3bed7676a93ad14314 Embed the original checkout observer and its call with include_str! and concat!.
fn identity_wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\njson.dump(observe_checkout(*sys.argv[1:]), sys.stdout, separators=(',', ':'))\n"
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary a8e6df907944fa76e5a1997eb7c05a4c870b7b91215b4b22179071ef95f74750 Embed the original restore planner and its call with include_str! and concat!.
fn plan_wire_reader() -> &'static str {
    concat!(
        include_str!("python_json_wire.py"),
        "\njson.dump(observe_plan(*sys.argv[1:4], sys.argv[4:]), sys.stdout, separators=(',', ':'))\n"
    )
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 1b1dee1e244ed250a638460c7762009369109bb9057837e5fbfe74fa56e845af Embed the original installer and planner with include_str! and concat!.
fn install_reader() -> &'static str {
    concat!(
        include_str!("actions_install.py"),
        "\n",
        include_str!("python_json_wire.py"),
        "\nprint(json.dumps(observe_plan(*sys.argv[1:4], sys.argv[4:], install), separators=(',', ':')))\n"
    )
}

/// The complete runtime domain binds the platform, toolchain and schema.
/// The historical address includes every observed field except the added runtime.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (runtime || common), result.1 == !runtime,
))]
pub fn address_membership(runtime: bool, common: bool) -> (bool, bool) {
    (runtime || common, !runtime)
}

/// Complete recovery skips reports. An explicit scope includes only the extras
/// and groups intersecting the Lake import closure. An empty scope selects nothing.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures selected ==
    ((!scoped && !report) || (scoped && nonempty && (extras || intersects))),
))]
pub fn restore_entry(
    scoped: bool,
    nonempty: bool,
    report: bool,
    extras: bool,
    intersects: bool,
) -> bool {
    (!scoped && !report) || (scoped && nonempty && (extras || intersects))
}

/// A requested all-or-nothing restore may commit only when every selected payload verified.
/// The complete output describes a nonempty, unscoped, fully recovered snapshot.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (requested && (!required || !missing)),
    result.1 == (requested && complete && !scoped && !missing),
))]
pub fn installation(
    requested: bool,
    required: bool,
    missing: bool,
    complete: bool,
    scoped: bool,
) -> (bool, bool) {
    (
        requested && (!required || !missing),
        requested && complete && !scoped && !missing,
    )
}

/// A seed index may name its immutable snapshot only after all required inventories agree.
#[cfg_attr(verus_keep_ghost, verus_spec(admitted => ensures admitted == (
    complete && owner && entries && fingerprints && sources && coverage
)))]
pub fn complete_seed(
    complete: bool,
    owner: bool,
    entries: bool,
    fingerprints: bool,
    sources: bool,
    coverage: bool,
) -> bool {
    complete && owner && entries && fingerprints && sources && coverage
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (digest_matches && 1 <= shards && shards <= 8),
))]
pub fn seed_group(digest_matches: bool, shards: usize) -> bool {
    digest_matches && shards >= 1 && shards <= 8
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (1 <= modules && modules <= 4),
))]
pub fn seed_shard(modules: usize) -> bool {
    modules >= 1 && modules <= 4
}

#[cfg(test)]
#[test]
fn scoped_and_unscoped_restore_membership() {
    for (scoped, nonempty, extras, report, intersects, expected) in [
        (false, false, false, false, false, true),
        (false, false, false, true, false, false),
        (false, false, true, false, false, true),
        (true, false, true, false, false, false),
        (true, true, true, false, false, true),
        (true, true, false, false, true, true),
        (true, true, false, false, false, false),
        (true, true, false, true, false, false),
    ] {
        assert_eq!(
            restore_entry(scoped, nonempty, report, extras, intersects),
            expected
        );
    }
}

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
// verus-boundary 0adf69785a356069456d11b23d60130f784b8a9930ab3d2eaa904b91b55bebd9 Embed the original command suite as test data via include_str!.
fn seed_fixtures() -> &'static str {
    include_str!("../tests/legacy_seed.py")
}

#[cfg(test)]
#[test]
fn command_layout_sizes_match_seed_policy() {
    let cases: Vec<(Vec<Vec<String>>, bool)> =
        crate::fixture_json(seed_fixtures(), "SEED_LAYOUT_CASES = ");
    for (layout, expected) in cases {
        assert_eq!(
            seed_group(true, layout.len()) && layout.iter().all(|shard| seed_shard(shard.len())),
            expected
        );
    }
}

#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize, Serialize))]
#[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
struct Owner {
    commit: String,
    #[cfg_attr(not(verus_keep_ghost), serde(rename = "ref"))]
    reference: String,
    run: String,
    attempt: String,
}
const DEV: &str = "refs/heads/dev";
const INTEGRATION: &str = "refs/heads/integration-";
#[cfg(verus_keep_ghost)]
verus! {
spec fn positive(b:Seq<u8>)->bool{b.len()>0 && b[0]!=48 && forall|i:int|0<=i<b.len()==>48<=#[trigger]b[i]<=57}
spec fn allowed(c:u8)->bool{
    48<=c<=57 || 65<=c<=90 || 97<=c<=122 || c==46 || c==95 || c==47 || c==45
}
spec fn reference_view(t:Seq<char>)->bool{
    let b=vstd::utf8::encode_utf8(t);
    let p=INTEGRATION.spec_bytes();
    t==DEV@ || (p.is_prefix_of(b) && p.len()<b.len() &&
        forall |i:int|p.len()<=i<b.len()==>allowed(#[trigger] b[i]))
}
spec fn lower_hex(b:Seq<u8>,n:int)->bool{
    b.len()==n && forall|i:int|0<=i<b.len()==>(48<=#[trigger] b[i]<=57 || 97<=b[i]<=102)
}
spec fn owned(o:&Owner)->bool{
    lower_hex(vstd::utf8::encode_utf8(o.commit@),40) && reference_view(o.reference@)
    && positive(vstd::utf8::encode_utf8(o.run@)) && positive(vstd::utf8::encode_utf8(o.attempt@))
}
spec fn segment(b:Seq<u8>,start:int,end:int)->bool{
    start<end && !(end==start+1 && b[start]==46) && !(end==start+2 && b[start]==46 && b[start+1]==46)
}
// Read one byte at a time. A slash ends the current component, including
// an empty one. At end of input the final component is checked the same way.
spec fn components(b:Seq<u8>,start:int,i:int)->bool decreases b.len()-i{
    if i>=b.len(){segment(b,start,i)}
    else if b[i]==47{segment(b,start,i) && components(b,i+1,i+1)}
    else{components(b,start,i+1)}
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==positive(value.spec_bytes())))]
fn decimal(value: &str) -> bool {
    let b = value.as_bytes();
    if b.is_empty() || b[0] == b'0' {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant b@==value.spec_bytes(),i<=b.len(),forall|j:int|0<=j<i==>48<=#[trigger]b@[j]<=57,
        decreases b.len()-i,
    ))]
    while i < b.len() {
        if b[i] < b'0' || b[i] > b'9' {
            #[cfg(verus_keep_ghost)]
            proof! {assert(!positive(b@));}
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==lower_hex(b@,n as int)))]
fn hexadecimal(b: &[u8], n: usize) -> bool {
    if b.len() != n {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=b.len(),forall |j:int|0<=j<i==>(48<=#[trigger] b@[j]<=57 || 97<=b@[j]<=102),
        decreases b.len()-i,
    ))]
    while i < b.len() {
        let c = b[i];
        if !((c >= b'0' && c <= b'9') || (c >= b'a' && c <= b'f')) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==allowed(c)))]
fn suffix_byte(c: u8) -> bool {
    c >= b'0' && c <= b'9'
        || c >= b'A' && c <= b'Z'
        || c >= b'a' && c <= b'z'
        || c == b'.'
        || c == b'_'
        || c == b'/'
        || c == b'-'
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==reference_view(s@)))]
fn valid_reference(s: &str) -> bool {
    if s == DEV {
        return true;
    }
    let p = INTEGRATION.as_bytes();
    let b = s.as_bytes();
    if b.len() <= p.len() || !b.starts_with(p) {
        return false;
    }
    let mut i = p.len();
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant s@!=DEV@,b@==s.spec_bytes(),p@==INTEGRATION.spec_bytes(),p.len()<=i<=b.len(),forall|j:int|p.len()<=j<i==>allowed(#[trigger] b@[j]),
        decreases b.len()-i,
    ))]
    while i < b.len() {
        if !suffix_byte(b[i]) {
            return false;
        }
        i += 1;
    }
    true
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==owned(owner)))]
fn valid_owner(owner: &Owner) -> bool {
    let reference = valid_reference(owner.reference.as_str());
    hexadecimal(owner.commit.as_str().as_bytes(), 40)
        && reference
        && decimal(owner.run.as_str())
        && decimal(owner.attempt.as_str())
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>requires start<=end<=b.len(),ensures ok==segment(b@,start as int,end as int)))]
fn valid_segment(b: &[u8], start: usize, end: usize) -> bool {
    start < end
        && !(end - start == 1 && b[start] == b'.')
        && !(end - start == 2 && b[start] == b'.' && b[start + 1] == b'.')
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==components(path.spec_bytes(),0,0)))]
fn valid_path(path: &str) -> bool {
    let b = path.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant b@==path.spec_bytes(),start<=i<=b.len(),components(b@,start as int,i as int)==components(b@,0,0),
        decreases b.len()-i,
    ))]
    while i < b.len() {
        if b[i] == b'/' {
            if !valid_segment(b, start, i) {
                #[cfg(verus_keep_ghost)]
                proof! {assert(!components(path.spec_bytes(),0,0));}
                return false;
            }
            start = i + 1;
        }
        i += 1;
    }
    valid_segment(b, start, i)
}

#[cfg(not(verus_keep_ghost))]
pub(super) mod runtime {
    use super::{
        Owner, address_membership, complete_seed, identity_wire_reader, installation,
        plan_wire_reader, restore_entry, seed_group, seed_shard, valid_owner, valid_path,
        wire_reader,
    };
    use crate::digest;
    use crate::observer_io::{receive, send};
    use serde::{Deserialize, Serialize};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::io::{BufRead, BufReader, Write};
    use std::path::Path;
    use std::process::{Command, ExitCode, Stdio};

    type Fields<T> = BTreeMap<String, T>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Index {
        state: String,
        binding: Binding,
        owner: Owner,
        layout: Fields<(String, Vec<Vec<String>>)>,
        entries: Fields<String>,
        fingerprints: Fields<String>,
        sources: Fields<String>,
        required: Fields<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct Binding {
        canonical: String,
        fields: Option<Fields<String>>,
        has_runtime: bool,
    }

    // verus-boundary 27bc38631c4a12002f65f898f93e123a4fab7278fd2a9bfb074cc5de70cc45db Compute SHA-256 of the supplied canonical UTF-8 bytes with sha2 and lowercase hex formatting.
    fn sha(text: &str) -> String {
        format!("{:x}", Sha256::digest(text.as_bytes()))
    }

    #[derive(Serialize)]
    struct Addresses {
        prefix: String,
        snapshot_prefix: String,
        legacy_prefix: Option<String>,
    }

    impl Binding {
        fn addresses(&self) -> Result<Addresses, Box<dyn Error>> {
            if !self.has_runtime {
                let prefix = format!("lean-shard-index-v1-{}-", sha(&self.canonical));
                return Ok(Addresses {
                    snapshot_prefix: format!("{prefix}snapshot-"),
                    prefix,
                    legacy_prefix: None,
                });
            }
            let fields = self
                .fields
                .as_ref()
                .ok_or("runtime binding must be an object")?;
            let mut domain = Vec::new();
            let mut legacy = Vec::new();
            for (key, wire) in fields {
                let (in_domain, in_legacy) = address_membership(
                    key == "runtime",
                    matches!(key.as_str(), "arch" | "mathlib" | "os" | "schema"),
                );
                if in_domain {
                    domain.push(wire.as_str());
                }
                if in_legacy {
                    legacy.push(wire.as_str());
                }
            }
            if domain.len() != 5 {
                return Err("missing runtime binding field".into());
            }
            let hash_fields = |values: &[&str]| sha(&format!("{{{}}}", values.join(",")));
            let prefix = format!("lean-shard-index-v2-{}-", hash_fields(&domain));
            let historical = hash_fields(&legacy);
            Ok(Addresses {
                snapshot_prefix: format!("{prefix}snapshot-{historical}-"),
                legacy_prefix: Some(format!("lean-shard-index-v1-{historical}-")),
                prefix,
            })
        }
    }

    pub(crate) fn checkout_identity(root: &Path, state: &Path) -> Result<String, Box<dyn Error>> {
        #[derive(Deserialize)]
        struct Observation {
            binding: Binding,
            owner: Owner,
        }
        #[derive(Serialize)]
        struct Identity {
            #[serde(flatten)]
            address: Addresses,
            owner: Owner,
        }
        let output = Command::new("python3")
            .args(["-I", "-B", "-c", identity_wire_reader()])
            .arg(std::env::current_exe()?)
            .arg(root)
            .arg(state)
            .output()?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned().into());
        }
        let observed: Observation = serde_json::from_slice(&output.stdout)?;
        Ok(serde_json::to_string(&Identity {
            address: observed.binding.addresses()?,
            owner: observed.owner,
        })?)
    }

    #[derive(Deserialize)]
    struct PlanInputs {
        entries: Fields<String>,
        layout: Fields<Vec<Vec<String>>>,
        scope: Option<BTreeSet<String>>,
    }
    impl PlanInputs {
        fn select(self) -> Fields<String> {
            let observed = self;
            observed
                .entries
                .into_iter()
                .filter(|(key, _)| {
                    let intersects = observed.scope.as_ref().is_some_and(|scope| {
                        observed
                            .layout
                            .get(key)
                            .into_iter()
                            .flatten()
                            .flatten()
                            .any(|module| scope.contains(module))
                    });
                    restore_entry(
                        observed.scope.is_some(),
                        observed
                            .scope
                            .as_ref()
                            .is_some_and(|scope| !scope.is_empty()),
                        key == "report",
                        key == "extras",
                        intersects,
                    )
                })
                .collect()
        }
    }

    pub(crate) fn checkout_plan(
        root: &Path,
        state: &Path,
        args: &[std::path::PathBuf],
    ) -> Result<std::process::ExitCode, Box<dyn Error>> {
        let output = Command::new("python3")
            .args(["-I", "-B", "-c", plan_wire_reader()])
            .arg(std::env::current_exe()?)
            .arg(root)
            .arg(state)
            .args(args)
            .output()?;
        if !output.status.success() {
            eprint!("{}", String::from_utf8_lossy(&output.stderr));
            return Ok(std::process::ExitCode::from(
                if output.status.code() == Some(2) {
                    2
                } else {
                    1
                },
            ));
        }
        let observed: PlanInputs = serde_json::from_slice(&output.stdout)?;
        let selected = observed.select();
        println!("{}", serde_json::to_string(&selected)?);
        Ok(std::process::ExitCode::SUCCESS)
    }

    fn authorize_install(
        reader: &mut impl BufRead,
        writer: &mut impl Write,
        complete: bool,
    ) -> Result<(Value, Value), Box<dyn Error>> {
        let request = receive(reader)?;
        let observed: PlanInputs = serde_json::from_value(request["plan"].clone())?;
        let scoped = observed.scope.is_some();
        let selected = observed.select();
        let required = request["require_complete"]
            .as_bool()
            .ok_or("missing installation mode")?;
        send(writer, &json!({"entries": selected}))?;
        let staged = receive(reader)?;
        let verified: Fields<Option<String>> = serde_json::from_value(staged["verified"].clone())?;
        if !verified.keys().eq(selected.keys()) {
            return Err("physical shard observations differ from the restore plan".into());
        }
        let mut available = BTreeSet::new();
        let mut missing = BTreeSet::new();
        for (key, digest) in &selected {
            if verified[key].as_ref() == Some(digest) {
                available.insert(digest);
            } else {
                missing.insert(digest);
            }
        }
        let (commit, complete) = installation(
            !selected.is_empty(),
            required,
            !missing.is_empty(),
            complete,
            scoped,
        );
        let count = if commit { available.len() } else { 0 };
        let result = json!({"available":count, "missing":missing, "requested":selected.len(), "complete":complete});
        send(writer, &json!({"install":commit, "result":result}))?;
        let timing = receive(reader)?;
        let receipt = json!({"layer":"shards", "status":"restore", "complete":complete,
                             "restored":count, "missing":missing.len(), "requested":selected.len(),
                             "extract_seconds":timing["extract_seconds"], "install_seconds":timing["install_seconds"]});
        Ok((result, receipt))
    }

    pub(crate) fn checkout_install(
        root: &Path,
        state: &Path,
        args: &[std::path::PathBuf],
    ) -> Result<ExitCode, Box<dyn Error>> {
        let mut child = Command::new("python3")
            .args(["-I", "-B", "-c", super::install_reader()])
            .arg(std::env::current_exe()?)
            .arg(root)
            .arg(state)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let result = {
            let mut reader = BufReader::new(
                child
                    .stdout
                    .take()
                    .ok_or("missing shard observation stream")?,
            );
            let mut writer = child.stdin.take().ok_or("missing shard command stream")?;
            authorize_install(&mut reader, &mut writer, state == Path::new("complete"))
        };
        let status = child.wait()?;
        if status.code() == Some(2) {
            return Ok(ExitCode::from(2));
        }
        let (result, receipt) = result?;
        if !status.success() {
            return Err("Actions shard installation did not finish".into());
        }
        if result["requested"] != 0 {
            println!("LEAN_ACTIONS_CACHE {receipt}");
        }
        println!("{result}");
        Ok(ExitCode::SUCCESS)
    }

    impl Index {
        fn module_inventory(&self) -> Option<BTreeSet<&str>> {
            let mut modules = BTreeSet::new();
            for (name, (canonical, group)) in &self.layout {
                if !seed_group(name == &sha(canonical), group.len()) {
                    return None;
                }
                for shard in group {
                    if !seed_shard(shard.len())
                        || !shard
                            .iter()
                            .all(|name| !name.is_empty() && modules.insert(name.as_str()))
                    {
                        return None;
                    }
                }
            }
            Some(modules)
        }

        fn snapshot_key(&self) -> Result<String, Box<dyn Error>> {
            let modules = self
                .module_inventory()
                .ok_or("invalid Actions shard layout or module")?;
            let entries = self.entries.iter().all(|(key, value)| {
                (self.layout.contains_key(key) || matches!(key.as_str(), "extras" | "report"))
                    && digest(value)
            });
            let fingerprints = self.entries.keys().eq(self.fingerprints.keys())
                && self.fingerprints.values().all(|value| digest(value));
            let sources = modules
                .into_iter()
                .eq(self.sources.keys().map(String::as_str))
                && self.sources.values().all(|value| digest(value));
            let coverage = self
                .required
                .keys()
                .any(|key| self.layout.contains_key(key))
                && self.required.iter().all(|(key, paths)| {
                    let mut seen = BTreeSet::new();
                    self.entries.contains_key(key)
                        && !paths.is_empty()
                        && paths.iter().all(|p| valid_path(p) && seen.insert(p))
                });
            if !complete_seed(
                self.state == "complete",
                valid_owner(&self.owner),
                entries,
                fingerprints,
                sources,
                coverage,
            ) {
                return Err("invalid complete Actions shard index".into());
            }
            let prefix = self.binding.addresses()?.snapshot_prefix;
            Ok(format!("{prefix}{}-{}", self.owner.run, self.owner.attempt))
        }
    }

    pub(crate) fn validate(path: &Path) -> Result<String, Box<dyn Error>> {
        // The legacy wire format specifies Python JSON encoding (including Unicode and numeric values).
        let decoded = Command::new("python3")
            .args(["-I", "-B", "-c", wire_reader()])
            .arg(path)
            .output()?;
        if !decoded.status.success() {
            return Err(String::from_utf8_lossy(&decoded.stderr).into_owned().into());
        }
        let index: Index = serde_json::from_slice(&decoded.stdout)?;
        index.snapshot_key()
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        fn owner() -> Owner {
            Owner {
                commit: "a".repeat(40),
                reference: "refs/heads/dev".to_string(),
                run: "23".into(),
                attempt: "4".into(),
            }
        }
        #[test]
        fn owner_uses_the_original_dev_or_nonempty_integration_reference_and_exact_commit() {
            let mut o = owner();
            assert!(valid_owner(&o));
            for suffix in ["x", "a/B_9-1.0", "/", ".."] {
                o.reference = format!("refs/heads/integration-{suffix}");
                assert!(valid_owner(&o), "{suffix}");
            }
            for bad in [
                "refs/heads/main",
                "refs/pull/2/merge",
                "refs/heads/integration-",
                "refs/heads/integration-a b",
                "refs/heads/integration-Ω",
                "refs/heads/developer",
            ] {
                o.reference = bad.into();
                assert!(!valid_owner(&o), "{bad}");
            }
            o.reference = "refs/heads/dev".into();
            for bad in [
                "0".repeat(39),
                "a".repeat(41),
                "A".repeat(40),
                "g".repeat(40),
            ] {
                o.commit = bad;
                assert!(!valid_owner(&o));
            }
        }
        #[test]
        fn owner_rejects_non_decimal_and_leading_zero_attempts_without_integer_conversion() {
            for bad in ["", "0", "01", " 2", "1x", "２", "3\n"] {
                let mut o = owner();
                o.run = bad.into();
                assert!(!valid_owner(&o));
                let mut o = owner();
                o.attempt = bad.into();
                assert!(!valid_owner(&o));
            }
            let mut o = owner();
            o.attempt = "9".repeat(100);
            assert!(valid_owner(&o));
        }
        #[test]
        fn required_paths_reject_empty_and_dot_segments_only() {
            for path in [
                "", "/", "./A", "A//B", "B/.", "A/..", "../lib", "x/", "x/../y",
            ] {
                assert!(!valid_path(path), "{path}");
            }
            for path in ["lib/lean/A.olean", "α/..b", ".cache/Ω", "...", "a\\b"] {
                assert!(valid_path(path), "{path}");
            }
        }
    }
}
