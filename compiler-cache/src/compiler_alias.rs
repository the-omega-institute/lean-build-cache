//! A read-only alternative for equivalent Git pins or Lake resource limits.
//! Never substitute an index key. The original selector must accept every
//! recalculated key before this alternative can replace even a partial hit.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires replay.requires(()),
    ensures
        if staged || same || exact >= wanted { out == current }
        else {
            (out == current && (replay.ensures((), None)
                || exists|alt:T,n:usize| #[trigger] replay.ensures((),Some((alt,n))) && n != wanted))
            || replay.ensures((),Some((out,wanted)))
        },
))]
pub(crate) fn prefer_exact<T, F: FnOnce() -> Option<(T, usize)>>(
    staged: bool,
    same: bool,
    current: T,
    exact: usize,
    wanted: usize,
    replay: F,
) -> T {
    if !staged && !same && exact < wanted {
        if let Some((candidate, count)) = replay() {
            if count == wanted {
                return candidate;
            }
        }
    }
    current
}

// A clean status can omit tracked files. ls-files -v reports S for a skipped
// path and lower-case flags for entries Git assumes unchanged. Neither is
// evidence of a complete checkout, even if HEAD is exactly the recorded SHA.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == (flags.len()>0 && forall|i:int| 0<=i<flags.len() ==>
        (#[trigger] flags@[i]) == 72u8),
))]
fn complete_index(flags: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=flags.len(), forall|j:int| 0<=j<i ==> (#[trigger] flags@[j]) == 72u8,
        decreases flags.len()-i,
    ))]
    while i < flags.len() {
        if flags[i] != b'H' {
            return false;
        }
        i += 1;
    }
    !flags.is_empty()
}

struct Checkout {
    revision: String,
    head: String,
    url: String,
    origin: String,
    effective: String,
    visible: bool,
    clean: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn bound(p:&Checkout)->bool {
    p.visible && p.clean && p.url@.len()>0 && p.url@==p.origin@ && p.url@==p.effective@
        && crate::module_page::revision(vstd::utf8::encode_utf8(p.revision@))
        && p.head@==p.revision@
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==bound(p)))]
fn bound_checkout(p: &Checkout) -> bool {
    p.visible
        && p.clean
        && !p.url.is_empty()
        && p.url.as_str() == p.origin.as_str()
        && p.url.as_str() == p.effective.as_str()
        && crate::publication_policy::commit_id(p.revision.as_str().as_bytes())
        && p.head.as_str() == p.revision.as_str()
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == (forall|i:int| 0<=i<rows.len() ==> bound(#[trigger] &rows[i])),
))]
fn all_bound(rows: &[Checkout]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=rows.len(), forall|j:int| 0<=j<i ==> bound(#[trigger] &rows[j]),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        if !bound_checkout(&rows[i]) {
            return false;
        }
        i += 1;
    }
    true
}

// The standalone Git partition is defined by the complete root lock.
// Neither an absent package nor a checkout with the right HEAD but missing
// sources is a complete observation of that partition.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == (expected>0 && default_paths && root_visible == Some(true) && !overridden && match rows {
        None=>false,Some(xs)=>xs.len()==expected &&
            forall|i:int| 0<=i<xs.len() ==> bound(#[trigger] &xs[i]),
    }),
))]
fn materialized(
    expected: usize,
    default_paths: bool,
    root_visible: Option<bool>,
    overridden: bool,
    rows: Option<Vec<Checkout>>,
) -> bool {
    let Some(rows) = rows else { return false };
    expected > 0
        && default_paths
        && matches!(root_visible, Some(true))
        && !overridden
        && rows.len() == expected
        && all_bound(&rows)
}

// Only one side is a release tag. The other side is the full locked
// revision, including Lake's null inputRev for an explicit direct SHA.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == (request@==revision@ && (input.is_none() ||
        (input matches Some(s) && s@==revision@))),
))]
fn direct(request: &str, input: Option<&str>, revision: &str) -> bool {
    request == revision
        && match input {
            None => true,
            Some(s) => s == revision,
        }
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == if old@==rev@ && (a.is_none() || (a matches Some(s) && s@==rev@)) {
        if b matches Some(t) && t@==new@ {Some(new)} else {None}
    } else if new@==rev@ && (b.is_none() || (b matches Some(s) && s@==rev@)) {
        if a matches Some(t) && t@==old@ {Some(old)} else {None}
    } else {None},
))]
fn other_pin<'a>(
    old: &'a str,
    a: Option<&str>,
    new: &'a str,
    b: Option<&str>,
    rev: &str,
) -> Option<&'a str> {
    if direct(old, a, rev) {
        if matches!(b,Some(v) if v==new) {
            return Some(new);
        }
    } else if direct(new, b, rev) {
        if matches!(a,Some(v) if v==old) {
            return Some(old);
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == (unique && explicit && git && at_root && (same_url || (implicit && same_scope))
        && release && crate::module_page::revision(revision.spec_bytes())),
))]
fn tag_matches(
    unique: bool,
    explicit: bool,
    git: bool,
    at_root: bool,
    same_url: bool,
    implicit: bool,
    same_scope: bool,
    release: bool,
    revision: &str,
) -> bool {
    unique
        && explicit
        && git
        && at_root
        && (same_url || (implicit && same_scope))
        && release
        && crate::publication_policy::commit_id(revision.as_bytes())
}

// Name, origin, release tag and locked revision, in lock name order.
type Pin = (String, String, String, String);

// Compare the version separately. Historical readers include it in every
// module key, so they must never replay a checkout with a different version.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    out == if same_fields && (!include_version || same_version) && pins.len()>0 {
        Some(pins)
    } else { None },
))]
fn candidate(
    pins: Vec<Pin>,
    same_fields: bool,
    same_version: bool,
    include_version: bool,
) -> Option<Vec<Pin>> {
    if same_fields && (!include_version || same_version) && !pins.is_empty() {
        Some(pins)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn confirmed(pin:&Pin, observed:&String)->bool {
    let requested = vstd::utf8::encode_utf8(pin.3@);
    crate::module_page::revision(requested) && requested == vstd::utf8::encode_utf8(observed@)
}
}

// Two distinct origins can use the same tag name for different commits.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == (pins.len()>0 && pins.len()==observed.len() &&
        forall|i:int| 0<=i<pins.len() ==> #[trigger] confirmed(&pins[i], &observed[i])),
))]
fn all_confirmed(pins: &[Pin], observed: &[String]) -> bool {
    if pins.is_empty() || pins.len() != observed.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=pins.len(), pins.len()==observed.len(),
            forall|j:int| 0<=j<i ==> #[trigger] confirmed(&pins[j], &observed[j]),
        decreases pins.len()-i,
    ))]
    while i < pins.len() {
        if !crate::publication_policy::approved_producer(
            pins[i].3.as_str().as_bytes(),
            observed[i].as_str().as_bytes(),
        ) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!confirmed(&pins[i as int], &observed[i as int])); }
            return false;
        }
        i += 1;
    }
    true
}

// The original settings and keys stay intact. A second lookup is only for
// one change to a standalone Lake resource argument, never for a general
// weakLeanArgs override (which can also carry -D or plugin options).
#[cfg(verus_keep_ghost)]
verus! {
spec fn numbered(s: Seq<u8>, p: Seq<u8>) -> bool {
    p.len() < s.len() <= p.len()+9 && s.take(p.len() as int)==p
        && s[p.len() as int]!=48
        && forall|i:int| 0<=i<s.len()-p.len() ==>
            48 <= (#[trigger] s.skip(p.len() as int)[i]) <= 57
}
spec fn resource(s:Seq<u8>)->u8 {
    if s.len()==0 {0}
    else if numbered(s,"-j".spec_bytes()) {1}
    else if numbered(s,"--tstack=".spec_bytes()) {2}
    else {3}
}
spec fn edits(a:Seq<String>, b:Seq<String>, changed:bool)->bool
    decreases a.len()
{
    if a.len()!=b.len() {false}
    else if a.len()==0 {changed}
    else {
        let x=resource(vstd::utf8::encode_utf8(a[0]@));
        let y=resource(vstd::utf8::encode_utf8(b[0]@));
        let diff=a[0]@!=b[0]@;
        x!=3 && y!=3 && (x==0 || y==0 || x==y) && !(changed && diff)
            && edits(a.drop_first(),b.drop_first(),changed || diff)
    }
}
}

// Nine decimal digits fit Lean's UInt32 thread count and a KiB stack
// converted to bytes on the supported 64-bit platforms.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==numbered(s@,p@)))]
fn numbered_arg(s: &[u8], p: &[u8]) -> bool {
    s.len() > p.len()
        && s.len() - p.len() <= 9
        && crate::publication_policy::equal_bytes(&s[..p.len()], p)
        && s[p.len()] != b'0'
        && crate::utility_inputs::digits_only(&s[p.len()..])
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out==resource(s@)))]
fn resource_kind(s: &[u8]) -> u8 {
    if s.is_empty() {
        0
    } else if numbered_arg(s, "-j".as_bytes()) {
        1
    } else if numbered_arg(s, "--tstack=".as_bytes()) {
        2
    } else {
        3
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==(same_lock && same_rest && edits(a@,b@,false)),
))]
fn resource_only(same_lock: bool, same_rest: bool, a: &[String], b: &[String]) -> bool {
    if !same_lock || !same_rest || a.len() != b.len() {
        return false;
    }
    let mut changed = false;
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {assert(a@.skip(0)==a@);assert(b@.skip(0)==b@);}
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=a.len(), a.len()==b.len(),
            edits(a@,b@,false)==edits(a@.skip(i as int),b@.skip(i as int),changed),
        decreases a.len()-i,
    ))]
    while i < a.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(a@.skip(i as int).drop_first()==a@.skip(i+1));
            assert(b@.skip(i as int).drop_first()==b@.skip(i+1));
        }
        let x = resource_kind(a[i].as_str().as_bytes());
        let y = resource_kind(b[i].as_str().as_bytes());
        let diff = a[i].as_str() != b[i].as_str();
        if x == 3 || y == 3 || (x != 0 && y != 0 && x != y) || (changed && diff) {
            return false;
        }
        changed = changed || diff;
        i += 1;
    }
    changed
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok==(standard && visible==Some(true) && !overridden && no_dependencies),
))]
fn empty_ready(
    standard: bool,
    visible: Option<bool>,
    overridden: bool,
    no_dependencies: bool,
) -> bool {
    standard && matches!(visible, Some(true)) && !overridden && no_dependencies
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use serde_json::Value;
    use std::{env, fs, path::Path};

    type Pair = (Value, Value);
    // verus-boundary 3f6343abec5cb38bcb397878e1256ae82a7289a99b2caf0b3b477f29f2bbb37a Decode one optional weak argument for the package and each library in declaration order. Empty string represents absence only. Keep all other fields in the JSON for comparison.
    fn weak_slots(config: &mut Value) -> Option<Vec<String>> {
        let root = config.as_object_mut()?;
        let mut fields = vec![root.remove("weakLeanArgs")];
        if let Some(libs) = root.get_mut("lean_lib") {
            for lib in libs.as_array_mut()? {
                fields.push(lib.as_object_mut()?.remove("weakLeanArgs"));
            }
        }
        fields
            .into_iter()
            .map(|field| match field {
                None => Some(String::new()),
                Some(arg) => match arg.as_array()?.as_slice() {
                    [value] => value.as_str().filter(|s| !s.is_empty()).map(str::to_owned),
                    _ => None,
                },
            })
            .collect()
    }

    // verus-boundary 2365afa505fed96e297c361e680490933ff86d77bddf8cde3bda9886c15844cb Separate package and library slots in two private TOML projections and pass their residual JSON equality to the resource comparison.
    fn resource_change(mut old: Value, mut live: Value, same_lock: bool) -> bool {
        match (weak_slots(&mut old), weak_slots(&mut live)) {
            (Some(a), Some(b)) => resource_only(same_lock, old == live, &a, &b),
            _ => false,
        }
    }

    // verus-boundary 0f36eb4ad3540eaa21e530bcba284d3d1f94c832f0a125aa7ad940e0edf482bf Decode an absent or empty TOML require list for the zero-package checkout.
    fn no_require(config: &Value) -> bool {
        config
            .get("require")
            .is_none_or(|r| r.as_array().is_some_and(Vec::is_empty))
    }

    // verus-boundary c5b8e5770fe2626a0209fdea7f5787997e0ec4023acc296d065ac0d494da1ef7 Observe package path overrides without treating an unreadable override file as absent.
    fn overrides() -> bool {
        ["LAKE_PKG_URL_MAP", "LAKE_PACKAGES"]
            .iter()
            .any(|s| env::var_os(s).is_some())
            || !matches!(
                Path::new(".lake/package-overrides.json").try_exists(),
                Ok(false)
            )
    }

    // verus-boundary 9b5f614aa5b5743736c8a204662252bea00644d71f92e703a18e570f88b6cde4 Decode a literal ls-tree record for a regular Git blob. No path lookup against the current worktree.
    fn blob<'a>(record: &'a str, path: &str) -> Option<&'a str> {
        let (entry, name) = record.split_once('\t')?;
        let mut parts = entry.split(' ');
        let (Some("100644" | "100755"), Some("blob"), Some(oid), None) =
            (parts.next(), parts.next(), parts.next(), parts.next())
        else {
            return None;
        };
        (name == path && crate::publication_policy::commit_id(oid.as_bytes())).then_some(oid)
    }

    // verus-boundary 4b1a13ce6dfef7b79654858adcf02ac32fd972395aa0cfd4dab5b53248c806d9 Read only the two regular blobs of the selected release's root. Git emits paths sorted and NUL terminated. A third (DSL) entry or shallow history cannot supply this observation.
    fn prior(source: &str) -> Option<Pair> {
        let root = Path::new(".");
        let fixed = ["--no-replace-objects", "--no-lazy-fetch"];
        let tree = crate::git(
            root,
            &fixed,
            &[
                "ls-tree",
                "-z",
                source,
                "--",
                "lakefile.toml",
                "lake-manifest.json",
                "lakefile.lean",
            ],
        )
        .ok()?;
        let mut entries = tree.split('\0');
        let lock = blob(entries.next()?, "lake-manifest.json")?;
        let config = blob(entries.next()?, "lakefile.toml")?;
        if entries.next()? != "" || entries.next().is_some() {
            return None;
        }
        let lock = crate::git(root, &fixed, &["cat-file", "blob", lock]).ok()?;
        let config = crate::git(root, &fixed, &["cat-file", "blob", config]).ok()?;
        let cfg: toml::Value = toml::from_str(&config).ok()?;
        Some((
            serde_json::to_value(cfg).ok()?,
            serde_json::from_str(&lock).ok()?,
        ))
    }

    // verus-boundary c1a5906d3a7d036ac295125edb32b97807f97ddd511db13e23fb8dcfc320c7b8 Decode Git's NUL-terminated ls-files -v records into one flag per tracked path. Paths can contain whitespace and newlines.
    fn index_flags(raw: &str) -> Option<Vec<u8>> {
        raw.strip_suffix('\0')?
            .split('\0')
            .map(|row| match row.as_bytes() {
                [flag, b' ', _, ..] => Some(*flag),
                _ => None,
            })
            .collect()
    }

    // verus-boundary 08ba913dc5aa02b93c3ebf995312ec223d155eebbede277731d5ff327d9437ae Read only Git index flags under the requested checkout and pathspec. No working tree or index updates.
    fn visible(dir: &Path, paths: &[&str]) -> Option<bool> {
        let raw = crate::git(dir, &["ls-files", "-v", "-z", "--"], paths).ok()?;
        Some(complete_index(&index_flags(&raw)?))
    }

    // verus-boundary ad7fb2641a16146c7700a71de90eeb8acd06715e8f540e7ec25ea118e729ac25 Decode the checked-out package's own Git root, HEAD, raw and effective URL and all changes outside generated Lake build outputs.
    fn package(p: &Value) -> Option<Checkout> {
        let name = p["name"].as_str()?;
        let dir = Path::new(".lake/packages").join(name);
        let here = env::current_dir().ok()?;
        if !matches!(Path::new(name).components().next(),Some(std::path::Component::Normal(n)) if n==name)
            || fs::canonicalize(&dir).ok()? != here.join(&dir)
            || Path::new(&crate::git(&dir, &["rev-parse", "--show-toplevel"], &[]).ok()?)
                != here.join(&dir)
        {
            return None;
        }
        Some(Checkout {
            revision: p["rev"].as_str()?.into(),
            head: crate::git(
                &dir,
                &["--no-replace-objects", "rev-parse", "--verify", "HEAD"],
                &[],
            )
            .ok()?,
            url: p["url"].as_str()?.into(),
            origin: crate::git(&dir, &["config", "--get-all", "remote.origin.url"], &[]).ok()?,
            effective: crate::git(&dir, &["remote", "get-url", "--all", "origin"], &[]).ok()?,
            visible: visible(&dir, &[])?,
            clean: crate::git(
                &dir,
                &[
                    "status",
                    "--porcelain=v1",
                    "--ignored=matching",
                    "--untracked-files=all",
                    "--",
                ],
                &[".", ":(exclude).lake/build"],
            )
            .ok()?
            .is_empty(),
        })
    }

    // verus-boundary 420cce423bdfe919280401a46b828b1214a209b6225588ac5dc6ee475884b646 Decode the exact requested tag and optional peeled object from ls-remote's tab-separated output.
    fn resolved<'a>(refs: &'a str, name: &str) -> Option<&'a str> {
        let mut lines = refs.lines();
        let (oid, r) = lines.next()?.split_once('\t')?;
        if r != name || !crate::publication_policy::commit_id(oid.as_bytes()) {
            return None;
        }
        let Some(second) = lines.next() else {
            return Some(oid);
        };
        let (peeled, r) = second.split_once('\t')?;
        (r.strip_suffix("^{}") == Some(name) && lines.next().is_none()).then_some(peeled)
    }

    // verus-boundary f00b7573e3c08dc75b24b20a34d983927abac969cf57b2760efccfce8d7f48fd Ask the already bound dependency origin for one full release ref and its peeled target. No new objects or credentials are installed.
    fn resolve(name: &str, url: &str, tag: &str) -> Option<String> {
        let dir = Path::new(".lake/packages").join(name);
        let reference = format!("refs/tags/{tag}");
        let protocol = if Path::new(url).is_absolute() {
            "protocol.file.allow=always"
        } else if url.starts_with("https://github.com/") {
            "protocol.https.allow=always"
        } else {
            return None;
        };
        let refs = crate::git(
            &dir,
            &[
                "-c",
                "protocol.allow=never",
                "-c",
                protocol,
                "-c",
                "http.followRedirects=false",
                "ls-remote",
                "--exit-code",
                "--tags",
                "origin",
            ],
            &[&reference, &format!("{reference}^{{}}")],
        )
        .ok()?;
        Some(resolved(&refs, &reference)?.to_owned())
    }

    // verus-boundary 3b15748c9205a733e665e077e232bb9f32fcafe536ae34d165fe4a3ba6ce644b Decode absent or null inputRev distinctly from a malformed JSON value.
    fn input(p: &Value) -> Option<Option<&str>> {
        match p.get("inputRev") {
            None | Some(Value::Null) => Some(None),
            Some(x) => Some(Some(x.as_str()?)),
        }
    }

    // verus-boundary c1334712a306b82095d85ff6b8eea414ef8b76ba03aa036a3ca47c2654ada7d0 Decode every differing lock row in name order and its declaration at the original index. Observe top-level package version equality separately from residual JSON after removing the checked pin spellings.
    fn change(mut a: Pair, mut b: Pair) -> Option<Vec<Pin>> {
        crate::compiler_keys::runtime::order_alias_lock(&mut a.1)?;
        crate::compiler_keys::runtime::order_alias_lock(&mut b.1)?;
        let mut declarations = std::collections::BTreeMap::new();
        for (j, r) in a.0["require"].as_array()?.iter().enumerate() {
            if let Some(name) = r["name"].as_str() {
                declarations
                    .entry(name.to_owned())
                    .and_modify(|(_, unique)| *unique = false)
                    .or_insert((j, true));
            }
        }
        let mut pins = Vec::new();
        let left = a.1["packages"].as_array_mut()?;
        let right = b.1["packages"].as_array_mut()?;
        for (x, y) in left.iter_mut().zip(right) {
            if x == y {
                continue;
            }
            let name = x["name"].as_str()?.to_owned();
            let rev = x["rev"].as_str()?.to_owned();
            let url = x["url"].as_str()?.to_owned();
            let &(j, unique) = declarations.get(&name)?;
            let old = a.0["require"].get_mut(j)?;
            let new = b.0["require"].get_mut(j)?;
            let old_req = old["rev"].as_str()?;
            let new_req = new["rev"].as_str()?;
            let tag = other_pin(old_req, input(x)?, new_req, input(y)?, &rev)?.to_owned();
            let same_scope = old["scope"]
                .as_str()
                .is_some_and(|s| !s.is_empty() && x["scope"] == s);
            if !tag_matches(
                unique,
                x["inherited"] == false,
                x["type"] == "git",
                x["subDir"].is_null(),
                old["git"] == url,
                old.get("git").is_none(),
                same_scope,
                crate::module_page::version(&crate::module_page::runtime::version_fields(&tag)),
                &rev,
            ) {
                return None;
            }
            x.as_object_mut()?.remove("inputRev");
            y.as_object_mut()?.remove("inputRev");
            old.as_object_mut()?.remove("rev");
            new.as_object_mut()?.remove("rev");
            pins.push((name, url, tag, rev));
        }
        let before = a.0.as_object_mut()?.remove("version");
        let after = b.0.as_object_mut()?.remove("version");
        candidate(
            pins,
            a == b,
            before == after,
            crate::module_settings::COMPILER_INCLUDE_PACKAGE_VERSION,
        )
    }

    // verus-boundary 84db1e19e22c86848422fbcafb1b228f14be7a92ea3dd839d56f4cbd6117a4e9 Read index flags over the same paths as input_status. Missing workspace or Git observations yield None.
    pub(crate) fn root_visible() -> Option<bool> {
        let root = Path::new(".");
        crate::with_input_paths(root, |paths| visible(root, paths)).ok()?
    }

    // verus-boundary 86cc9d09ee549af8c47e2e85753849a5dd863b148fc9dea3f55dd6f8d126858c Observe Lake's package root, overrides and one physical Git checkout per decoded package row.
    pub(crate) fn ready(lock: &Value, rows: &[Value], root_visible: Option<bool>) -> bool {
        let overridden = overrides();
        let standard = lock["packagesDir"] == ".lake/packages";
        let observations = rows.iter().map(package).collect();
        materialized(rows.len(), standard, root_visible, overridden, observations)
    }

    // verus-boundary 9dbe1cddcd7c31e158fc2ab99db4b6f7af8a80c41898cc5332d21fa18cadac94 Read the two TOML checkouts and current Git observations. Reuse the original inputs only after a resource comparison and checkout check, or matching resolved pins.
    pub(crate) fn inputs(source: &str) -> Option<Pair> {
        if !crate::publication_policy::commit_id(source.as_bytes())
            || crate::publication_policy::compiler_workspace()
                .ok()?
                .is_some()
            || !matches!(Path::new("lakefile.lean").try_exists(), Ok(false))
        {
            return None;
        }
        let live: Value = serde_json::from_slice(&fs::read("lake-manifest.json").ok()?).ok()?;
        let rows = live["packages"].as_array()?;
        if !crate::git(Path::new("."), &["rev-parse", "--show-prefix"], &[])
            .ok()?
            .is_empty()
        {
            return None;
        }
        let config: toml::Value =
            toml::from_str(&fs::read_to_string("lakefile.toml").ok()?).ok()?;
        let old = prior(source)?;
        let config = serde_json::to_value(config).ok()?;
        if resource_change(old.0.clone(), config.clone(), old.1 == live) {
            let visible = root_visible();
            let complete = if rows.is_empty() {
                empty_ready(
                    live["packagesDir"] == ".lake/packages",
                    visible,
                    overrides(),
                    no_require(&old.0),
                )
            } else {
                ready(&live, rows, visible)
            };
            return complete.then_some(old);
        }
        let pins = change(old.clone(), (config, live.clone()))?;
        if !ready(&live, rows, root_visible()) {
            return None;
        }
        let observed = pins
            .iter()
            .map(|(name, url, tag, _)| resolve(name, url, tag))
            .collect::<Option<Vec<_>>>()?;
        all_confirmed(&pins, &observed).then_some(old)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        #[test]
        fn resource_replay_preserves_lock_and_strong_inputs() {
            let cfg = json!({"name":"reader", "lean_lib":[
                {"name":"Core","leanOptions":{"maxHeartbeats":4000000}},
                {"name":"Entry"}, {"name":"Side"}]});
            let lock = json!({"packages":[],"packagesDir":".lake/packages"});
            let accepts = |a: &Value, b: &Value| resource_change(a.clone(), b.clone(), true);
            let mut threaded = cfg.clone();
            threaded["weakLeanArgs"] = json!(["-j4"]);
            assert!(accepts(&cfg, &threaded));
            assert!(accepts(&threaded, &cfg));
            let mut other = threaded.clone();
            other["weakLeanArgs"] = json!(["-j2"]);
            assert!(accepts(&threaded, &other));
            assert!(!accepts(&cfg, &cfg));
            assert!(!resource_change(cfg.clone(), threaded.clone(), false));
            let mut stack = threaded.clone();
            stack["lean_lib"][0]["weakLeanArgs"] = json!(["--tstack=400000"]);
            assert!(accepts(&threaded, &stack));
            assert!(!accepts(&cfg, &stack));
            let mut raised = stack.clone();
            raised["lean_lib"][0]["weakLeanArgs"] = json!(["--tstack=450000"]);
            assert!(accepts(&stack, &raised));
            raised["lean_lib"][0]["leanOptions"]["maxHeartbeats"] = json!(4500000);
            assert!(!accepts(&stack, &raised));
            let mut moved = stack.clone();
            moved["lean_lib"].as_array_mut().unwrap().swap(0, 1);
            assert!(!accepts(&threaded, &moved));
            for bad in [
                json!(["-Dfoo=true"]),
                json!(["--plugin=x"]),
                json!(["-j", "4"]),
                json!(["-j4", "-j1"]),
                json!(["-j0"]),
                json!(["-j01"]),
                json!(["-j"]),
                json!(["-j4294967296"]),
                json!(["--tstack=x"]),
                json!(["--tstack=1x"]),
                json!(["-j4 "]),
                json!([""]),
                json!([3]),
                json!("-j4"),
                json!(null),
            ] {
                other["weakLeanArgs"] = bad;
                assert!(!accepts(&cfg, &other));
                assert!(!accepts(&other, &threaded));
            }
            other["weakLeanArgs"] = json!(["--tstack=400000"]);
            assert!(!accepts(&threaded, &other));
            other = threaded.clone();
            other["version"] = json!("0.1.0");
            assert!(!accepts(&cfg, &other));
            assert!(empty_ready(true, Some(true), false, true));
            assert!(!empty_ready(true, None, false, true));
            assert!(!empty_ready(true, Some(false), false, true));
            assert!(!empty_ready(true, Some(true), true, true));
            assert!(!empty_ready(true, Some(true), false, false));
            assert!(!empty_ready(false, Some(true), false, true));
            assert!(no_require(&cfg));
            other["require"] = json!([{"name":"absent"}]);
            assert!(!no_require(&other));
            assert!(change((cfg.clone(), lock.clone()), (threaded, lock)).is_none());
        }

        #[test]
        fn only_complete_published_replay_replaces_a_miss() {
            for (staged, same, n) in [(true, false, 0), (false, true, 1), (false, false, 2)] {
                assert_eq!(
                    prefer_exact(staged, same, 1, n, 2, || panic!("unexpected replay")),
                    1
                );
            }
            for (attempt, expected) in [
                (None, 1),
                (Some((9, 1)), 1),
                (Some((9, 2)), 9),
                (Some((9, 3)), 1),
            ] {
                assert_eq!(prefer_exact(false, false, 1, 1, 2, || attempt), expected);
            }
        }

        #[test]
        fn alias_preserves_every_field_except_the_direct_spelling() {
            let sha = "a".repeat(40);
            let tag = "v1.2.3";
            let url = "https://github.com/example/project";
            let old = (
                json!({"require":[{"name":"dep","git":url,"rev":sha}]}),
                json!({"packages":[{"type":"git","name":"dep","url":url,"rev":sha,"inputRev":sha,"inherited":false}]}),
            );
            let mut new = old.clone();
            new.0["require"][0]["rev"] = json!(tag);
            new.1["packages"][0]["inputRev"] = json!(tag);
            let expect = Some(vec![(
                "dep".to_owned(),
                url.to_owned(),
                tag.to_owned(),
                sha.clone(),
            )]);
            assert_eq!(change(old.clone(), new.clone()), expect);
            assert_eq!(change(new.clone(), old.clone()), expect);
            // Lake may reorder the lock table without changing declaration order.
            let mut locked = old.clone();
            let mut tagged = new.clone();
            for (config, manifest) in [&mut locked, &mut tagged] {
                config["require"].as_array_mut().unwrap().push(json!({
                    "name":"other", "git":"https://github.com/example/other", "rev":"b".repeat(40)
                }));
                manifest["packages"].as_array_mut().unwrap().push(json!({
                    "name":"other", "type":"git", "url":"https://github.com/example/other",
                    "rev":"b".repeat(40), "inputRev":"b".repeat(40), "inherited":false
                }));
            }
            tagged.1["packages"].as_array_mut().unwrap().reverse();
            assert_eq!(change(locked.clone(), tagged.clone()), expect);
            assert_eq!(change(tagged.clone(), locked.clone()), expect);
            // Both origins use the same release name but point at distinct commits.
            let mut both = tagged.clone();
            both.0["require"][1]["rev"] = json!(tag);
            both.1["packages"][0]["inputRev"] = json!(tag);
            let mut pins = expect.clone().unwrap();
            pins.push((
                "other".to_owned(),
                "https://github.com/example/other".to_owned(),
                tag.to_owned(),
                "b".repeat(40),
            ));
            assert_eq!(change(locked.clone(), both.clone()), Some(pins.clone()));
            assert_eq!(change(both.clone(), locked.clone()), Some(pins.clone()));
            // The trusted historical key format retains the root package version.
            let historical = option_env!("LEAN_CACHE_COMPILER_KEY_FORMAT").is_some();
            let expected = (!historical).then(|| pins.clone());
            let mut versioned = locked.clone();
            versioned.0["version"] = json!("0.1.0");
            assert_eq!(change(versioned.clone(), both.clone()), expected);
            assert_eq!(change(both.clone(), versioned.clone()), expected);
            let mut updated = both.clone();
            updated.0["version"] = json!("0.2.0");
            assert_eq!(change(versioned.clone(), updated.clone()), expected);
            updated.0["version"] = json!("0.1.0");
            assert_eq!(
                change(versioned.clone(), updated.clone()),
                Some(pins.clone())
            );
            for include in [false, true] {
                assert_eq!(
                    candidate(pins.clone(), true, false, include),
                    (!include).then(|| pins.clone())
                );
                assert!(candidate(pins.clone(), false, true, include).is_none());
                assert!(candidate(vec![], true, true, include).is_none());
            }
            updated.0["lean_lib"] = json!([{"name":"Core","version":"nested"}]);
            assert!(change(versioned.clone(), updated).is_none());
            versioned.1["version"] = json!("1.3.0");
            assert!(change(versioned, both.clone()).is_none());
            assert!(all_confirmed(&pins, &[sha.clone(), "b".repeat(40)]));
            assert!(!all_confirmed(&pins, &["b".repeat(40), sha.clone()]));
            assert!(!all_confirmed(&pins, &[sha.clone(), "c".repeat(40)]));
            assert!(!all_confirmed(&pins, std::slice::from_ref(&sha)));
            assert!(!all_confirmed(&[], &[]));
            assert!(change(locked.clone(), locked.clone()).is_none());
            let (mut a, mut b) = (locked.clone(), both.clone());
            for config in [&mut a.0, &mut b.0] {
                let rows = config["require"].as_array_mut().unwrap();
                rows.push(rows[1].clone());
            }
            assert!(change(a, b).is_none());
            let mut wrong = both.clone();
            wrong.1["packages"][0]["rev"] = json!("c".repeat(40));
            assert!(change(locked.clone(), wrong).is_none());
            let mut dirty = both.clone();
            dirty.0["require"][1]["scope"] = json!("elsewhere");
            assert!(change(locked.clone(), dirty).is_none());
            let mut reordered = tagged.clone();
            reordered.0["require"].as_array_mut().unwrap().reverse();
            assert!(change(locked.clone(), reordered).is_none());
            let mut modified = tagged.clone();
            modified.1["packages"][0]["rev"] = json!("c".repeat(40));
            assert!(change(locked.clone(), modified).is_none());
            assert!(change(old.clone(), tagged.clone()).is_none());
            for invalid in [None, Some(json!("dep")), Some(json!("")), Some(json!(17))] {
                let (mut a, mut b) = (locked.clone(), tagged.clone());
                for p in [&mut a.1["packages"][1], &mut b.1["packages"][0]] {
                    match &invalid {
                        Some(name) => p["name"] = name.clone(),
                        None => {
                            p.as_object_mut().unwrap().remove("name");
                        }
                    }
                }
                assert!(change(a, b).is_none());
            }
            let mut bare = old.clone();
            bare.1["packages"][0]
                .as_object_mut()
                .unwrap()
                .remove("inputRev");
            assert_eq!(change(bare, new.clone()), expect);
            for field in [
                "name",
                "url",
                "rev",
                "subDir",
                "inherited",
                "extra",
                "inputRev",
            ] {
                let mut bad = new.clone();
                bad.1["packages"][0][field] = json!("other");
                assert!(change(old.clone(), bad).is_none(), "{field}");
            }
            for field in ["git", "rev", "scope", "name"] {
                let mut bad = new.clone();
                bad.0["require"][0][field] = json!("other");
                assert!(change(old.clone(), bad).is_none());
            }
            new.0["leanOptions"] = json!({"maxRecDepth":2048});
            assert!(change(old, new).is_none());
        }

        #[test]
        fn physical_packages_and_peeled_tag_must_match() {
            let flags = index_flags("H file with space\0H name\nS misleading.lean\0").unwrap();
            assert!(complete_index(&flags));
            for hidden in ["S", "s", "h", "M"] {
                let raw = format!("H Core.lean\0{hidden} LeftInput.lean\0");
                assert!(!complete_index(&index_flags(&raw).unwrap()));
            }
            assert!(!complete_index(&[]));
            for malformed in ["", "H Core.lean", "H \0", "H\0", "H x\0\0"] {
                assert_eq!(index_flags(malformed), None);
            }
            let sha = "b".repeat(40);
            let reference = "refs/tags/v1.2.3";
            let direct = format!("{sha}\t{reference}");
            let annotated = format!("{}\t{reference}\n{direct}^{{}}", "c".repeat(40));
            assert_eq!(resolved(&direct, reference), Some(sha.as_str()));
            assert_eq!(resolved(&annotated, reference), Some(sha.as_str()));
            for bad in [
                "".to_owned(),
                format!("{direct}\n{direct}"),
                format!("{direct}x"),
                format!("{annotated}\n?"),
            ] {
                assert_eq!(resolved(&bad, reference), None);
            }
            assert_eq!(blob(&format!("120000 blob {sha}\tx"), "x"), None);
            assert_eq!(
                blob(&format!("100644 blob {sha}\tx"), "x"),
                Some(sha.as_str())
            );
            let good = || Checkout {
                revision: sha.clone(),
                head: sha.clone(),
                url: "r".into(),
                origin: "r".into(),
                effective: "r".into(),
                visible: true,
                clean: true,
            };
            assert!(all_bound(&[good(), good()]));
            assert!(materialized(1, true, Some(true), false, Some(vec![good()])));
            assert!(!materialized(1, true, Some(true), false, None));
            assert!(!materialized(
                2,
                true,
                Some(true),
                false,
                Some(vec![good()])
            ));
            assert!(!materialized(1, true, Some(true), true, Some(vec![good()])));
            assert!(!materialized(
                1,
                false,
                Some(true),
                false,
                Some(vec![good()])
            ));
            for absent in [None, Some(false)] {
                assert!(!materialized(1, true, absent, false, Some(vec![good()])));
            }
            for bad in [
                Checkout {
                    visible: false,
                    ..good()
                },
                Checkout {
                    clean: false,
                    ..good()
                },
                Checkout {
                    origin: "else".into(),
                    ..good()
                },
                Checkout {
                    effective: "else".into(),
                    ..good()
                },
                Checkout {
                    head: "a".repeat(40),
                    ..good()
                },
            ] {
                assert!(!all_bound(&[good(), bad]));
            }
        }
    }
}
