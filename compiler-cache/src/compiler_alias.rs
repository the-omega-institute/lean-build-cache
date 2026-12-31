//! A read-only alternative for a changed spelling of one direct Git pin.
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
        && same_fields && release && crate::module_page::revision(revision.spec_bytes())),
))]
fn tag_matches(
    unique: bool,
    explicit: bool,
    git: bool,
    at_root: bool,
    same_url: bool,
    implicit: bool,
    same_scope: bool,
    same_fields: bool,
    release: bool,
    revision: &str,
) -> bool {
    unique
        && explicit
        && git
        && at_root
        && (same_url || (implicit && same_scope))
        && same_fields
        && release
        && crate::publication_policy::commit_id(revision.as_bytes())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use serde_json::Value;
    use std::{env, fs, path::Path};

    type Pair = (Value, Value);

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

    // verus-boundary 7bc27121de7c9ed57da862df62bda128936813382ca0495774c9a05d4466ce1a Decode the changed direct row in the two name-ordered lock tables and compare all remaining JSON including declaration order after removing just the two interchangeable fields.
    fn change(mut a: Pair, mut b: Pair) -> Option<(String, String, String, String)> {
        crate::compiler_keys::runtime::order_alias_lock(&mut a.1)?;
        crate::compiler_keys::runtime::order_alias_lock(&mut b.1)?;
        let left = a.1["packages"].as_array()?;
        let right = b.1["packages"].as_array()?;
        let mut different = left
            .iter()
            .zip(right)
            .enumerate()
            .filter(|(_, (x, y))| x != y);
        let (i, (x, y)) = different.next()?;
        let one_change = different.next().is_none();
        let name = x["name"].as_str()?.to_owned();
        let rev = x["rev"].as_str()?.to_owned();
        let url = x["url"].as_str()?.to_owned();
        let mut matches = a.0["require"]
            .as_array()?
            .iter()
            .enumerate()
            .filter(|(_, r)| r["name"] == name);
        let (j, old) = matches.next()?;
        let unique = one_change && matches.next().is_none();
        let explicit = x["inherited"] == false;
        let git = x["type"] == "git";
        let at_root = x["subDir"].is_null();
        let same_url = old["git"] == url;
        let implicit = old.get("git").is_none();
        let same_scope = old["scope"]
            .as_str()
            .is_some_and(|s| !s.is_empty() && x["scope"] == s);
        let new = b.0["require"].get(j)?;
        let old_req = old["rev"].as_str()?;
        let new_req = new["rev"].as_str()?;
        let tag = other_pin(old_req, input(x)?, new_req, input(y)?, &rev)?.to_owned();
        for pair in [&mut a, &mut b] {
            pair.1["packages"][i].as_object_mut()?.remove("inputRev");
            pair.0["require"][j].as_object_mut()?.remove("rev");
        }
        let release =
            crate::module_page::version(&crate::module_page::runtime::version_fields(&tag));
        tag_matches(
            unique,
            explicit,
            git,
            at_root,
            same_url,
            implicit,
            same_scope,
            a == b,
            release,
            &rev,
        )
        .then_some((name, url, tag, rev))
    }

    // verus-boundary 84db1e19e22c86848422fbcafb1b228f14be7a92ea3dd839d56f4cbd6117a4e9 Read index flags over the same paths as input_status. Missing workspace or Git observations yield None.
    pub(crate) fn root_visible() -> Option<bool> {
        let root = Path::new(".");
        crate::with_input_paths(root, |paths| visible(root, paths)).ok()?
    }

    // verus-boundary 4c1a332ad47fbc653ab34cdfdf00667e0db24665e38168c7440fdc1881bd1478 Observe Lake's package root, overrides and one physical Git checkout per decoded package row.
    pub(crate) fn ready(lock: &Value, rows: &[Value], root_visible: Option<bool>) -> bool {
        let overridden = ["LAKE_PKG_URL_MAP", "LAKE_PACKAGES"]
            .iter()
            .any(|s| env::var_os(s).is_some())
            || !matches!(
                Path::new(".lake/package-overrides.json").try_exists(),
                Ok(false)
            );
        let standard = lock["packagesDir"] == ".lake/packages";
        let observations = rows.iter().map(package).collect();
        materialized(rows.len(), standard, root_visible, overridden, observations)
    }

    // verus-boundary 78e597576821e46116f3dafc8409c2c409237fd4c4cc42b061c1b4bab7eb2446 Read the two TOML checkouts, current package Git observations and the remote tag. Missing I/O is an unavailable alternative. No checkout files are modified.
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
        if rows.is_empty()
            || !crate::git(Path::new("."), &["rev-parse", "--show-prefix"], &[])
                .ok()?
                .is_empty()
        {
            return None;
        }
        let config: toml::Value =
            toml::from_str(&fs::read_to_string("lakefile.toml").ok()?).ok()?;
        let old = prior(source)?;
        let (name, url, tag, revision) = change(
            old.clone(),
            (serde_json::to_value(config).ok()?, live.clone()),
        )?;
        if !ready(&live, rows, root_visible()) {
            return None;
        }
        let observed = resolve(&name, &url, &tag)?;
        crate::publication_policy::approved_producer(revision.as_bytes(), observed.as_bytes())
            .then_some(old)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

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
            let expect = Some((
                "dep".to_owned(),
                url.to_owned(),
                tag.to_owned(),
                sha.clone(),
            ));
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
