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

struct Checkout {
    revision: String,
    head: String,
    url: String,
    origin: String,
    effective: String,
    clean: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn bound(p:&Checkout)->bool {
    p.clean && p.url@.len()>0 && p.url@==p.origin@ && p.url@==p.effective@
        && crate::module_page::revision(vstd::utf8::encode_utf8(p.revision@))
        && p.head@==p.revision@
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==bound(p)))]
fn bound_checkout(p: &Checkout) -> bool {
    p.clean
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
    ok == (expected>0 && default_paths && !overridden && match rows {
        None=>false,Some(xs)=>xs.len()==expected &&
            forall|i:int| 0<=i<xs.len() ==> bound(#[trigger] &xs[i]),
    }),
))]
fn materialized(
    expected: usize,
    default_paths: bool,
    overridden: bool,
    rows: Option<Vec<Checkout>>,
) -> bool {
    let Some(rows) = rows else { return false };
    expected > 0 && default_paths && !overridden && rows.len() == expected && all_bound(&rows)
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

#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures
    ok == (same_fields && release && tag@.len()>0 && request@==tag@
        && (input matches Some(s) && s@==tag@)
        && crate::module_page::revision(revision.spec_bytes())
       ),
))]
fn tag_matches(
    same_fields: bool,
    release: bool,
    tag: &str,
    request: &str,
    input: Option<&str>,
    revision: &str,
) -> bool {
    same_fields
        && release
        && !tag.is_empty()
        && request == tag
        && matches!(input,Some(s) if s==tag)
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

    // verus-boundary f9fd924aedda5f1c0e319c881f42d008a0f5b0184af03b9ca34c291395ebfd22 Decode the checked-out package's own Git root, HEAD, raw and effective URL and all changes outside generated Lake build outputs.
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

    // verus-boundary f190a15ee17ecd92c6f4a6efd7a2b8aa0672d60aa6bf55a88de94ac7e9896927 Extract the unique changed direct row and compare the complete residual JSON trees, including declaration order, after removing just the two interchangeable fields.
    fn change(mut a: Pair, mut b: Pair) -> Option<(String, String, String, String)> {
        let left = a.1["packages"].as_array()?;
        let right = b.1["packages"].as_array()?;
        let mut different = left
            .iter()
            .zip(right)
            .enumerate()
            .filter(|(_, (x, y))| x != y);
        let (i, (x, y)) = different.next()?;
        if different.next().is_some() {
            return None;
        }
        let name = x["name"].as_str()?.to_owned();
        let rev = x["rev"].as_str()?.to_owned();
        let url = x["url"].as_str()?.to_owned();
        let mut matches = a.0["require"]
            .as_array()?
            .iter()
            .enumerate()
            .filter(|(_, r)| r["name"] == name);
        let (j, old) = matches.next()?;
        if matches.next().is_some()
            || x["inherited"] != false
            || x["type"] != "git"
            || !x["subDir"].is_null()
            || (old["git"] != url
                && !(old.get("git").is_none()
                    && old["scope"]
                        .as_str()
                        .is_some_and(|s| !s.is_empty() && x["scope"] == s)))
        {
            return None;
        }
        let new = b.0["require"].get(j)?;
        let old_req = old["rev"].as_str()?;
        let new_req = new["rev"].as_str()?;
        let (tag, requested, spelling) = if direct(old_req, input(x)?, &rev) {
            (input(y)??, new_req, input(y)?)
        } else if direct(new_req, input(y)?, &rev) {
            (input(x)??, old_req, input(x)?)
        } else {
            return None;
        };
        let tag = tag.to_owned();
        let request = requested.to_owned();
        let spelling = spelling.map(str::to_owned);
        for pair in [&mut a, &mut b] {
            pair.1["packages"][i].as_object_mut()?.remove("inputRev");
            pair.0["require"][j].as_object_mut()?.remove("rev");
        }
        let release =
            crate::module_page::version(&crate::module_page::runtime::version_fields(&tag));
        tag_matches(a == b, release, &tag, &request, spelling.as_deref(), &rev)
            .then_some((name, url, tag, rev))
    }

    // verus-boundary b215b35bbccb57de4a0b7761e6c98a7e0a8681d57c83950b5ec45dfa82d2d17f Observe Lake's package root, overrides and one physical Git checkout per decoded package row.
    pub(crate) fn ready(lock: &Value, rows: &[Value]) -> bool {
        let overridden = ["LAKE_PKG_URL_MAP", "LAKE_PACKAGES"]
            .iter()
            .any(|s| env::var_os(s).is_some())
            || !matches!(
                Path::new(".lake/package-overrides.json").try_exists(),
                Ok(false)
            );
        let standard = lock["packagesDir"] == ".lake/packages";
        let observations = rows.iter().map(package).collect();
        materialized(rows.len(), standard, overridden, observations)
    }

    // verus-boundary c397bd80f27198aa5356ce379f62d63b7c5cc54f93e900fadd550b819c416325 Read the two TOML checkouts, current package Git observations and the remote tag. Missing I/O is an unavailable alternative. No checkout files are modified.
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
        if !ready(&live, rows) {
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
                clean: true,
            };
            assert!(all_bound(&[good(), good()]));
            assert!(materialized(1, true, false, Some(vec![good()])));
            assert!(!materialized(1, true, false, None));
            assert!(!materialized(2, true, false, Some(vec![good()])));
            assert!(!materialized(1, true, true, Some(vec![good()])));
            assert!(!materialized(1, false, false, Some(vec![good()])));
            for bad in [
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
