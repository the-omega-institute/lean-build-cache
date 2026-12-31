//! Release notes for verified compiler and report indexes.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == ((current_title && current_body) || (old_title && (old_body || old_without_link)))
))]
fn keep_page(
    current_title: bool,
    current_body: bool,
    old_title: bool,
    old_body: bool,
    old_without_link: bool,
) -> bool {
    (current_title && current_body) || (old_title && (old_body || old_without_link))
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count <= total, count <= limit, count == total || count == limit
))]
fn visible(total: usize, limit: usize) -> usize {
    if total < limit { total } else { limit }
}

// The manifest adapter supplies the original strip_prefix / split_once /
// split projections. A fourth component suffices to reject a longer stem.
struct Version<'a> {
    prefixed: bool,
    components: [&'a [u8]; 3],
    extra: bool,
    tag: Option<&'a [u8]>,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn component(bytes: Seq<u8>, tag: bool) -> bool {
    bytes.len() > 0 && forall|j:int| 0 <= j < bytes.len() ==> (
        48 <= (#[trigger] bytes[j]) <= 57 ||
        (tag && (65 <= bytes[j] <= 90 || 97 <= bytes[j] <= 122 || bytes[j] == 45 || bytes[j] == 46))
    )
}

spec fn release(v: &Version) -> bool {
    v.prefixed && (match v.tag { Some(t) => component(t@,true), None => true })
    && !v.extra
    && forall|j:int| 0 <= j < 3 ==> component((#[trigger] v.components@[j])@,false)
}

pub(crate) open spec fn revision(bytes: Seq<u8>) -> bool {
    bytes.len() == 40 && forall|j:int| 0 <= j < 40 ==>
        (48 <= (#[trigger] bytes[j]) <= 57 || 97 <= bytes[j] <= 102)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == component(bytes@,tag),
))]
fn version_component(bytes: &[u8], tag: bool) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i <= bytes.len(), bytes.len() > 0,
            forall|j:int| 0 <= j < i ==> (
                48 <= (#[trigger] bytes@[j]) <= 57 ||
                (tag && (65 <= bytes@[j] <= 90 || 97 <= bytes@[j] <= 122 || bytes@[j] == 45 || bytes@[j] == 46))
            ),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        let digit = b'0' <= b && b <= b'9';
        if !(digit
            || tag && (b'A' <= b && b <= b'Z' || b'a' <= b && b <= b'z' || b == b'.' || b == b'-'))
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == release(v)))]
fn version(v: &Version) -> bool {
    if !v.prefixed {
        return false;
    }
    if let Some(tag) = v.tag {
        if !version_component(tag, true) {
            return false;
        }
    }
    let parts = &v.components;
    !v.extra
        && version_component(parts[0], false)
        && version_component(parts[1], false)
        && version_component(parts[2], false)
}

#[cfg_attr(verus_keep_ghost,verus_spec(result => ensures
    !objects ==> result == Err::<usize,&str>("invalid package"),
    result is Ok ==> objects && result->Ok_0 < names.len() &&
        names@[result->Ok_0 as int]@ == "mathlib".spec_bytes() &&
        forall|j:int| 0 <= j < names.len() && j != result->Ok_0 ==>
            (#[trigger] names@[j])@ != "mathlib".spec_bytes(),
    objects && result is Err ==> result == Err::<usize,&str>("expected one mathlib package"),
))]
fn lock_index(objects: bool, names: &[&[u8]]) -> Result<usize, &'static str> {
    if !objects {
        return Err("invalid package");
    }
    match crate::publication_policy::resolved_mathlib(names) {
        Some(i) => Ok(i),
        None => Err("expected one mathlib package"),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(result => ensures
    result.is_ok() == (revision(rev@) && (release(parts) || input@ == rev@)),
    !revision(rev@) ==> result == Err::<(),&str>("invalid mathlib revision"),
    revision(rev@) && !release(parts) && input@ != rev@ ==> result == Err::<(),&str>("expected a mathlib release version"),
))]
fn validate_mathlib(rev: &[u8], input: &[u8], parts: &Version) -> Result<(), &'static str> {
    if !crate::publication_policy::commit_id(rev) {
        return Err("invalid mathlib revision");
    }
    if !version(parts) && !crate::publication_policy::approved_producer(input, rev) {
        return Err("expected a mathlib release version");
    }
    Ok(())
}

// This is a partition and shard filename prefix, never a revision or a release.
// It cannot collide with a validated commit or a v-prefixed Mathlib release.
const NO_PACKAGES: &str = "no-packages";

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires observe.requires(()),
    ensures
        !compiler || count != Some(0usize) ==> out == Ok::<Option<&str>,E>(None),
        compiler && count == Some(0usize) ==> match out {
            Ok(Some(key)) => key@ == "no-packages"@ && observe.ensures((),Ok((false,0usize))),
            Ok(None) => false,
            Err(e) => observe.ensures((),Err(e)) || (e == invalid &&
                exists |facts:(bool,usize)| #[trigger] observe.ensures((),Ok(facts))
                    && (facts.0 || facts.1 != 0)),
        },
))]
fn standalone<E, F: FnOnce() -> Result<(bool, usize), E>>(
    compiler: bool,
    count: Option<usize>,
    observe: F,
    invalid: E,
) -> Result<Option<&'static str>, E> {
    if !compiler || !matches!(count, Some(0)) {
        return Ok(None);
    }
    let (executable_config, requirements) = observe()?;
    if executable_config || requirements != 0 {
        return Err(invalid);
    }
    Ok(Some(NO_PACKAGES))
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    match standalone {
        Some(id) => out == Ok::<&str,&str>(id),
        None => match resolved {
            Some(rev) => if revision(rev.spec_bytes()) { out == Ok::<&str,&str>(rev) }
                else { out == Err::<&str,&str>("invalid resolved mathlib revision") },
            None => out == Err::<&str,&str>("invalid resolved mathlib revision"),
        },
    },
))]
pub(crate) fn compiler_revision<'a>(
    standalone: Option<&'a str>,
    resolved: Option<&'a str>,
) -> Result<&'a str, &'static str> {
    if let Some(key) = standalone {
        return Ok(key);
    }
    if let Some(rev) = resolved {
        if crate::publication_policy::commit_id(rev.as_bytes()) {
            return Ok(rev);
        }
    }
    Err("invalid resolved mathlib revision")
}

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    requires locked.requires(()),
    ensures match standalone {
        Some(id) => out matches Ok((rev, prefix)) && rev@ == id@ && prefix@ == id@,
        None => locked.ensures((),out),
    },
))]
fn publication_pair<E, F: FnOnce() -> Result<(String, String), E>>(
    standalone: Option<&str>,
    locked: F,
) -> Result<(String, String), E> {
    match standalone {
        Some(key) => Ok((key.to_string(), key.to_string())),
        None => locked(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out == if same && rev@ != "no-packages"@ { Some(input) } else { None },
))]
fn release_label(rev: &str, input: String, same: bool) -> Option<String> {
    if same && rev != NO_PACKAGES {
        Some(input)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn groups(value:usize, right:nat) -> Seq<char>
    decreases value
{
    let leading = if value<10 {Seq::empty()} else {
        let more=groups(value/10,((right+1)%3) as nat);
        if right%3==2 {more.push(',')} else {more}
    };
    leading.push(((48+value%10) as u8) as char)
}
spec fn uppercase(n:u8)->char {
    (if n<10 {(48+n) as u8} else {(55+n) as u8}) as char
}
spec fn escaped(bytes:Seq<u8>,end:nat)->Seq<char>
    decreases end
{
    if end==0 {Seq::empty()} else {
        let prev=escaped(bytes,(end-1) as nat);
        let c=bytes[end-1];
        if 65<=c<=90 || 97<=c<=122 || 48<=c<=57 || c==45 || c==46 || c==95 || c==126 || c==47 {
            prev.push(c as char)
        } else {prev.push('%').push(uppercase(c/16)).push(uppercase(c%16))}
    }
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(text=>
    requires right<=2,
    ensures text@==groups(value,right as nat),
    decreases value,
))]
fn decimal_group(value: usize, right: u8) -> String {
    let mut text = if value < 10 {
        String::new()
    } else {
        let mut prefix = decimal_group(value / 10, (right + 1) % 3);
        if right == 2 {
            prefix.push(',');
        }
        prefix
    };
    text.push((b'0' + (value % 10) as u8) as char);
    text
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==groups(value,0)))]
fn grouped(value: usize) -> String {
    decimal_group(value, 0)
}

#[cfg_attr(verus_keep_ghost,verus_spec(c=>requires n<16,ensures c==uppercase(n)))]
fn hex(n: u8) -> char {
    (if n < 10 { n + b'0' } else { n + 55 }) as char
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out@==escaped(name.spec_bytes(),name.spec_bytes().len())))]
fn quote(name: &str) -> String {
    let bytes = name.as_bytes();
    let mut encoded = String::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=bytes.len(),encoded@==escaped(bytes@,i as nat),
        decreases bytes.len()-i,
    ))]
    while i < bytes.len() {
        let b = bytes[i];
        match b {
            b'0'..=b'9' | b'A'..=b'Z' | b'a'..=b'z' | b'-' | b'.' | b'_' | b'~' | b'/' => {
                encoded.push(b as char)
            }
            _ => {
                encoded.push('%');
                encoded.push(hex(b / 16));
                encoded.push(hex(b % 16));
            }
        }
        i += 1;
    }
    encoded
}

struct Page {
    title: String,
    navigation: String,
    content: String,
}
impl Page {
    #[cfg_attr(verus_keep_ghost,verus_spec(text=>ensures text@==
        if self.navigation@.len()==0 { self.content@ } else { self.navigation@+" · "@+self.content@ }
    ))]
    fn body(&self) -> String {
        if self.navigation.is_empty() {
            return self.content.clone();
        }
        let mut text = self.navigation.clone();
        text.push_str(" · ");
        text.push_str(&self.content);
        text
    }
}


#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde_json::Value;
    use std::{collections::BTreeMap, error::Error, fmt::Write, fs, path::Path};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    // verus-boundary 824c631839f6c93523f420425a43c278bf6bb184af48d0f05ee8a0b8ccd26b0b Split the input at its v prefix, first hyphen and dots, reporting any fourth part. version checks the observed bytes and arity.
    fn version_fields(input: &str) -> Version<'_> {
        let v = input.strip_prefix('v');
        let data = v.unwrap_or_default();
        let (stem, tag) = data
            .split_once('-')
            .map_or((data, None), |(s, t)| (s, Some(t.as_bytes())));
        let mut parts = stem.split('.');
        Version {
            prefixed: v.is_some(),
            tag,
            components: std::array::from_fn(|_| parts.next().unwrap_or_default().as_bytes()),
            extra: parts.next().is_some(),
        }
    }

    #[derive(serde::Deserialize)]
    struct Requirements {
        #[serde(default)]
        require: Vec<toml::Value>,
    }

    // verus-boundary 097891dcb80e0624932a2522d5a6eef7e2f255d742132ed489fbed36fc51a39a Read the TOML requirement count and executable Lake configuration presence for standalone.
    pub(crate) fn standalone_partition(
        root: &Path,
        compiler: bool,
        count: Option<usize>,
    ) -> Result<Option<&'static str>> {
        standalone(
            compiler,
            count,
            || {
                let config: Requirements =
                    toml::from_str(&fs::read_to_string(root.join("lakefile.toml"))?)?;
                Ok((
                    root.join("lakefile.lean").try_exists()?,
                    config.require.len(),
                ))
            },
            "empty manifest cannot resolve Lake dependencies".into(),
        )
    }

    // verus-boundary 8b2d5222a03b978b009848c60ec001be9676cc00b0b7d03c7493107f708d2412 Forward the original report reader to the Mathlib-only form of publication_lock.
    pub(crate) fn mathlib() -> Result<Option<(String, String)>> {
        publication_lock(false)
    }

    // verus-boundary adf2665bae8f570bab6150a7697623ef80483b072e39dafec343883818848d36 Observe the manifest file and JSON array length, then supply the original lock reader to publication_pair.
    pub(crate) fn publication_lock(compiler: bool) -> Result<Option<(String, String)>> {
        let path = Path::new("lake-manifest.json");
        if !path.is_file() {
            return Ok(None);
        }
        let manifest: Value = serde_json::from_slice(&fs::read(path)?)?;
        let count = manifest["packages"].as_array().map(Vec::len);
        let standalone = standalone_partition(Path::new("."), compiler, count)?;
        publication_pair(standalone, || locked_mathlib(&manifest)).map(Some)
    }

    // verus-boundary 86230cb8a608439eb2123b7d689f431c817b24bc5097c46a68b900f1710d86ca Decode package objects, names, rev and inputRev with serde_json. lock_index and validate_mathlib decide acceptance.
    fn locked_mathlib(manifest: &Value) -> Result<(String, String)> {
        let packages = manifest["packages"]
            .as_array()
            .ok_or("missing manifest packages")?;
        let names: Vec<_> = packages
            .iter()
            .map(|p| p["name"].as_str().unwrap_or_default().as_bytes())
            .collect();
        let package = &packages[lock_index(packages.iter().all(Value::is_object), &names)?];
        let rev = package["rev"].as_str().unwrap_or_default();
        let input = package["inputRev"].as_str().unwrap_or_default();
        validate_mathlib(rev.as_bytes(), input.as_bytes(), &version_fields(input))?;
        Ok((rev.to_owned(), input.to_owned()))
    }

    #[cfg(test)]
    #[test]
    fn mathlib_allows_only_the_resolved_commit_or_release() {
        use serde_json::json;
        let rev = "b".repeat(40);
        let mut lock = json!({"packages":[
            {"name":"other"}, {"name":"mathlib", "rev":rev, "inputRev":rev}
        ]});
        for input in [&rev[..], "v4.35.0", "v4.35.0-rc.1", "v1.0.0-RC-2"] {
            lock["packages"][1]["inputRev"] = json!(input);
            assert_eq!(
                locked_mathlib(&lock).unwrap(),
                (rev.clone(), input.to_owned())
            );
        }
        for input in [
            "main",
            "",
            "4.34.1",
            "v1..2",
            "v1.2",
            "v1.2.3.4",
            "v1.2.3-",
            "v1.2.3-a_b",
            "v1.2.3-β",
            &rev[..39],
            &"a".repeat(40),
            &rev.to_uppercase(),
        ] {
            lock["packages"][1]["inputRev"] = json!(input);
            assert!(locked_mathlib(&lock).is_err(), "{input}");
        }
        lock["packages"][1]["inputRev"] = json!(rev);
        lock["packages"][1]["rev"] = json!("main");
        assert!(locked_mathlib(&lock).is_err());
        lock["packages"][1]["rev"] = json!(rev);
        lock["packages"][0] = lock["packages"][1].clone();
        assert!(locked_mathlib(&lock).is_err());
        assert!(locked_mathlib(&json!({"packages":[]})).is_err());
    }

    #[cfg(test)]
    #[test]
    fn no_packages_requires_an_explicit_empty_compiler_lock() {
        for (compiler, count) in [(false, Some(0)), (true, None), (true, Some(1))] {
            assert_eq!(standalone(compiler, count, || panic!(), "bad"), Ok(None));
        }
        for facts in [(true, 0), (false, 1)] {
            assert_eq!(standalone(true, Some(0), || Ok(facts), "bad"), Err("bad"));
        }
        let id = standalone(true, Some(0), || Ok((false, 0)), "bad").unwrap();
        let (rev, prefix) = publication_pair::<(), _>(id, || panic!()).unwrap();
        assert_eq!(rev, "no-packages");
        assert_eq!(compiler_revision(id, None), Ok(rev.as_str()));
        assert!(compiler_revision(None, Some(&rev)).is_err());
        assert_eq!(release_label(&rev, prefix, true), None);
        assert_eq!(publication_pair(None, || Err("invalid")), Err("invalid"));
    }

    // verus-boundary 79e25a126832f09ac8584468322f8f53fed5c23134aa0341485f34a177b66b27 Read the local lock and project the compiler kind and revision equality from the index for release_label.
    fn checkout(index: &Value) -> Result<Option<String>> {
        let lock = publication_lock(index["kind"] == "compiler")?;
        Ok(lock.and_then(|(rev, input)| release_label(&rev, input, index["mathlib"] == rev)))
    }

    // Callers have checked the root and each owner against the source-tag grammar.
    fn render(index: &Value, report: bool, checkout: Option<&str>, old: bool) -> Result<Page> {
        let tag = index["version"].as_str().ok_or("missing version")?;
        let source = index["source"].as_str().ok_or("missing source")?;
        let short = &source[..8];
        let mut release = checkout;
        let mut current = Vec::new();
        let mut reused = BTreeMap::new();
        let shards = index["shards"].as_object().ok_or("missing shards")?;
        let prefix = format!("{tag}-part-");
        for (i, (name, row)) in shards.iter().enumerate() {
            let owner = row["version"].as_str().ok_or("missing shard tag")?;
            if owner == tag || owner.starts_with(&prefix) {
                current.push(row)
            } else {
                reused.entry(owner).or_insert((0usize, i)).0 += 1;
            }
            let key = if row.get("assembly").is_some() {
                "key"
            } else {
                "asset"
            };
            let file = row[key].as_str().ok_or("missing shard file")?;
            let file = file.strip_suffix("-report").unwrap_or(file);
            let candidate = file
                .strip_suffix(&format!("-{name}.tar.gz"))
                .unwrap_or(file);
            if version(&version_fields(candidate)) {
                release = Some(candidate)
            }
        }
        let product = match (report, old) {
            (true, false) => "Lean module report",
            (false, false) => "Lean compilation cache",
            (true, true) => "Lean 模块报告",
            (false, true) => "Lean 编译缓存",
        };
        let mathlib = release
            .map(|v| format!(" · mathlib {v}"))
            .unwrap_or_default();
        let title = format!("{product}{mathlib} · {short}");
        let base = format!("https://github.com/{}", crate::publication_policy::REPO);
        let link = format!("{base}/releases/download/{tag}/index.json");
        let (truth, download, tree) = if old {
            (
                "下载最新 Truth 与 DAG",
                "下载完整索引（index.json）",
                "查看源码",
            )
        } else {
            (
                "Download the latest Truth snapshot and DAG",
                "Download the full index (index.json)",
                "View source ",
            )
        };
        let navigation = if !report && option_env!("LEAN_CACHE_REPOSITORY").is_some() {
            String::new()
        } else {
            format!("[{truth}]({base}/releases/latest)")
        };
        let source_link = if old {
            format!("{tree}（{short}）")
        } else {
            format!("{tree}({short})")
        };
        let mut content =
            format!("[{download}]({link}) · [{source_link}]({base}/tree/{source})\n\n");
        let targets = grouped(index["targets"].as_object().ok_or("missing targets")?.len());
        let total = grouped(shards.len());
        let here = grouped(current.len());
        let history = grouped(shards.len() - current.len());
        if old {
            write!(
                content,
                "覆盖 **{targets}** 个模块，共 **{total}** 个分片。本版发布 **{here}** 个，复用历史分片 **{history}** 个。"
            )?;
        } else {
            write!(
                content,
                "**{targets}** modules across **{total}** shards. This release publishes **{here}** and reuses **{history}** from earlier releases."
            )?;
        }
        if !current.is_empty() {
            content.push_str(if old {
                "\n\n### 本版下载\n\n| 文件 | 模块数 | 压缩大小 |"
            } else {
                "\n\n### Downloads for this release\n\n| File | Modules | Compressed size |"
            });
            content.push_str("\n| --- | ---: | ---: |");
            let shown = visible(current.len(), 32);
            for row in &current[..shown] {
                let asset = row["asset"].as_str().ok_or("missing asset")?;
                let owner = row["version"].as_str().ok_or("missing owner")?;
                let size = row["bytes"].as_u64().ok_or("missing size")? as f64 / 1048576.0;
                let formatted = format!("{size:.2}");
                let (whole, fraction) =
                    formatted.split_once('.').ok_or("invalid compressed size")?;
                let size = grouped(whole.parse()?);
                let count = grouped(row["members"].as_array().ok_or("missing members")?.len());
                write!(
                    content,
                    "\n| [{asset}]({base}/releases/download/{owner}/{}) | {count} | {size}.{fraction} MiB |",
                    quote(asset)
                )?;
            }
            if current.len() > shown {
                let n = grouped(current.len() - shown);
                if old {
                    write!(
                        content,
                        "\n\n其余 {n} 个本版分片可通过[完整索引]({link})定位。"
                    )?
                } else {
                    write!(
                        content,
                        "\n\nSee the [full index]({link}) for the remaining {n} shards."
                    )?
                }
            }
        }
        if !reused.is_empty() {
            content.push_str(if old {
                "\n\n### 历史分片来源\n\n| Release | 复用分片数 |"
            } else {
                "\n\n### Sources of reused shards\n\n| Release | Reused shards |"
            });
            content.push_str("\n| --- | ---: |");
            let mut sources: Vec<_> = reused.into_iter().collect();
            sources.sort_unstable_by_key(|(_, (count, order))| (std::cmp::Reverse(*count), *order));
            let shown = visible(sources.len(), 16);
            for (owner, (n, _)) in &sources[..shown] {
                let part = owner
                    .split_once("-part-")
                    .map(|(_, p)| format!(" / part {p}"))
                    .unwrap_or_default();
                write!(
                    content,
                    "\n| [{}{part}]({base}/releases/tag/{owner}) | {} |",
                    &owner[13..21],
                    grouped(*n)
                )?;
            }
            if sources.len() > shown {
                let n = grouped(sources.len() - shown);
                if old {
                    write!(content, "\n\n其余 {n} 个来源见[完整索引]({link})。")?
                } else {
                    write!(
                        content,
                        "\n\nSee the [full index]({link}) for the remaining {n} source releases."
                    )?
                }
            }
        }
        content.push_str(if old{"\n\n按模块下载时，在索引中查 `targets[模块].shard`，再用 `shards[分片].version` 和 `.asset` 定位文件。"}
            else{"\n\nTo download a module, find `targets[module].shard` in the index. Use `shards[shard].version` and `.asset` to locate its file."});
        Ok(Page {
            title,
            navigation,
            content,
        })
    }

    #[cfg(test)]
    #[test]
    fn compiler_links_belong_to_the_bound_repository() {
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}");
        let input = serde_json::json!({"version":tag,"source":source,"shards":{},"targets":{}});
        let repo = crate::publication_policy::REPO;
        for old in [false, true] {
            let page = render(&input, false, None, old).unwrap().body();
            assert!(page.contains(&format!(
                "https://github.com/{repo}/releases/download/{tag}/index.json"
            )));
            assert!(page.contains(&format!("https://github.com/{repo}/tree/{source}")));
            assert_eq!(
                page.contains("Truth"),
                option_env!("LEAN_CACHE_REPOSITORY").is_none()
            );
            assert_eq!(
                page.contains("/releases/latest"),
                option_env!("LEAN_CACHE_REPOSITORY").is_none()
            );
            assert!(page.starts_with('['));
        }
    }

    #[cfg(test)]
    #[test]
    fn report_overflow_preserves_published_pages() {
        use serde_json::json;
        use sha2::{Digest, Sha256};
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}-report");
        let mut shards = json!({});
        for i in 0..52 {
            let owner = match i {
                1 => tag.clone(),
                0..34 => format!("{tag}-part-2"),
                _ => format!("lean-modules-{:040x}-report-part-3", i % 17),
            };
            shards[i.to_string()] = json!({"members":["A"],"version":owner,"asset":format!("foo x+{i}π"),"bytes":1400000000+i});
        }
        shards["1"]["assembly"] = json!(true);
        shards["1"]["key"] = json!("v4.36.0-rc.1-1.tar.gz-report");
        let index =
            json!({"source":source,"version":tag,"shards":shards,"targets":{},"kind":"report"});
        let page = render(&index, true, Some("v4.33.0"), false).unwrap();
        let legacy = render(&index, true, Some("v4.33.0"), true).unwrap();
        assert_eq!(
            page.title,
            "Lean module report · mathlib v4.36.0-rc.1 · aaaaaaaa"
        );
        assert_eq!(
            legacy.title,
            "Lean 模块报告 · mathlib v4.36.0-rc.1 · aaaaaaaa"
        );
        // Byte identities from the Tools release_page renderer at 48c0fad3d406.
        for (title, body, hash) in [
            (
                &page.title,
                page.body(),
                "8c22689eb6687db631d71c7b0f614ab83d8b18242d3cf52726a1030bd6ce5ea2",
            ),
            (
                &legacy.title,
                legacy.body(),
                "b9af5b1242d2ae49870a9593d4e7fa1c3604a5d285aae52ccde7e392f1752740",
            ),
            (
                &legacy.title,
                legacy.content,
                "2d50de06a2441387b90e69fc25451050ca477120899a32139cb49a3db44c7a07",
            ),
        ] {
            assert_eq!(format!("{:x}", Sha256::digest(body.as_bytes())), hash);
            let stored = json!({"name":title,"body":body});
            assert!(update(&index, &stored, true).unwrap().is_none());
        }
        assert!(
            update(&index, &json!({"name":legacy.title,"body":"stale"}), true)
                .unwrap()
                .is_some()
        );
    }

    pub(crate) fn update(
        index: &Value,
        release: &Value,
        report: bool,
    ) -> Result<Option<(String, String)>> {
        let version = checkout(index)?;
        let page = render(index, report, version.as_deref(), false)?;
        let body = page.body();
        let old = if release["name"]
            .as_str()
            .is_some_and(|s| s.starts_with("Lean 编译缓存 · ") || s.starts_with("Lean 模块报告 · "))
        {
            Some(render(index, report, version.as_deref(), true)?)
        } else {
            None
        };
        let keep = keep_page(
            release["name"] == page.title,
            release["body"] == body,
            old.as_ref().is_some_and(|p| release["name"] == p.title),
            old.as_ref().is_some_and(|p| release["body"] == p.body()),
            old.as_ref().is_some_and(|p| release["body"] == p.content),
        );
        Ok((!keep).then_some((page.title, body)))
    }

    #[cfg(test)]
    #[test]
    fn page_groups_decimal_triples_from_the_right() {
        for (n, s) in [
            (0, "0"),
            (7, "7"),
            (999, "999"),
            (1000, "1,000"),
            (10_003, "10,003"),
            (999_999, "999,999"),
            (1_000_000, "1,000,000"),
            (12_345_678, "12,345,678"),
        ] {
            assert_eq!(grouped(n), s);
        }
        let digits = usize::MAX.to_string();
        let mut parts: Vec<_> = digits
            .as_bytes()
            .rchunks(3)
            .map(|s| std::str::from_utf8(s).unwrap())
            .collect();
        parts.reverse();
        assert_eq!(grouped(usize::MAX), parts.join(","));
    }
    #[cfg(test)]
    #[test]
    fn page_escapes_utf8_bytes_with_uppercase_hex_and_keeps_slashes() {
        assert_eq!(quote(""), "");
        assert_eq!(
            quote("aZ09-._~/ π+%?#\n🎯"),
            "aZ09-._~/%20%CF%80%2B%25%3F%23%0A%F0%9F%8E%AF"
        );
        for b in 0..=127u8 {
            let s = (b as char).to_string();
            let expected = if b.is_ascii_alphanumeric() || b"-._~/".contains(&b) {
                s.clone()
            } else {
                format!("%{b:02X}")
            };
            assert_eq!(quote(&s), expected);
        }
    }
    #[cfg(test)]
    #[test]
    fn page_joins_only_nonempty_navigation_without_trimming() {
        for (navigation, content, expected) in [
            ("", "text\n", "text\n"),
            (" ", "", "  · "),
            ("Go", " 源", "Go ·  源"),
        ] {
            let p = Page {
                title: "ignored".into(),
                navigation: navigation.into(),
                content: content.into(),
            };
            assert_eq!(p.body(), expected);
        }
    }
}
