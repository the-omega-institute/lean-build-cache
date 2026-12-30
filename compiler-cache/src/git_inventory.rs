//! Enumerate Git paths without consulting installed Tools or opening file bodies.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((regular || (allow_links && link)) && merged && !duplicate)
))]
fn index_entry(
    regular: bool,
    link: bool,
    allow_links: bool,
    merged: bool,
    duplicate: bool,
) -> bool {
    (regular || (allow_links && link)) && merged && !duplicate
}

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
trait Fields:Sized{
    spec fn split(s:Text,sep:char)->Option<(Text,Text)>;
    fn cut(s:&str,sep:char)->(out:Option<(&str,&str)>) ensures match out{
        None=>Self::split(s@,sep)==None && !s@.contains(sep),
        Some((a,b))=>Self::split(s@,sep)==Some((a@,b@)) && s@==a@.push(sep)+b@
            && !a@.contains(sep) && b@.len()<s@.len(),
    };
    fn first(s:&str)->(out:Option<(char,&str)>) ensures match out{
        None=>s@.len()==0,
        Some((c,t))=>s@.len()>0 && c==s@[0] && t@==s@.drop_first(),
    };
    fn control(c:char)->(yes:bool) ensures yes==((c as u32)<32 || 127<=c as u32<=159);
}
spec fn printable(s:Text)->bool decreases s.len(){
    s.len()==0 || (s[0]!='\\' && 32<=s[0] as u32 && !(127<=s[0] as u32<=159) && printable(s.drop_first()))
}
spec fn component(s:Text)->bool{s!=""@ && s!="."@ && s!=".."@}
spec fn components<S:Fields>(s:Text)->bool decreases s.len(){
    match S::split(s,'/'){
        None=>component(s),
        Some((part,tail))=>component(part) && tail.len()<s.len() && components::<S>(tail),
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Fields: Sized {
    fn cut(s: &str, sep: char) -> Option<(&str, &str)>;
    fn first(s: &str) -> Option<(char, &str)>;
    fn control(c: char) -> bool;
}
#[cfg(not(verus_keep_ghost))]
struct Native;
#[cfg(not(verus_keep_ghost))]
impl Fields for Native {
    // verus-boundary 49c9a8b0b3a844df2107986d5c5edd0211937b5b5a6458b85267763fd6334809 Borrow the two slices around the first occurrence of the supplied literal separator.
    fn cut(s: &str, sep: char) -> Option<(&str, &str)> {
        s.split_once(sep)
    }
    // verus-boundary 3a6a1b415a7cdba9b5a629f7e7c3cf44441bca35dd5515c11c3d275e1982a0a0 Borrow one Unicode scalar and the remaining UTF-8 slice from the native iterator.
    fn first(s: &str) -> Option<(char, &str)> {
        let mut chars = s.chars();
        Some((chars.next()?, chars.as_str()))
    }
    // verus-boundary 849720439b762b623876dd83f832ffc80b9aade00922483c6a68692ff5b73bc9 Retain the native Unicode Cc classification, including the C1 controls.
    fn control(c: char) -> bool {
        c.is_control()
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==printable(path@)))]
fn valid_chars<S: Fields>(path: &str) -> bool {
    let mut s = path;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant printable(path@)==printable(s@),
        decreases s@.len(),
    ))]
    loop {
        let Some((c, t)) = S::first(s) else {
            return true;
        };
        if c == '\\' || S::control(c) {
            return false;
        }
        s = t;
    }
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==component(s@)))]
fn valid_part(s: &str) -> bool {
    s != "" && s != "." && s != ".."
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==(printable(path@) && components::<S>(path@))))]
fn valid_path<S: Fields>(path: &str) -> bool {
    if !valid_chars::<S>(path) {
        return false;
    }
    let mut s = path;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant printable(path@),components::<S>(path@)==components::<S>(s@),
        decreases s@.len(),
    ))]
    loop {
        let Some((part, tail)) = S::cut(s, '/') else {
            return valid_part(s);
        };
        if !valid_part(part) {
            return false;
        }
        s = tail;
    }
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn allowed<S:Fields>(meta:Text,links:bool,duplicate:bool)->Option<Text>{
    match S::split(meta,' '){
        None=>None,
        Some((mode,rest))=>{
            let merged=match S::split(rest,' '){None=>false,Some((_,stage))=>stage=="0"@};
            if (mode=="100644"@ || mode=="100755"@ || (links && mode=="120000"@)) && merged && !duplicate{
                Some(mode)
            }else{None}
        }
    }
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures out.deep_view()==allowed::<S>(meta@,links,duplicate)))]
fn tracked_mode<S: Fields>(meta: &str, links: bool, duplicate: bool) -> Option<&str> {
    let (mode, rest) = S::cut(meta, ' ')?;
    // The middle field is opaque. The last field must be exactly "0", with no trailing fields.
    let (_, stage) = S::cut(rest, ' ')?;
    if index_entry(
        mode == "100644" || mode == "100755",
        mode == "120000",
        links,
        stage == "0",
        duplicate,
    ) {
        Some(mode)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn inventory(
    patterns: &[&str],
    allow_links: bool,
) -> Result<std::collections::BTreeMap<String, Option<String>>, Box<dyn std::error::Error>> {
    use std::process::Command;

    let prefix = Command::new("git")
        .args(["rev-parse", "--show-prefix"])
        .output()?;
    if !prefix.status.success() || prefix.stdout != b"\n" {
        return Err("report workspace requires the Git checkout root".into());
    }
    let mut paths = std::collections::BTreeMap::new();
    for tracked in [true, false] {
        let mut git = Command::new("git");
        git.args(["--no-optional-locks", "ls-files", "-z", "--full-name"]);
        if tracked {
            git.arg("--stage");
        } else {
            git.args(["--others", "--exclude-standard"]);
        }
        let output = git.arg("--").args(patterns).output()?;
        if !output.status.success() {
            return Err(String::from_utf8_lossy(&output.stderr).into_owned().into());
        }
        let rows = std::str::from_utf8(&output.stdout)?;
        if !rows.is_empty() && !rows.ends_with('\0') {
            return Err("git emitted an unterminated entry".into());
        }
        for row in rows.split_terminator('\0') {
            let (path, mode) = if tracked {
                let (meta, path) = row.split_once('\t').ok_or("invalid Git entry")?;
                let Some(mode) =
                    tracked_mode::<Native>(meta, allow_links, paths.contains_key(path))
                else {
                    return Err(format!("unsupported index entry: {path}").into());
                };
                (path, Some(mode.to_owned()))
            } else {
                (row, None)
            };
            if !valid_path::<Native>(path) {
                return Err("invalid Git path".into());
            }
            paths.entry(path.to_owned()).or_insert(mode);
        }
    }
    Ok(paths)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn path_rejects_empty_dot_and_parent_segments_without_normalizing_names() {
        for path in [
            "", "/A", "A/", "A//B", ".", "..", "A/./B", "A/..", "../A", r"A\B",
        ] {
            assert!(!valid_path::<Native>(path), "{path:?}");
        }
        for path in [
            ".lean",
            "...",
            "D5/.../A.lean",
            "a/..b",
            ".x/y.",
            " a / b ",
            "a:b",
            "é/路径",
            "💡",
        ] {
            assert!(valid_path::<Native>(path), "{path:?}");
        }
    }
    #[test]
    fn path_checks_unicode_controls_without_rejecting_non_ascii_or_spaces() {
        for code in 0u32..=0xff {
            let c = char::from_u32(code).unwrap();
            let path = format!("A{c}b");
            assert_eq!(
                valid_path::<Native>(&path),
                c != '\\' && !c.is_control(),
                "{code}"
            );
        }
        assert!(valid_path::<Native>("A\u{2028}/B\u{200b}"));
        assert!(!valid_path::<Native>("A/B\u{85}C"));
    }
    #[test]
    fn tracked_mode_requires_exact_stage_zero_but_leaves_the_object_field_opaque() {
        for meta in ["100644 aa 0", "100644  0", "100644 非散列 0"] {
            assert_eq!(tracked_mode::<Native>(meta, false, false), Some("100644"));
        }
        for meta in [
            "",
            "100644",
            "100644 0",
            " 100644 id 0",
            "100644 id",
            "100644 id 0 ",
            "100644 id 00",
            "100644 id 1",
            "100644 id 2",
            "100644 id 3",
            "100644 id  0",
            "100644 id 0 extra",
        ] {
            assert_eq!(tracked_mode::<Native>(meta, true, false), None, "{meta:?}");
        }
    }
    #[test]
    fn tracked_mode_only_allows_regular_modes_or_explicit_links_and_rejects_duplicates() {
        for mode in [
            "100644", "100755", "120000", "160000", "040000", "100600", "120001", "",
        ] {
            let meta = format!("{mode} hash 0");
            for links in [false, true] {
                let expected = matches!(mode, "100644" | "100755") || (links && mode == "120000");
                assert_eq!(
                    tracked_mode::<Native>(&meta, links, false),
                    expected.then_some(mode)
                );
                assert_eq!(tracked_mode::<Native>(&meta, links, true), None);
            }
        }
    }
}
