//! Report utility references and refutation inputs over managed snapshot text.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (previous < next && next <= 4)
))]
fn ordered(previous: u8, next: u8) -> bool {
    previous < next && next <= 4
}

#[cfg_attr(verus_keep_ghost, verus_spec(emit => ensures
    emit == (refutes && claim && result)
))]
fn obligation(refutes: bool, claim: bool, result: bool) -> bool {
    refutes && claim && result
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|j:int| 0 <= j < digits@.len() ==>
        ('0' as u8) <= (#[trigger] digits@[j]) <= ('9' as u8))
))]
pub(crate) fn digits_only(digits: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=digits.len(),forall|j:int|0<=j<i==>('0' as u8)<=(#[trigger] digits@[j])<=('9' as u8),
        decreases digits.len()-i
    ))]
    while i < digits.len() {
        if digits[i] < ('0' as u8) || digits[i] > ('9' as u8) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
type Chunks<'a> = std::str::Split<'a, &'static str>;

#[cfg(verus_keep_ghost)]
verus! {
type Text=Seq<char>;
struct Chunks<'a>{parts:Ghost<Seq<&'a str>>}
spec fn view(r:Option<&str>)->Option<Text>{match r{None=>None,Some(t)=>Some(t@)}}
spec fn after(s:Text,p:Text)->Option<Text>{
    if p.len()<=s.len() && s.take(p.len() as int)==p{Some(s.skip(p.len() as int))}else{None}
}
trait Syntax:Sized{
    spec fn pieces(text:Text,sep:Text)->Seq<Text>;
    spec fn rest(it:&Chunks<'_>)->Seq<Text>;
    fn split<'a>(text:&'a str,sep:&'static str)->(it:Chunks<'a>) ensures Self::rest(&it)==Self::pieces(text@,sep@);
    fn next<'a>(it:&mut Chunks<'a>)->(r:Option<&'a str>) ensures match r{
        None=>Self::rest(old(it)).len()==0,
        Some(t)=>Self::rest(old(it)).len()>0 && t@==Self::rest(old(it))[0] && Self::rest(final(it))==Self::rest(old(it)).drop_first(),
    };
    fn strip<'a>(text:&'a str,p:&str)->(r:Option<&'a str>) ensures view(r)==after(text@,p@);
    fn ends(s:&str,c:char)->(b:bool) ensures b==(s@.len()>0 && s@.last()==c);
    spec fn last_split(s:Text,sep:Text)->Option<Text>;
    fn before_last<'a>(s:&'a str,sep:&str)->(r:Option<&'a str>) ensures view(r)==Self::last_split(s@,sep@);
    spec fn trimmed(t:Text)->Text;
    fn trim(s:&str)->(r:&str) ensures r@==Self::trimmed(s@);
}
spec fn field(lines:Seq<Text>,p:Text)->Option<Text>{
    if lines.len()==0{None}else{after(lines[0],p)}
}
spec fn declaration<S:Syntax>(lines:Seq<Text>)->Option<Text>{
    let gid=field(lines,"/- GID: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let g=field(lines,"   generality: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let b=field(lines,"   mirror-B: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let e=field(lines,"   mirror-E: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let anchors=field(lines,"   anchors: ["@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let utility=field(lines,"   utility: "@);
    let lines=if lines.len()>0{lines.drop_first()}else{lines};
    let tail=field(lines,"   digest: "@);
    match (gid,g,b,e,anchors,tail){
        (Some(id),Some(kind),Some(mb),Some(me),Some(a),Some(t))=>
            if id.len()>0 && (kind=="G"@ || kind=="I"@ || kind=="E"@) && mb.len()>0 && me.len()>0 &&
                a.len()>0 && a.last()==']' && (S::last_split(t," -/"@) matches Some(d) && S::trimmed(d).len()>0)
            {utility}else{None},
        _=>None,
    }
}
}
#[cfg(not(verus_keep_ghost))]
trait Syntax: Sized {
    fn split<'a>(text: &'a str, sep: &'static str) -> Chunks<'a>;
    fn next<'a>(it: &mut Chunks<'a>) -> Option<&'a str>;
    fn strip<'a>(text: &'a str, p: &str) -> Option<&'a str>;
    fn ends(s: &str, c: char) -> bool;
    fn before_last<'a>(s: &'a str, sep: &str) -> Option<&'a str>;
    fn trim(s: &str) -> &str;
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures
    view(out)==field(S::rest(old(lines)),prefix@),
    out.is_some() ==> S::rest(final(lines))==S::rest(old(lines)).drop_first(),
))]
fn line<'a, S: Syntax>(lines: &mut Chunks<'a>, prefix: &str) -> Option<&'a str> {
    S::strip(S::next(lines)?, prefix)
}
#[cfg_attr(verus_keep_ghost,verus_spec(out=>ensures view(out)==declaration::<S>(S::pieces(text@,"\n"@))))]
fn header<S: Syntax>(text: &str) -> Option<&str> {
    let mut lines = S::split(text, "\n");
    let gid = line::<S>(&mut lines, "/- GID: ")?;
    let generality = line::<S>(&mut lines, "   generality: ")?;
    let b = line::<S>(&mut lines, "   mirror-B: ")?;
    let e = line::<S>(&mut lines, "   mirror-E: ")?;
    let anchors = line::<S>(&mut lines, "   anchors: [")?;
    if !S::ends(anchors, ']') {
        return None;
    }
    let utility = line::<S>(&mut lines, "   utility: ")?;
    let tail = line::<S>(&mut lines, "   digest: ")?;
    let digest = S::before_last(tail, " -/")?;
    if !gid.is_empty()
        && (generality == "G" || generality == "I" || generality == "E")
        && !b.is_empty()
        && !e.is_empty()
        && !S::trim(digest).is_empty()
    {
        Some(utility)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::publication_policy::lowercase_hex;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };
    use unicode_general_category::{GeneralCategory, get_general_category};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    struct Native;
    impl Syntax for Native {
        // verus-boundary cae80de5bb1c211ba5f676311c7ddf06f7c7258ad590da50a1e6de41935925ae Borrow the std split iterator over the supplied literal delimiter, retaining empty fields.
        fn split<'a>(text: &'a str, sep: &'static str) -> Chunks<'a> {
            text.split(sep)
        }
        // verus-boundary b7d42a44f7f8bf2fde6230affb7b6ca779831f451c25dd88dfdcf351b4018899 Advance the native iterator once and return its borrowed head, if present.
        fn next<'a>(it: &mut Chunks<'a>) -> Option<&'a str> {
            it.next()
        }
        // verus-boundary 501957f38f86520970b139ac539e94ce7c0e6523f009227a1d2a45ab55af42ab Use the standard library to strip the exact prefix, preserving the suffix verbatim.
        fn strip<'a>(text: &'a str, p: &str) -> Option<&'a str> {
            text.strip_prefix(p)
        }
        // verus-boundary fc98211b47be24a3481473ceef2af35e72d014f4187e16d27614aef63ab8dcd2 Use native str::ends_with on the supplied character.
        fn ends(s: &str, c: char) -> bool {
            s.ends_with(c)
        }
        // verus-boundary c9dcec2c5e221ecdffb63412224f15226279b7eca8b15a15500308e7a52dd1a6 Borrow the left component of the last native delimiter split.
        fn before_last<'a>(s: &'a str, sep: &str) -> Option<&'a str> {
            s.rsplit_once(sep).map(|(left, _)| left)
        }
        // verus-boundary a06d2a096edc4451a11e7cf63a16b5d8a1c69db72a389134a779581268e973b2 Borrow the native Unicode whitespace trim result.
        fn trim(s: &str) -> &str {
            s.trim()
        }
    }
    fn camel(name: &str) -> bool {
        name.as_bytes().first().is_some_and(u8::is_ascii_uppercase)
            && name.bytes().all(|c| c.is_ascii_alphanumeric())
    }

    // The managed parser accepts letters within one UTF-16 code unit.
    fn letter(c: char) -> bool {
        use GeneralCategory::*;
        c.len_utf16() == 1
            && matches!(
                get_general_category(c),
                UppercaseLetter | LowercaseLetter | TitlecaseLetter | ModifierLetter | OtherLetter
            )
    }

    struct Gid<'a> {
        value: &'a str,
        stem: &'a str,
        selector: &'a str,
    }
    impl<'a> Gid<'a> {
        fn parse(value: &'a str) -> Option<Self> {
            let (stem, selector) = value.split_once('.')?;
            let parts: Vec<_> = stem.strip_prefix("D5/")?.split('/').collect();
            let (module, dirs) = parts.split_last()?;
            let (zone, buckets) = dirs.split_first()?;
            let valid = match *zone {
                "S0" | "S1" | "S2" | "S3" | "S4" => {
                    !buckets.is_empty()
                        && buckets.iter().all(|b| camel(b))
                        && buckets.windows(2).all(|w| w[0] != w[1])
                }
                "X_Assumptions" | "X_Certificates" | "X_Frontier" => buckets.is_empty(),
                _ => false,
            };
            if !valid
                || !camel(module)
                || selector.is_empty()
                || !selector
                    .chars()
                    .enumerate()
                    .all(|(i, c)| c == '_' || letter(c) || i > 0 && c.is_ascii_digit())
            {
                return None;
            }
            Some(Self {
                value,
                stem,
                selector,
            })
        }

        fn module(&self) -> String {
            self.stem.replace('/', ".")
        }
    }

    #[derive(Default)]
    struct Utility<'a> {
        references: BTreeSet<String>,
        refutes: bool,
        claim: Option<Gid<'a>>,
        result: Option<Gid<'a>>,
    }
    fn parse(text: &str) -> Option<Utility<'_>> {
        let mut fields = header::<Native>(text)?.split("; ");
        let kind = fields.next()?.strip_prefix("kind=")?;
        if !matches!(
            kind,
            "bounded-enumeration" | "checker" | "numeric-reduction" | "certified-instance"
        ) {
            return None;
        }
        let (basis, target) = fields.next()?.strip_prefix("basis=")?.split_once('=')?;
        let mut utility = Utility {
            refutes: basis == "refutes",
            ..Utility::default()
        };
        match basis {
            "consumer" => {
                utility.references.insert(Gid::parse(target)?.module());
            }
            "refutes" | "terminal" => match target.split_once(':')? {
                ("gid", gid) => {
                    utility.references.insert(Gid::parse(gid)?.module());
                }
                ("atom", raw) if lowercase_hex(raw.as_bytes(), 64) => {}
                ("task", raw)
                    if raw.strip_prefix("D5-T").is_some_and(|digits| {
                        digits.len() == 4 && digits_only(digits.as_bytes())
                    }) => {}
                _ => return None,
            },
            _ => return None,
        }
        let mut previous = 0;
        for field in fields {
            let (name, raw) = field.split_once('=')?;
            let rank = match name {
                "instance" => 1,
                "premises" => 2,
                "result" => 3,
                "claim" => 4,
                _ => return None,
            };
            if !ordered(previous, rank) {
                return None;
            }
            previous = rank;
            if name == "premises" {
                for item in raw.split(',') {
                    utility.references.insert(Gid::parse(item)?.module());
                }
            } else {
                let gid = Gid::parse(raw)?;
                utility.references.insert(gid.module());
                match name {
                    "claim" => utility.claim = Some(gid),
                    "result" => utility.result = Some(gid),
                    _ => {}
                }
            }
        }
        Some(utility)
    }

    pub(crate) fn references(text: &str, root: bool) -> BTreeSet<String> {
        let Some(u) = parse(text) else {
            return BTreeSet::new();
        };
        if root {
            return u.references;
        }
        if obligation(u.refutes, u.claim.is_some(), u.result.is_some()) {
            return u.claim.iter().map(Gid::module).collect();
        }
        BTreeSet::new()
    }

    pub(crate) fn read(files: BTreeMap<String, String>) -> Result<Value> {
        let mut scopes = BTreeMap::new();
        let mut utilities = BTreeMap::new();
        for (path, text) in &files {
            if !(path == "Trureturing.lean" || path.starts_with("D5/") && path.ends_with(".lean")) {
                continue;
            }
            let Some(u) = parse(text) else { continue };
            if !u.references.is_empty() {
                scopes.insert(path, u.references);
            }
            if !obligation(u.refutes, u.claim.is_some(), u.result.is_some()) {
                continue;
            }
            let claim = u.claim.ok_or("missing claim")?;
            let result = u.result.ok_or("missing result")?;
            let source = format!("{}.lean", claim.stem);
            let bytes = files
                .get(&source)
                .ok_or_else(|| format!("missing claim source: {source}"))?;
            let digest = format!("sha256:{:x}", Sha256::digest(bytes.as_bytes()));
            utilities.insert(path,json!({"modulePath":path,"claimGid":claim.value,
                "claimModule":claim.module(),"claimSelector":claim.selector,
                "claimSourcePath":source,"claimSourceSha256":digest,
                "resultGid":result.value,"resultModule":result.module(),"resultSelector":result.selector}));
        }
        Ok(json!({"scope_inputs":scopes,"utilities":utilities}))
    }
    pub fn run(file: &OsStr) -> ExitCode {
        match fs::read(file)
            .map_err(Into::into)
            .and_then(|data| read(serde_json::from_slice(&data)?))
        {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("utility inputs: {e}");
                ExitCode::FAILURE
            }
        }
    }
    #[cfg(test)]
    mod tests {
        use super::*;
        fn document(fields: &str) -> String {
            format!(
                "/- GID: id\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: {fields}\n   digest: bound -/\n"
            )
        }
        #[test]
        fn header_keeps_the_exact_utility_and_the_last_digest_delimiter() {
            for kind in ["G", "I", "E"] {
                let text = document("  x; y  ")
                    .replace("generality: G", &format!("generality: {kind}"))
                    .replace("bound -/", " -/ other -/tail");
                assert_eq!(header::<Native>(&text), Some("  x; y  "));
            }
            assert_eq!(
                header::<Native>(&document("").replace("id", " ").replace("[]", "[a,b]")),
                Some("")
            );
        }
        #[test]
        fn header_rejects_missing_lines_bad_anchors_and_blank_digests() {
            let text = document("value");
            for (old, new) in [
                ("id", ""),
                ("generality: G", "generality: g"),
                ("mirror-B: b", "mirror-B: "),
                ("mirror-E: e", "mirror-E: "),
                ("[]", "[a] "),
                ("   utility: ", "  utility: "),
                ("bound -/", "bound"),
                ("bound", " \u{2003}\t"),
                ("\n", "\r\n"),
            ] {
                assert_eq!(header::<Native>(&text.replace(old, new)), None, "{new:?}");
            }
            for n in 0..7 {
                assert_eq!(
                    header::<Native>(&text.lines().take(n).collect::<Vec<_>>().join("\n")),
                    None
                );
            }
        }
    }
}
