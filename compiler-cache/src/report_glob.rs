//! Case-sensitive FileMap patterns for both report selection and admission.
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
spec fn part(p:Seq<u8>,a:int,b:int)->bool{
    a<b && !(b==a+1 && p[a]==46) && !(b==a+2 && p[a]==46 && p[a+1]==46)
}
spec fn permitted(p:Seq<u8>,a:int,i:int)->bool
    decreases p.len()-i
{
    if i>=p.len(){part(p,a,i)}
    else if p[i]==47{part(p,a,i) && permitted(p,i+1,i+1)}
    else{32<=p[i]<=126 && p[i]!=92 && p[i]!=63 && permitted(p,a,i+1)}
}
spec fn valid(p:Seq<u8>)->bool{
    p.len()>0 && p[0]!=32 && p.last()!=32 && permitted(p,0,0)
}
}
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>
    requires a<=b,b<=p.len(),
    ensures ok==part(p@,a as int,b as int),
))]
fn component(p: &[u8], a: usize, b: usize) -> bool {
    a < b && !(b - a == 1 && p[a] == b'.') && !(b - a == 2 && p[a] == b'.' && p[a + 1] == b'.')
}

// Printable ASCII admits only space as whitespace. Spaces inside the pattern
// are significant, including those next to a path separator.
#[cfg_attr(verus_keep_ghost,verus_spec(ok=>ensures ok==valid(p@)))]
fn safe(p: &[u8]) -> bool {
    let n = p.len();
    if n == 0 || p[0] == b' ' || p[n - 1] == b' ' {
        return false;
    }
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant start<=i<=n, n==p.len(),valid(p@)==permitted(p@,start as int,i as int),
        decreases n-i,
    ))]
    while i < n {
        let b = p[i];
        if b == b'/' {
            if !component(p, start, i) {
                return false;
            }
            start = i + 1;
        } else if b < 32 || b > 126 || b == b'\\' || b == b'?' {
            return false;
        }
        i += 1;
    }
    component(p, start, n)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn matches_glob(pattern: &str, source: &str) -> Result<bool> {
    if !safe(pattern.as_bytes()) {
        return Err(format!("unsafe report_modules pattern {pattern:?}").into());
    }
    // Each row records the source prefixes consumed by the glob so far.
    let source = source.as_bytes();
    let mut ends = vec![false; source.len() + 1];
    let mut next = ends.clone();
    ends[0] = true;
    let mut pattern = pattern.as_bytes();
    while let Some((&literal, rest)) = pattern.split_first() {
        match pattern {
            [b'*', b'*', b'/', rest @ ..] => {
                let mut prefix = false;
                next[0] = ends[0];
                for (i, &b) in source.iter().enumerate() {
                    prefix |= ends[i];
                    next[i + 1] = ends[i + 1] || (prefix && b == b'/');
                }
                pattern = rest;
            }
            [b'*', rest @ ..] => {
                let across_dirs = rest.first() == Some(&b'*');
                next[0] = ends[0];
                for (i, &b) in source.iter().enumerate() {
                    next[i + 1] = ends[i + 1] || (next[i] && (across_dirs || b != b'/'));
                }
                pattern = if across_dirs { &rest[1..] } else { rest };
            }
            _ => {
                next[0] = false;
                for (i, &b) in source.iter().enumerate() {
                    next[i + 1] = ends[i] && literal == b;
                }
                pattern = rest;
            }
        }
        std::mem::swap(&mut ends, &mut next);
    }
    Ok(ends[source.len()])
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn rejects_unsafe_patterns_with_the_original_quoted_input() {
        for p in [
            "", " a", "a ", "/a", "a/", "a//b", ".", "..", "a/./b", "a/../b", "a?b", "a\\b",
            "a\tb", "x\u{7f}", "α", "\u{a0}A",
        ] {
            assert_eq!(
                matches_glob(p, "x").unwrap_err().to_string(),
                format!("unsafe report_modules pattern {p:?}")
            );
        }
    }
    #[test]
    fn printable_literals_preserve_case_spaces_and_component_boundaries() {
        for p in ["a b", "a / b", "...", "a/.../b", ".a", "~/[A].lean", "!"] {
            assert!(matches_glob(p, p).unwrap());
        }
        assert!(!matches_glob("Root/[Leaf].lean", "Root/L.lean").unwrap());
        assert!(!matches_glob("Root/Leaf.lean", "root/Leaf.lean").unwrap());
    }
}
