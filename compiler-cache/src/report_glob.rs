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

#[derive(Clone, Copy)]
enum Token {
    Dirs,
    Star(bool),
    Byte(u8),
}

#[cfg(verus_keep_ghost)]
verus! {
type Bytes=Seq<u8>;
type States=Seq<bool>;
spec fn token(p:Bytes)->(Token,int){
    if p[0]!=42{(Token::Byte(p[0]),1)}
    else if p.len()<2 || p[1]!=42{(Token::Star(false),1)}
    else if p.len()>2 && p[2]==47{(Token::Dirs,3)}
    else{(Token::Star(true),2)}
}
spec fn earlier(a:States,j:int)->bool{
    exists|k:int|0<=k<j && #[trigger] a[k]
}
// A state is the set of all source prefixes matched so far. **/ may
// consume nothing, or end immediately after any subsequent slash.
spec fn reached(t:Token,x:Bytes,a:States,j:int)->bool
    decreases j
{
    if j<=0{!(t is Byte) && a[0]}
    else{match t{
        Token::Dirs=>a[j] || (x[j-1]==47 && earlier(a,j)),
        Token::Star(across)=>a[j] || ((across || x[j-1]!=47) && reached(t,x,a,j-1)),
        Token::Byte(b)=>a[j-1] && x[j-1]==b,
    }}
}
spec fn advance(t:Token,x:Bytes,a:States)->States{
    Seq::new(x.len()+1,|j:int|reached(t,x,a,j))
}
spec fn accepts(p:Bytes,x:Bytes,a:States)->bool
    decreases p.len()
{
    if p.len()==0{a[x.len() as int]}
    else{
        let (t,width)=token(p);
        accepts(p.skip(width),x,advance(t,x,a))
    }
}
spec fn initial(x:Bytes)->States{Seq::new(x.len()+1,|j:int|j==0)}
pub(crate) closed spec fn recognized(p:Bytes,x:Bytes)->Option<bool>{
    if valid(p){Some(accepts(p,x,initial(x)))}else{None}
}
}

#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires p.len()>0,
    ensures (out.0,out.1 as int)==token(p@),0<out.1<=p.len(),
))]
fn consume(p: &[u8]) -> (Token, usize) {
    if p[0] != b'*' {
        (Token::Byte(p[0]), 1)
    } else if p.len() < 2 || p[1] != b'*' {
        (Token::Star(false), 1)
    } else if p.len() >= 3 && p[2] == b'/' {
        (Token::Dirs, 3)
    } else {
        (Token::Star(true), 2)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(
    requires ends.len()==source.len()+1,old(next).len()==ends.len(),
    ensures final(next)@==advance(t,source@,ends@),
))]
fn step(t: Token, source: &[u8], ends: &[bool], next: &mut [bool]) {
    next[0] = !matches!(t, Token::Byte(_)) && ends[0];
    let mut prefix = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant i<=source.len(),ends.len()==source.len()+1,next.len()==ends.len(),
            t is Dirs ==> prefix==earlier(ends@,i as int),
            forall|k:int|0<=k<=i ==> #[trigger] next@[k]==reached(t,source@,ends@,k),
        decreases source.len()-i,
    ))]
    while i < source.len() {
        let b = source[i];
        let hit = match t {
            Token::Dirs => {
                prefix |= ends[i];
                #[cfg(verus_keep_ghost)]
                proof! {assert(earlier(ends@,i+1)==prefix);}
                ends[i + 1] || (prefix && b == b'/')
            }
            Token::Star(across) => ends[i + 1] || (next[i] && (across || b != b'/')),
            Token::Byte(literal) => ends[i] && literal == b,
        };
        next[i + 1] = hit;
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(next@,advance(t,source@,ends@));}
}

// An addressable Rust str fits in isize::MAX bytes. The extra position is
// the empty prefix, not a bound on authored paths.
#[cfg_attr(verus_keep_ghost,verus_spec(out=>
    requires source.len()<usize::MAX,
    ensures out==recognized(p@,source@),
))]
pub(crate) fn evaluate(p: &[u8], source: &[u8]) -> Option<bool> {
    if !safe(p) {
        return None;
    }
    let mut ends = vec![false; source.len() + 1];
    let mut next = ends.clone();
    ends[0] = true;
    #[cfg(verus_keep_ghost)]
    proof! {vstd::assert_seqs_equal!(ends@,initial(source@));}
    let mut pattern = p;
    #[cfg_attr(verus_keep_ghost,verus_spec(
        invariant ends.len()==source.len()+1,next.len()==ends.len(),
            recognized(p@,source@)==Some(accepts(pattern@,source@,ends@)),
        decreases pattern.len(),
    ))]
    while !pattern.is_empty() {
        let (t, width) = consume(pattern);
        step(t, source, &ends, &mut next);
        pattern = &pattern[width..];
        std::mem::swap(&mut ends, &mut next);
    }
    Some(ends[source.len()])
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 94e4ddc7a1fb5a96fd2d66ceb59df3d25df204bedcaceab1f59ecfab88a2779f Borrow native str bytes and format the original quoted error for a rejected pattern.
pub(crate) fn matches_glob(pattern: &str, source: &str) -> Result<bool> {
    evaluate(pattern.as_bytes(), source.as_bytes())
        .ok_or_else(|| format!("unsafe report_modules pattern {pattern:?}").into())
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
    #[test]
    fn single_star_stays_inside_one_component_and_allows_empty_bytes() {
        for (path, accepted) in [
            ("R/.lean", true),
            ("R/α.lean", true),
            ("R/a/b.lean", false),
            ("R/a.LEAN", false),
        ] {
            assert_eq!(matches_glob("R/*.lean", path).unwrap(), accepted);
        }
        assert!(matches_glob("*", "").unwrap());
        assert!(!matches_glob("*", "/").unwrap());
        assert!(matches_glob("a*b*c", "abc").unwrap());
    }
    #[test]
    fn directory_glob_keeps_zero_segments_and_requires_a_boundary_after_consumption() {
        for (path, accepted) in [
            ("Leaf", true),
            ("a/Leaf", true),
            ("a/b/Leaf", true),
            ("aLeaf", false),
            ("a/leaf", false),
        ] {
            assert_eq!(matches_glob("**/Leaf", path).unwrap(), accepted);
        }
        assert!(matches_glob("Dir/**/Leaf", "Dir/Leaf").unwrap());
        assert!(matches_glob("Dir/**/Leaf", "Dir/α/β/Leaf").unwrap());
        assert!(!matches_glob("Dir/**/Leaf", "Dir/abcLeaf").unwrap());
        assert!(matches_glob("pre**/Leaf", "preLeaf").unwrap());
    }
    #[test]
    fn bare_double_star_can_end_mid_component_and_reuses_rows() {
        for path in ["Leaf", "xLeaf", "dir/xLeaf", "α/β/Leaf"] {
            assert!(matches_glob("**Leaf", path).unwrap());
        }
        assert!(matches_glob("Dir/**", "Dir/").unwrap());
        assert!(matches_glob("**/**/X", "X").unwrap());
        assert!(matches_glob("a/**/b/*/c", "a/q/b/ü/c").unwrap());
        assert!(!matches_glob("a/**/b/*/c", "a/q/b/y/z/c").unwrap());
        assert!(matches_glob("***X", "a/bX").unwrap());
    }
}
