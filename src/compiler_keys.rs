// Apache-2.0. Extracted from compiler-cache/src/compiler_keys.rs at 0932320c.
//! Import family and ordered module inputs for compiler publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(full => ensures
    full == (custom || unknown_family)
))]
pub fn requires_complete(custom: bool, unknown_family: bool) -> bool {
    custom || unknown_family
}

#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;

verus! {

// The three fingerprints from Package::load. Configuration is projected separately.
pub struct Package {
    pub plain: String,
    pub mathlib: String,
    pub complete: String,
}

pub open spec fn root(name: Seq<char>, part: Seq<char>) -> bool {
    &&& part.len() <= name.len()
    &&& part == name.take(part.len() as int)
    &&& (part.len() == name.len() || name[part.len() as int] == '.')
    &&& forall|i: int| 0 <= i < part.len() ==> #[trigger] part[i] != '.'
}

// name.split('.').next().unwrap_or_default() from the original pin loop.
fn first(name: &str) -> (part: String)
    ensures root(name@, part@),
{
    let mut part = String::new();
    for c in iter: name.chars()
        invariant
            iter.seq() == name@, part@ == iter.history@,
            forall|i: int| 0 <= i < part@.len() ==> #[trigger] part@[i] != '.',
    {
        if c == '.' {
            assert(part@ =~= name@.take(part@.len() as int));
            return part;
        }
        part.push(c);
    }
    assert(part@ =~= name@);
    assert(part@ =~= name@.take(part@.len() as int));
    part
}

pub open spec fn builtin(s: Seq<char>) -> bool {
    s == "Init"@ || s == "Lean"@ || s == "Std"@ || s == "Lake"@
}

pub open spec fn mathlib_family(s: Seq<char>) -> bool {
    s == "Mathlib"@ || s == "Archive"@ || s == "Counterexamples"@ || s == "Batteries"@
    || s == "Qq"@ || s == "Aesop"@ || s == "ProofWidgets"@ || s == "ImportGraph"@
    || s == "LeanSearchClient"@ || s == "Plausible"@ || s == "Cli"@
}

pub open spec fn prefix(name: Seq<char>) -> Seq<char> {
    choose|part: Seq<char>| root(name, part)
}

proof fn unique_root(name: Seq<char>, part: Seq<char>)
    requires root(name, part),
    ensures prefix(name) == part,
{
    let p = prefix(name);
    assert(exists|r: Seq<char>| root(name, r));
    assert(root(name, p));
    if part.len() < p.len() {
        assert(p[part.len() as int] != '.');
    }
    if p.len() < part.len() {
        assert(part[p.len() as int] != '.');
    }
}

pub open spec fn families(names: Seq<String>, n: int) -> (bool, bool)
    decreases n
{
    if n <= 0 { (false, false) }
    else {
        let s = prefix(names[n-1]@);
        let (m,u) = families(names,n-1);
        (m || (!builtin(s) && mathlib_family(s)), u || (!builtin(s) && !mathlib_family(s)))
    }
}

impl Package {
    pub fn pin(&self, custom: bool, external: &[String]) -> (out: &str)
        ensures ({
            let (m,u) = families(external@, external.len() as int);
            out@ == (if custom || u { self.complete@ } else if m { self.mathlib@ } else { self.plain@ })
        }),
    {
        let mut mathlib = false;
        let mut unknown = false;
        let mut i = 0;
        while i < external.len()
            invariant
                i <= external.len(), families(external@, i as int) == (mathlib, unknown),
            decreases external.len() - i,
        {
            let name = first(external[i].as_str());
            let s = name.as_str();
            proof { unique_root(external@[i as int]@, s@); }
            if s == "Init" || s == "Lean" || s == "Std" || s == "Lake" {
            } else if s == "Mathlib" || s == "Archive" || s == "Counterexamples"
                || s == "Batteries" || s == "Qq" || s == "Aesop" || s == "ProofWidgets"
                || s == "ImportGraph" || s == "LeanSearchClient" || s == "Plausible" || s == "Cli" {
                mathlib = true;
            } else {
                unknown = true;
            }
            assert(families(external@, i + 1) == (mathlib, unknown));
            i += 1;
        }
        if requires_complete(custom, unknown) {
            self.complete.as_str()
        } else if mathlib {
            self.mathlib.as_str()
        } else {
            self.plain.as_str()
        }
    }
}
}

// Original Environment and the eight ordered fields of keyed_targets (lines
// 661–670). Callers supply the projected settings digest, file reading and
// dependency keys from the graph. This step does not authorize a restore.
pub type Environment = (String, Vec<String>, String);

verus! {
pub fn keyed_target<'a>(
    environment: &'a Environment,
    owner: &'a str,
    pin: &'a str,
    path: &'a str,
    build: &'a str,
    settings: &'a str,
    file_sha: &'a str,
    keys: &'a [(String, String)],
) -> (address: (&'a Environment, &'a str, &'a str, &'a str, &'a str, &'a str, &'a str, &'a [(String, String)]))
    ensures
        address.0 == environment,
        address.1 == owner,
        address.2 == pin,
        address.3 == path,
        address.4 == build,
        address.5 == settings,
        address.6 == file_sha,
        address.7@ == keys@,
{
    (environment, owner, pin, path, build, settings, file_sha, keys)
}
}
