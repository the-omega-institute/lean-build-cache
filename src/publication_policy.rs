// Apache-2.0. Adapted from compiler-cache/src/publication_policy.rs at c37db21571d9cdfb19f13b6555ed7540a2c382b0.
// Module paths and visibility adjusted for the shared crate. See SOURCES.md.
//! Admission rules shared by the addressed publication CLI and the Verus proof.
//!
//! The CLI decodes GitHub and compiler records and supplies their named fields.
//! Git/GitHub observations, JSON decoding, key computation and staged I/O are
//! outside this policy. Byte strings retain the identifiers from those records.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal == (left@ == right@)))]
pub fn equal_bytes(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= left.len(), left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] left@[j]) == right@[j],
        decreases left.len() - i,
    ))]
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { vstd::assert_seqs_equal!(left@, right@); }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    value@.len() == front@.len() + back@.len()
    && value@.subrange(0, front@.len() as int) == front@
    && value@.subrange(front@.len() as int, value@.len() as int) == back@
)))]
pub(crate) fn joined(value: &[u8], front: &[u8], back: &[u8]) -> bool {
    let boundary = front.len();
    boundary <= value.len()
        && value.len() - boundary == back.len()
        && equal_bytes(&value[0..boundary], front)
        && equal_bytes(&value[boundary..value.len()], back)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    value@.len() == width && forall|j: int| 0 <= j < value@.len() ==>
        (('0' as u8) <= (#[trigger] value@[j]) <= ('9' as u8) || ('a' as u8) <= value@[j] <= ('f' as u8))
)))]
pub fn lowercase_hex(value: &[u8], width: usize) -> bool {
    if value.len() != width {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant value.len() == width, i <= value.len(),
            forall|j: int| 0 <= j < i ==>
                (('0' as u8) <= (#[trigger] value@[j]) <= ('9' as u8) || ('a' as u8) <= value@[j] <= ('f' as u8)),
        decreases value.len() - i,
    ))]
    while i < value.len() {
        let byte = value[i];
        if !(('0' as u8) <= byte && byte <= ('9' as u8)
            || ('a' as u8) <= byte && byte <= ('f' as u8))
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    value@.len() == 40 && forall|j: int| 0 <= j < value@.len() ==>
        (('0' as u8) <= (#[trigger] value@[j]) <= ('9' as u8) || ('a' as u8) <= value@[j] <= ('f' as u8))
)))]
pub fn commit_id(value: &[u8]) -> bool {
    lowercase_hex(value, 40)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == {
    let prefix = "lean-modules-".spec_bytes();
    let suffix = if report { "-report".spec_bytes() } else { "".spec_bytes() };
    let rest = version@.subrange(prefix.len() as int, version@.len() as int);
    source@.len() == 40
    && (forall|j: int| 0 <= j < source@.len() ==>
        (('0' as u8) <= (#[trigger] source@[j]) <= ('9' as u8) || ('a' as u8) <= source@[j] <= ('f' as u8)))
    && prefix.len() <= version@.len()
    && version@.subrange(0, prefix.len() as int) == prefix
    && rest.len() == source@.len() + suffix.len()
    && rest.subrange(0, source@.len() as int) == source@
    && rest.subrange(source@.len() as int, rest.len() as int) == suffix
}))]
pub fn addressed_tag(version: &[u8], source: &[u8], report: bool) -> bool {
    let prefix = "lean-modules-".as_bytes();
    if !commit_id(source) || version.len() < prefix.len() {
        return false;
    }
    let suffix = if report {
        "-report".as_bytes()
    } else {
        "".as_bytes()
    };
    equal_bytes(&version[0..prefix.len()], prefix)
        && joined(&version[prefix.len()..version.len()], source, suffix)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    expected_head@ == head@ && status@.len() == 0
)))]
pub fn clean_checkout(expected_head: &[u8], head: &[u8], status: &[u8]) -> bool {
    equal_bytes(expected_head, head) && status.is_empty()
}

pub struct Release<'a> {
    pub tag: &'a [u8],
    pub draft: bool,
    pub prerelease: bool,
    pub reference: &'a [u8],
    pub object_type: &'a [u8],
    pub object_sha: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    release.tag@ == version@ && !release.draft && !release.prerelease
    && release.reference@.len() == "refs/tags/".spec_bytes().len() + version@.len()
    && release.reference@.subrange(0, "refs/tags/".spec_bytes().len() as int) == "refs/tags/".spec_bytes()
    && release.reference@.subrange("refs/tags/".spec_bytes().len() as int,
        release.reference@.len() as int) == version@
    && release.object_type@ == "commit".spec_bytes() && release.object_sha@ == source@
)))]
pub fn release_matches(version: &[u8], source: &[u8], release: &Release<'_>) -> bool {
    equal_bytes(release.tag, version)
        && !release.draft
        && !release.prerelease
        && joined(release.reference, "refs/tags/".as_bytes(), version)
        && equal_bytes(release.object_type, "commit".as_bytes())
        && equal_bytes(release.object_sha, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    name@ == "index.json".spec_bytes()
    && label@ == if report { "verified-report-index".spec_bytes() } else { "verified-compiler-index".spec_bytes() }
)))]
pub fn verified_index(name: &[u8], label: &[u8], report: bool) -> bool {
    let expected = if report {
        "verified-report-index"
    } else {
        "verified-compiler-index"
    };
    equal_bytes(name, "index.json".as_bytes()) && equal_bytes(label, expected.as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    indexed_module@ == module@ && graph_key@ == current@ && index_input@ == current@
    && published_environment@ == environment@
)))]
pub fn compiler_inputs(
    module: &[u8],
    indexed_module: &[u8],
    current: &[u8],
    graph_key: &[u8],
    index_input: &[u8],
    environment: &[u8],
    published_environment: &[u8],
) -> bool {
    equal_bytes(indexed_module, module)
        && equal_bytes(graph_key, current)
        && equal_bytes(index_input, current)
        && equal_bytes(published_environment, environment)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    target_shard@ == shard_id@ && owner@ == version@ && shard_asset@ == release_asset@
)))]
pub fn physical_owner(
    target_shard: &[u8],
    shard_id: &[u8],
    owner: &[u8],
    version: &[u8],
    shard_asset: &[u8],
    release_asset: &[u8],
) -> bool {
    equal_bytes(target_shard, shard_id)
        && equal_bytes(owner, version)
        && equal_bytes(shard_asset, release_asset)
}

// Additional compiler input checks from module-plan 0932320c.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result is Some ==> (
        result->Some_0 < names.len()
        && names@[result->Some_0 as int]@ == "mathlib".spec_bytes()
        && forall|j: int| 0 <= j < names.len() && j != result->Some_0 ==>
            (#[trigger] names@[j])@ != "mathlib".spec_bytes()
    ),
))]
pub fn resolved_mathlib(names: &[&[u8]]) -> Option<usize> {
    let name = "mathlib".as_bytes();
    let mut found = names.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(), found == names.len() || found < i,
            name@ == "mathlib".spec_bytes(),
            forall|j: int| 0 <= j < i ==> ((#[trigger] names@[j])@ == name@) == (j == found),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        if equal_bytes(names[i], name) {
            if found < names.len() {
                return None;
            }
            found = i;
        }
        i += 1;
    }
    if found < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! { assert(names@[found as int]@ == name@); }
        Some(found)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    initial@ == observed@ && initial_input@ == observed_input@
)))]
pub fn same_leaf_input(
    initial: &[u8],
    observed: &[u8],
    initial_input: &[u8],
    observed_input: &[u8],
) -> bool {
    equal_bytes(initial, observed) && equal_bytes(initial_input, observed_input)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    lean_path@.len() == 0 && lean_src_path@.len() == 0 && lean_sysroot@.len() == 0 && lean_opts@.len() == 0
)))]
pub fn unoverridden(
    lean_path: &[u8],
    lean_src_path: &[u8],
    lean_sysroot: &[u8],
    lean_opts: &[u8],
) -> bool {
    lean_path.is_empty()
        && lean_src_path.is_empty()
        && lean_sysroot.is_empty()
        && lean_opts.is_empty()
}
