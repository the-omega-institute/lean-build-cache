// Apache-2.0. Adapted from compiler-cache/src/policy.rs at 0932320c4d359c3a8f4b163cf10eb75c6f08add1.
// Module paths and visibility adjusted for the shared crate. See SOURCES.md.
//! Compare decoded identities and observations after the caller validates the publication and input fields.
use super::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
pub struct Identity {
    pub module: Vec<u8>,
    pub environment: Vec<u8>,
    pub input: Vec<u8>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures found ==> (
    exists|i: int| 0 <= i < members.len() && (#[trigger] members@[i])@ == name@
        && (forall|j: int| 0 <= j < members.len() && j != i ==> (#[trigger] members@[j])@ != name@)
)))]
fn unique_member(members: &[Vec<u8>], name: &[u8]) -> bool {
    let mut first = members.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= members.len(), first == members.len() || first < i,
            forall|j: int| 0 <= j < i ==> ((#[trigger] members@[j])@ == name@) == (j == first),
        decreases members.len() - i,
    ))]
    while i < members.len() {
        if equal_bytes(&members[i], name) {
            if first < members.len() {
                return false;
            }
            first = i;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        if first < members.len() {
            assert(members@[first as int]@ == name@);
        }
    }
    first < members.len()
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed ==> (
    request.module@ == published.module@ && request.environment@ == published.environment@
    && request.input@ == published.input@
    && (exists|i: int| 0 <= i < members.len() && (#[trigger] members@[i])@ == request.module@
        && (forall|j: int| 0 <= j < members.len() && j != i ==> (#[trigger] members@[j])@ != request.module@))
    && required_len > 0 && required_len == observed_len
    && required_digest.len() == 64 && required_digest@ == observed_digest@
)))]
pub fn allow_restore(
    request: &Identity,
    published: &Identity,
    members: &[Vec<u8>],
    required_digest: &[u8],
    observed_digest: &[u8],
    required_len: u64,
    observed_len: u64,
) -> bool {
    required_len > 0
        && required_len == observed_len
        && required_digest.len() == 64
        && equal_bytes(required_digest, observed_digest)
        && equal_bytes(&request.module, &published.module)
        && equal_bytes(&request.environment, &published.environment)
        && equal_bytes(&request.input, &published.input)
        && unique_member(members, &request.module)
}
