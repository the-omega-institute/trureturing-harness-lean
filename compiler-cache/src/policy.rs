#![allow(unexpected_cfgs)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal == (left@ == right@)))]
fn equal_bytes(left: &[u8], right: &[u8]) -> bool {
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
    proof! { assert(left@ =~= right@); }
    true
}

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

/// A seed index may name its immutable snapshot only after all required inventories agree.
#[cfg_attr(verus_keep_ghost, verus_spec(admitted => ensures admitted == (
    complete && owner && entries && fingerprints && sources && coverage
)))]
pub fn complete_seed(
    complete: bool,
    owner: bool,
    entries: bool,
    fingerprints: bool,
    sources: bool,
    coverage: bool,
) -> bool {
    complete && owner && entries && fingerprints && sources && coverage
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (digest_matches && 1 <= shards && shards <= 8),
))]
pub fn seed_group(digest_matches: bool, shards: usize) -> bool {
    digest_matches && shards >= 1 && shards <= 8
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (1 <= modules && modules <= 4),
))]
pub fn seed_shard(modules: usize) -> bool {
    modules >= 1 && modules <= 4
}
