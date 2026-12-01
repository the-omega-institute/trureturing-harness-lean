#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
#[path = "bytes.rs"]
mod bytes;

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted == (direct && root@ == reg@)))]
pub fn mathlib(direct: bool, root: &[u8], reg: &[u8]) -> bool {
    direct && bytes::same(root, reg)
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted ==
    (url@ == "https://github.com/the-omega-institute/omegamath".spec_bytes() && revision@ == source@)))]
pub fn omega(url: &[u8], revision: &[u8], source: &[u8]) -> bool {
    bytes::same(
        url,
        "https://github.com/the-omega-institute/omegamath".as_bytes(),
    ) && bytes::same(revision, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures accepted ==
    (owner@ == "the-omega-institute/omegamath".spec_bytes() && pinned@ == actual@)))]
pub fn receipt(owner: &[u8], pinned: &[u8], actual: &[u8]) -> bool {
    bytes::same(owner, "the-omega-institute/omegamath".as_bytes()) && bytes::same(pinned, actual)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid ==
    (digest.len() == 64 && forall|i: int| 0 <= i < digest.len() ==>
        (48 <= #[trigger] digest@[i] <= 57 || 97 <= digest@[i] <= 102))))]
pub fn valid_digest(digest: &[u8]) -> bool {
    if digest.len() != 64 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= digest.len(), digest.len() == 64,
            forall|j: int| 0 <= j < i ==>
                (48 <= #[trigger] digest@[j] <= 57 || 97 <= digest@[j] <= 102),
        decreases digest.len() - i,
    ))]
    while i < digest.len() {
        let byte = digest[i];
        if !(48 <= byte && byte <= 57 || 97 <= byte && byte <= 102) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (audit && (!matched || !artifacts))))]
pub fn prepare_external(audit: bool, matched: bool, artifacts: bool) -> bool {
    audit && (!matched || !artifacts)
}
