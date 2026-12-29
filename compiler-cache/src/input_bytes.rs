//! Exact byte and hex checks shared by the Inspector writers and publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    proof! { assert(left@ =~= right@); }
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

#[path = "lowercase_hex.rs"]
mod hex;
pub use hex::lowercase_hex;
