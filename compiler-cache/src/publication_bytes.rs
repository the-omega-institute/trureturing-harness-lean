//! Byte comparisons and shard names used by both publication entry points.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "input_bytes.rs"]
mod input_bytes;
pub(crate) use input_bytes::{equal_bytes, joined, lowercase_hex};

#[cfg(not(verus_keep_ghost))]
pub(crate) const LAKE_NIL: u64 = 0x6bb;

// Lake.Hash.nil and lean_uint64_mix_hash, preserving the order of inputs.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn lake_input_hash(parts: impl IntoIterator<Item = u64>) -> u64 {
    const M: u64 = 0xc6a4a7935bd1e995;
    parts.into_iter().fold(LAKE_NIL, |h, item| {
        let k = item.wrapping_mul(M);
        (h ^ k ^ (k >> 47) ^ M).wrapping_mul(M)
    })
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn digest(key: Seq<u8>) -> bool {
        key.len() == 64 && forall|i: int| 0 <= i < key.len() ==>
            (48 <= #[trigger] key[i] <= 57 || 97 <= key[i] <= 102)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == digest(key@)))]
pub(crate) fn report_digest(key: &[u8]) -> bool {
    lowercase_hex(key, 64)
}

#[path = "../../tools/compiled-judge-runtime/src/report_name.rs"]
mod report_name;
#[cfg(verus_keep_ghost)]
pub(crate) use report_name::valid;
pub(crate) use report_name::valid_name;
