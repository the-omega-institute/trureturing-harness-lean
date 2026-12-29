//! Byte comparisons and shard names used by both publication entry points.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[path = "input_bytes.rs"]
mod input_bytes;
pub(crate) use input_bytes::{equal_bytes, joined, lowercase_hex};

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
