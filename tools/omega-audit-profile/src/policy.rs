#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Each count comes from a separate import basis in the batch.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (hosted as int * 32 + paired as int * 60 >= 3840),
))]
pub fn mixed_large(hosted: usize, paired: usize) -> bool {
    hosted >= 120 || paired >= 64 || hosted * 32 + paired * 60 >= 3840
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == 2) == (hosted >= 120 || paired >= 64 || mixed),
    (result == 0) == (hosted < 60 && paired < 32 && !mixed),
    result <= 2,
))]
pub fn audit_stage(hosted: usize, paired: usize, mixed: bool) -> u8 {
    if hosted >= 120 || paired >= 64 || mixed {
        2
    } else if hosted >= 60 || paired >= 32 {
        1
    } else {
        0
    }
}

// Positive finite binary64 encodings have the same unsigned ordering as their values.
// 0x40bc200000000000 is 7,200 seconds.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (0 < bits && bits <= 0x40bc200000000000u64),
))]
pub fn admitted_allowance(bits: u64) -> bool {
    bits > 0 && bits <= 0x40bc200000000000u64
}
