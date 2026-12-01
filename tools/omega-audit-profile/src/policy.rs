#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A paired owner also needs comparison in a strict environment.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == 2) == (hosted as int + paired as int >= 120 || paired >= 64),
    (result == 0) == (hosted < 60 && paired < 32),
    result <= 2,
))]
pub fn audit_stage(hosted: usize, paired: usize) -> u8 {
    if hosted >= 120 || paired >= 120 - hosted || paired >= 64 {
        2
    } else if hosted >= 60 || paired >= 32 {
        1
    } else {
        0
    }
}
