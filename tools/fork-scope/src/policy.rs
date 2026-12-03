#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A selected Lean path is required even when absent, so the caller diagnoses its deletion.
/// A companion is included only if it is a file in the worktree.
#[cfg_attr(verus_keep_ghost, verus_spec(included => ensures
    included == (selected || (companion_selected && exists))))]
pub fn include_root(selected: bool, companion_selected: bool, exists: bool) -> bool {
    selected || (companion_selected && exists)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == (
    (65 <= byte && byte <= 90) || (97 <= byte && byte <= 122) || byte == 95
    || (!initial && 48 <= byte && byte <= 57))))]
pub fn identifier_byte(byte: u8, initial: bool) -> bool {
    (65 <= byte && byte <= 90)
        || (97 <= byte && byte <= 122)
        || byte == 95
        || (!initial && 48 <= byte && byte <= 57)
}
