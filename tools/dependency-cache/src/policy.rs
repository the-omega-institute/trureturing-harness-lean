#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The caller obtains the branch, event and source identity from the job environment.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    enabled && checked && accepted_branch && ((push && protected) || (dispatch && bound_source)))))]
pub fn save_allowed(
    enabled: bool,
    checked: bool,
    accepted_branch: bool,
    push: bool,
    protected: bool,
    dispatch: bool,
    bound_source: bool,
) -> bool {
    enabled && checked && accepted_branch && ((push && protected) || (dispatch && bound_source))
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == (
    (65 <= byte && byte <= 90) || (97 <= byte && byte <= 122)
    || (48 <= byte && byte <= 57) || byte == 95 || byte == 46
    || byte == 47 || byte == 45 || byte == 42)))]
pub fn archive_path_byte(byte: u8) -> bool {
    (65 <= byte && byte <= 90)
        || (97 <= byte && byte <= 122)
        || (48 <= byte && byte <= 57)
        || matches!(byte, 95 | 46 | 47 | 45 | 42)
}

pub enum RestoreDecision {
    MissingMatch,
    WrongPartition,
    MissingDirectory,
    Accepted,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    RestoreDecision::MissingMatch => !succeeded || !has_key,
    RestoreDecision::WrongPartition => succeeded && has_key && !same_partition,
    RestoreDecision::MissingDirectory => succeeded && has_key && same_partition && !directory,
    RestoreDecision::Accepted => succeeded && has_key && same_partition && directory,
}))]
pub fn restore_decision(
    succeeded: bool,
    has_key: bool,
    same_partition: bool,
    directory: bool,
) -> RestoreDecision {
    if !succeeded || !has_key {
        RestoreDecision::MissingMatch
    } else if !same_partition {
        RestoreDecision::WrongPartition
    } else if !directory {
        RestoreDecision::MissingDirectory
    } else {
        RestoreDecision::Accepted
    }
}
