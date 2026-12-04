#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// One directory or module stem in an existing Lean state selector.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (bytes.len() > 0 && forall|i: int| 0 <= i < bytes.len() ==>
        ((65 <= #[trigger] bytes@[i] <= 90) ||
         (i > 0 && ((97 <= bytes@[i] <= 122) || (48 <= bytes@[i] <= 57) ||
                    bytes@[i] == 95))))))]
pub fn module_segment(bytes: &[u8]) -> bool {
    if bytes.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==>
            ((65 <= #[trigger] bytes@[j] <= 90) ||
             (j > 0 && ((97 <= bytes@[j] <= 122) || (48 <= bytes@[j] <= 57) ||
                        bytes@[j] == 95))),
        decreases bytes.len() - i))]
    while i < bytes.len() {
        let byte = bytes[i];
        if !(65 <= byte && byte <= 90
            || i > 0 && (97 <= byte && byte <= 122 || 48 <= byte && byte <= 57 || byte == 95))
        {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(size => ensures
    size <= 32 && size <= remaining && (size == 0) == (remaining == 0),
    remaining <= 32 ==> size == remaining,
    remaining > 32 ==> size == 32))]
pub fn batch_size(remaining: usize) -> usize {
    if remaining <= 32 {
        remaining
    } else {
        32
    }
}

/// The host reader supports cached facts and the caller's explicit driver selection.
#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (manifest@.len() > 0 || configured_driver)))]
pub fn requires_host_report(manifest: &[u8], configured_driver: bool) -> bool {
    !manifest.is_empty() || configured_driver
}

/// Portable sources always require a boolean paired measurement from Lake.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (!portable || has_boolean)))]
pub fn accepts_measurement(portable: bool, has_boolean: bool) -> bool {
    !portable || has_boolean
}

/// A nonempty refresh builds the host project only when using the host ledger.
#[cfg_attr(verus_keep_ghost, verus_spec(build => ensures
    build == (records > 0 && !packaged)))]
pub fn needs_host_build(records: usize, packaged: bool) -> bool {
    records > 0 && !packaged
}

/// Only a silent answer from the canonical ledger can distinguish membership from absence.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == 0) == (status == 0 && !has_output),
    (result == 1) == (status == 1 && !has_output),
    result <= 2))]
pub fn membership_status(status: i32, has_output: bool) -> u8 {
    if !has_output && status == 0 {
        0
    } else if !has_output && status == 1 {
        1
    } else {
        2
    }
}
