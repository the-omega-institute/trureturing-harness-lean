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

/// Resolve a writer only for a nonempty first batch. Subsequent batches
/// start at the previous successful end, with no gap or overlap.
#[cfg_attr(verus_keep_ghost, verus_spec(end => requires
    start <= total,
    ensures
    start <= end <= total,
    (end == start) == (start == total),
    total - start <= 32 ==> end == total,
    total - start > 32 ==> end == start + 32))]
pub fn batch_end(start: usize, total: usize) -> usize {
    if total - start <= 32 {
        total
    } else {
        start + 32
    }
}

/// Neither output from a failed lookup nor an empty version can select
/// the ledger or the measurement reader.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (success && version.len() > 0)))]
pub fn usable_pin(success: bool, version: &[u8]) -> bool {
    success && !version.is_empty()
}

/// Portable sources always require a boolean paired measurement from Lake.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (!portable || has_boolean)))]
pub fn accepts_measurement(portable: bool, has_boolean: bool) -> bool {
    !portable || has_boolean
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

pub enum Preparation {
    Host,
    Frozen,
    Reject,
}

/// Missing and invalid selections have different semantics.
#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == Preparation::Host) == !specified,
    (route == Preparation::Frozen) == (specified && executable),
    (route == Preparation::Reject) == (specified && !executable)))]
pub fn prepare_route(specified: bool, executable: bool) -> Preparation {
    if !specified {
        Preparation::Host
    } else if executable {
        Preparation::Frozen
    } else {
        Preparation::Reject
    }
}

/// The host owns the release pairing. A single-component rollback to
/// a known pre-handoff preparer must stop before activation.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (fixed && !(preparer && pre_handoff))))]
pub fn allow_installation(fixed: bool, preparer: bool, pre_handoff: bool) -> bool {
    fixed && !(preparer && pre_handoff)
}

/// The caller's explicit driver (even an empty one) and nonempty facts
/// select the host report. Only the pinned ordinary route uses the worker.
#[cfg_attr(verus_keep_ghost, verus_spec(worker => ensures
    worker == (selected && manifest@.len() == 0 && !configured_driver)))]
pub fn ordinary_report(selected: bool, manifest: &[u8], configured_driver: bool) -> bool {
    selected && manifest.is_empty() && !configured_driver
}
