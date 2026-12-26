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

/// A lease can be released only by the holder of the same directory and record.
#[cfg_attr(verus_keep_ghost, verus_spec(yes => ensures
    yes == (same_device && same_inode && same_record)))]
pub fn owns_slot(same_device: bool, same_inode: bool, same_record: bool) -> bool {
    same_device && same_inode && same_record
}

/// A missing or incomplete owner has a grace period. A known PID needs
/// positive evidence of exit or reuse even if its record is old.
#[cfg_attr(verus_keep_ghost, verus_spec(yes => ensures
    has_owner ==> (yes == (dead || reused)),
    !has_owner ==> (yes == grace_expired)))]
pub fn reclaimable(has_owner: bool, dead: bool, reused: bool, grace_expired: bool) -> bool {
    if has_owner {
        dead || reused
    } else {
        grace_expired
    }
}

pub enum Admission {
    Reject,
    Held,
    Acquire,
}

/// The pinned holder strips the switch exactly when it took admission.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Admission::Reject) == !valid,
    (result == Admission::Held) == (valid && !delegated),
    (result == Admission::Acquire) == (valid && delegated)))]
pub fn admission(valid: bool, delegated: bool) -> Admission {
    if !valid {
        Admission::Reject
    } else if delegated {
        Admission::Acquire
    } else {
        Admission::Held
    }
}

/// Zero disables the inner timer. An explicit outer deadline, even at
/// epoch zero, can only shorten the permitted interval.
#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    (limit.is_none()) == (seconds == 0 && outer.is_none()),
    outer.is_some() ==> (limit.is_some() && limit.unwrap() <= outer.unwrap()),
    seconds > 0 && start + seconds <= u64::MAX ==> (
        limit.is_some() && limit.unwrap() <= start + seconds),
    limit.is_some() ==> ((outer.is_some() && limit == outer)
        || (seconds > 0 && start + seconds <= u64::MAX && limit.unwrap() == start + seconds)
        || (seconds > 0 && start + seconds > u64::MAX && limit.unwrap() == u64::MAX))))]
pub fn deadline(start: u64, seconds: u64, outer: Option<u64>) -> Option<u64> {
    if seconds == 0 {
        return outer;
    }
    let inner = if start > u64::MAX - seconds {
        u64::MAX
    } else {
        start + seconds
    };
    match outer {
        Some(end) if end < inner => Some(end),
        _ => Some(inner),
    }
}

/// Never align the ledger after incomplete teardown or undelivered
/// output. Preserve a nonzero worker status under either failure.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == 0) == (child == 0 && clean && delivered),
    child != 0 ==> result == child,
    child == 0 && !(clean && delivered) ==> result == 125))]
pub fn worker_result(child: u8, clean: bool, delivered: bool) -> u8 {
    if child == 0 && !(clean && delivered) {
        125
    } else {
        child
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => requires signal <= 127,
    ensures
    signal > 0 ==> code == 128 + signal,
    signal == 0 && timed_out ==> code == 124,
    signal == 0 && !timed_out ==> code == child))]
pub fn completion(signal: u8, timed_out: bool, child: u8) -> u8 {
    if signal != 0 {
        128 + signal
    } else if timed_out {
        124
    } else {
        child
    }
}

/// Detached workers need a confirmed start identity. Members of the
/// reserved process group are signalled together by the supervisor.
#[cfg_attr(verus_keep_ghost, verus_spec(eligible => ensures
    eligible == (pid > 1 && pid != leader && pid != me && group != leader
        && same_birth && !zombie)))]
pub fn signal_target(
    pid: i32,
    leader: i32,
    me: i32,
    group: i32,
    same_birth: bool,
    zombie: bool,
) -> bool {
    pid > 1 && pid != leader && pid != me && group != leader && same_birth && !zombie
}
