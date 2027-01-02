#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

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

/// Require an explicit decision on every supplied row. The ledger checks
/// the module set against its request, including an empty response.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (forall|i: int| 0 <= i < eligibility.len() ==>
        (#[trigger] eligibility@[i]) is Some),
))]
pub fn paired_measurements(eligibility: &[Option<bool>]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= eligibility.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] eligibility@[j]) is Some,
        decreases eligibility.len() - i,
    ))]
    while i < eligibility.len() {
        if eligibility[i].is_none() {
            return false;
        }
        i += 1;
    }
    true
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

/// A frozen batch must have a runtime and cannot fall back to a
/// different producer when a caller requests an unsupported mode.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (runtime && !driver && !manifest)))]
pub fn allow_batch(runtime: bool, driver: bool, manifest: bool) -> bool {
    runtime && !driver && !manifest
}

#[cfg_attr(verus_keep_ghost, verus_spec(name => ensures name == "trureturing-report-prepare"))]
pub fn preparer() -> &'static str {
    "trureturing-report-prepare"
}

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn digit_run(v: Seq<u8>, start: int, end: int) -> bool {
        0 <= start <= end <= v.len()
            && (forall|i: int| start <= i < end ==> 48 <= #[trigger] v[i] <= 57)
            && (end == v.len() || !(48 <= v[end] <= 57))
    }

    // The first non-digit, or the end of the input. digits_until proves
    // existence and uniqueness at every start used by the parser.
    pub open spec fn digits_end(v: Seq<u8>, start: int) -> int {
        choose|end: int| digit_run(v, start, end)
    }

    pub open spec fn suffix_byte(b: u8) -> bool {
        48 <= b <= 57 || 65 <= b <= 90 || 97 <= b <= 122 || b == 46 || b == 45 || b == 43
    }

    pub open spec fn fixed_release(v: Seq<u8>) -> bool {
        let a = digits_end(v, 0);
        let b = digits_end(v, a + 1);
        let c = digits_end(v, b + 1);
        0 < a < v.len() && v[a] == 46
            && a + 1 < b < v.len() && v[b] == 46
            && b + 1 < c <= v.len()
            && (c == v.len() || (c + 1 < v.len() && (v[c] == 45 || v[c] == 43)
                && forall|i: int| c < i < v.len() ==> suffix_byte(#[trigger] v[i])))
    }

    pub open spec fn pre_handoff(v: Seq<u8>) -> bool {
        v.len() >= 17 && v.subrange(0, 12) == "0.1.0-alpha.".spec_bytes()
            && 49 <= v[12] <= 55 && v.subrange(13, 17) == ".pr.".spec_bytes()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(end =>
    requires start <= v.len(),
    ensures start <= end <= v.len(), end == digits_end(v@, start as int),
))]
fn digits_until(v: &[u8], start: usize) -> usize {
    let mut i = start;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant start <= i <= v.len(),
            forall|j: int| start <= j < i ==> 48 <= #[trigger] v@[j] <= 57,
        decreases v.len() - i,
    ))]
    while i < v.len() && (48..=57).contains(&v[i]) {
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(digit_run(v@, start as int, i as int));
        assert(exists|j: int| #[trigger] digit_run(v@, start as int, j));
        let j = digits_end(v@, start as int);
        assert(digit_run(v@, start as int, j));
        assert(j == i) by {
            if j < i { assert(48 <= v@[j] <= 57); }
            if i < j { assert(48 <= v@[i as int] <= 57); }
        }
    }
    i
}

// HTTP profiles require three decimal fields and permit a nonempty release
// suffix. Keep the profile grammar, including leading zeroes and '+'.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == fixed_release(v@)))]
fn release_version(v: &[u8]) -> bool {
    // ASCII separators are dot (46), minus (45) and plus (43).
    let major = digits_until(v, 0);
    if major == 0 || major == v.len() || v[major] != 46 {
        return false;
    }
    let minor = digits_until(v, major + 1);
    if minor == major + 1 || minor == v.len() || v[minor] != 46 {
        return false;
    }
    let patch = digits_until(v, minor + 1);
    if patch == minor + 1 {
        return false;
    }
    if patch == v.len() {
        return true;
    }
    if patch + 1 == v.len() || (v[patch] != 45 && v[patch] != 43) {
        return false;
    }
    suffix_chars(v, patch)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires patch < v.len(),
    ensures ok == (forall|j: int| patch < j < v.len() ==> suffix_byte(#[trigger] v@[j])),
))]
fn suffix_chars(v: &[u8], patch: usize) -> bool {
    let mut i = patch + 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant patch < i <= v.len(),
            forall|j: int| patch < j < i ==> suffix_byte(#[trigger] v@[j]),
        decreases v.len() - i,
    ))]
    while i < v.len() {
        let b = v[i];
        if !((48..=57).contains(&b)
            || (65..=90).contains(&b)
            || (97..=122).contains(&b)
            || b == 46
            || b == 45
            || b == 43)
        {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!suffix_byte(v@[i as int]));
                assert(!(forall|j: int| patch < j < v.len() ==> suffix_byte(#[trigger] v@[j])));
            }
            return false;
        }
        i += 1;
    }
    true
}

/// Preparers 0.1.0-alpha.[1-7].pr.* start a managed build. Other tools
/// have their own version series. The host still owns the release pairing.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (fixed_release(version@) && !(tool@ == "trureturing-report-prepare".spec_bytes()
        && pre_handoff(version@)))))]
pub fn allow_installation(tool: &[u8], version: &[u8]) -> bool {
    release_version(version)
        && !(same_bytes(tool, preparer().as_bytes())
            && version.len() >= 17
            && same_bytes(&version[0..12], "0.1.0-alpha.".as_bytes())
            && (49..=55).contains(&version[12])
            && same_bytes(&version[13..17], ".pr.".as_bytes()))
}

/// Accept only the requested physical member. The filesystem supplies the
/// executable flag and the canonical path at the time of each check.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (executable && expected@ == resolved@)))]
pub fn installed_member(executable: bool, expected: &[u8], resolved: &[u8]) -> bool {
    executable && same_bytes(expected, resolved)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (expected@ == resolved@)))]
fn same_bytes(expected: &[u8], resolved: &[u8]) -> bool {
    if expected.len() != resolved.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= expected.len(), resolved.len() == expected.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] expected@[j] == resolved@[j],
        decreases expected.len() - i,
    ))]
    while i < expected.len() {
        if expected[i] != resolved[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(expected@ =~= resolved@); }
    true
}

/// Resolve both native tools before preparation. The resolver checks the
/// physical path and executable mode under one fixed Inspector installation.
#[cfg_attr(verus_keep_ghost, verus_spec(pair =>
    requires resolve.requires(("bin/trureturing-scoped-report",)),
             resolve.requires(("bin/trureturing-compiler-publication",)),
    ensures match pair {
        Ok((selector, publication)) =>
            resolve.ensures(("bin/trureturing-scoped-report",), Ok(selector)) &&
            resolve.ensures(("bin/trureturing-compiler-publication",), Ok(publication)),
        Err(error) => resolve.ensures(("bin/trureturing-scoped-report",), Err(error)) ||
            ((exists|s: T| #[trigger] resolve.ensures(("bin/trureturing-scoped-report",), Ok(s))) &&
                resolve.ensures(("bin/trureturing-compiler-publication",), Err(error))),
    },
))]
pub fn inspector_pair<T, E>(resolve: impl Fn(&'static str) -> Result<T, E>) -> Result<(T, T), E> {
    let selector = resolve("bin/trureturing-scoped-report")?;
    let publication = resolve("bin/trureturing-compiler-publication")?;
    Ok((selector, publication))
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
