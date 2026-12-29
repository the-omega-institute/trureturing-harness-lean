#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

use crate::byte_match::same_bytes;
use crate::cache_profile::Profile;

#[cfg_attr(verus_keep_ghost, verus_spec(label => ensures
    (label == "lean-report build:") <==> (profile == Some(Profile::Prepare)),
    (label == "LEAN_BUILD_WORK_UNKNOWN") <==> (profile != Some(Profile::Prepare)),
))]
pub(crate) fn diagnostic(profile: Option<Profile>) -> &'static str {
    match profile {
        Some(Profile::Prepare) => "lean-report build:",
        _ => "LEAN_BUILD_WORK_UNKNOWN",
    }
}

/// Count each observed project caption, ignore resolved dependency captions and
/// retain the uncertainty from captions that neither output tree owns.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == None::<(u64, bool)>) <==> (project && count == u64::MAX),
    match r {
        Some((n, uncertain)) => n as int == count as int + (if project { 1int } else { 0int })
            && uncertain == (unknown || (!project && !dependency)),
        None => true,
    },
))]
pub fn caption(count: u64, unknown: bool, project: bool, dependency: bool) -> Option<(u64, bool)> {
    if project && count == u64::MAX {
        None
    } else {
        Some((
            if project { count + 1 } else { count },
            unknown || (!project && !dependency),
        ))
    }
}

pub enum Activity {
    Reject,
    Unchanged,
    Add,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Activity::Reject) <==> (!known_kind || !unsigned_integer),
    (r == Activity::Unchanged) <==> (known_kind && unsigned_integer && !positive),
    (r == Activity::Add) <==> (known_kind && unsigned_integer && positive),
))]
pub fn activity(known_kind: bool, unsigned_integer: bool, positive: bool) -> Activity {
    if !known_kind || !unsigned_integer {
        Activity::Reject
    } else if positive {
        Activity::Add
    } else {
        Activity::Unchanged
    }
}

/// When an exact sum exceeds the machine word, the recorder continues in
/// arbitrary precision. A positive activity establishes a lower bound even
/// when Lake's phase work was unknown.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    match r {
        Some(n) => n as int == previous as int + increment as int,
        None => previous as int + increment as int > u64::MAX as int,
    },
))]
pub fn add_activity(previous: u64, increment: u64) -> Option<u64> {
    if increment > u64::MAX - previous {
        None
    } else {
        Some(previous + increment)
    }
}

// Cache preparation observes monotonic start and finish events from Lake,
// the Inspector and the regeneration driver. Events may be interleaved.
#[cfg_attr(verus_keep_ghost, verus_spec(start => ensures
    (start == Some(true)) <==> (name@ == "start".spec_bytes()),
    (start == Some(false)) <==> (name@ == "finish".spec_bytes()),
    start.is_none() <==> (name@ != "start".spec_bytes() && name@ != "finish".spec_bytes()),
))]
pub fn boundary(name: &[u8]) -> Option<bool> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("start");
        reveal_strlit("finish");
        assert("start".is_ascii());
        assert("finish".is_ascii());
        vstd::string::is_ascii_spec_bytes("start");
        vstd::string::is_ascii_spec_bytes("finish");
        assert("start".spec_bytes().len() != "finish".spec_bytes().len());
    }
    if same_bytes(name, "start".as_bytes()) {
        Some(true)
    } else if same_bytes(name, "finish".as_bytes()) {
        Some(false)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(delta => ensures
    delta as int == (if start { -(ms as int) } else { ms as int }) * 1_000_000,
))]
fn elapsed_delta(start: bool, ms: u64) -> i128 {
    let ns = (ms as i128) * 1_000_000;
    if start {
        -ns
    } else {
        ns
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Default, Clone, Copy))]
pub struct Timing {
    pub started: usize,
    pub finished: usize,
    pub failed: usize,
    pub elapsed: i128,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match result {
        Some(next) => {
            &&& next.started as int == item.started as int + (if start { 1int } else { 0int })
            &&& next.finished as int == item.finished as int + (if start { 0int } else { 1int })
            &&& next.failed as int == item.failed as int + (if failed { 1int } else { 0int })
            &&& next.elapsed as int == item.elapsed as int +
                (if start { -(ms as int) } else { ms as int }) * 1_000_000
        },
        None => (start && item.started == usize::MAX) || (!start && item.finished == usize::MAX)
            || (failed && item.failed == usize::MAX)
            || item.elapsed as int + (if start { -(ms as int) } else { ms as int }) * 1_000_000 < i128::MIN as int
            || item.elapsed as int + (if start { -(ms as int) } else { ms as int }) * 1_000_000 > i128::MAX as int,
    },
))]
pub fn observe(item: Timing, start: bool, failed: bool, ms: u64) -> Option<Timing> {
    Some(Timing {
        started: item.started.checked_add(if start { 1 } else { 0 })?,
        finished: item.finished.checked_add(if start { 0 } else { 1 })?,
        failed: item.failed.checked_add(if failed { 1 } else { 0 })?,
        elapsed: item.elapsed.checked_add(elapsed_delta(start, ms))?,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(elapsed)) <==> (started == finished && elapsed >= 0),
    (result == None::<i128>) <==> (started != finished || elapsed < 0),
))]
pub fn elapsed_ns(started: usize, finished: usize, elapsed: i128) -> Option<i128> {
    if started == finished && elapsed >= 0 {
        Some(elapsed)
    } else {
        None
    }
}
