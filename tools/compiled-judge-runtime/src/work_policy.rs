#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Some(count)) <==> (success && completed && (count > 0 || !unknown)),
    (r == None::<u64>) <==> (!success || !completed || (count == 0 && unknown)),
))]
pub fn phase(success: bool, completed: bool, count: u64, unknown: bool) -> Option<u64> {
    if success && completed && (count > 0 || !unknown) {
        Some(count)
    } else {
        None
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
