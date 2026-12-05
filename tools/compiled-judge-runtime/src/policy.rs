#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Observed {
    Absent,
    Matching,
    Occupied,
}

pub enum Action {
    Keep,
    Add,
    Refuse,
}

/// An indexed path can be used as-is. Missing indexed paths are left to Git.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Action::Add) <==> (wanted && observed == Observed::Absent && !indexed),
    (result == Action::Keep) <==> (
        (wanted && observed == Observed::Matching) ||
        (!wanted && observed == Observed::Absent)
    ),
    observed == Observed::Occupied ==> result == Action::Refuse,
))]
pub fn select(wanted: bool, observed: Observed, indexed: bool) -> Action {
    match observed {
        Observed::Absent if !wanted => Action::Keep,
        Observed::Absent if !indexed => Action::Add,
        Observed::Matching if wanted => Action::Keep,
        _ => Action::Refuse,
    }
}

pub enum Entry {
    Judge,
    Frozen,
    FrozenMembership,
}

/// Both frozen driver profiles fingerprint the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected != Entry::Judge)))]
pub fn needs_frozen_inputs(selected: &Entry) -> bool {
    matches!(selected, Entry::Frozen | Entry::FrozenMembership)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && frozen),
    (result == Some(Entry::FrozenMembership)) <==> (suffix_count == 2 && frozen && membership),
    (result == None::<Entry>) <==> (
        suffix_count > 2 || (suffix_count > 0 && !frozen) || (suffix_count == 2 && !membership)
    ),
))]
pub fn entry(suffix_count: usize, frozen: bool, membership: bool) -> Option<Entry> {
    match suffix_count {
        0 => Some(Entry::Judge),
        1 if frozen => Some(Entry::Frozen),
        2 if frozen && membership => Some(Entry::FrozenMembership),
        _ => None,
    }
}
