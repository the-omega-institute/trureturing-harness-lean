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
    Prepare,
    PrepareFull,
}

/// Preparation and frozen refresh fingerprint the host sources registered by its producer.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected != Entry::Judge)))]
pub fn needs_registered_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen | Entry::Prepare | Entry::PrepareFull
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Some(Entry::Frozen)),
    (result == Some(Entry::PrepareFull)) <==> (suffix_count == 1 && requested == Some(Entry::PrepareFull)),
    (result == Some(Entry::Prepare)) <==> (suffix_count == 2 && requested == Some(Entry::Prepare) && has_roots),
    result != Some(Entry::Judge) && result != Some(Entry::Frozen) &&
      result != Some(Entry::PrepareFull) && result != Some(Entry::Prepare) ==> result == None::<Entry>,
))]
pub fn entry(suffix_count: usize, requested: Option<Entry>, has_roots: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (1, Some(Entry::Frozen)) => Some(Entry::Frozen),
        (1, Some(Entry::PrepareFull)) => Some(Entry::PrepareFull),
        (2, Some(Entry::Prepare)) if has_roots => Some(Entry::Prepare),
        _ => None,
    }
}
