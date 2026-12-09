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
    Build,
    PrepareCache,
    EnsureCache,
    PrepareVerifiedRelease,
    FetchMathlib,
}

/// Only the Build entry may reuse an installed, byte- and mode-matched alternate.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (*selected == Entry::Build && issuer && stamp && alternate_matches),
))]
pub fn accepts_build_input(
    selected: &Entry,
    issuer: bool,
    stamp: bool,
    alternate_matches: bool,
) -> bool {
    matches!(selected, Entry::Build) && issuer && stamp && alternate_matches
}

/// Report production and archive restoration validate the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::Frozen || *selected == Entry::PrepareCache || *selected == Entry::EnsureCache || *selected == Entry::PrepareVerifiedRelease)))]
pub fn needs_report_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen | Entry::PrepareCache | Entry::EnsureCache | Entry::PrepareVerifiedRelease
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::Build)) <==> (suffix_count > 0 && requested == Entry::Build),
    (result == Some(Entry::PrepareVerifiedRelease)) <==> (suffix_count == 1 && requested == Entry::PrepareVerifiedRelease),
    (result == Some(Entry::EnsureCache)) <==> (suffix_count == 1 && requested == Entry::EnsureCache),
    (result == Some(Entry::FetchMathlib)) <==> (suffix_count == 1 && requested == Entry::FetchMathlib),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Entry::Frozen),
    (result == Some(Entry::PrepareCache)) <==> (
        requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate))
    ),
    (result == None::<Entry>) <==> (suffix_count > 0
        && requested != Entry::Build
        && !(suffix_count == 1 && (requested == Entry::EnsureCache || requested == Entry::FetchMathlib || requested == Entry::PrepareVerifiedRelease || requested == Entry::Frozen))
        && !(requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate)))),
))]
pub fn entry(suffix_count: usize, requested: Entry, regenerate: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (_, Entry::Build) => Some(Entry::Build),
        (1, Entry::PrepareVerifiedRelease) => Some(Entry::PrepareVerifiedRelease),
        (1, Entry::EnsureCache) => Some(Entry::EnsureCache),
        (1, Entry::FetchMathlib) => Some(Entry::FetchMathlib),
        (1, Entry::Frozen) => Some(Entry::Frozen),
        (1, Entry::PrepareCache) => Some(Entry::PrepareCache),
        (2, Entry::PrepareCache) if regenerate => Some(Entry::PrepareCache),
        _ => None,
    }
}
