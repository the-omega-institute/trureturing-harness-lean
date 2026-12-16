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
    FetchMathlib,
    RestorePrReports,
    RestoreCompilers,
    CompilerUnits,
}

/// Report production and archive restoration validate the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::Frozen || *selected == Entry::PrepareCache || *selected == Entry::EnsureCache || *selected == Entry::RestorePrReports || *selected == Entry::RestoreCompilers || *selected == Entry::CompilerUnits)))]
pub fn needs_report_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen
            | Entry::PrepareCache
            | Entry::EnsureCache
            | Entry::RestorePrReports
            | Entry::RestoreCompilers
            | Entry::CompilerUnits
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::Build)) <==> (suffix_count > 0 && requested == Entry::Build),
    (result == Some(Entry::EnsureCache)) <==> (suffix_count == 1 && requested == Entry::EnsureCache),
    (result == Some(Entry::FetchMathlib)) <==> (suffix_count == 1 && requested == Entry::FetchMathlib),
    (result == Some(Entry::RestorePrReports)) <==> (suffix_count == 2 && requested == Entry::RestorePrReports),
    (result == Some(Entry::CompilerUnits)) <==> (suffix_count == 5 && requested == Entry::CompilerUnits),
    (result == Some(Entry::RestoreCompilers)) <==> (suffix_count == 2 && requested == Entry::RestoreCompilers),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Entry::Frozen),
    (result == Some(Entry::PrepareCache)) <==> (
        requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate))
    ),
    (result == None::<Entry>) <==> (suffix_count > 0
        && requested != Entry::Build
        && !(suffix_count == 5 && requested == Entry::CompilerUnits)
        && !(suffix_count == 2 && (requested == Entry::RestorePrReports || requested == Entry::RestoreCompilers))
        && !(suffix_count == 1 && (requested == Entry::EnsureCache || requested == Entry::FetchMathlib || requested == Entry::Frozen))
        && !(requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate)))),
))]
pub fn entry(suffix_count: usize, requested: Entry, regenerate: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (_, Entry::Build) => Some(Entry::Build),
        (1, Entry::EnsureCache) => Some(Entry::EnsureCache),
        (1, Entry::FetchMathlib) => Some(Entry::FetchMathlib),
        (2, Entry::RestorePrReports) => Some(Entry::RestorePrReports),
        (5, Entry::CompilerUnits) => Some(Entry::CompilerUnits),
        (2, Entry::RestoreCompilers) => Some(Entry::RestoreCompilers),
        (1, Entry::Frozen) => Some(Entry::Frozen),
        (1, Entry::PrepareCache) => Some(Entry::PrepareCache),
        (2, Entry::PrepareCache) if regenerate => Some(Entry::PrepareCache),
        _ => None,
    }
}

/// A PR report selection contains well-formed module names and covers every requested root.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (names_valid && missing_roots == 0),
))]
pub fn accepts_report_selection(names_valid: bool, missing_roots: usize) -> bool {
    names_valid && missing_roots == 0
}

/// Only the pull request current job can reuse eligible compiler inputs as Lake seeds.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result <==> (pull_request && current_job)))]
pub fn restore_lake_seeds(pull_request: bool, current_job: bool) -> bool {
    pull_request && current_job
}

/// Only a whole assignment declined before work can go back to the previous worker.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (code == 5)))]
pub fn defer_assignment(code: u8) -> bool {
    code == 5
}
