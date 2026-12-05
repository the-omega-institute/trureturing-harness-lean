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
}

/// Report production and archive restoration validate the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::Frozen || *selected == Entry::PrepareCache || *selected == Entry::EnsureCache || *selected == Entry::RestorePrReports)))]
pub fn needs_report_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen | Entry::PrepareCache | Entry::EnsureCache | Entry::RestorePrReports
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::Build)) <==> (suffix_count > 0 && requested == Entry::Build),
    (result == Some(Entry::EnsureCache)) <==> (suffix_count == 1 && requested == Entry::EnsureCache),
    (result == Some(Entry::FetchMathlib)) <==> (suffix_count == 1 && requested == Entry::FetchMathlib),
    (result == Some(Entry::RestorePrReports)) <==> (suffix_count == 2 && requested == Entry::RestorePrReports),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Entry::Frozen),
    (result == Some(Entry::PrepareCache)) <==> (
        requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate))
    ),
    (result == None::<Entry>) <==> (suffix_count > 0
        && requested != Entry::Build
        && !(suffix_count == 2 && requested == Entry::RestorePrReports)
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

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn role_alphanumeric(byte: u8) -> bool {
        (48 <= byte && byte <= 57) || (97 <= byte && byte <= 122)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == role_alphanumeric(byte)))]
fn is_role_alphanumeric(byte: u8) -> bool {
    // ASCII '0' through '9' or 'a' through 'z'.
    (48 <= byte && byte <= 57) || (97 <= byte && byte <= 122)
}

/// The supervisor needs an observation label and at least one worker word.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == (
    worker_words > 0 && role.len() > 0 && role_alphanumeric(role@[0]) &&
    (forall|j: int| 1 <= j < role.len() ==>
        role_alphanumeric(#[trigger] role@[j]) || role@[j] == 45)
)))]
pub fn accepts_supervisor_command(role: &[u8], worker_words: usize) -> bool {
    if worker_words == 0 || role.is_empty() || !is_role_alphanumeric(role[0]) {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i <= role.len(),
            forall|j: int| 1 <= j < i ==>
                role_alphanumeric(#[trigger] role@[j]) || role@[j] == 45,
        decreases role.len() - i,
    ))]
    while i < role.len() {
        let byte = role[i];
        if !is_role_alphanumeric(byte) && byte != 45 {
            return false;
        }
        i += 1;
    }
    true
}

/// A deadline termination overrides the status returned by the worker wait.
#[cfg_attr(verus_keep_ghost, verus_spec(override_status => ensures
    timed_out ==> override_status == Some(124u8),
    !timed_out ==> override_status == None::<u8>,
))]
pub fn supervisor_status_override(timed_out: bool) -> Option<u8> {
    if timed_out {
        Some(124)
    } else {
        None
    }
}
