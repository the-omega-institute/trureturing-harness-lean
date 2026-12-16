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
    RestorePublishedReports,
    FetchMathlibRoots,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::FetchMathlibRoots)))]
pub fn scoped_mathlib(selected: &Entry) -> bool {
    matches!(selected, Entry::FetchMathlibRoots)
}

pub enum HostRoute {
    Snapshot,
    InstalledArchive,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == HostRoute::Refuse) <==> (issuer && *selected != Entry::FetchMathlibRoots),
    (result == HostRoute::InstalledArchive) <==> (issuer && archive && *selected == Entry::FetchMathlibRoots),
    (result == HostRoute::Snapshot) <==> (!issuer || (!archive && *selected == Entry::FetchMathlibRoots)),
))]
pub fn host_route(selected: &Entry, issuer: bool, archive: bool) -> HostRoute {
    if !issuer {
        HostRoute::Snapshot
    } else if !scoped_mathlib(selected) {
        HostRoute::Refuse
    } else if archive {
        HostRoute::InstalledArchive
    } else {
        HostRoute::Snapshot
    }
}

/// Report production and archive restoration validate the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::Frozen || *selected == Entry::PrepareCache || *selected == Entry::EnsureCache || *selected == Entry::RestorePrReports || *selected == Entry::RestorePublishedReports)))]
pub fn needs_report_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen
            | Entry::PrepareCache
            | Entry::EnsureCache
            | Entry::RestorePrReports
            | Entry::RestorePublishedReports
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::Build)) <==> (suffix_count > 0 && requested == Entry::Build),
    (result == Some(Entry::EnsureCache)) <==> (suffix_count == 1 && requested == Entry::EnsureCache),
    (result == Some(Entry::FetchMathlib)) <==> (suffix_count == 1 && requested == Entry::FetchMathlib),
    (result == Some(Entry::FetchMathlibRoots)) <==> (suffix_count >= 2 && requested == Entry::FetchMathlibRoots),
    (result == Some(Entry::RestorePrReports)) <==> (suffix_count == 2 && requested == Entry::RestorePrReports),
    (result == Some(Entry::RestorePublishedReports)) <==> (suffix_count == 2 && requested == Entry::RestorePublishedReports),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Entry::Frozen),
    (result == Some(Entry::PrepareCache)) <==> (
        requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate))
    ),
    (result == None::<Entry>) <==> (suffix_count > 0
        && requested != Entry::Build
        && !(suffix_count >= 2 && requested == Entry::FetchMathlibRoots)
        && !(suffix_count == 2 && requested == Entry::RestorePrReports)
        && !(suffix_count == 2 && requested == Entry::RestorePublishedReports)
        && !(suffix_count == 1 && (requested == Entry::EnsureCache || requested == Entry::FetchMathlib || requested == Entry::Frozen))
        && !(requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate)))),
))]
pub fn entry(suffix_count: usize, requested: Entry, regenerate: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (_, Entry::Build) => Some(Entry::Build),
        (1, Entry::EnsureCache) => Some(Entry::EnsureCache),
        (1, Entry::FetchMathlib) => Some(Entry::FetchMathlib),
        (count, Entry::FetchMathlibRoots) if count >= 2 => Some(Entry::FetchMathlibRoots),
        (2, Entry::RestorePrReports) => Some(Entry::RestorePrReports),
        (2, Entry::RestorePublishedReports) => Some(Entry::RestorePublishedReports),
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

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (member && !visited && !covered),
))]
pub fn request_report(member: bool, visited: bool, covered: bool) -> bool {
    member && !visited && !covered
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (requested && includes_self),
))]
pub fn report_hit(requested: bool, includes_self: bool) -> bool {
    requested && includes_self
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == 64 && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn report_digest(key: &[u8]) -> bool {
    if key.len() != 64 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= key.len(),
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] key@[j] <= 57 || 97 <= key@[j] <= 102),
        decreases key.len() - i,
    ))]
    while i < key.len() {
        let c = key[i];
        if !(48 <= c && c <= 57 || 97 <= c && c <= 102) {
            return false;
        }
        i += 1;
    }
    true
}

/// Validate all published members, even if the request covers only a subset.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() <==> (named && unique && key.len() == 64 &&
        forall|i: int| 0 <= i < key.len() ==>
            (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
    result == Some(true) <==> result.is_some() && matching,
))]
pub fn owner_member(named: bool, unique: bool, key: &[u8], matching: bool) -> Option<bool> {
    if named && unique && report_digest(key) {
        Some(matching)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (!same && named && consistent && key.len() == 64 &&
        forall|i: int| 0 <= i < key.len() ==>
            (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn accepts_report_parent(same: bool, named: bool, key: &[u8], consistent: bool) -> bool {
    !same && named && consistent && report_digest(key)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (raw && ready == parents),
))]
pub fn compose_report(raw: bool, ready: usize, parents: usize) -> bool {
    raw && ready == parents
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (regular && size > 0 && size <= 134217728),
))]
pub fn report_manifest(regular: bool, size: u64) -> bool {
    regular && size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (!occupied && !invalid_trace && !different),
))]
pub fn restore_member(occupied: bool, invalid_trace: bool, different: bool) -> bool {
    !occupied && !invalid_trace && !different
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (complete && ((facts && paths == 4) || (!facts && paths == 3))),
))]
pub fn report_installable(complete: bool, facts: bool, paths: usize) -> bool {
    complete && paths == if facts { 4 } else { 3 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (members > 0 && !duplicate && valid),
))]
pub fn report_shard_inputs(members: usize, duplicate: bool, valid: bool) -> bool {
    members > 0 && !duplicate && valid
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (valid_receipt && bytes > 0 && (facts.is_none() || (facts != Some(0usize) && bound))),
))]
pub fn report_unit_inputs(
    valid_receipt: bool,
    bytes: u64,
    facts: Option<usize>,
    bound: bool,
) -> bool {
    valid_receipt
        && bytes > 0
        && match facts {
            None => true,
            Some(count) => count > 0 && bound,
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (characters <= 512),
))]
pub fn report_key_length(characters: usize) -> bool {
    characters <= 512
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (requested && !candidate),
))]
pub fn exact_report(requested: bool, candidate: bool) -> bool {
    requested && !candidate
}

pub enum PublishedReport {
    Restore,
    Candidate,
    Skip,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == PublishedReport::Restore) <==> (current && (separate || reports) && matching),
    (result == PublishedReport::Candidate) <==> (current && separate && !matching && capture),
    (result == PublishedReport::Skip) <==> (!current || (!separate && !reports)
        || (!matching && (!separate || !capture))),
))]
pub fn published_report(
    current: bool,
    separate: bool,
    reports: bool,
    matching: bool,
    capture: bool,
) -> PublishedReport {
    if !current || (!separate && !reports) {
        PublishedReport::Skip
    } else if matching {
        PublishedReport::Restore
    } else if separate && capture {
        PublishedReport::Candidate
    } else {
        PublishedReport::Skip
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (source && expected == present && (!expected || bound)),
))]
pub fn report_source(source: bool, expected: bool, present: bool, bound: bool) -> bool {
    source && expected == present && (!expected || bound)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == 16 && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn lake_hash(key: &[u8]) -> bool {
    if key.len() != 16 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= key.len(),
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] key@[j] <= 57 || 97 <= key@[j] <= 102),
        decreases key.len() - i,
    ))]
    while i < key.len() {
        let c = key[i];
        if !(48 <= c && c <= 57 || 97 <= c && c <= 102) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (header.len() == 75 && key.len() == 64 &&
        header@[0] == 31 && header@[1] == 139 && header@[2] == 8 && header@[3] == 8 &&
        header@[74] == 0 && (forall|i: int| 0 <= i < key.len() ==>
            (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102) && header@[10+i] == key@[i])),
))]
pub fn report_header(header: &[u8], key: &[u8]) -> bool {
    if header.len() != 75
        || !report_digest(key)
        || header[0] != 31
        || header[1] != 139
        || header[2] != 8
        || header[3] != 8
        || header[74] != 0
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            header.len() == 75,
            key.len() == 64,
            i <= key.len(),
            forall|j: int| 0 <= j < i ==> header@[10+j] == #[trigger] key@[j],
        decreases key.len() - i,
    ))]
    while i < key.len() {
        if header[10 + i] != key[i] {
            return false;
        }
        i += 1;
    }
    true
}
