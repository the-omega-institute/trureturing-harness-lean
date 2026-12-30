#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[path = "byte_match.rs"]
mod byte_match;
use self::byte_match::same_bytes;

pub enum Entry {
    Judge,
    Frozen,
    Build,
    ReadDependencies,
    EnsureCache,
    FetchMathlib,
    RestorePrReports,
    RestorePublishedReports,
}

// Historical restore commands select their own reader before snapshot admission.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == !issuer))]
pub fn snapshot_allowed(issuer: bool) -> bool {
    !issuer
}

/// Report production and archive restoration validate the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::Frozen || *selected == Entry::EnsureCache || *selected == Entry::RestorePrReports || *selected == Entry::RestorePublishedReports)))]
pub fn needs_report_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen
            | Entry::EnsureCache
            | Entry::RestorePrReports
            | Entry::RestorePublishedReports
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (count == 0),
    (result == Some(Entry::Build)) <==> (count > 0 && verb@ == "build".spec_bytes()),
    (result == Some(Entry::ReadDependencies)) <==> (count == 2 && verb@ == "read-dependencies".spec_bytes()),
    (result == Some(Entry::EnsureCache)) <==> (count == 1 && verb@ == "ensure-cache".spec_bytes()),
    (result == Some(Entry::FetchMathlib)) <==> (count == 1 && verb@ == "fetch-mathlib".spec_bytes()),
    (result == Some(Entry::RestorePrReports)) <==> (count == 2 && verb@ == "restore-pr-reports".spec_bytes()),
    (result == Some(Entry::RestorePublishedReports)) <==> (count == 2 && verb@ == "restore-published-reports".spec_bytes()),
    (result == Some(Entry::Frozen)) <==> (count == 1 && verb@ == "frozen-refresh".spec_bytes()),
    (result is None) <==> (count > 0 && verb@ != "build".spec_bytes()
        && !(count == 2 && (verb@ == "read-dependencies".spec_bytes()
            || verb@ == "restore-pr-reports".spec_bytes() || verb@ == "restore-published-reports".spec_bytes()))
        && !(count == 1 && (verb@ == "ensure-cache".spec_bytes()
            || verb@ == "fetch-mathlib".spec_bytes() || verb@ == "frozen-refresh".spec_bytes()))),
))]
pub fn entry(count: usize, verb: &[u8]) -> Option<Entry> {
    // Each accepted verb has a distinct byte length.
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("build");
        vstd::string::is_ascii_spec_bytes("build");
        reveal_strlit("read-dependencies");
        vstd::string::is_ascii_spec_bytes("read-dependencies");
        reveal_strlit("ensure-cache");
        vstd::string::is_ascii_spec_bytes("ensure-cache");
        reveal_strlit("fetch-mathlib");
        vstd::string::is_ascii_spec_bytes("fetch-mathlib");
        reveal_strlit("restore-pr-reports");
        vstd::string::is_ascii_spec_bytes("restore-pr-reports");
        reveal_strlit("restore-published-reports");
        vstd::string::is_ascii_spec_bytes("restore-published-reports");
        reveal_strlit("frozen-refresh");
        vstd::string::is_ascii_spec_bytes("frozen-refresh");
    }
    match count {
        0 => Some(Entry::Judge),
        _ if same_bytes(verb, "build".as_bytes()) => Some(Entry::Build),
        2 if same_bytes(verb, "read-dependencies".as_bytes()) => Some(Entry::ReadDependencies),
        1 if same_bytes(verb, "ensure-cache".as_bytes()) => Some(Entry::EnsureCache),
        1 if same_bytes(verb, "fetch-mathlib".as_bytes()) => Some(Entry::FetchMathlib),
        2 if same_bytes(verb, "restore-pr-reports".as_bytes()) => Some(Entry::RestorePrReports),
        2 if same_bytes(verb, "restore-published-reports".as_bytes()) => {
            Some(Entry::RestorePublishedReports)
        }
        1 if same_bytes(verb, "frozen-refresh".as_bytes()) => Some(Entry::Frozen),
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
    result <==> (requested && !candidate),
))]
pub fn exact_report(requested: bool, candidate: bool) -> bool {
    requested && !candidate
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
