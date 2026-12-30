#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    report_hex(key, 64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == length && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub(crate) fn report_hex(key: &[u8], length: usize) -> bool {
    if key.len() != length {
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
