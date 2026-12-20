#![allow(unexpected_cfgs)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == (approved && production && !indexed)
))]
pub fn approved_seed(approved: bool, production: bool, indexed: bool) -> bool {
    approved && production && !indexed
}

/// Select the non-indexed verification and production archives supported by the pinned v4 issuer.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == (candidate && supported_archive && producer && plain_request)
))]
pub fn candidate_seed(
    candidate: bool,
    supported_archive: bool,
    producer: bool,
    plain_request: bool,
) -> bool {
    candidate && supported_archive && producer && plain_request
}

pub enum Route {
    Compatibility,
    SkipCi,
    RefuseLinked,
    SkipSeeded,
    Addressed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(use_native => ensures use_native == (
    registered && !archive && production && indexed && ordinary && canonical && valid_version
)))]
pub fn local_indexed(
    registered: bool,
    archive: bool,
    production: bool,
    indexed: bool,
    ordinary: bool,
    canonical: bool,
    valid_version: bool,
) -> bool {
    registered && !archive && production && indexed && ordinary && canonical && valid_version
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Route::Addressed) == (eligible && at_root && !ci && !linked && !seeded && producer_checkout),
    (result == Route::SkipCi) == (eligible && at_root && ci),
    (result == Route::RefuseLinked) == (eligible && at_root && !ci && linked),
    (result == Route::SkipSeeded) == (eligible && at_root && !ci && !linked && seeded),
))]
pub fn route(
    eligible: bool,
    at_root: bool,
    ci: bool,
    linked: bool,
    seeded: bool,
    producer_checkout: bool,
) -> Route {
    if !eligible || !at_root {
        Route::Compatibility
    } else if ci {
        Route::SkipCi
    } else if linked {
        Route::RefuseLinked
    } else if seeded {
        Route::SkipSeeded
    } else if producer_checkout {
        Route::Addressed
    } else {
        Route::Compatibility
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    ordinary_args && production && indexed && no_source_override && immutable_tag && count == 1 && canonical_repository
)))]
pub fn eligible(
    ordinary_args: bool,
    production: bool,
    indexed: bool,
    no_source_override: bool,
    immutable_tag: bool,
    count: usize,
    canonical_repository: bool,
) -> bool {
    ordinary_args
        && production
        && indexed
        && no_source_override
        && immutable_tag
        && count == 1
        && canonical_repository
}

/// Check the prefix and a complete lowercase SHA-1 as received on the CLI.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    tag.len() == prefix.len() + 40
    && (forall|i: int| 0 <= i < prefix.len() ==> (#[trigger] tag@[i]) == prefix@[i])
    && (forall|i: int| prefix.len() <= i < tag.len() ==> (48 <= #[trigger] tag@[i] <= 57 || 97 <= tag@[i] <= 102))
)))]
pub fn addressed_tag(tag: &[u8], prefix: &[u8]) -> bool {
    if tag.len() < 40 || tag.len() - 40 != prefix.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant i <= prefix.len(), prefix.len() + 40 == tag.len(), forall|j: int| 0 <= j < i ==> (#[trigger] tag@[j]) == prefix@[j], decreases prefix.len() - i))]
    while i < prefix.len() {
        if tag[i] != prefix[i] {
            return false;
        }
        i += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(invariant prefix.len() <= i <= tag.len(), prefix.len() + 40 == tag.len(), forall|j: int| 0 <= j < prefix.len() ==> (#[trigger] tag@[j]) == prefix@[j], forall|j: int| prefix.len() <= j < i ==> (48 <= #[trigger] tag@[j] <= 57 || 97 <= tag@[j] <= 102), decreases tag.len() - i))]
    while i < tag.len() {
        let b = tag[i];
        if !((48 <= b && b <= 57) || (97 <= b && b <= 102)) {
            return false;
        }
        i += 1;
    }
    true
}
