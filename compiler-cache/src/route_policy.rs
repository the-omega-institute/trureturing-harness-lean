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

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn timeout_prefix(bytes: Seq<u8>, count: nat) -> Option<int>
        decreases count,
    {
        if count == 0 {
            Some(0)
        } else {
            let digit = bytes[count as int - 1] as int - 48;
            match timeout_prefix(bytes, (count - 1) as nat) {
                Some(previous) if 0 <= digit <= 9 && previous * 10 + digit <= 21600 =>
                    Some(previous * 10 + digit),
                _ => None,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result is Some ==> 1 <= result->Some_0 <= 21600,
    match raw {
        None => result == Some(1800u32),
        Some(bytes) => match timeout_prefix(bytes@, bytes.len() as nat) {
            Some(seconds) if seconds > 0 =>
                result is Some && result->Some_0 as int == seconds,
            _ => result is None,
        },
    },
))]
pub fn operation_timeout(raw: Option<&[u8]>) -> Option<u32> {
    let Some(bytes) = raw else {
        return Some(1800);
    };
    let mut i = 0;
    let mut parsed = Some(0u32);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(),
            parsed is Some ==> parsed->Some_0 <= 21600,
            (parsed is Some) == (timeout_prefix(bytes@, i as nat) is Some),
            parsed is Some ==> parsed->Some_0 as int == timeout_prefix(bytes@, i as nat)->Some_0,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let digit = bytes[i];
        parsed = match parsed {
            Some(previous) if 48 <= digit && digit <= 57 => {
                let seconds = previous * 10 + (digit - 48) as u32;
                if seconds <= 21600 {
                    Some(seconds)
                } else {
                    None
                }
            }
            _ => None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(timeout_prefix, 2);
            assert((i + 1) - 1 == i);
        }
        i += 1;
    }
    match parsed {
        Some(0) => None,
        _ => parsed,
    }
}
