//! Protected Report catalog lookup, validation and recovery.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A positional array can deserialize into a named struct. Require the
// object token before handing the full document to the JSON parser.
#[cfg_attr(verus_keep_ghost, verus_spec(i => ensures
    i <= bytes.len(),
    forall|j: int| 0 <= j < i ==> (#[trigger] bytes@[j] == 32 || bytes@[j] == 9 || bytes@[j] == 10 || bytes@[j] == 13),
    i < bytes.len() ==> bytes@[i as int] != 32 && bytes@[i as int] != 9 && bytes@[i as int] != 10 && bytes@[i as int] != 13,
))]
fn first_token(bytes: &[u8]) -> usize {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] bytes@[j] == 32 || bytes@[j] == 9 || bytes@[j] == 10 || bytes@[j] == 13),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if !matches!(bytes[i], 32 | 9 | 10 | 13) {
            return i;
        }
        i += 1;
    }
    i
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> exists|i: int| 0 <= i < bytes.len() && #[trigger] bytes@[i] == 123 &&
        forall|j: int| 0 <= j < i ==> (#[trigger] bytes@[j] == 32 || bytes@[j] == 9 || bytes@[j] == 10 || bytes@[j] == 13),
))]
pub(super) fn starts_object(bytes: &[u8]) -> bool {
    let i = first_token(bytes);
    i < bytes.len() && bytes[i] == 123
}

// A hit ends the search before validation. A bad payload must fail at that key.
#[cfg_attr(verus_keep_ghost, verus_spec(probe => ensures
    probe <==> !has_source || !specific_hit,
))]
pub(super) fn probe_shared(has_source: bool, specific_hit: bool) -> bool {
    !(has_source && specific_hit)
}

// The requested origin still binds a shared hit. The receipt binds even an
// unpinned lookup to the source recorded in the catalog.
#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept <==> schema && mathlib && origin && receipt && valid_sha && valid_source,
))]
pub(super) fn accept_catalog(
    schema: bool,
    mathlib: bool,
    origin: bool,
    receipt: bool,
    valid_sha: bool,
    valid_source: bool,
) -> bool {
    schema && mathlib && origin && receipt && valid_sha && valid_source
}

#[cfg_attr(verus_keep_ghost, verus_spec(compare => ensures
    compare <==> marker_current && has_latest && !same_source,
))]
pub(super) fn needs_compare(marker_current: bool, has_latest: bool, same_source: bool) -> bool {
    marker_current && has_latest && !same_source
}

// None means no comparison was required. The caller propagates comparison
// errors before deciding whether to advance the shared catalog.
#[cfg_attr(verus_keep_ghost, verus_spec(shared => ensures
    shared <==> marker_current && (comparison.is_none() || comparison == Some(true)),
))]
pub(super) fn write_shared(marker_current: bool, comparison: Option<bool>) -> bool {
    marker_current && !matches!(comparison, Some(false))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> publisher && published_backfill,
))]
pub(super) fn recovery_allowed(publisher: bool, published_backfill: bool) -> bool {
    publisher && published_backfill
}

#[cfg_attr(verus_keep_ghost, verus_spec(missing => ensures
    missing <==> status == Some(true) || (status.is_none() && diagnostic),
))]
pub(super) fn marker_missing(status: Option<bool>, diagnostic: bool) -> bool {
    match status {
        Some(missing) => missing,
        None => diagnostic,
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn only_json_whitespace_may_precede_an_object() {
        assert!(starts_object(b" \t\n\r{}"));
        assert!(!starts_object(b"\x0c{}"));
        assert!(!starts_object(b"  [ {} ]"));
        assert!(!starts_object(b" "));
        assert!(!starts_object(b""));
    }

    #[test]
    fn specific_hit_stops_lookup_even_if_validation_fails() {
        assert!(probe_shared(false, false));
        assert!(probe_shared(false, true));
        assert!(probe_shared(true, false));
        assert!(!probe_shared(true, true));
        assert!(!accept_catalog(true, true, false, true, true, true));
        assert!(!accept_catalog(true, true, true, false, true, true));
    }

    #[test]
    fn catalog_requires_matching_metadata_and_valid_identifiers() {
        assert!(accept_catalog(true, true, true, true, true, true));
        assert!(!accept_catalog(false, true, true, true, true, true));
        assert!(!accept_catalog(true, false, true, true, true, true));
        assert!(!accept_catalog(true, true, true, true, false, true));
        assert!(!accept_catalog(true, true, true, true, true, false));
    }

    #[test]
    fn only_a_current_marker_with_a_different_prior_source_needs_comparison() {
        assert!(needs_compare(true, true, false));
        assert!(!needs_compare(false, true, false));
        assert!(!needs_compare(true, false, false));
        assert!(!needs_compare(true, true, true));
    }

    #[test]
    fn stale_marker_or_divergent_history_prevents_shared_writes() {
        for comparison in [None, Some(false), Some(true)] {
            assert!(!write_shared(false, comparison));
        }
        assert!(write_shared(true, None));
        assert!(write_shared(true, Some(true)));
        assert!(!write_shared(true, Some(false)));
    }
}
