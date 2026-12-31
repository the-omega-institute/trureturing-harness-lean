//! Publication decisions for a merged Report catalog.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub(super) enum Update {
    Empty,
    Unchanged,
    Upload,
}

// An empty catalog cannot count as a successful publication, even on a repeat.
#[cfg_attr(verus_keep_ghost, verus_spec(update => ensures
    (update == Update::Empty) <==> !native && !inherited,
    (update == Update::Unchanged) <==> (native || inherited) && unchanged,
    (update == Update::Upload) <==> (native || inherited) && !unchanged,
))]
pub(super) fn decide(native: bool, inherited: bool, unchanged: bool) -> Update {
    if !native && !inherited {
        Update::Empty
    } else if unchanged {
        Update::Unchanged
    } else {
        Update::Upload
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(saved => ensures
    saved <==> id_present && receipt_len == 1,
))]
pub(super) fn confirmed(id_present: bool, receipt_len: usize) -> bool {
    id_present && receipt_len == 1
}

// Only the source-specific cache key includes the protected origin.
#[cfg_attr(verus_keep_ghost, verus_spec(origin => ensures
    origin.is_some() <==> source_only,
    origin.is_some() ==> origin.unwrap().spec_bytes() == source.spec_bytes(),
))]
pub(super) fn destination<'a>(source_only: bool, source: &'a str) -> Option<&'a str> {
    if source_only {
        Some(source)
    } else {
        None
    }
}

// Missing means a fresh lock owner. Recovery already selected a baseline,
// including the case where the source lookup completed without a hit.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> !source_only || (supplied && backfill),
))]
pub(super) fn accepts_state(source_only: bool, supplied: bool, backfill: bool) -> bool {
    !source_only || (supplied && backfill)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> schema && mathlib && (!source_only || same_source),
))]
pub(super) fn bound(schema: bool, mathlib: bool, source_only: bool, same_source: bool) -> bool {
    schema && mathlib && (!source_only || same_source)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn empty_precedes_equality_and_inherited_units_count() {
        assert_eq!(decide(false, false, false), Update::Empty);
        assert_eq!(decide(false, false, true), Update::Empty);
        for (native, inherited) in [(true, false), (false, true), (true, true)] {
            assert_eq!(decide(native, inherited, true), Update::Unchanged);
            assert_eq!(decide(native, inherited, false), Update::Upload);
        }
    }

    #[test]
    fn only_the_requested_id_alone_confirms_an_upload() {
        assert!(confirmed(true, 1));
        assert!(!confirmed(false, 1));
        assert!(!confirmed(false, 0));
        assert!(!confirmed(true, 0));
        assert!(!confirmed(true, 2));
        assert!(!confirmed(true, usize::MAX));
    }

    #[test]
    fn shared_keys_omit_the_origin_and_scoped_keys_preserve_it() {
        let source = "0123456789abcdef0123456789abcdef01234567";
        assert_eq!(destination(false, source), None);
        assert_eq!(destination(true, source), Some(source));
    }
}
