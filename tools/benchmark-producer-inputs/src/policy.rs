#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A historical comparison only adds selected, newly introduced regular producer files.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (selected && !already_present && !content && !bound)
))]
pub fn supplemental(selected: bool, already_present: bool, content: bool, bound: bool) -> bool {
    selected && !already_present && !content && !bound
}

/// A retired Git path needs its historical registration only for infrastructure
/// whose candidate FILEMAP no longer covers it.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (!content && !covered)
))]
pub fn needs_retired_registration(content: bool, covered: bool) -> bool {
    !content && !covered
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == ((scope == 218 || scope == 219) && targets == 20 && programs == 0
                      || scope == 373 && targets == 28 && programs == 0)
))]
pub fn benchmark_roots(scope: u32, targets: usize, programs: usize) -> bool {
    programs == 0
        && (((scope == 218 || scope == 219) && targets == 20) || (scope == 373 && targets == 28))
}

/// A retired overlay is authorized only by the ordinary selected Git tree.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (ordinary && !candidate_tracks_lock && historical_tracks_lock)
))]
pub fn retired_lock(
    ordinary: bool,
    candidate_tracks_lock: bool,
    historical_tracks_lock: bool,
) -> bool {
    ordinary && !candidate_tracks_lock && historical_tracks_lock
}

/// The ordinary benchmark carries the protected admission registration only for
/// a selected Git tree that explicitly retired its aggregate pin.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (!candidate_has_pin && binding_registered)
))]
pub fn project_protected_admission(candidate_has_pin: bool, binding_registered: bool) -> bool {
    !candidate_has_pin && binding_registered
}

/// Reviewed benchmarks require the candidate lock. Ordinary benchmarks also accept a retired tree.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures
        result.is_none() == (reviewed && !tracked),
        result == Some(true) <==> tracked,
        result == Some(false) <==> !reviewed && !tracked
))]
pub fn retain_candidate_lock(reviewed: bool, tracked: bool) -> Option<bool> {
    if reviewed && !tracked {
        None
    } else {
        Some(tracked)
    }
}

/// A paired Git comparison must retain a nonempty, byte-identical raw delta.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (original_length > 0 && identical)
))]
pub fn exact_content_delta(original_length: usize, identical: bool) -> bool {
    original_length > 0 && identical
}

/// An additional report profile needs an owner only if the historical registry has none.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == !historical_owner))]
pub fn add_profile_owner(historical_owner: bool) -> bool {
    !historical_owner
}
