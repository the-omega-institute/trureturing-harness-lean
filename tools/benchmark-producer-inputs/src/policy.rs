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

/// Compare the archive pin with the installed historical marker.
#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal == (left@ == right@)))]
pub(crate) fn matching_archive(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= left.len(), left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] left@[j] == right@[j],
        decreases left.len() - i,
    ))]
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(left@ =~= right@); }
    true
}

/// Preserve only Git regular-file permissions for historical Inspector inputs.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (if git_mode == 0o100644 { 0o644u32 } else if git_mode == 0o100755 { 0o755u32 } else { 0u32 })
))]
pub fn inspector_permissions(git_mode: u32) -> u32 {
    match git_mode {
        0o100644 => 0o644,
        0o100755 => 0o755,
        _ => 0,
    }
}
