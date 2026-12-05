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
