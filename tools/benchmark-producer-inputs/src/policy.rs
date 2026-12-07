#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A historical comparison only adds selected, newly introduced regular producer files.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures result == (selected && !already_present && !content && !bound)
))]
pub fn supplemental(selected: bool, already_present: bool, content: bool, bound: bool) -> bool {
    selected && !already_present && !content && !bound
}
