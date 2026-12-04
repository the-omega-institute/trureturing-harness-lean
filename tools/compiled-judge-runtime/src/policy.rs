#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Observed {
    Absent,
    Matching,
    Occupied,
}

pub enum Action {
    Keep,
    Add,
    Refuse,
}

/// An indexed path can be used as-is. Missing indexed paths are left to Git.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Action::Add) <==> (wanted && observed == Observed::Absent && !indexed),
    (result == Action::Keep) <==> (
        (wanted && observed == Observed::Matching) ||
        (!wanted && observed == Observed::Absent)
    ),
    observed == Observed::Occupied ==> result == Action::Refuse,
))]
pub fn select(wanted: bool, observed: Observed, indexed: bool) -> Action {
    match observed {
        Observed::Absent if !wanted => Action::Keep,
        Observed::Absent if !indexed => Action::Add,
        Observed::Matching if wanted => Action::Keep,
        _ => Action::Refuse,
    }
}

/// Plans without cache_suites predate hosted compiler expansion.
/// A pull request may still need its report members for one of these plans.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (has_suites_field && (has_modules || has_suites))))]
pub fn expand_compilers(has_suites_field: bool, has_modules: bool, has_suites: bool) -> bool {
    has_suites_field && (has_modules || has_suites)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (expand || (report_output && has_roots))))]
pub fn read_inventory(expand: bool, report_output: bool, has_roots: bool) -> bool {
    expand || (report_output && has_roots)
}

/// Typed Catalog and Registration interfaces require the runtime enrollment module.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (catalog || registration)))]
pub fn needs_runtime_enrollment(catalog: bool, registration: bool) -> bool {
    catalog || registration
}
