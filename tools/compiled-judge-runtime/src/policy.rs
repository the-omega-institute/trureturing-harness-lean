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

pub enum ScopedProducer {
    Installed,
    Inspector,
}

/// An explicit driver is interpreted by the issued Inspector, including its validation errors.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == ScopedProducer::Inspector) <==> driver_configured,
    (result == ScopedProducer::Installed) <==> !driver_configured,
))]
pub fn scoped_producer(driver_configured: bool) -> ScopedProducer {
    if driver_configured {
        ScopedProducer::Inspector
    } else {
        ScopedProducer::Installed
    }
}

pub enum Entry {
    Judge,
    Frozen,
    Prepare,
    Report,
    VerifyScoped,
    ValidateInputs,
    ValidateInputModules,
    BuildPrograms,
    TestPrograms,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (requested && !occupied && !tracked &&
        (*selected == Entry::Prepare || *selected == Entry::Report || *selected == Entry::VerifyScoped
        || *selected == Entry::BuildPrograms || *selected == Entry::TestPrograms)),
))]
pub fn temporary_report(selected: &Entry, requested: bool, occupied: bool, tracked: bool) -> bool {
    requested
        && !occupied
        && !tracked
        && matches!(
            selected,
            Entry::Prepare
                | Entry::Report
                | Entry::VerifyScoped
                | Entry::BuildPrograms
                | Entry::TestPrograms
        )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (absolute_report && explicit_roots)))]
pub fn verification_inputs(absolute_report: bool, explicit_roots: bool) -> bool {
    absolute_report && explicit_roots
}

/// The activating report entries stage the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected != Entry::Judge && *selected != Entry::ValidateInputs && *selected != Entry::ValidateInputModules)))]
pub fn needs_registered_inputs(selected: &Entry) -> bool {
    !matches!(
        selected,
        Entry::Judge | Entry::ValidateInputs | Entry::ValidateInputModules
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::ValidateInputs)) <==> (suffix_count == 1 && requested == Some(Entry::ValidateInputs)),
    (result == Some(Entry::ValidateInputModules)) <==> (suffix_count == 2 && requested == Some(Entry::ValidateInputModules) && has_operands),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Some(Entry::Frozen)),
    (result == Some(Entry::Prepare)) <==> (suffix_count == 2 && requested == Some(Entry::Prepare) && has_operands),
    (result == Some(Entry::Report)) <==> (suffix_count == 2 && requested == Some(Entry::Report)),
    (result == Some(Entry::VerifyScoped)) <==> (suffix_count == 3 && requested == Some(Entry::VerifyScoped) && has_operands),
    (result == Some(Entry::BuildPrograms)) <==> (suffix_count > 1 && requested == Some(Entry::BuildPrograms) && has_operands),
    (result == Some(Entry::TestPrograms)) <==> (suffix_count > 1 && requested == Some(Entry::TestPrograms) && has_operands),
    result != Some(Entry::BuildPrograms) && result != Some(Entry::TestPrograms) &&
    result != Some(Entry::ValidateInputs) && result != Some(Entry::ValidateInputModules) &&
        result != Some(Entry::VerifyScoped) && result != Some(Entry::Judge) && result != Some(Entry::Frozen) &&
        result != Some(Entry::Prepare) && result != Some(Entry::Report) ==> result == None::<Entry>,
))]
pub fn entry(suffix_count: usize, requested: Option<Entry>, has_operands: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (2.., Some(Entry::BuildPrograms)) if has_operands => Some(Entry::BuildPrograms),
        (2.., Some(Entry::TestPrograms)) if has_operands => Some(Entry::TestPrograms),
        (1, Some(Entry::ValidateInputs)) => Some(Entry::ValidateInputs),
        (2, Some(Entry::ValidateInputModules)) if has_operands => Some(Entry::ValidateInputModules),
        (1, Some(Entry::Frozen)) => Some(Entry::Frozen),
        (2, Some(Entry::Prepare)) if has_operands => Some(Entry::Prepare),
        (2, Some(Entry::Report)) => Some(Entry::Report),
        (3, Some(Entry::VerifyScoped)) if has_operands => Some(Entry::VerifyScoped),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (!occupied && !tracked && !deleted)))]
pub fn supply_report_input(occupied: bool, tracked: bool, deleted: bool) -> bool {
    !occupied && !tracked && !deleted
}
