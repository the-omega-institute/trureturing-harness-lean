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

pub enum Entry {
    Judge,
    Frozen,
    Prepare,
    Report,
    VerifyScoped,
    BuildPrograms,
    TestPrograms,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::BuildPrograms || *selected == Entry::TestPrograms)))]
pub fn program_entry(selected: &Entry) -> bool {
    matches!(selected, Entry::BuildPrograms | Entry::TestPrograms)
}

/// Under an existing pin only generated Reg overrides may be added.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    pinned && !generated && wanted && observed == Observed::Absent ==> result == Action::Refuse,
    (result == Action::Keep) <==> ((wanted && observed == Observed::Matching) || (!wanted && observed == Observed::Absent)),
    (result == Action::Add) <==> (wanted && observed == Observed::Absent && !indexed && (!pinned || generated)),
    observed == Observed::Occupied ==> result == Action::Refuse,
))]
pub fn activation(
    wanted: bool,
    observed: Observed,
    indexed: bool,
    pinned: bool,
    generated: bool,
) -> Action {
    select(wanted, observed, indexed || (pinned && !generated))
}

/// The report entries fingerprint the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::Frozen || *selected == Entry::Prepare || *selected == Entry::Report || *selected == Entry::VerifyScoped)))]
pub fn needs_registered_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen | Entry::Prepare | Entry::Report | Entry::VerifyScoped
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Some(Entry::Frozen)),
    (result == Some(Entry::Prepare)) <==> (suffix_count == 2 && requested == Some(Entry::Prepare) && has_operands),
    (result == Some(Entry::Report)) <==> (suffix_count == 2 && requested == Some(Entry::Report)),
    (result == Some(Entry::VerifyScoped)) <==> (suffix_count == 3 && requested == Some(Entry::VerifyScoped) && has_operands),
    (result == Some(Entry::BuildPrograms)) <==> (suffix_count > 1 && requested == Some(Entry::BuildPrograms) && has_operands),
    (result == Some(Entry::TestPrograms)) <==> (suffix_count > 1 && requested == Some(Entry::TestPrograms) && has_operands),
    result != Some(Entry::BuildPrograms) && result != Some(Entry::TestPrograms) && result != Some(Entry::VerifyScoped) && result != Some(Entry::Judge) && result != Some(Entry::Frozen) &&
        result != Some(Entry::Prepare) && result != Some(Entry::Report) ==> result == None::<Entry>,
))]
pub fn entry(suffix_count: usize, requested: Option<Entry>, has_operands: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (1, Some(Entry::Frozen)) => Some(Entry::Frozen),
        (2, Some(Entry::Prepare)) if has_operands => Some(Entry::Prepare),
        (2, Some(Entry::Report)) => Some(Entry::Report),
        (3, Some(Entry::VerifyScoped)) if has_operands => Some(Entry::VerifyScoped),
        (2.., Some(Entry::BuildPrograms)) if has_operands => Some(Entry::BuildPrograms),
        (2.., Some(Entry::TestPrograms)) if has_operands => Some(Entry::TestPrograms),
        _ => None,
    }
}
