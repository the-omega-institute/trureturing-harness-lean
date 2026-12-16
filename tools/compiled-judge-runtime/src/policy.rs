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

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (directory && git && inherited && paths)
))]
pub fn matches_workspace(directory: bool, git: bool, inherited: bool, paths: bool) -> bool {
    directory && git && inherited && paths
}

pub enum Entry {
    Judge,
    Frozen,
    Build,
    ReadDependencies,
    ReadFrozen,
    PrepareCache,
    EnsureCache,
    FetchMathlib,
    FetchMathlibRoots,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::FetchMathlibRoots)))]
pub fn scoped_mathlib(selected: &Entry) -> bool {
    matches!(selected, Entry::FetchMathlibRoots)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (*selected == Entry::FetchMathlibRoots || *selected == Entry::EnsureCache || *selected == Entry::Build || *selected == Entry::ReadDependencies)))]
pub fn accepts_archive(selected: &Entry) -> bool {
    scoped_mathlib(selected)
        || matches!(
            selected,
            Entry::EnsureCache | Entry::Build | Entry::ReadDependencies
        )
}

pub enum HostRoute {
    Snapshot,
    InstalledArchive,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == HostRoute::Refuse) <==> (issuer && *selected != Entry::FetchMathlibRoots && (!archive || (*selected != Entry::EnsureCache && *selected != Entry::Build && *selected != Entry::ReadDependencies))),
    (result == HostRoute::InstalledArchive) <==> (issuer && archive && (*selected == Entry::FetchMathlibRoots || *selected == Entry::EnsureCache || *selected == Entry::Build || *selected == Entry::ReadDependencies)),
    (result == HostRoute::Snapshot) <==> (!issuer || (!archive && *selected == Entry::FetchMathlibRoots)),
))]
pub fn host_route(selected: &Entry, issuer: bool, archive: bool) -> HostRoute {
    if !issuer {
        HostRoute::Snapshot
    } else if archive && accepts_archive(selected) {
        HostRoute::InstalledArchive
    } else if scoped_mathlib(selected) {
        HostRoute::Snapshot
    } else {
        HostRoute::Refuse
    }
}

pub enum BuildScope {
    Refuse,
    Named,
    Full,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == BuildScope::Full) <==> (count == 0 && confirmed),
    (result == BuildScope::Named) <==> (count > 0 && !blank),
    (result == BuildScope::Refuse) <==> ((count == 0 && !confirmed) || (count > 0 && blank)),
))]
pub fn build_scope(count: usize, blank: bool, confirmed: bool) -> BuildScope {
    match count {
        0 if confirmed => BuildScope::Full,
        0 => BuildScope::Refuse,
        _ if blank => BuildScope::Refuse,
        _ => BuildScope::Named,
    }
}

/// Report production and archive restoration validate the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::Frozen || *selected == Entry::PrepareCache || *selected == Entry::EnsureCache)))]
pub fn needs_report_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen | Entry::PrepareCache | Entry::EnsureCache
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (suffix_count == 0),
    (result == Some(Entry::Build)) <==> (suffix_count > 0 && requested == Entry::Build),
    (result == Some(Entry::ReadDependencies)) <==> (suffix_count == 2 && requested == Entry::ReadDependencies),
    (result == Some(Entry::ReadFrozen)) <==> (suffix_count == 3 && requested == Entry::ReadFrozen),
    (result == Some(Entry::EnsureCache)) <==> (suffix_count == 1 && requested == Entry::EnsureCache),
    (result == Some(Entry::FetchMathlib)) <==> (suffix_count == 1 && requested == Entry::FetchMathlib),
    (result == Some(Entry::FetchMathlibRoots)) <==> (suffix_count >= 2 && requested == Entry::FetchMathlibRoots),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Entry::Frozen),
    (result == Some(Entry::PrepareCache)) <==> (
        requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate))
    ),
    (result == None::<Entry>) <==> (suffix_count > 0
        && requested != Entry::Build
        && !(suffix_count == 2 && requested == Entry::ReadDependencies)
        && !(suffix_count == 3 && requested == Entry::ReadFrozen)
        && !(suffix_count >= 2 && requested == Entry::FetchMathlibRoots)
        && !(suffix_count == 1 && (requested == Entry::EnsureCache || requested == Entry::FetchMathlib || requested == Entry::Frozen))
        && !(requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate)))),
))]
pub fn entry(suffix_count: usize, requested: Entry, regenerate: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (_, Entry::Build) => Some(Entry::Build),
        (2, Entry::ReadDependencies) => Some(Entry::ReadDependencies),
        (3, Entry::ReadFrozen) => Some(Entry::ReadFrozen),
        (1, Entry::EnsureCache) => Some(Entry::EnsureCache),
        (1, Entry::FetchMathlib) => Some(Entry::FetchMathlib),
        (count, Entry::FetchMathlibRoots) if count >= 2 => Some(Entry::FetchMathlibRoots),
        (1, Entry::Frozen) => Some(Entry::Frozen),
        (1, Entry::PrepareCache) => Some(Entry::PrepareCache),
        (2, Entry::PrepareCache) if regenerate => Some(Entry::PrepareCache),
        _ => None,
    }
}

pub enum ConfigAction {
    Link,
    Block,
    Omit,
}

/// A missing trace or any lock path must reject Lake's attempt to write.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == ConfigAction::Link) <==> (present && !lock),
    (result == ConfigAction::Block) <==> (lock || (!present && trace)),
    (result == ConfigAction::Omit) <==> (!present && !trace && !lock),
))]
pub fn config_action(present: bool, trace: bool, lock: bool) -> ConfigAction {
    if lock || (trace && !present) {
        ConfigAction::Block
    } else if present {
        ConfigAction::Link
    } else {
        ConfigAction::Omit
    }
}
