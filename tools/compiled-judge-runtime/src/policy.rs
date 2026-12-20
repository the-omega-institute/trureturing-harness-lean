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
    Build,
    PrepareCache,
    EnsureCache,
    FetchMathlib,
    FetchMathlibRoots,
    RecoverCompileLayer,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::FetchMathlibRoots)))]
pub fn scoped_mathlib(selected: &Entry) -> bool {
    matches!(selected, Entry::FetchMathlibRoots)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (*selected == Entry::FetchMathlibRoots || *selected == Entry::RecoverCompileLayer),
))]
pub fn accepts_installed_archive(selected: &Entry) -> bool {
    scoped_mathlib(selected) || matches!(selected, Entry::RecoverCompileLayer)
}

pub enum HostRoute {
    Snapshot,
    InstalledArchive,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == HostRoute::Refuse) <==> (issuer && *selected != Entry::FetchMathlibRoots && *selected != Entry::RecoverCompileLayer),
    (result == HostRoute::InstalledArchive) <==> (issuer && archive && (*selected == Entry::FetchMathlibRoots || *selected == Entry::RecoverCompileLayer)),
    (result == HostRoute::Snapshot) <==> (!issuer || (!archive && (*selected == Entry::FetchMathlibRoots || *selected == Entry::RecoverCompileLayer))),
))]
pub fn host_route(selected: &Entry, issuer: bool, archive: bool) -> HostRoute {
    if !issuer {
        HostRoute::Snapshot
    } else if !accepts_installed_archive(selected) {
        HostRoute::Refuse
    } else if archive {
        HostRoute::InstalledArchive
    } else {
        HostRoute::Snapshot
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
    (result == Some(Entry::EnsureCache)) <==> (suffix_count == 1 && requested == Entry::EnsureCache),
    (result == Some(Entry::FetchMathlib)) <==> (suffix_count == 1 && requested == Entry::FetchMathlib),
    (result == Some(Entry::FetchMathlibRoots)) <==> (suffix_count >= 2 && requested == Entry::FetchMathlibRoots),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Entry::Frozen),
    (result == Some(Entry::PrepareCache)) <==> (
        requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate))
    ),
    (result == None::<Entry>) <==> (suffix_count > 0
        && requested != Entry::Build
        && !(suffix_count >= 2 && requested == Entry::FetchMathlibRoots)
        && !(suffix_count == 1 && (requested == Entry::EnsureCache || requested == Entry::FetchMathlib || requested == Entry::Frozen))
        && !(requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate)))),
))]
pub fn entry(suffix_count: usize, requested: Entry, regenerate: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (_, Entry::Build) => Some(Entry::Build),
        (1, Entry::EnsureCache) => Some(Entry::EnsureCache),
        (1, Entry::FetchMathlib) => Some(Entry::FetchMathlib),
        (count, Entry::FetchMathlibRoots) if count >= 2 => Some(Entry::FetchMathlibRoots),
        (1, Entry::Frozen) => Some(Entry::Frozen),
        (1, Entry::PrepareCache) => Some(Entry::PrepareCache),
        (2, Entry::PrepareCache) if regenerate => Some(Entry::PrepareCache),
        _ => None,
    }
}

pub enum ReportRequest {
    Prepare,
    Run,
    Invalid,
}

pub enum ReportRoute {
    PrepareWorkspace,
    RunManaged,
    HistoricalSource,
    Refuse,
}

/// Historical sources already have their pinned workspace. The forwarding
/// command remains available for report generation on either workspace.
#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == ReportRoute::PrepareWorkspace) <==> (request == ReportRequest::Prepare && !source_pin),
    (route == ReportRoute::HistoricalSource) <==> (request == ReportRequest::Prepare && source_pin),
    (route == ReportRoute::RunManaged) <==> (request == ReportRequest::Run),
    (route == ReportRoute::Refuse) <==> (request == ReportRequest::Invalid),
))]
pub fn report_route(request: ReportRequest, source_pin: bool) -> ReportRoute {
    match request {
        ReportRequest::Prepare if source_pin => ReportRoute::HistoricalSource,
        ReportRequest::Prepare => ReportRoute::PrepareWorkspace,
        ReportRequest::Run => ReportRoute::RunManaged,
        ReportRequest::Invalid => ReportRoute::Refuse,
    }
}

/// A lock upgrade during installation can change the selected workspace.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (route == HostRoute::Snapshot && !multiline),
))]
pub fn report_reader_allowed(route: HostRoute, multiline: bool) -> bool {
    matches!(route, HostRoute::Snapshot) && !multiline
}

/// The report adapter attributes only a utility call for its selected DLL.
#[cfg_attr(verus_keep_ghost, verus_spec(managed => ensures
    managed <==> (in_checkout && utility && selected_dll),
))]
pub fn report_managed_call(in_checkout: bool, utility: bool, selected_dll: bool) -> bool {
    in_checkout && utility && selected_dll
}
