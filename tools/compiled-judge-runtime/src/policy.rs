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

#[cfg_attr(verus_keep_ghost, verus_spec(native => ensures
    native <==> (worker && snapshot && own_reader && paired),
))]
pub fn report_utility_call(worker: bool, snapshot: bool, own_reader: bool, paired: bool) -> bool {
    worker && snapshot && own_reader && paired
}

#[cfg_attr(verus_keep_ghost, verus_spec(native => ensures
    native <==> (in_checkout && selected_dll && full && shard_reader),
))]
pub fn report_writer_call(
    in_checkout: bool,
    selected_dll: bool,
    full: bool,
    shard_reader: bool,
) -> bool {
    in_checkout && selected_dll && full && shard_reader
}

#[cfg_attr(verus_keep_ghost, verus_spec(needed => ensures
    needed <==> (issuer || declared || configured),
))]
pub fn report_install_guard(issuer: bool, declared: bool, configured: bool) -> bool {
    issuer || declared || configured
}

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    300 <= limit <= 21600,
    seconds < 300 ==> limit == 300,
    300 <= seconds <= 21600 ==> limit == seconds,
    seconds > 21600 ==> limit == 21600,
))]
pub fn dependency_seconds(seconds: i32) -> u64 {
    if seconds < 300 {
        300
    } else if seconds > 21600 {
        21600
    } else {
        seconds as u64
    }
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum ExistingStamp {
    Match,
    Missing,
    Corrupt,
    Mismatch,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum ExistingCache {
    Present,
    ArchiveIfClear,
    LinkedCold,
    LinkedBuild,
    LinkedReplace,
    MainReplace,
    DonorIfClear,
    Reproduce,
}

// Only for an existing .lake directory. A matching non-cold checkout
// returns before any worktree enumeration.
#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == ExistingCache::Present) <==> (stamp == ExistingStamp::Match && !cold),
    (route == ExistingCache::ArchiveIfClear) <==> (stamp == ExistingStamp::Match && cold && !linked),
    (route == ExistingCache::LinkedCold) <==> (stamp == ExistingStamp::Match && cold && linked),
    (route == ExistingCache::LinkedBuild) <==> (stamp == ExistingStamp::Missing && linked),
    (route == ExistingCache::LinkedReplace) <==> (linked && (stamp == ExistingStamp::Corrupt || stamp == ExistingStamp::Mismatch)),
    (route == ExistingCache::MainReplace) <==> (!linked && stamp == ExistingStamp::Mismatch),
    (route == ExistingCache::DonorIfClear) <==> (!linked && stamp == ExistingStamp::Missing && cold),
    (route == ExistingCache::Reproduce) <==> (!linked && (stamp == ExistingStamp::Corrupt || (stamp == ExistingStamp::Missing && !cold))),
))]
pub fn existing_cache(stamp: ExistingStamp, cold: bool, linked: bool) -> ExistingCache {
    match stamp {
        ExistingStamp::Match if !cold => ExistingCache::Present,
        ExistingStamp::Match if linked => ExistingCache::LinkedCold,
        ExistingStamp::Match => ExistingCache::ArchiveIfClear,
        ExistingStamp::Missing if linked => ExistingCache::LinkedBuild,
        ExistingStamp::Missing if cold => ExistingCache::DonorIfClear,
        ExistingStamp::Missing => ExistingCache::Reproduce,
        ExistingStamp::Mismatch if !linked => ExistingCache::MainReplace,
        ExistingStamp::Corrupt if !linked => ExistingCache::Reproduce,
        _ => ExistingCache::LinkedReplace,
    }
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum CacheProbe {
    Refuse,
    Consent,
    Ready,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == CacheProbe::Refuse) <==> (mathlib_failed || project_failed),
    (route == CacheProbe::Consent) <==> (!mathlib_failed && !project_failed && full && cold),
    (route == CacheProbe::Ready) <==> (!mathlib_failed && !project_failed && !(full && cold)),
))]
pub fn report_cache_probe(
    mathlib_failed: bool,
    project_failed: bool,
    full: bool,
    cold: bool,
) -> CacheProbe {
    if mathlib_failed || project_failed {
        CacheProbe::Refuse
    } else if full && cold {
        CacheProbe::Consent
    } else {
        CacheProbe::Ready
    }
}

// Only the old root owners can invalidate the Reg products, and only after
// all the directories have been checked.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (root_package && !still_declared)
))]
pub fn retired_report_library(root_package: bool, still_declared: bool) -> bool {
    root_package && !still_declared
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum OmegaSelection {
    Overrides,
    Workspace,
    Absent,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == OmegaSelection::Workspace) <==> (workspace && selected),
    (route == OmegaSelection::Overrides) <==> (!workspace && root_pin),
    (route == OmegaSelection::Absent) <==> ((workspace && !selected) || (!workspace && !root_pin)),
))]
pub fn report_omega(workspace: bool, selected: bool, root_pin: bool) -> OmegaSelection {
    if workspace && selected {
        OmegaSelection::Workspace
    } else if !workspace && root_pin {
        OmegaSelection::Overrides
    } else {
        OmegaSelection::Absent
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum ArchiveOutcome {
    Skipped,
    Unpacked,
    Miss,
    Rejected,
    Failed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(consistent => ensures
    consistent == (outcome == ArchiveOutcome::Failed ||
        (success && (outcome == ArchiveOutcome::Skipped || outcome == ArchiveOutcome::Unpacked)) ||
        (!success && (outcome == ArchiveOutcome::Miss || outcome == ArchiveOutcome::Rejected)))
))]
pub fn archive_consistent(outcome: ArchiveOutcome, success: bool) -> bool {
    match outcome {
        ArchiveOutcome::Skipped | ArchiveOutcome::Unpacked => success,
        ArchiveOutcome::Miss | ArchiveOutcome::Rejected => !success,
        ArchiveOutcome::Failed => true,
    }
}

#[derive(Clone, Copy)]
pub enum CopyRoute {
    Fresh,
    Replace,
    MissingBuild,
    LinkedCold,
}

pub enum DonorAction {
    Unavailable,
    ReseedRequired,
    RestoreBuild,
    Clone,
    Replace,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action == DonorAction::Unavailable) <==> !available,
    (action == DonorAction::Replace) <==> (available && route == CopyRoute::Replace),
    (action == DonorAction::Clone) <==> (available && route == CopyRoute::Fresh),
    (action == DonorAction::RestoreBuild) <==> (available && route == CopyRoute::MissingBuild),
    (action == DonorAction::ReseedRequired) <==> (available && route == CopyRoute::LinkedCold),
))]
pub fn donor_action(route: CopyRoute, available: bool) -> DonorAction {
    if !available {
        return DonorAction::Unavailable;
    }
    match route {
        CopyRoute::LinkedCold => DonorAction::ReseedRequired,
        CopyRoute::MissingBuild => DonorAction::RestoreBuild,
        CopyRoute::Fresh => DonorAction::Clone,
        CopyRoute::Replace => DonorAction::Replace,
    }
}

pub enum FetchFailure {
    Command,
    Directory,
    Publication,
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (cleanup_ok && !file && !symlink &&
        (failure == FetchFailure::Command || (existing && failure == FetchFailure::Publication)))
))]
pub fn may_build_after_fetch(
    failure: FetchFailure,
    existing: bool,
    cleanup_ok: bool,
    file: bool,
    symlink: bool,
) -> bool {
    let safe = match failure {
        FetchFailure::Command => true,
        FetchFailure::Directory => false,
        FetchFailure::Publication => existing,
    };
    safe && cleanup_ok && !file && !symlink
}
