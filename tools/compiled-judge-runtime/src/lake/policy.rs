#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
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
pub enum CacheProbe {
    Refuse,
    Consent,
    Ready,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == CacheProbe::Refuse) <==> (mathlib_failed || project_failed),
    (route == CacheProbe::Consent) <==> (!mathlib_failed && !project_failed && cold),
    (route == CacheProbe::Ready) <==> (!mathlib_failed && !project_failed && !cold),
))]
pub fn report_cache_probe(mathlib_failed: bool, project_failed: bool, cold: bool) -> CacheProbe {
    if mathlib_failed || project_failed {
        CacheProbe::Refuse
    } else if cold {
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
