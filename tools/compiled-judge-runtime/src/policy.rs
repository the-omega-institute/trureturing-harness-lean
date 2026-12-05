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

pub enum ModuleShardRoute {
    Standalone,
    SourceArchive,
    WorkflowTransport,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == ModuleShardRoute::Standalone) <==> !source_pin,
    (route == ModuleShardRoute::SourceArchive) <==> (source_pin && !exact),
    (route == ModuleShardRoute::WorkflowTransport) <==> (source_pin && exact),
))]
pub fn module_shard_route(source_pin: bool, exact: bool) -> ModuleShardRoute {
    match (source_pin, exact) {
        (false, _) => ModuleShardRoute::Standalone,
        (true, false) => ModuleShardRoute::SourceArchive,
        (true, true) => ModuleShardRoute::WorkflowTransport,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (status == 0 || (status == 3 && !addressed)),
))]
pub fn module_shard_restore_accepted(status: u8, addressed: bool) -> bool {
    status == 0 || (status == 3 && !addressed)
}

pub enum ShardTargets {
    Skip,
    File,
    Inline,
    Default,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == ShardTargets::Skip) <==> (file && empty_file),
    (route == ShardTargets::File) <==> (file && !empty_file),
    (route == ShardTargets::Inline) <==> (!file && inline),
    (route == ShardTargets::Default) <==> (!file && !inline),
))]
pub fn module_shard_forward(file: bool, empty_file: bool, inline: bool) -> ShardTargets {
    match (file, empty_file, inline) {
        (true, true, _) => ShardTargets::Skip,
        (true, false, _) => ShardTargets::File,
        (false, _, true) => ShardTargets::Inline,
        (false, _, false) => ShardTargets::Default,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (known_kind && known_mode && (!staged || (addressed && explicit_kind))),
))]
pub fn module_shard_valid(
    staged: bool,
    addressed: bool,
    explicit_kind: bool,
    known_kind: bool,
    known_mode: bool,
) -> bool {
    known_kind && known_mode && (!staged || (addressed && explicit_kind))
}

pub enum RecoveryMember {
    Manifest,
    Output,
    Refuse,
}

/// An archive has one terminal manifest. Each output has one authorized name.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == RecoveryMember::Manifest) <==> (regular && !finished && manifest),
    (result == RecoveryMember::Output) <==> (regular && !finished && !manifest && allowed && !seen),
    (result == RecoveryMember::Refuse) <==> (!regular || finished || (!manifest && (!allowed || seen))),
))]
pub fn recovery_member(
    regular: bool,
    finished: bool,
    manifest: bool,
    allowed: bool,
    seen: bool,
) -> RecoveryMember {
    if !regular || finished {
        RecoveryMember::Refuse
    } else if manifest {
        RecoveryMember::Manifest
    } else if allowed && !seen {
        RecoveryMember::Output
    } else {
        RecoveryMember::Refuse
    }
}

/// Staging may proceed to publication only after all archive checks pass.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (stream_complete && matches_manifest && compiler_complete),
))]
pub fn recovery_ready(
    stream_complete: bool,
    matches_manifest: bool,
    compiler_complete: bool,
) -> bool {
    stream_complete && matches_manifest && compiler_complete
}
