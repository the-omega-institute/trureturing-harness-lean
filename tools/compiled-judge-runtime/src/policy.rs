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
    SerialBuild,
    FetchMathlib,
    FetchMathlibRoots,
    VerifyCompileLayer,
    RecoverCompileLayer,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::FetchMathlibRoots)))]
pub fn scoped_mathlib(selected: &Entry) -> bool {
    matches!(selected, Entry::FetchMathlibRoots)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (*selected == Entry::FetchMathlibRoots || *selected == Entry::RecoverCompileLayer || *selected == Entry::VerifyCompileLayer || *selected == Entry::SerialBuild),
))]
pub fn accepts_installed_archive(selected: &Entry) -> bool {
    scoped_mathlib(selected)
        || matches!(
            selected,
            Entry::RecoverCompileLayer | Entry::VerifyCompileLayer | Entry::SerialBuild
        )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::VerifyCompileLayer)))]
pub fn verifies_layer(selected: &Entry) -> bool {
    matches!(selected, Entry::VerifyCompileLayer)
}

pub enum HostRoute {
    Snapshot,
    InstalledArchive,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == HostRoute::Refuse) <==> (issuer && !(*selected == Entry::FetchMathlibRoots || *selected == Entry::VerifyCompileLayer || *selected == Entry::RecoverCompileLayer || *selected == Entry::SerialBuild)),
    (result == HostRoute::InstalledArchive) <==> (issuer && archive && (*selected == Entry::FetchMathlibRoots || *selected == Entry::VerifyCompileLayer || *selected == Entry::RecoverCompileLayer || *selected == Entry::SerialBuild)),
    (result == HostRoute::Snapshot) <==> (!issuer || (!archive && (*selected == Entry::FetchMathlibRoots || *selected == Entry::VerifyCompileLayer || *selected == Entry::RecoverCompileLayer || *selected == Entry::SerialBuild))),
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

/// An installed layer workspace may be read after checking its stamp and bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (route == HostRoute::Snapshot || (route == HostRoute::InstalledArchive && (*selected == Entry::VerifyCompileLayer || *selected == Entry::SerialBuild)))
))]
pub fn permits_workspace(selected: &Entry, route: HostRoute) -> bool {
    match route {
        HostRoute::Snapshot => true,
        HostRoute::InstalledArchive => {
            verifies_layer(selected) || matches!(selected, Entry::SerialBuild)
        }
        HostRoute::Refuse => false,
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
    (result == Some(Entry::SerialBuild)) <==> ((suffix_count == 1 || suffix_count == 2) && requested == Entry::SerialBuild),
    (result == Some(Entry::FetchMathlib)) <==> (suffix_count == 1 && requested == Entry::FetchMathlib),
    (result == Some(Entry::FetchMathlibRoots)) <==> (suffix_count >= 2 && requested == Entry::FetchMathlibRoots),
    (result == Some(Entry::VerifyCompileLayer)) <==> (suffix_count >= 2 && requested == Entry::VerifyCompileLayer),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Entry::Frozen),
    (result == Some(Entry::PrepareCache)) <==> (
        requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate))
    ),
    (result == None::<Entry>) <==> (suffix_count > 0
        && requested != Entry::Build
        && !(suffix_count >= 2 && requested == Entry::FetchMathlibRoots)
        && !(suffix_count >= 2 && requested == Entry::VerifyCompileLayer)
        && !((suffix_count == 1 || suffix_count == 2) && requested == Entry::SerialBuild)
        && !(suffix_count == 1 && (requested == Entry::EnsureCache || requested == Entry::FetchMathlib || requested == Entry::Frozen))
        && !(requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate)))),
))]
pub fn entry(suffix_count: usize, requested: Entry, regenerate: bool) -> Option<Entry> {
    match (suffix_count, requested) {
        (0, _) => Some(Entry::Judge),
        (_, Entry::Build) => Some(Entry::Build),
        (1, Entry::EnsureCache) => Some(Entry::EnsureCache),
        (1 | 2, Entry::SerialBuild) => Some(Entry::SerialBuild),
        (1, Entry::FetchMathlib) => Some(Entry::FetchMathlib),
        (count, Entry::FetchMathlibRoots) if count >= 2 => Some(Entry::FetchMathlibRoots),
        (count, Entry::VerifyCompileLayer) if count >= 2 => Some(Entry::VerifyCompileLayer),
        (1, Entry::Frozen) => Some(Entry::Frozen),
        (1, Entry::PrepareCache) => Some(Entry::PrepareCache),
        (2, Entry::PrepareCache) if regenerate => Some(Entry::PrepareCache),
        _ => None,
    }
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

/// A failed Lake preview can still report work to do.
pub enum SerialPreview {
    Done,
    QueryFailed,
    Retry,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == SerialPreview::Retry) <==> has_targets,
    (result == SerialPreview::QueryFailed) <==> (!has_targets && !success),
    (result == SerialPreview::Done) <==> (!has_targets && success),
))]
pub fn serial_preview(success: bool, has_targets: bool) -> SerialPreview {
    if has_targets {
        SerialPreview::Retry
    } else if success {
        SerialPreview::Done
    } else {
        SerialPreview::QueryFailed
    }
}

/// The next preview is permitted only after progress and within the original limit.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (pass <= 200 && made_progress)))]
pub fn serial_continue(pass: u32, made_progress: bool) -> bool {
    pass <= 200 && made_progress
}
