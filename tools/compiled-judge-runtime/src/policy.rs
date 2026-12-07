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
    VerifyCompileLayer,
    BuildCompileLayer,
    RecoverCompileLayer,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::FetchMathlibRoots)))]
pub fn scoped_mathlib(selected: &Entry) -> bool {
    matches!(selected, Entry::FetchMathlibRoots)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (*selected == Entry::FetchMathlibRoots || *selected == Entry::RecoverCompileLayer || *selected == Entry::VerifyCompileLayer || *selected == Entry::BuildCompileLayer),
))]
pub fn accepts_installed_archive(selected: &Entry) -> bool {
    scoped_mathlib(selected)
        || matches!(
            selected,
            Entry::RecoverCompileLayer | Entry::VerifyCompileLayer | Entry::BuildCompileLayer
        )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::VerifyCompileLayer || *selected == Entry::BuildCompileLayer)))]
pub fn verifies_layer(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::VerifyCompileLayer | Entry::BuildCompileLayer
    )
}

pub enum HostRoute {
    Snapshot,
    InstalledArchive,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == HostRoute::Refuse) <==> (issuer && !(*selected == Entry::FetchMathlibRoots || *selected == Entry::VerifyCompileLayer || *selected == Entry::RecoverCompileLayer || *selected == Entry::BuildCompileLayer)),
    (result == HostRoute::InstalledArchive) <==> (issuer && archive && (*selected == Entry::FetchMathlibRoots || *selected == Entry::VerifyCompileLayer || *selected == Entry::RecoverCompileLayer || *selected == Entry::BuildCompileLayer)),
    (result == HostRoute::Snapshot) <==> (!issuer || (!archive && (*selected == Entry::FetchMathlibRoots || *selected == Entry::VerifyCompileLayer || *selected == Entry::RecoverCompileLayer || *selected == Entry::BuildCompileLayer))),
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
    (route == HostRoute::Snapshot || (route == HostRoute::InstalledArchive && (*selected == Entry::VerifyCompileLayer || *selected == Entry::BuildCompileLayer)))
))]
pub fn permits_workspace(selected: &Entry, route: HostRoute) -> bool {
    match route {
        HostRoute::Snapshot => true,
        HostRoute::InstalledArchive => verifies_layer(selected),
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
    (result == Some(Entry::FetchMathlib)) <==> (suffix_count == 1 && requested == Entry::FetchMathlib),
    (result == Some(Entry::FetchMathlibRoots)) <==> (suffix_count >= 2 && requested == Entry::FetchMathlibRoots),
    (result == Some(Entry::BuildCompileLayer)) <==> (suffix_count >= 5 && requested == Entry::BuildCompileLayer),
    (result == Some(Entry::VerifyCompileLayer)) <==> (suffix_count >= 2 && requested == Entry::VerifyCompileLayer),
    (result == Some(Entry::Frozen)) <==> (suffix_count == 1 && requested == Entry::Frozen),
    (result == Some(Entry::PrepareCache)) <==> (
        requested == Entry::PrepareCache && (suffix_count == 1 || (suffix_count == 2 && regenerate))
    ),
    (result == None::<Entry>) <==> (suffix_count > 0
        && requested != Entry::Build
        && !(suffix_count >= 2 && requested == Entry::FetchMathlibRoots)
        && !(suffix_count >= 2 && requested == Entry::VerifyCompileLayer)
        && !(suffix_count >= 5 && requested == Entry::BuildCompileLayer)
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
        (count, Entry::BuildCompileLayer) if count >= 5 => Some(Entry::BuildCompileLayer),
        (count, Entry::VerifyCompileLayer) if count >= 2 => Some(Entry::VerifyCompileLayer),
        (1, Entry::Frozen) => Some(Entry::Frozen),
        (1, Entry::PrepareCache) => Some(Entry::PrepareCache),
        (2, Entry::PrepareCache) if regenerate => Some(Entry::PrepareCache),
        _ => None,
    }
}

/// The package reports the first missing or non-regular managed file in declaration order.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == None::<usize>) <==> (regular[0] && regular[1] && regular[2]),
    (result == Some(0usize)) <==> !regular[0],
    (result == Some(1usize)) <==> (regular[0] && !regular[1]),
    (result == Some(2usize)) <==> (regular[0] && regular[1] && !regular[2]),
    result.is_some() ==> result.unwrap() < 3,
))]
pub fn missing_managed_file(regular: [bool; 3]) -> Option<usize> {
    if !regular[0] {
        Some(0)
    } else if !regular[1] {
        Some(1)
    } else if !regular[2] {
        Some(2)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (forall|i: int| 0 <= i < bytes.len() ==>
        #[trigger] bytes@[i] != 10 && bytes@[i] != 13)))]
pub fn single_line_path(bytes: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(), forall|j: int| 0 <= j < i ==>
            #[trigger] bytes@[j] != 10 && bytes@[j] != 13,
        decreases bytes.len() - i))]
    while i < bytes.len() {
        if bytes[i] == 10 || bytes[i] == 13 {
            return false;
        }
        i += 1;
    }
    true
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
