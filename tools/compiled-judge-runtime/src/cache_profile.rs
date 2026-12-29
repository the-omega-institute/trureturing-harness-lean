//! Binding shared by the preparation issuer and the installed launcher.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub(crate) enum Profile {
    Work,
    Prepare,
}

#[cfg_attr(verus_keep_ghost, verus_spec(profile => ensures
    (profile == Some(Profile::Work)) <==> (work && !prepare),
    (profile == Some(Profile::Prepare)) <==> (!work && prepare),
    profile.is_none() <==> (work == prepare),
))]
pub(crate) fn identify(work: bool, prepare: bool) -> Option<Profile> {
    match (work, prepare) {
        (true, false) => Some(Profile::Work),
        (false, true) => Some(Profile::Prepare),
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
impl Profile {
    // New paths can coexist with previously installed, immutable snapshots.
    pub(crate) fn inputs(self) -> &'static str {
        match self {
            Self::Work => "tools/lean-inspector/cache_work_profile.json",
            Self::Prepare => "tools/lean-inspector/cache_prepare_profile.json",
        }
    }
}
