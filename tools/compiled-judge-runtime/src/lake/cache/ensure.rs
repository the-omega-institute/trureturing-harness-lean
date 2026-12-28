//! FULL_BUILD preparation under the Report writer. A selected donor keeps
//! its shared lock until the corresponding copy or overlay has settled.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::{Stamp, Warmth};

#[cfg_attr(verus_keep_ghost, verus_spec(skip_lookup => ensures
    skip_lookup == (*current == Stamp::Match && *project != Warmth::Cold),
))]
fn matching_without_lookup(current: &Stamp, project: &Warmth) -> bool {
    matches!(current, Stamp::Match) && !matches!(project, Warmth::Cold)
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::lake::policy::CopyRoute;
#[cfg(not(verus_keep_ghost))]
use admission::Admission;
#[cfg(not(verus_keep_ghost))]
use donor::Selection;
#[cfg(not(verus_keep_ghost))]
use receipt::Receipt;
#[cfg(not(verus_keep_ghost))]
use worktrees::Location;

#[cfg(not(verus_keep_ghost))]
pub(in crate::lake) enum Preparation {
    Complete(Prepared),
    Refused(Vec<u8>),
    Donor {
        source: Selection,
        location: Location,
        route: CopyRoute,
        miss: Option<&'static str>,
        reason: Option<String>,
        project: Warmth,
    },
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn join(first: Option<String>, next: Option<String>) -> Option<String> {
    match (
        first.filter(|s| !s.trim().is_empty()),
        next.filter(|s| !s.trim().is_empty()),
    ) {
        (Some(a), Some(b)) => Some(format!("{a}; {b}")),
        (a, b) => a.or(b),
    }
}

#[cfg(not(verus_keep_ghost))]
fn failure(admission: &Admission, miss: Option<&str>, error: &str) -> Result<Preparation> {
    let mut receipt = Receipt::new("failed", admission.root(), Some(&admission.pins.identity));
    receipt.stamp_miss = miss;
    receipt.reason = Some(error);
    Ok(Preparation::Refused(receipt.render()?))
}

#[cfg(not(verus_keep_ghost))]
fn obstacle(lake: &Path) -> Option<String> {
    match inspect(&lake.join("build")) {
        Ok(None) => None,
        Ok(Some(_)) => Some("content root already exists".into()),
        Err(error) => Some(format!("content root inspection failed: {error}")),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(in crate::lake) fn prepare(
    admission: &Admission,
    program: &str,
    donor: Option<&Path>,
) -> Result<Preparation> {
    let lake = admission.owned_lake()?;
    let root = admission.root();
    let pins = &admission.pins;
    let mut project = Warmth::probe(&lake.join("build/lib/lean"));
    let mut miss = None;
    let mut reason = None;
    let result = (|| -> Result<Preparation> {
        if lake.is_dir() {
            let current = stamp(lake, &pins.mathlib);
            reason = donor::stamp_reason(&current).map(str::to_owned);
            miss = match current {
                Stamp::Match => None,
                Stamp::Missing => Some("missing"),
                Stamp::Corrupt(_) => Some("corrupt"),
                Stamp::Mismatch => Some("mismatch"),
            };
            if matching_without_lookup(&current, &project) {
                return Ok(Preparation::Complete(Prepared::matching(
                    admission, project,
                )?));
            }
            if current != Stamp::Match {
                if let Err(error) = admission.before_provision() {
                    return failure(admission, None, &error.to_string());
                }
            }
            let location = worktrees::locate(root)?;
            let route = current.route(&project, location.linked);
            match route {
                ExistingCache::Present | ExistingCache::ArchiveIfClear => {
                    return Ok(Preparation::Complete(Prepared::matching(
                        admission, project,
                    )?))
                }
                ExistingCache::LinkedCold
                | ExistingCache::LinkedBuild
                | ExistingCache::LinkedReplace => {
                    let route = match route {
                        ExistingCache::LinkedCold => CopyRoute::LinkedCold,
                        ExistingCache::LinkedBuild => CopyRoute::MissingBuild,
                        _ => CopyRoute::Replace,
                    };
                    let source = donor::select_main(&location, pins)?;
                    return Ok(Preparation::Donor {
                        source,
                        location,
                        route,
                        miss,
                        reason,
                        project,
                    });
                }
                ExistingCache::MainReplace => {
                    fs::remove_dir_all(lake)?;
                    project = Warmth::Cold;
                }
                ExistingCache::DonorIfClear | ExistingCache::Reproduce => {
                    if matches!(route, ExistingCache::DonorIfClear) {
                        if let Some(obstruction) = obstacle(lake) {
                            reason = join(reason, Some(obstruction));
                        } else {
                            match donor::select(root, pins, true, None) {
                                Ok(source) if source.donor.is_some() => {
                                    return Ok(Preparation::Donor {
                                        source,
                                        location,
                                        route: CopyRoute::MissingBuild,
                                        miss,
                                        reason,
                                        project,
                                    });
                                }
                                Ok(source) => reason = join(reason, source.notice),
                                Err(error) => {
                                    reason = join(
                                        reason,
                                        Some(format!("donor enumeration failed closed: {error}")),
                                    )
                                }
                            }
                        }
                    }
                    return Ok(Preparation::Complete(Prepared::from_fetch(
                        admission, program, true, project, miss, reason,
                    )?));
                }
            }
        } else if lake.is_file() {
            return failure(
                admission,
                Some("corrupt"),
                ".lake exists but is not a directory",
            );
        }
        let location = worktrees::locate(root)?;
        let source = if location.linked {
            donor::select_main(&location, pins)?
        } else {
            donor::select(root, pins, false, donor)?
        };
        if location.linked || source.donor.is_some() {
            return Ok(Preparation::Donor {
                source,
                location,
                route: CopyRoute::Fresh,
                miss,
                reason,
                project,
            });
        }
        // The notice occurs both in the selection and in the fallback warning.
        let reason = join(join(reason, source.notice.clone()), source.notice);
        Ok(Preparation::Complete(Prepared::from_fetch(
            admission, program, false, project, miss, reason,
        )?))
    })();
    match result {
        Err(error) => failure(admission, miss, &error.to_string()),
        ok => ok,
    }
}
