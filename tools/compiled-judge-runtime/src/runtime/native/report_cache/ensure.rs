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
use crate::policy::CopyRoute;
#[cfg(not(verus_keep_ghost))]
use report_admission::Admission;
#[cfg(not(verus_keep_ghost))]
use report_donor::Selection;
#[cfg(not(verus_keep_ghost))]
use report_receipt::Receipt;
#[cfg(not(verus_keep_ghost))]
use report_worktrees::Location;

#[cfg(not(verus_keep_ghost))]
pub(in crate::runtime::native) enum Preparation {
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
pub(in crate::runtime::native) fn prepare(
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
            reason = report_donor::stamp_reason(&current).map(str::to_owned);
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
            let location = report_worktrees::locate(root)?;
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
                    let source = report_donor::select_main(&location, pins)?;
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
                            match report_donor::select(root, pins, true, None) {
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
        let location = report_worktrees::locate(root)?;
        let source = if location.linked {
            report_donor::select_main(&location, pins)?
        } else {
            report_donor::select(root, pins, false, donor)?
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

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    fn checkout(script: &str) -> Result<(tempfile::TempDir, Admission, String)> {
        let temp = report_pins::tests::fixture()?;
        let root = temp.path().canonicalize()?;
        let status = Command::new("git")
            .current_dir(&root)
            .args(["init", "-q"])
            .status()?;
        assert!(status.success());
        let lake = root.join("lake");
        fs::write(
            &lake,
            format!("#!/bin/sh\n[ \"$*\" = 'exe cache get' ] || exit 87\n{script}\n"),
        )?;
        fs::set_permissions(&lake, fs::Permissions::from_mode(0o755))?;
        let admission =
            report_admission::acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        Ok((temp, admission, lake.to_string_lossy().into_owned()))
    }

    #[test]
    fn fresh_fetch_creates_stamp_then_reuses_it_without_fetching_again() -> Result<()> {
        let (_temp, admission, program) = checkout("mkdir -p .lake/packages; echo read >> calls")?;
        let lake = admission.owned_lake()?;
        let Preparation::Complete(first) = prepare(&admission, &program, None)? else {
            panic!("expected successful fetch")
        };
        assert_eq!(first.status, "fetched");
        assert_eq!(first.method, "cache-get");
        assert_eq!(first.reason.as_deref(), Some("no existing worktree contains .lake; no existing worktree contains .lake; refusing to clone .lake and running lake exe cache get; used lake exe cache get"));
        assert_eq!(stamp(lake, &admission.pins.mathlib), Stamp::Match);
        assert_eq!(first.receipt(&admission).archive_status, "failed");
        fs::create_dir(lake.join("build"))?;
        let Preparation::Complete(warm) = prepare(&admission, &program, None)? else {
            panic!("expected existing project")
        };
        assert_eq!(warm.status, "present");
        assert_eq!(
            warm.receipt(&admission).archive_skip_reason,
            Some("content root already exists")
        );
        assert_eq!(fs::read(admission.root().join("calls"))?, b"read\n");
        Ok(())
    }

    #[test]
    fn degraded_fetch_cleans_new_tree_and_preserves_corrupt_existing_tree() -> Result<()> {
        let (_temp, admission, program) = checkout("mkdir -p .lake; echo offline >&2; exit 42")?;
        let lake = admission.owned_lake()?;
        for existing in [false, true] {
            if existing {
                fs::create_dir(lake)?;
                fs::write(lake.join(FILE), "{}")?;
                fs::write(lake.join("original"), "keep")?;
            }
            let Preparation::Complete(cache) = prepare(&admission, &program, None)? else {
                panic!("expected degraded fetch")
            };
            assert_eq!(cache.status, "degraded");
            assert_eq!(cache.stamp_miss, existing.then_some("corrupt"));
            assert!(cache
                .reason
                .unwrap()
                .contains("lake exe cache get failed: offline"));
            assert_eq!(lake.exists(), existing);
        }
        assert_eq!(fs::read(lake.join("original"))?, b"keep");
        Ok(())
    }

    #[test]
    fn occupied_cache_path_preserves_original_and_does_not_start_lake() -> Result<()> {
        let (_temp, admission, program) = checkout("touch unexpected")?;
        let lake = admission.owned_lake()?;
        fs::write(lake, "data")?;
        let Preparation::Refused(line) = prepare(&admission, &program, None)? else {
            panic!("expected refusal")
        };
        let receipt: Value = serde_json::from_slice(line.strip_prefix(b"LEAN_CACHE ").unwrap())?;
        assert_eq!(receipt["status"], "failed");
        assert_eq!(receipt["stamp_miss"], "corrupt");
        assert_eq!(fs::read(lake)?, b"data");
        assert!(!admission.root().join("unexpected").exists());
        Ok(())
    }
}
