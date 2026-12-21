//! Donor copies in EnsureLocked. Selection owns the shared guard until
//! staging completes. Only whole-tree publication can discard a new target.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::policy::DonorAction;

#[cfg_attr(verus_keep_ghost, verus_spec(reseed => ensures
    (reseed == Some(false)) <==> (*action == DonorAction::Unavailable),
    (reseed == Some(true)) <==> (*action == DonorAction::ReseedRequired),
    reseed.is_none() <==> (*action == DonorAction::RestoreBuild ||
        *action == DonorAction::Clone || *action == DonorAction::Replace),
))]
fn donor_refusal(action: &DonorAction) -> Option<bool> {
    match action {
        DonorAction::Unavailable => Some(false),
        DonorAction::ReseedRequired => Some(true),
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use clonefile::Trace;
#[cfg(not(verus_keep_ghost))]
use report_admission::Admission;

mod build;
mod whole;

#[cfg(not(verus_keep_ghost))]
fn private(path: &Path) -> Result<()> {
    if let Some(message) = fetch::private_directory_error(path) {
        return Err(message.into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn cleanup_error(
    trace: &mut Trace,
    staged: &Path,
    target: Option<&Path>,
    mut warning: Option<String>,
    error: String,
) -> String {
    trace.cleanup(staged, "staging cleanup", &mut warning);
    if let Some(path) = target {
        trace.cleanup(path, "published cache cleanup", &mut warning);
    }
    ensure::join(Some(error), warning).unwrap_or_default()
}

#[cfg(not(verus_keep_ghost))]
fn quote(path: &Path) -> String {
    format!("'{}'", path.to_string_lossy().replace('\'', "'\"'\"'"))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn linked_failure(
    root: &Path,
    main: &Path,
    reason: Option<String>,
    reseed: bool,
) -> String {
    let remediation = if reseed {
        format!("the lane's content layer is cold while the main checkout is warm: remove {} and re-run so ensure seeds it from the main checkout", quote(&root.join(".lake")))
    } else {
        format!(
            "sync dev and warm the dev cache: make -C {} warm-donor FULL_BUILD=1",
            quote(main)
        )
    };
    let message = match reason {
        Some(text) if text.contains(&remediation) => text,
        Some(text) if !text.is_empty() => format!("{text}; {remediation}"),
        _ => remediation,
    };
    format!("{message}; for a scoped build from local Lake artifacts run: make -C {} lean LEAN_TARGETS=\"<nonempty module list>\"; full cache seeding requires make lean-cache-ensure FULL_BUILD=1", quote(root))
}

#[cfg(not(verus_keep_ghost))]
impl Preparation {
    pub(in crate::runtime::native) fn finish(
        self,
        admission: &Admission,
        argv: &[OsString],
        maintenance: &mut report_maintenance::Maintenance,
    ) -> Result<u8> {
        let resolved = self.resolve(admission, argv[0].to_str().ok_or("invalid command")?)?;
        match resolved {
            Preparation::Complete(cache) => cache.finish(admission, argv, maintenance),
            Preparation::Refused(line) => {
                use std::io::Write;
                maintenance.failure_receipt(&line);
                io::stderr().write_all(&line)?;
                Ok(2)
            }
            Preparation::Donor { .. } => unreachable!("donor already resolved"),
        }
    }

    fn resolve(self, admission: &Admission, program: &str) -> Result<Self> {
        use crate::policy::donor_action;
        use report_archive::Attempt;
        let Self::Donor {
            mut source,
            location,
            route,
            miss,
            reason,
            project,
        } = self
        else {
            return Ok(self);
        };
        let linked = location.linked;
        let root = admission.root();
        let action = donor_action(route, source.donor.is_some());
        let mut result = Prepared {
            status: "failed",
            method: "none",
            stamp_miss: miss,
            reason: if linked {
                None
            } else {
                ensure::join(reason, source.notice.clone())
            },
            archive: if linked {
                Attempt::skipped("linked worktree: release archive disabled")
            } else {
                Attempt::not_attempted()
            },
            inventory: (None, vec![]),
            donor: if linked {
                Some(location.main.clone())
            } else {
                source.donor.clone()
            },
            project,
            trace: Trace::default(),
            additive: false,
            linked_donor: linked,
        };
        let fail = |reason, reseed| Some(linked_failure(root, &location.main, reason, reseed));
        if let Some(reseed) = donor_refusal(&action) {
            result.reason = fail(source.notice, reseed);
            return Ok(Self::Complete(result));
        }
        let donor = source.donor.as_deref().expect("donor admitted");
        // In #226 the clone/build helper takes the lock from the selection.
        // Release it before any subsequent fetch or wrapped command.
        let guard = source.guard.take();
        let lake = admission.owned_lake()?;
        if matches!(action, DonorAction::RestoreBuild) {
            let attempt = build::restore(admission, donor, linked, &mut result.trace);
            drop(guard);
            match attempt {
                Ok(build::Attempt::Restored(warning)) => {
                    result.reason = ensure::join(result.reason, warning);
                    result.additive = linked;
                    result.project = Warmth::Warm;
                    result.inventory = inventory(lake);
                }
                Ok(build::Attempt::Discarded(warning)) if !linked => {
                    let mut fallback = Prepared::from_fetch(
                        admission,
                        program,
                        true,
                        result.project,
                        miss,
                        ensure::join(result.reason, Some(warning)),
                    )?;
                    fallback.trace = result.trace;
                    return Ok(Self::Complete(fallback));
                }
                other => {
                    let error = match other {
                        Ok(build::Attempt::Discarded(warning)) => warning,
                        Err(e) => e.to_string(),
                        _ => unreachable!(),
                    };
                    if linked {
                        result.method = "clonefile-additive";
                        result.reason = Some(format!("{error}; additive restoration did not complete; existing target artifacts were retained; repair the reported provisioning boundary, then retry make -C {} lean-cache-ensure FULL_BUILD=1", quote(root)));
                    } else {
                        result.donor = None;
                        result.reason = Some(error);
                    }
                    return Ok(Self::Complete(result));
                }
            }
        } else {
            let attempt = (|| {
                if matches!(action, DonorAction::Replace) {
                    fs::remove_dir_all(lake)?;
                }
                whole::install(admission, donor, linked, &mut result.trace)
            })();
            drop(guard);
            match attempt {
                Ok(observed) => {
                    result.inventory = observed;
                    result.project = Warmth::probe(&lake.join("build/lib/lean"));
                    if !linked {
                        result.archive = Prepared::after_install(admission, &mut result.project)?;
                    }
                }
                Err(e) => {
                    if linked {
                        result.reason = fail(Some(e.to_string()), false);
                    } else if lake.is_symlink() {
                        result.status = "refused";
                        result.reason =
                            Some(".lake is a symlink; shared Lean caches are forbidden".into());
                        result.stamp_miss = None;
                        result.trace = Trace::default();
                        result.donor = None;
                    } else {
                        result.reason = ensure::join(result.reason, Some(e.to_string()));
                    }
                    return Ok(Self::Complete(result));
                }
            }
        }
        result.status = "seeded";
        result.method = "clonefile";
        Ok(Self::Complete(result))
    }
}
