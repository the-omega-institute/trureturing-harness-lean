//! Owned data collected while the cache writer is active.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::Warmth;
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use admission::Admission;
#[cfg(not(verus_keep_ghost))]
use archive::Attempt;
#[cfg(not(verus_keep_ghost))]
use receipt::Receipt;

#[cfg_attr(verus_keep_ghost, verus_spec(check => ensures
    check == (!linked && *project == Warmth::Cold),
))]
fn check_content_root(project: &Warmth, linked: bool) -> bool {
    !linked && matches!(project, Warmth::Cold)
}

#[cfg_attr(verus_keep_ghost, verus_spec(check => ensures
    check == (!linked && *mathlib != Some(Warmth::Warm) && *project == Warmth::Warm),
))]
fn check_archive_age(mathlib: &Option<Warmth>, project: &Warmth, linked: bool) -> bool {
    !linked && !matches!(mathlib, Some(Warmth::Warm)) && matches!(project, Warmth::Warm)
}

#[cfg(not(verus_keep_ghost))]
pub(in crate::lake) struct Prepared {
    pub(in crate::lake) status: &'static str,
    pub(in crate::lake) method: &'static str,
    pub(in crate::lake) reason: Option<String>,
    pub(in crate::lake) stamp_miss: Option<&'static str>,
    pub(in crate::lake) inventory: (Option<usize>, Vec<String>),
    pub(in crate::lake) archive: Attempt,
    pub(in crate::lake) project: Warmth,
    linked: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Prepared {
    pub(in crate::lake) fn from_fetch(
        admission: &Admission,
        existing: bool,
        mut project: Warmth,
        linked: bool,
    ) -> Result<Self> {
        let stamp_miss = existing.then_some("missing");
        let mut reason = existing.then(|| "cache producer stamp is absent".to_owned());
        let lake = admission.root().join(".lake");
        let mut archive = Attempt::NotAttempted;
        let append = |reason: &mut Option<String>, message: &str| {
            if let Some(prior) = reason.as_mut().filter(|s| !s.trim().is_empty()) {
                prior.push_str("; ");
                prior.push_str(message);
            } else {
                *reason = Some(message.to_owned());
            }
        };
        let outcome = admission.fetch_dependencies(existing);
        let (status, method, inventory) = match outcome {
            Ok(inventory) => {
                if existing {
                    append(&mut reason, "ran the current-pin producer in place; the pin-identity stamp was published after the producer completed");
                } else {
                    append(&mut reason, "used lake exe cache get");
                }
                project = Warmth::probe(&admission.owned_lake()?.join("build/lib/lean"));
                archive = Self::seed_diagnostic(admission, &project, linked)?;
                ("fetched", "cache-get", inventory)
            }
            Err(_) if lake.is_symlink() => {
                reason = Some(".lake is a symlink; shared Lean caches are forbidden".into());
                return Ok(Self {
                    status: "refused",
                    method: "none",
                    reason,
                    stamp_miss: None,
                    inventory: (None, vec![]),
                    archive,
                    project,
                    linked,
                });
            }
            Err(error) => {
                if existing {
                    append(&mut reason, &error.reason);
                } else {
                    append(
                        &mut reason,
                        &format!("cache fallback failed ({})", error.reason),
                    );
                }
                if error.safe_to_continue {
                    ("degraded", "cache-get", inventory(&lake))
                } else {
                    (
                        "failed",
                        if existing { "cache-get" } else { "none" },
                        (None, vec![]),
                    )
                }
            }
        };
        Ok(Self {
            status,
            method,
            reason,
            stamp_miss,
            inventory,
            archive,
            project,
            linked,
        })
    }

    // Preserve receipt precedence without opening the registered publisher script.
    fn seed_diagnostic(admission: &Admission, project: &Warmth, linked: bool) -> Result<Attempt> {
        let lake = admission.owned_lake()?;
        if check_content_root(project, linked) {
            return Ok(match inspect(&lake.join("build")) {
                Ok(None) => archive::disabled(),
                Ok(Some(_)) => Attempt::skipped("content root already exists"),
                Err(error) => Attempt::skipped(format!("content root inspection failed: {error}")),
            });
        }
        Ok(match project {
            Warmth::Cold => Attempt::NotAttempted,
            Warmth::Warm => Attempt::skipped("project olean state is warm"),
            Warmth::Failed(_) => Attempt::skipped("project olean state is probe_failed"),
        })
    }

    pub(super) fn matching(admission: &Admission, project: Warmth, linked: bool) -> Result<Self> {
        let archive = Self::seed_diagnostic(admission, &project, linked)?;
        Ok(Self::present(
            admission.owned_lake()?,
            project,
            archive,
            linked,
        ))
    }

    fn present(lake: &Path, project: Warmth, archive: Attempt, linked: bool) -> Self {
        Self {
            status: "present",
            method: "none",
            reason: None,
            stamp_miss: None,
            inventory: inventory(lake),
            archive,
            project,
            linked,
        }
    }

    pub(in crate::lake) fn receipt<'a>(&'a self, admission: &'a Admission) -> Receipt<'a> {
        let mut receipt = Receipt::new(
            self.status,
            admission.root(),
            Some(&admission.pins.identity),
        );
        receipt.method = self.method;
        receipt.stamp_miss = self.stamp_miss;
        receipt.reason = self.reason.as_deref();
        receipt.mathlib_missing_olean_files = self.inventory.0;
        receipt.mathlib_missing_olean_samples = &self.inventory.1;
        self.archive.record(&mut receipt);
        receipt
    }

    pub(in crate::lake) fn finish(
        mut self,
        admission: &Admission,
        argv: &[OsString],
    ) -> Result<u8> {
        use std::io::Write;
        if !matches!(self.status, "failed" | "refused") {
            match self.observe(admission) {
                Ok(state) => {
                    return writer::execute(admission, argv, state, self.receipt(admission))
                }
                Err(e) => self.observation_failure(e.to_string()),
            }
        }
        let line = self.receipt(admission).render()?;
        io::stderr().write_all(&line)?;
        Ok(2)
    }

    fn observation_failure(&mut self, reason: String) {
        self.status = "failed";
        self.method = "none";
        self.inventory = (None, vec![]);
        self.archive = Attempt::NotAttempted;
        self.reason = Some(reason);
    }

    fn observe(&mut self, admission: &Admission) -> Result<State> {
        let lake = admission.owned_lake()?;
        let probe_mathlib = || Warmth::probe(&lake.join("packages/mathlib/.lake/build/lib/lean"));
        let mathlib = (self.status == "present").then(probe_mathlib);
        if self.linked {
            self.archive = Attempt::skipped("linked worktree: release archive disabled");
        }
        if check_archive_age(&mathlib, &self.project, self.linked) {
            match archive::expired(admission.root(), std::time::SystemTime::now()) {
                Ok(true) => self.archive = archive::disabled(),
                Ok(false) => (),
                Err(e) => self.archive = Attempt::skipped(format!("cache age unavailable: {e}")),
            }
        }
        admission.retire_project(&mut self.project)?;
        Ok(State {
            mathlib: mathlib.unwrap_or_else(probe_mathlib),
            project: std::mem::replace(&mut self.project, Warmth::Cold),
        })
    }
}
