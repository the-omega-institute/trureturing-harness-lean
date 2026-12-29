//! Owned data collected while the cache writer is active.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::Warmth;
#[cfg(not(verus_keep_ghost))]
use super::*;
use crate::lake::policy::ArchiveOutcome;
#[cfg(not(verus_keep_ghost))]
use admission::Admission;
#[cfg(not(verus_keep_ghost))]
use archive::Attempt;
#[cfg(not(verus_keep_ghost))]
use receipt::Receipt;

#[cfg_attr(verus_keep_ghost, verus_spec(check => ensures
    check == (*mathlib != Some(Warmth::Warm) && *project == Warmth::Warm &&
        outcome == ArchiveOutcome::Skipped),
))]
fn check_archive_age(mathlib: &Option<Warmth>, project: &Warmth, outcome: ArchiveOutcome) -> bool {
    !matches!(mathlib, Some(Warmth::Warm))
        && matches!(project, Warmth::Warm)
        && matches!(outcome, ArchiveOutcome::Skipped)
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
    pub(super) donor: Option<PathBuf>,
    pub(super) trace: clonefile::Trace,
    pub(super) additive: bool,
    pub(super) linked_donor: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Prepared {
    pub(in crate::lake) fn from_fetch(
        admission: &Admission,
        program: &str,
        existing: bool,
        mut project: Warmth,
        stamp_miss: Option<&'static str>,
        mut reason: Option<String>,
    ) -> Result<Self> {
        let lake = admission.root().join(".lake");
        let mut archive = Attempt::not_attempted();
        let append = |reason: &mut Option<String>, message: &str| {
            if let Some(prior) = reason.as_mut().filter(|s| !s.trim().is_empty()) {
                prior.push_str("; ");
                prior.push_str(message);
            } else {
                *reason = Some(message.to_owned());
            }
        };
        let outcome = if existing {
            admission.reproduce(program)
        } else {
            append(
                &mut reason,
                "refusing to clone .lake and running lake exe cache get",
            );
            admission.fetch_new(program)
        };
        let (status, method, inventory) = match outcome {
            Ok(inventory) => {
                if existing {
                    append(&mut reason, "ran the current-pin producer in place; the pin-identity stamp was published after the producer completed");
                } else {
                    append(&mut reason, "used lake exe cache get");
                    archive = Self::after_install(admission, &mut project)?;
                }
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
                    donor: None,
                    trace: Default::default(),
                    additive: false,
                    linked_donor: false,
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
            donor: None,
            trace: Default::default(),
            additive: false,
            linked_donor: false,
        })
    }

    pub(super) fn after_install(admission: &Admission, project: &mut Warmth) -> Result<Attempt> {
        let archive = match project {
            Warmth::Cold => archive::fetch(admission, false)?,
            Warmth::Warm => Attempt::skipped("project olean state is warm"),
            Warmth::Failed(_) => Attempt::skipped("project olean state is probe_failed"),
        };
        if matches!(archive.outcome, ArchiveOutcome::Unpacked) {
            *project = Warmth::probe(&admission.owned_lake()?.join("build/lib/lean"));
        }
        Ok(archive)
    }

    pub(in crate::lake) fn matching(admission: &Admission, mut project: Warmth) -> Result<Self> {
        let lake = admission.owned_lake()?;
        let archive = match project {
            Warmth::Cold => match inspect(&lake.join("build")) {
                Ok(None) => archive::fetch(admission, false)?,
                Ok(Some(_)) => Attempt::skipped("content root already exists"),
                Err(error) => Attempt::skipped(format!("content root inspection failed: {error}")),
            },
            Warmth::Warm => Attempt::skipped("project olean state is warm"),
            Warmth::Failed(_) => Attempt::skipped("project olean state is probe_failed"),
        };
        if matches!(archive.outcome, ArchiveOutcome::Unpacked) {
            project = Warmth::probe(&lake.join("build/lib/lean"));
        }
        Ok(Self::present(lake, project, archive))
    }

    pub(in crate::lake) fn present(lake: &Path, project: Warmth, archive: Attempt) -> Self {
        Self {
            status: "present",
            method: "none",
            reason: None,
            stamp_miss: None,
            inventory: inventory(lake),
            archive,
            project,
            donor: None,
            trace: Default::default(),
            additive: false,
            linked_donor: false,
        }
    }

    pub(in crate::lake) fn receipt<'a>(&'a self, admission: &'a Admission) -> Receipt<'a> {
        let mut receipt = Receipt::new(
            self.status,
            admission.root(),
            Some(&admission.pins.identity),
        );
        receipt.method = self.method;
        receipt.donor = self.donor.as_deref();
        receipt.clonefile_attempts = self.trace.attempts;
        receipt.clonefile_errnos = &self.trace.errnos;
        receipt.clonefile_cleanup_error = self.trace.cleanup.as_deref();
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
        launch: impl FnOnce(&[u8]) -> Result<u8>,
    ) -> Result<u8> {
        use std::io::Write;
        if !matches!(self.status, "failed" | "refused") {
            match self.observe(admission) {
                Ok(state) => {
                    return writer::admitted(
                        admission,
                        state,
                        self.receipt(admission),
                        true,
                        launch,
                    )
                }
                Err(e) => self.observation_failure(admission, e.to_string()),
            }
        }
        let line = self.receipt(admission).render()?;
        io::stderr().write_all(&line)?;
        Ok(2)
    }

    fn observation_failure(&mut self, admission: &Admission, reason: String) {
        self.status = "failed";
        self.method = "none";
        self.inventory = (None, vec![]);
        if let Some(main) = self.donor.as_deref().filter(|_| self.linked_donor) {
            self.reason = Some(provision::linked_failure(
                admission.root(),
                main,
                Some(reason),
                false,
            ));
            self.trace = Default::default();
            return;
        }
        self.archive = Attempt::not_attempted();
        self.reason = Some(reason);
        self.donor = None;
    }

    fn observe(&mut self, admission: &Admission) -> Result<State> {
        let lake = admission.owned_lake()?;
        if self.additive {
            return Ok(State::inspect(lake));
        }
        let probe_mathlib = || Warmth::probe(&lake.join("packages/mathlib/.lake/build/lib/lean"));
        let mut mathlib = (self.status == "present").then(probe_mathlib);
        let linked = worktrees::locate(admission.root())?.linked;
        if linked {
            self.archive = Attempt::skipped("linked worktree: release archive disabled");
        } else if check_archive_age(&mathlib, &self.project, self.archive.outcome) {
            match archive::expired(admission.root(), std::time::SystemTime::now()) {
                Ok(true) => {
                    self.archive = archive::fetch(admission, true)?;
                    if matches!(self.archive.outcome, ArchiveOutcome::Unpacked) {
                        self.project = Warmth::probe(&lake.join("build/lib/lean"));
                        mathlib = None;
                    }
                }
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
