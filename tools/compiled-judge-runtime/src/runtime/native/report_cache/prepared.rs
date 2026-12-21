//! Owned data collected while the cache writer is active.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::Warmth;
#[cfg(not(verus_keep_ghost))]
use super::*;
use crate::policy::ArchiveOutcome;
#[cfg(not(verus_keep_ghost))]
use report_admission::Admission;
#[cfg(not(verus_keep_ghost))]
use report_archive::Attempt;
#[cfg(not(verus_keep_ghost))]
use report_receipt::Receipt;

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
pub(in crate::runtime::native) struct Prepared {
    pub(in crate::runtime::native) status: &'static str,
    pub(in crate::runtime::native) method: &'static str,
    pub(in crate::runtime::native) reason: Option<String>,
    pub(in crate::runtime::native) stamp_miss: Option<&'static str>,
    pub(in crate::runtime::native) inventory: (Option<usize>, Vec<String>),
    pub(in crate::runtime::native) archive: Attempt,
    pub(in crate::runtime::native) project: Warmth,
    pub(super) donor: Option<PathBuf>,
    pub(super) trace: clonefile::Trace,
    pub(super) additive: bool,
    pub(super) linked_donor: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Prepared {
    pub(in crate::runtime::native) fn from_fetch(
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
            Warmth::Cold => report_archive::fetch(admission, false)?,
            Warmth::Warm => Attempt::skipped("project olean state is warm"),
            Warmth::Failed(_) => Attempt::skipped("project olean state is probe_failed"),
        };
        if matches!(archive.outcome, ArchiveOutcome::Unpacked) {
            *project = Warmth::probe(&admission.owned_lake()?.join("build/lib/lean"));
        }
        Ok(archive)
    }

    pub(in crate::runtime::native) fn matching(
        admission: &Admission,
        mut project: Warmth,
    ) -> Result<Self> {
        let lake = admission.owned_lake()?;
        let archive = match project {
            Warmth::Cold => match inspect(&lake.join("build")) {
                Ok(None) => report_archive::fetch(admission, false)?,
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

    pub(in crate::runtime::native) fn present(
        lake: &Path,
        project: Warmth,
        archive: Attempt,
    ) -> Self {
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

    pub(in crate::runtime::native) fn receipt<'a>(
        &'a self,
        admission: &'a Admission,
    ) -> Receipt<'a> {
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

    // #226 passes refreshWarmArchive=false only on the initial matching
    // stamp path. The reproduction paths still use the default true.
    pub(in crate::runtime::native) fn finish(
        mut self,
        admission: &Admission,
        argv: &[OsString],
        maintenance: &mut report_maintenance::Maintenance,
    ) -> Result<u8> {
        use std::io::Write;
        if !matches!(self.status, "failed" | "refused") {
            match self.observe(admission) {
                Ok(state) => {
                    return report_writer::execute(admission, argv, state, self.receipt(admission))
                }
                Err(e) => self.observation_failure(admission, e.to_string()),
            }
        }
        let line = self.receipt(admission).render()?;
        maintenance.failure_receipt(&line);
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
        let linked = report_worktrees::locate(admission.root())?.linked;
        if linked {
            self.archive = Attempt::skipped("linked worktree: release archive disabled");
        } else if check_archive_age(&mathlib, &self.project, self.archive.outcome) {
            match report_archive::expired(admission.root(), std::time::SystemTime::now()) {
                Ok(true) => {
                    self.archive = report_archive::fetch(admission, true)?;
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

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn rejected_retirement_preserves_outputs_and_returns_a_failure_receipt() -> Result<()> {
        let tmp = report_pins::tests::fixture()?;
        let root = tmp.path().canonicalize()?;
        assert!(Command::new("git")
            .current_dir(&root)
            .args(["init", "-q"])
            .status()?
            .success());
        let admission =
            report_admission::acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        let lake = admission.owned_lake()?;
        fs::write(root.join("lakefile.toml"), "name = 'trureturing'\n")?;
        let old = lake.join("build/lib/lean/LeanInformationAudit");
        fs::create_dir_all(&old)?;
        fs::write(old.join("old.olean"), "keep")?;
        std::os::unix::fs::symlink("old.olean", old.join("link"))?;
        let mut cache = Prepared::matching(&admission, Warmth::Warm)?;
        let error = cache.observe(&admission).err().expect("unsafe output");
        cache.observation_failure(&admission, error.to_string());
        let line = cache.receipt(&admission).render()?;
        let row: Value = serde_json::from_slice(line.strip_prefix(b"LEAN_CACHE ").unwrap())?;
        assert_eq!(row["status"], "failed");
        assert_eq!(row["method"], "none");
        assert_eq!(
            row["reason"],
            format!(
                "cache output contains a forbidden symlink: {}",
                old.join("link").display()
            )
        );
        assert!(row["archive_skip_reason"].is_null());
        assert_eq!(fs::read(old.join("old.olean"))?, b"keep");
        assert!(old.join("link").is_symlink());
        Ok(())
    }
}
