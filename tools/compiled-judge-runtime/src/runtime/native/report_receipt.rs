//! Wire format for the Report worker's LEAN_CACHE line.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::report_admission::ReceiptFormat;
#[cfg(not(verus_keep_ghost))]
use super::report_cache::{State, Warmth};
#[cfg(not(verus_keep_ghost))]
use super::Result;
#[cfg(not(verus_keep_ghost))]
use serde::ser::{SerializeMap, Serializer};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg_attr(verus_keep_ghost, verus_spec(errno => ensures
    errnos.len() == 0 ==> errno == None::<i32>,
    errnos.len() > 0 ==> errno == Some(errnos@.last())
))]
fn clonefile_errno(errnos: &[i32]) -> Option<i32> {
    if errnos.is_empty() {
        None
    } else {
        Some(errnos[errnos.len() - 1])
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Receipt<'a> {
    pub(super) status: &'a str,
    pub(super) worktree: &'a Path,
    pub(super) donor: Option<&'a Path>,
    pub(super) method: &'a str,
    pub(super) reason: Option<&'a str>,
    pub(super) stamp_miss: Option<&'a str>,
    pub(super) pin_sha256: Option<&'a str>,
    pub(super) clonefile_errnos: &'a [i32],
    pub(super) clonefile_attempts: u32,
    pub(super) clonefile_cleanup_error: Option<&'a str>,
    pub(super) mathlib_missing_olean_files: Option<usize>,
    pub(super) mathlib_missing_olean_samples: &'a [String],
    pub(super) archive_status: &'a str,
    pub(super) archive_mode: Option<&'a str>,
    pub(super) archive_skip_reason: Option<&'a str>,
    pub(super) archive_reason: Option<&'a str>,
    pub(super) archive_producer_commit_sha: Option<&'a str>,
    pub(super) archive_workflow_run_id: Option<&'a str>,
    pub(super) state: Option<&'a State>,
    pub(super) cold_build_consent: bool,
}

#[cfg(not(verus_keep_ghost))]
fn warmth(value: &Warmth) -> (&'static str, Option<&str>) {
    match value {
        Warmth::Cold => ("cold", None),
        Warmth::Warm => ("warm", None),
        Warmth::Failed(reason) => ("probe_failed", Some(reason)),
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'a> Receipt<'a> {
    pub(super) fn new(status: &'a str, worktree: &'a Path, pin_sha256: Option<&'a str>) -> Self {
        Self {
            status,
            worktree,
            donor: None,
            method: "none",
            reason: None,
            stamp_miss: None,
            pin_sha256,
            clonefile_errnos: &[],
            clonefile_attempts: 0,
            clonefile_cleanup_error: None,
            mathlib_missing_olean_files: None,
            mathlib_missing_olean_samples: &[],
            archive_status: "not_attempted",
            archive_mode: None,
            archive_skip_reason: None,
            archive_reason: None,
            archive_producer_commit_sha: None,
            archive_workflow_run_id: None,
            state: None,
            cold_build_consent: false,
        }
    }

    pub(super) fn render(&self) -> Result<Vec<u8>> {
        let mut line = b"LEAN_CACHE ".to_vec();
        let mut serializer = serde_json::Serializer::with_formatter(&mut line, ReceiptFormat);
        // Serialize in RenderReceipt order, then append the observed state and consent.
        let mut map = serializer.serialize_map(None)?;
        map.serialize_entry("status", self.status)?;
        map.serialize_entry("worktree", self.worktree)?;
        map.serialize_entry("donor", &self.donor)?;
        map.serialize_entry("method", self.method)?;
        map.serialize_entry("reason", &self.reason)?;
        map.serialize_entry("stamp_miss", &self.stamp_miss)?;
        map.serialize_entry("pin_sha256", &self.pin_sha256)?;
        map.serialize_entry("clonefile_errno", &clonefile_errno(self.clonefile_errnos))?;
        map.serialize_entry("clonefile_errnos", self.clonefile_errnos)?;
        map.serialize_entry("clonefile_attempts", &self.clonefile_attempts)?;
        map.serialize_entry("clonefile_cleanup_error", &self.clonefile_cleanup_error)?;
        map.serialize_entry(
            "mathlib_missing_olean_files",
            &self.mathlib_missing_olean_files,
        )?;
        map.serialize_entry(
            "mathlib_missing_olean_samples",
            self.mathlib_missing_olean_samples,
        )?;
        map.serialize_entry("archive_status", self.archive_status)?;
        map.serialize_entry("archive_mode", &self.archive_mode)?;
        map.serialize_entry("archive_skip_reason", &self.archive_skip_reason)?;
        map.serialize_entry("archive_reason", &self.archive_reason)?;
        map.serialize_entry(
            "archive_producer_commit_sha",
            &self.archive_producer_commit_sha,
        )?;
        map.serialize_entry("archive_workflow_run_id", &self.archive_workflow_run_id)?;
        if let Some(state) = self.state {
            let (mathlib, mathlib_error) = warmth(&state.mathlib);
            let (project, project_error) = warmth(&state.project);
            map.serialize_entry("mathlib_olean_state", mathlib)?;
            map.serialize_entry("mathlib_olean_probe_error", &mathlib_error)?;
            map.serialize_entry("project_olean_state", project)?;
            map.serialize_entry("project_olean_probe_error", &project_error)?;
            if self.cold_build_consent {
                map.serialize_entry("cold_build_consent", &true)?;
            }
        }
        map.end()?;
        line.push(b'\n');
        Ok(line)
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    fn line(receipt: &Receipt<'_>, expected: &str) -> Result<()> {
        assert_eq!(
            receipt.render()?,
            format!("LEAN_CACHE {expected}\n").as_bytes()
        );
        Ok(())
    }

    #[test]
    fn present_main_checkout_has_known_inventory_and_no_consent() -> Result<()> {
        let state = State {
            mathlib: Warmth::Warm,
            project: Warmth::Warm,
        };
        let mut receipt = Receipt::new("present", Path::new("/main"), Some("sha256:pin"));
        receipt.state = Some(&state);
        receipt.mathlib_missing_olean_files = Some(0);
        receipt.archive_skip_reason = Some("project olean state is warm");
        line(
            &receipt,
            concat!(
                r#"{"status":"present","worktree":"/main","donor":null,"method":"none","reason":null,"stamp_miss":null,"pin_sha256":"sha256:pin","#,
                r#""clonefile_errno":null,"clonefile_errnos":[],"clonefile_attempts":0,"clonefile_cleanup_error":null,"#,
                r#""mathlib_missing_olean_files":0,"mathlib_missing_olean_samples":[],"#,
                r#""archive_status":"not_attempted","archive_mode":null,"archive_skip_reason":"project olean state is warm","archive_reason":null,"archive_producer_commit_sha":null,"archive_workflow_run_id":null,"#,
                r#""mathlib_olean_state":"warm","mathlib_olean_probe_error":null,"project_olean_state":"warm","project_olean_probe_error":null}"#
            ),
        )
    }

    #[test]
    fn ready_scoped_has_unknown_inventory_even_with_warm_mathlib() -> Result<()> {
        let state = State {
            mathlib: Warmth::Warm,
            project: Warmth::Cold,
        };
        let mut receipt = Receipt::new("ready", Path::new("/main"), Some("pin"));
        receipt.method = "lake-local";
        receipt.archive_skip_reason = Some("scoped build");
        receipt.state = Some(&state);
        line(
            &receipt,
            concat!(
                r#"{"status":"ready","worktree":"/main","donor":null,"method":"lake-local","reason":null,"stamp_miss":null,"pin_sha256":"pin","#,
                r#""clonefile_errno":null,"clonefile_errnos":[],"clonefile_attempts":0,"clonefile_cleanup_error":null,"#,
                r#""mathlib_missing_olean_files":null,"mathlib_missing_olean_samples":[],"#,
                r#""archive_status":"not_attempted","archive_mode":null,"archive_skip_reason":"scoped build","archive_reason":null,"archive_producer_commit_sha":null,"archive_workflow_run_id":null,"#,
                r#""mathlib_olean_state":"warm","mathlib_olean_probe_error":null,"project_olean_state":"cold","project_olean_probe_error":null}"#
            ),
        )
    }

    #[test]
    fn failed_clone_keeps_last_errno_and_escapes_diagnostics_without_state() -> Result<()> {
        let mut receipt = Receipt::new("failed", Path::new("/a+b"), None);
        receipt.donor = Some(Path::new("/donor"));
        receipt.method = "clonefile";
        receipt.stamp_miss = Some("mismatch");
        receipt.reason = Some("<\"&'>\n\u{4e2d}\u{1f600}");
        receipt.clonefile_errnos = &[16, 5];
        receipt.clonefile_attempts = 3;
        receipt.clonefile_cleanup_error = Some("failed\\path");
        line(
            &receipt,
            concat!(
                r#"{"status":"failed","worktree":"/a\u002Bb","donor":"/donor","method":"clonefile","reason":"\u003C\u0022\u0026\u0027\u003E\n\u4E2D\uD83D\uDE00","stamp_miss":"mismatch","pin_sha256":null,"#,
                r#""clonefile_errno":5,"clonefile_errnos":[16,5],"clonefile_attempts":3,"clonefile_cleanup_error":"failed\\path","#,
                r#""mathlib_missing_olean_files":null,"mathlib_missing_olean_samples":[],"#,
                r#""archive_status":"not_attempted","archive_mode":null,"archive_skip_reason":null,"archive_reason":null,"archive_producer_commit_sha":null,"archive_workflow_run_id":null}"#
            ),
        )
    }

    #[test]
    fn reproduced_existing_preserves_sample_order_and_appends_consent_last() -> Result<()> {
        let samples = ["Mathlib/Z".to_owned(), "Mathlib/A".to_owned()];
        let state = State {
            mathlib: Warmth::Warm,
            project: Warmth::Cold,
        };
        let mut receipt = Receipt::new("fetched", Path::new("/main"), Some("pin"));
        receipt.method = "cache-get";
        receipt.reason = Some("cache producer stamp is absent; ran the current-pin producer in place; the pin-identity stamp was published after the producer completed");
        receipt.stamp_miss = Some("missing");
        receipt.mathlib_missing_olean_files = Some(2);
        receipt.mathlib_missing_olean_samples = &samples;
        receipt.state = Some(&state);
        receipt.cold_build_consent = true;
        line(
            &receipt,
            concat!(
                r#"{"status":"fetched","worktree":"/main","donor":null,"method":"cache-get","reason":"cache producer stamp is absent; ran the current-pin producer in place; the pin-identity stamp was published after the producer completed","stamp_miss":"missing","pin_sha256":"pin","#,
                r#""clonefile_errno":null,"clonefile_errnos":[],"clonefile_attempts":0,"clonefile_cleanup_error":null,"#,
                r#""mathlib_missing_olean_files":2,"mathlib_missing_olean_samples":["Mathlib/Z","Mathlib/A"],"#,
                r#""archive_status":"not_attempted","archive_mode":null,"archive_skip_reason":null,"archive_reason":null,"archive_producer_commit_sha":null,"archive_workflow_run_id":null,"#,
                r#""mathlib_olean_state":"warm","mathlib_olean_probe_error":null,"project_olean_state":"cold","project_olean_probe_error":null,"cold_build_consent":true}"#
            ),
        )
    }

    #[test]
    fn archive_identity_is_text_and_probe_errors_follow_their_state() -> Result<()> {
        let state = State {
            mathlib: Warmth::Failed("mathlib\tdenied".into()),
            project: Warmth::Failed("project <denied>".into()),
        };
        let mut receipt = Receipt::new("present", Path::new("/main"), Some("pin"));
        receipt.archive_status = "rejected";
        receipt.archive_mode = Some("verification");
        receipt.archive_reason = Some("source mismatch");
        receipt.archive_producer_commit_sha = Some("commit");
        receipt.archive_workflow_run_id = Some("00123");
        receipt.state = Some(&state);
        line(
            &receipt,
            concat!(
                r#"{"status":"present","worktree":"/main","donor":null,"method":"none","reason":null,"stamp_miss":null,"pin_sha256":"pin","#,
                r#""clonefile_errno":null,"clonefile_errnos":[],"clonefile_attempts":0,"clonefile_cleanup_error":null,"#,
                r#""mathlib_missing_olean_files":null,"mathlib_missing_olean_samples":[],"#,
                r#""archive_status":"rejected","archive_mode":"verification","archive_skip_reason":null,"archive_reason":"source mismatch","archive_producer_commit_sha":"commit","archive_workflow_run_id":"00123","#,
                r#""mathlib_olean_state":"probe_failed","mathlib_olean_probe_error":"mathlib\tdenied","project_olean_state":"probe_failed","project_olean_probe_error":"project \u003Cdenied\u003E"}"#
            ),
        )
    }
}
