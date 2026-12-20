//! Decode the optional Release fetcher's final LEAN_CACHE_FETCH result.
use super::report_receipt::Receipt;
use crate::policy::{archive_consistent, ArchiveOutcome};
use serde_json::Value;

pub(super) struct Attempt {
    pub(super) outcome: ArchiveOutcome,
    mode: Option<String>,
    producer: Option<String>,
    workflow: Option<String>,
    reason: Option<String>,
    skip: Option<String>,
}

impl Attempt {
    pub(super) fn skipped(reason: impl Into<String>) -> Self {
        Self {
            outcome: ArchiveOutcome::Skipped,
            skip: Some(reason.into()),
            reason: None,
            mode: None,
            producer: None,
            workflow: None,
        }
    }

    pub(super) fn failed(reason: String) -> Self {
        Self {
            outcome: ArchiveOutcome::Failed,
            skip: None,
            reason: Some(reason),
            mode: None,
            producer: None,
            workflow: None,
        }
    }

    pub(super) fn record<'a>(&'a self, receipt: &mut Receipt<'a>) {
        use ArchiveOutcome::*;
        receipt.archive_status = match self.outcome {
            Unpacked => "unpacked",
            Skipped => "not_attempted",
            Miss => "miss",
            Rejected => "rejected",
            Failed => "failed",
        };
        receipt.archive_mode = self.mode.as_deref();
        receipt.archive_skip_reason = self.skip.as_deref();
        receipt.archive_reason = self.reason.as_deref();
        receipt.archive_producer_commit_sha = self.producer.as_deref();
        receipt.archive_workflow_run_id = self.workflow.as_deref();
    }

    pub(super) fn parse(stdout: &[u8], stderr: &[u8], code: i32) -> Self {
        use ArchiveOutcome::*;
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(stdout),
            String::from_utf8_lossy(stderr)
        );
        let Some(line) = text
            .split('\n')
            .rev()
            .find_map(|s| s.trim_start().strip_prefix("LEAN_CACHE_FETCH "))
        else {
            return Self::failed(format!("archive fetcher emitted no receipt (exit {code})"));
        };
        let payload: Value = match serde_json::from_str(line) {
            Ok(value) => value,
            Err(error) => return Self::failed(format!("archive receipt is malformed: {error}")),
        };
        let kind = match &payload {
            Value::Null => "Null",
            Value::Bool(true) => "True",
            Value::Bool(false) => "False",
            Value::String(_) => "String",
            Value::Array(_) => "Array",
            Value::Number(_) => "Number",
            Value::Object(_) => "",
        };
        if !kind.is_empty() {
            return Self::failed(format!("archive receipt is not an object ({kind})"));
        }
        let field = |name: &str| payload[name].as_str().map(str::to_owned);
        let status = field("status");
        let outcome = match status.as_deref() {
            Some("unpacked") => Unpacked,
            Some("skipped") => Skipped,
            Some("miss") => Miss,
            Some("rejected") => Rejected,
            _ => Failed,
        };
        if !archive_consistent(outcome, code == 0) {
            return Self::failed(format!(
                "archive receipt says {} but the fetcher exited {code}",
                status.unwrap_or_default()
            ));
        }
        let mut reason = field("reason");
        match outcome {
            Skipped => {
                return Self::skipped(
                    reason.unwrap_or_else(|| "no archive material was installed".into()),
                )
            }
            Unpacked => reason = None,
            Rejected => {
                if let Some(stage) = field("stage") {
                    reason = Some(format!("{stage}: {}", reason.unwrap_or_default()));
                }
                reason = reason.or(status);
            }
            _ => reason = reason.or(status),
        }
        Self {
            outcome,
            mode: field("mode"),
            producer: field("producer_commit_sha"),
            workflow: field("workflow_run_id"),
            reason,
            skip: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ArchiveOutcome::*;

    #[test]
    fn contradictory_or_missing_receipts_never_claim_installation() {
        for (label, good, outcome) in [
            ("unpacked", 0, Unpacked),
            ("skipped", 0, Skipped),
            ("miss", 1, Miss),
            ("rejected", 1, Rejected),
        ] {
            let line = format!("LEAN_CACHE_FETCH {{\"status\":\"{label}\"}}");
            let parse = |code| Attempt::parse(line.as_bytes(), &[], code);
            assert_eq!(parse(good).outcome, outcome);
            assert_eq!(parse(1 - good).outcome, Failed);
        }
        for payload in ["", "LEAN_CACHE_FETCH []", "LEAN_CACHE_FETCH {"] {
            assert_eq!(Attempt::parse(payload.as_bytes(), &[], 0).outcome, Failed);
        }
    }

    #[test]
    fn last_receipt_in_concatenated_stream_controls_reason_and_provenance() {
        let success = b"LEAN_CACHE_FETCH {\"status\":\"unpacked\"}\n";
        let refusal = br#"  LEAN_CACHE_FETCH {"status":"rejected","stage":"fetch","reason":"absent","producer_commit_sha":"source","workflow_run_id":"42"}
diagnostic"#;
        let attempt = Attempt::parse(success, refusal, 1);
        let mut receipt = Receipt::new("ready", std::path::Path::new("/worktree"), None);
        attempt.record(&mut receipt);
        assert_eq!(receipt.archive_status, "rejected");
        assert_eq!(receipt.archive_reason, Some("fetch: absent"));
        assert_eq!(receipt.archive_producer_commit_sha, Some("source"));
        assert_eq!(receipt.archive_workflow_run_id, Some("42"));
        assert!(receipt.archive_skip_reason.is_none());
    }
}
