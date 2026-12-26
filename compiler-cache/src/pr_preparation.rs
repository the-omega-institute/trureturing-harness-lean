//! Bind a cache preparation to its source PR and the target workflow dispatch.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum PrState {
    Changed,
    LabelRemoved,
    Eligible,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == PrState::Changed) == !(same_head && same_target && same_repository && (open || (packing && merged))),
    (result == PrState::LabelRemoved) == (same_head && same_target && same_repository && open && !packing && !opted_in),
    (result == PrState::Eligible) == (same_head && same_target && same_repository && ((open && (packing || opted_in)) || (packing && merged)))
))]
pub fn pr_state(
    open: bool,
    merged: bool,
    packing: bool,
    opted_in: bool,
    same_head: bool,
    same_target: bool,
    same_repository: bool,
) -> PrState {
    if !same_head || !same_target || !same_repository || !(open || (packing && merged)) {
        PrState::Changed
    } else if !packing && !opted_in {
        PrState::LabelRemoved
    } else {
        PrState::Eligible
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (same_run && same_attempt && pr_event && same_head && same_workflow)
))]
pub fn source_attempt(
    same_run: bool,
    same_attempt: bool,
    pr_event: bool,
    same_head: bool,
    same_workflow: bool,
) -> bool {
    same_run && same_attempt && pr_event && same_head && same_workflow
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (elapsed_ms >= 60000)))]
pub fn expired(elapsed_ms: u128) -> bool {
    elapsed_ms >= 60_000
}

pub enum Metadata {
    Timeout,
    Failed,
    Decode,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Metadata::Timeout) == timed_out,
    (result == Metadata::Failed) == (!timed_out && !success),
    (result == Metadata::Decode) == (!timed_out && success)
))]
pub fn metadata(timed_out: bool, success: bool) -> Metadata {
    if timed_out {
        Metadata::Timeout
    } else if success {
        Metadata::Decode
    } else {
        Metadata::Failed
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{Metadata, PrState, expired, metadata, pr_state, source_attempt};
    use crate::{git, policy};
    use serde_json::{Value, json};
    use std::env;
    use std::error::Error;
    use std::ffi::OsStr;
    use std::path::Path;
    use std::process::Command;
    use std::sync::{
        Arc,
        atomic::{AtomicBool, AtomicUsize, Ordering},
    };

    type Outcome<T> = Result<T, Box<dyn Error>>;
    const WORKFLOW: &str = ".github/workflows/lean-cache-publish.yml";
    const SOURCE_FIELDS: [&str; 8] = [
        "repository",
        "pr",
        "head",
        "merge",
        "base",
        "source_run",
        "source_attempt",
        "target_ref",
    ];

    fn require(value: bool, diagnostic: &'static str) -> Outcome<()> {
        if value {
            Ok(())
        } else {
            Err(diagnostic.into())
        }
    }

    pub(crate) fn check_source(source: &Value) -> Outcome<()> {
        let fields = source.as_object().ok_or("invalid source identity fields")?;
        require(
            fields.len() == SOURCE_FIELDS.len()
                && SOURCE_FIELDS.iter().all(|k| fields.contains_key(*k)),
            "invalid source identity fields",
        )?;
        let repo = source["repository"].as_str().ok_or("invalid repository")?;
        let (org, project) = repo.split_once('/').ok_or("invalid repository")?;
        require(
            org.as_bytes()
                .first()
                .is_some_and(u8::is_ascii_alphanumeric)
                && org.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'-')
                && !matches!(project, "" | "." | "..")
                && project
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b"_.-".contains(&b)),
            "invalid repository",
        )?;
        for field in ["pr", "source_run", "source_attempt"] {
            let number = source[field].as_str().unwrap_or("");
            if !matches!(number.as_bytes().first(), Some(b'1'..=b'9'))
                || !number.bytes().all(|b| b.is_ascii_digit())
            {
                return Err(format!("invalid {field}").into());
            }
        }
        for field in ["head", "merge", "base"] {
            let rev = source[field].as_str().unwrap_or("");
            if !nonzero_oid(rev) {
                return Err(format!("invalid {field}").into());
            }
        }
        let reference = source["target_ref"].as_str().unwrap_or("");
        let branch = reference.strip_prefix("refs/heads/").unwrap_or("");
        require(
            branch == "dev"
                || branch.strip_prefix("integration-").is_some_and(|suffix| {
                    !suffix.is_empty()
                        && suffix
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b"._/-".contains(&b))
                }),
            "target outside protected dev/integration scope",
        )?;
        let check = Command::new("git")
            .args(["check-ref-format", reference])
            .output()?;
        require(check.status.success(), "invalid target ref")
    }

    fn nonzero_oid(value: &str) -> bool {
        policy::commit_id(value.as_bytes()) && value.bytes().any(|b| b != b'0')
    }

    // Each invocation has one metadata phase. Defer termination only while
    // the owned gh group needs cleanup, then restore normal signal behavior
    // before any material observer runs.
    struct Requests<'a> {
        repo: &'a str,
        pass_through: Arc<AtomicBool>,
        signal: Arc<AtomicUsize>,
    }

    impl<'a> Requests<'a> {
        fn new(repo: &'a str) -> Outcome<Self> {
            let pass_through = Arc::new(AtomicBool::new(true));
            let signal = Arc::new(AtomicUsize::new(0));
            for sig in [signal_hook::consts::SIGINT, signal_hook::consts::SIGTERM] {
                signal_hook::flag::register_conditional_default(sig, pass_through.clone())?;
                signal_hook::flag::register_usize(sig, signal.clone(), sig as usize)?;
            }
            Ok(Self {
                repo,
                pass_through,
                signal,
            })
        }

        fn api(&self, path: &str) -> Outcome<Value> {
            let mut command = Command::new("gh");
            command.args(["api", &format!("repos/{}/{path}", self.repo)]);
            self.pass_through.store(false, Ordering::SeqCst);
            let response = crate::operation_budget::capture(&mut command, |start, _| {
                self.signal.load(Ordering::SeqCst) != 0 || expired(start.elapsed().as_millis())
            });
            self.pass_through.store(true, Ordering::SeqCst);
            let signal = self.signal.load(Ordering::SeqCst);
            if signal != 0 {
                signal_hook::low_level::emulate_default_handler(signal as i32)?;
                return Err("GitHub metadata request interrupted".into());
            }
            let (output, stopped) = response?;
            let diagnostic = || String::from_utf8_lossy(&output.stderr).trim().to_owned();
            match metadata(stopped, output.status.success()) {
                Metadata::Decode => Ok(serde_json::from_slice(&output.stdout)?),
                Metadata::Failed => Err(diagnostic().into()),
                Metadata::Timeout => Err(format!(
                    "{}\nGitHub metadata request timed out after 60 seconds",
                    diagnostic()
                )
                .trim()
                .to_owned()
                .into()),
            }
        }
    }

    fn require_ancestor(
        requests: &Requests,
        ancestor: &str,
        target: &str,
        reason: &'static str,
    ) -> Outcome<()> {
        if ancestor == target {
            return Ok(());
        }
        let history = requests.api(&format!("commits?sha={target}&per_page=100"))?;
        let commits = history
            .as_array()
            .ok_or("commit history does not bind the protected target")?;
        require(
            commits.first().is_some_and(|c| c["sha"] == target),
            "commit history does not bind the protected target",
        )?;
        if commits.iter().any(|c| c["sha"] == ancestor) {
            return Ok(());
        }
        let comparison = requests.api(&format!("compare/{ancestor}...{target}"))?;
        require(comparison["merge_base_commit"]["sha"] == ancestor, reason)
    }

    pub(crate) fn same_id(value: &Value, expected: &str) -> bool {
        value.as_str() == Some(expected)
            || value.as_u64().is_some_and(|n| n.to_string() == expected)
    }

    pub fn context(root: &Path, mode: &OsStr) -> Outcome<Value> {
        let packing = mode == "pack";
        require(packing || mode == "prepare", "expected prepare or pack")?;
        let source: Value = serde_json::from_str(&env::var("PR_SOURCE")?)?;
        check_source(&source)?;
        // check_source established all eight string fields.
        let field = |k: &str| source[k].as_str().unwrap();
        let reference = field("target_ref");
        let repo = field("repository");
        require(
            env::var("GITHUB_EVENT_NAME")? == "workflow_dispatch"
                && env::var("GITHUB_REF")? == reference,
            "producer is outside the target dispatch scope",
        )?;
        require(
            env::var("SOURCE_REF")? == reference && env::var("SOURCE_SHA")? == field("merge"),
            "dispatch inputs differ from PR source",
        )?;
        let sha = env::var("GITHUB_SHA")?;
        require(nonzero_oid(&sha), "invalid workflow runtime SHA")?;
        let workflow_ref = env::var("GITHUB_WORKFLOW_REF")?;
        require(
            workflow_ref == format!("{repo}/{WORKFLOW}@{reference}")
                && env::var("GITHUB_WORKFLOW_SHA")? == sha,
            "workflow is not the pinned target runtime",
        )?;
        let observe_git = |args: &[&str]| {
            git(root, args, &[]).map_err(|error| match error {
                crate::Failure::Refused(reason) => reason,
                crate::Failure::Unsupported(reason) => reason.into(),
            })
        };
        require(
            observe_git(&["rev-parse", "HEAD"])? == field("merge"),
            "checkout is not source merge M",
        )?;
        let parents = observe_git(&["show", "-s", "--format=%P", "HEAD"])?;
        require(
            parents
                .split_whitespace()
                .eq([field("base"), field("head")]),
            "source M parents are not B,H",
        )?;
        require(
            env::var("GITHUB_REPOSITORY")? == repo,
            "foreign source repository",
        )?;
        let branch = reference.strip_prefix("refs/heads/").unwrap();
        let requests = Requests::new(repo)?;
        let target = requests.api(&format!("branches/{}", branch.replace('/', "%2F")))?;
        require(
            target["protected"] == true,
            "producer target is not protected",
        )?;
        let target_head = target["commit"]["sha"]
            .as_str()
            .filter(|v| policy::commit_id(v.as_bytes()))
            .ok_or("protected target has no commit identity")?;
        require_ancestor(
            &requests,
            field("base"),
            target_head,
            "B is not in the target history",
        )?;

        let pr = requests.api(&format!("pulls/{}", field("pr")))?;
        require(
            pr["number"].is_u64() && same_id(&pr["number"], field("pr")),
            "source PR identity differs",
        )?;
        let open = pr["state"] == "open";
        let merged = pr["merged"] == true;
        let same_head = pr["head"]["sha"] == field("head");
        let same_target = pr["base"]["ref"] == branch;
        let same_repository = pr["base"]["repo"]["full_name"] == repo;
        let opted_in = pr["labels"]
            .as_array()
            .is_some_and(|a| a.iter().any(|l| l["name"] == "lean-cache-produce"));
        match pr_state(
            open,
            merged,
            packing,
            opted_in,
            same_head,
            same_target,
            same_repository,
        ) {
            PrState::Changed => {
                return Err("PR head or target changed, or PR is no longer open".into());
            }
            PrState::LabelRemoved => return Err("PR is no longer opted-in for preparation".into()),
            PrState::Eligible => {}
        }
        let attempt = requests.api(&format!(
            "actions/runs/{}/attempts/{}",
            field("source_run"),
            field("source_attempt")
        ))?;
        require(
            source_attempt(
                same_id(&attempt["id"], field("source_run")),
                same_id(&attempt["run_attempt"], field("source_attempt")),
                attempt["event"] == "pull_request",
                attempt["head_sha"] == field("head"),
                attempt["path"] == WORKFLOW,
            ),
            "source run does not bind the PR head and workflow",
        )?;
        require_ancestor(
            &requests,
            &sha,
            target_head,
            "workflow runtime is outside target history",
        )?;
        Ok(
            json!({"source":source,"runtime":{"ref":reference,"sha":sha,"workflow_ref":workflow_ref,
            "workflow_sha":sha,"run":env::var("GITHUB_RUN_ID")?,"attempt":env::var("GITHUB_RUN_ATTEMPT")?}}),
        )
    }
}
