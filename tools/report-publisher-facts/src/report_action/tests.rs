#![cfg(test)]

use super::{command::Action, native_operand};
use crate::child_group::InterruptMask;
use std::{
    ffi::OsString,
    fs,
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn executable(name: &Path, code: &str) -> Result<()> {
    fs::write(name, format!("#!/bin/sh\nset -eu\n{code}\n"))?;
    fs::set_permissions(name, fs::Permissions::from_mode(0o700))?;
    Ok(())
}

// Reader capabilities advertised by the fixture publisher.
const HELP: &str =
    "report-action report-archive-checks report-assigned-facts report-assignment-name
report-backfill report-cache-listing report-checkout report-compiler-availability
report-compiler-session report-compose-facts report-conflicts report-coordinate
report-discover-units report-dispatch report-dispatch-batch report-ensure-owners
report-fact-inputs report-final-lane report-final-operand report-fingerprint report-hash-stream
report-index report-inherited-compilers report-install report-lanes report-merge-catalog
report-owner-lanes report-owner-layout report-owners report-paired-shard report-phase
report-plan-artifact report-plan-job report-plan-source report-poll-workers report-prepare-wave
report-projections report-publication report-publish report-publish-operand
report-repair-members report-repair-missing report-reuse report-row report-save-units
report-select-units report-session report-shard report-source report-traces report-unit-row
report-verify-worker report-wave-evidence report-worker-owner report-workers report-writer";

struct Fixture {
    dir: tempfile::TempDir,
    program: PathBuf,
    worker: PathBuf,
    mask: InterruptMask,
}

impl Fixture {
    fn new() -> Result<Self> {
        let dir = tempfile::Builder::new()
            .prefix("Report action ")
            .tempdir()?;
        let worker = dir.path().join("historical worker");
        let program = dir.path().join("publisher");
        executable(
            &dir.path().join("mise"),
            r#"
test "$1" = -C
test "$2" = "$MISE_TRUSTED_CONFIG_PATHS"
test "$MISE_CEILING_PATHS" = "$OWNER/Meta"
test "$MISE_OVERRIDE_CONFIG_FILENAMES" = mise.toml
name=${2##*/}
if test "$3" = install; then
    test "$name" != "${UNAVAILABLE-}"
else
    printf '%s/%s\n' "$OWNER" "$name"
fi"#,
        )?;
        executable(
            &program,
            r#"
case "$1" in
 --help) printf '%s\n' "$WORDS";;
 report-verify-worker)
   test "$TRURETURING_REPORT_WORKER_OWNER" = "$0"
   printf 'verified\n' >> "$LOG"
   exit "${VERIFY_STATUS-0}";;
 report-final-operand|report-publish-operand)
   test "$TRURETURING_REPORT_PUBLICATION" = "$0"
   printf '%s\n' "$1" >> "$LOG"
   printf '%s\n' "$OPERAND";;
 report-restore|report-restore-pr|report-restore-compilers)
   test "$STRATALINT_CACHE_WRITES" = false
   if test "$1" = report-restore-compilers; then
     test "$LEAN_MODULE_ACTIONS_CACHE" = 1
   else
     test "$LEAN_MODULE_ACTIONS_CACHE" = 0
   fi
   test "$PWD" -ef "$OWNER"
   test "$TRURETURING_REPORT_WORKER_RUNTIME" = "$OWNER/pr-report-restore"
   test "$TRURETURING_REPORT_TARGETS" = "$OWNER/module-report-plan"
   printf '%s\n' "$@" "${TRURETURING_REPORT_CACHE-none}" "${TRURETURING_REPORT_COMPILER-none}" >> "$LOG";;
 *)
   test "$TRURETURING_REPORT_CACHE" = "$0"
   test "$LEAN_MODULE_ACTIONS_CACHE" = 1
   test -z "${TRURETURING_REPORT_WAVE+x}"
   test "$TRURETURING_REPORT_COMPILER" = "$OWNER/compiler-pin"
   if test "$1" = report-backfill; then test "$TRURETURING_REPORT_SCRIBE" = "$OWNER/ci-unit-definition"; fi
   printf '%s\n' "$@" >> "$LOG";;
esac"#,
        )?;
        executable(
            &worker,
            r#"
test "$ACTIONS_RUNTIME_TOKEN" = token
test "$TRURETURING_REPORT_CACHE" = "$OWNER/publisher"
test "$TRURETURING_REPORT_PUBLICATION" = "$OWNER/publisher"
printf '%s\n' "$@" >> "$LOG"
exit "${WORKER_STATUS-0}""#,
        )?;
        Ok(Self {
            dir,
            program,
            worker,
            mask: InterruptMask::block()?,
        })
    }

    fn log(&self) -> PathBuf {
        self.dir.path().join("calls")
    }

    fn run(&self, op: &str, overrides: &[(&str, &str)]) -> Result<String> {
        fs::write(self.log(), "")?;
        let root = self.dir.path();
        let mut env: std::collections::BTreeMap<OsString, Option<OsString>> = [
            ("PATH", root.as_os_str().to_owned()),
            ("LOG", self.log().into_os_string()),
            ("OWNER", root.as_os_str().to_owned()),
            ("TRURETURING_REPORT_WORKER_RUNTIME", self.worker.as_os_str().to_owned()),
            ("TRURETURING_REPORT_CACHE", "polluted".into()),
            ("TRURETURING_REPORT_COMPILER", "polluted".into()),
            ("TRURETURING_REPORT_WAVE", "polluted".into()),
            ("RUNNER_TEMP", "/runner directory".into()),
            ("GITHUB_WORKSPACE", "/workspace".into()),
            ("GITHUB_REPOSITORY", "the-omega-institute/trureturing".into()),
            ("GITHUB_EVENT_NAME", "workflow_dispatch".into()),
            ("GITHUB_REF", "refs/heads/dev".into()),
            ("GITHUB_REF_PROTECTED", "true".into()),
            ("GITHUB_WORKFLOW_REF", "the-omega-institute/trureturing/.github/workflows/report-release-publish.yml@refs/heads/dev".into()),
            ("STRATALINT_CACHE_WRITES", "true".into()),
            ("ACTIONS_RUNTIME_TOKEN", "token".into()),
            ("OWNER_RUN", "41".into()),
            ("PARENT_RUN", "57".into()),
            ("PARENT_ATTEMPT", "2".into()),
            ("MODULE_LANE", "2".into()),
            ("LANE", "0".into()),
            ("INPUT_OPERATION", op.into()),
            ("SOURCE", "source".into()),
            ("OPERAND", "native".into()),
            ("INPUT_TARGETS-FILE", "PR targets".into()),
            ("INPUT_REPORT-SELECTION", "PR selection".into()),
            ("WORDS", HELP.into()),
        ].into_iter().map(|(k,v)| (k.into(), Some(v))).collect();
        for (k, v) in overrides {
            env.insert((*k).into(), Some((*v).into()));
        }
        Action {
            env,
            mask: &self.mask,
            root,
            program: &self.program,
        }
        .dispatch()?;
        Ok(fs::read_to_string(self.log())?)
    }
}

#[test]
fn writes_require_the_owner_and_a_complete_inventory_before_any_worker() -> Result<()> {
    let f = Fixture::new()?;
    for (name, value) in [
        ("OWNER_RUN", ""),
        ("TRURETURING_REPORT_WORKER_RUNTIME", ""),
        ("GITHUB_EVENT_NAME", "pull_request"),
        ("GITHUB_WORKFLOW_REF", "untrusted"),
        ("STRATALINT_CACHE_WRITES", "false"),
        ("GITHUB_REF_PROTECTED", "false"),
        ("GITHUB_REF", "refs/heads/master"),
        ("GITHUB_REPOSITORY", "fork/trureturing"),
        ("WORDS", "report-worker-owner report-unit-row-old"),
    ] {
        assert!(f.run("publish", &[(name, value)]).is_err(), "{name}");
        assert_eq!(fs::read(f.log())?, b"");
    }
    for op in ["publish", "reuse"] {
        assert!(f.run(op, &[("VERIFY_STATUS", "53")]).is_err());
        assert_eq!(fs::read(f.log())?, b"verified\n");
    }
    assert_eq!(f.run("reuse", &[])?, "verified\nreport-reuse\n");
    assert_eq!(f.run("coordinate", &[])?, "report-coordinate\n");
    assert_eq!(
        f.run("backfill", &[])?,
        "report-backfill\n--source\nsource\n"
    );
    Ok(())
}

#[test]
fn push_fallback_is_independent_of_read_only_pr_restore() -> Result<()> {
    let f = Fixture::new()?;
    let pull = [("GITHUB_EVENT_NAME", "pull_request")];
    assert!(f.run("restore", &pull).is_err());
    assert!(f.run("restore-pr-reports", &[]).is_err());
    assert!(f.run("restore", &[("INPUT_TARGETS-FILE", "")]).is_err());
    assert_eq!(
        f.run("restore-pr-reports", &pull)?,
        format!(
            "report-restore-pr\nPR selection\n{}\nnone\n",
            f.program.display()
        )
    );
    let owner = f.dir.path().display();
    for unavailable in ["report-publisher-facts", "compiler-pin", ""] {
        let cache = if unavailable == "report-publisher-facts" {
            "none".into()
        } else {
            format!("{owner}/report-publisher-facts")
        };
        let history = if unavailable == "compiler-pin" {
            "none".into()
        } else {
            format!("{owner}/compiler-pin")
        };
        assert_eq!(
            f.run("restore", &[("UNAVAILABLE", unavailable)])?,
            format!("report-restore\nPR targets\n{cache}\n{history}\n")
        );
    }
    Ok(())
}

#[test]
fn exact_operands_preserve_plan_paths_and_worker_errors_never_replay() -> Result<()> {
    let f = Fixture::new()?;
    for bad in [
        b"native".as_slice(),
        b"script\r\n",
        b"",
        b"native\nscript\n",
    ] {
        assert_eq!(native_operand(bad), None);
    }
    assert!(f.run("publish", &[("OPERAND", "bad")]).is_err());
    assert_eq!(fs::read(f.log())?, b"verified\nreport-publish-operand\n");
    for operand in ["native", "script"] {
        let native = operand == "native";
        let script = format!(
            "run\n{}/.github/scripts/report_progress.py",
            f.dir.path().display()
        );
        let ordinary = if native { "publish" } else { &script };
        let final_lane = if native {
            format!("run\n{}", f.program.display())
        } else {
            script.clone()
        };
        let publish = format!("verified\nreport-publish-operand\n--host-root\n/workspace\nreport-worker\n{ordinary}\nwork\n--plan\n/runner directory/report-progress/report-plan.json\n--compiler-plan\n/runner directory/report-progress/module-plan.json\n--lane\n0\n--parent-run\n57\n--parent-attempt\n2\n");
        let finalize = format!("report-final-operand\n--host-root\n/workspace\nreport-worker\n{final_lane}\ncache-final-lane\n--plan\n/runner directory/module-plan.json\n--lane\n2\n");
        for (op, expected) in [("publish", publish), ("finalize-lane", finalize)] {
            assert_eq!(f.run(op, &[("OPERAND", operand)])?, expected);
            assert!(f
                .run(op, &[("OPERAND", operand), ("WORKER_STATUS", "61")])
                .is_err());
            assert_eq!(fs::read_to_string(f.log())?, expected);
        }
    }
    Ok(())
}

#[test]
fn compiler_restore_only_uses_read_only_pinned_inputs() -> Result<()> {
    let f = Fixture::new()?;
    for event in ["push", "pull_request"] {
        let log = f.run(
            "restore-compilers",
            &[
                ("GITHUB_EVENT_NAME", event),
                ("UNAVAILABLE", "report-publisher-facts"),
            ],
        )?;
        assert_eq!(log, "report-restore-compilers\nPR targets\nnone\nnone\n");
    }
    for entry in [
        ("INPUT_TARGETS-FILE", ""),
        ("UNAVAILABLE", "pr-report-restore"),
        ("UNAVAILABLE", "module-report-plan"),
    ] {
        assert!(f.run("restore-compilers", &[entry]).is_err());
        assert_eq!(fs::read(f.log())?.len(), 0);
    }
    Ok(())
}
