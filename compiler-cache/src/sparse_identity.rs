//! Authenticate a rolling Release source before inspecting candidate producers.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Publisher {
    Reject,
    Direct,
    ManualDev,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route is ManualDev) == (!verification && dispatch),
    (route is Direct) == ((verification || !dispatch)
        && (push || (verification && dispatch) || (!verification && schedule))),
    (route is Reject) == (!push && !dispatch && (verification || !schedule)),
))]
fn publisher(verification: bool, push: bool, schedule: bool, dispatch: bool) -> Publisher {
    if !verification && dispatch {
        Publisher::ManualDev
    } else if push || dispatch || (!verification && schedule) {
        Publisher::Direct
    } else {
        Publisher::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    protected && repository && workflow && source_ref
    && ((route is ManualDev) || ((route is Direct) && same_ref))
)))]
fn source_allowed(
    route: &Publisher,
    protected: bool,
    repository: bool,
    workflow: bool,
    source_ref: bool,
    same_ref: bool,
) -> bool {
    protected
        && repository
        && workflow
        && source_ref
        && match route {
            Publisher::Reject => false,
            Publisher::Direct => same_ref,
            Publisher::ManualDev => true,
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    event && branch && workflow_sha && (manual || source_sha)
)))]
fn matches_event(
    event: bool,
    branch: bool,
    workflow_sha: bool,
    manual: bool,
    source_sha: bool,
) -> bool {
    event && branch && workflow_sha && (manual || source_sha)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    run && attempt && repository && workflow
)))]
fn matches_run(run: bool, attempt: bool, repository: bool, workflow: bool) -> bool {
    run && attempt && repository && workflow
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    allowed_ref && actor && triggering_actor
)))]
fn manual_allowed(allowed_ref: bool, actor: bool, triggering_actor: bool) -> bool {
    allowed_ref && actor && triggering_actor
}

enum Prior {
    Skip,
    Conflict,
    CheckWorkflow,
    Compare,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Skip) == ((route is Reject) || ((route is Direct) && !same_ref)
        || ((route is ManualDev) && !authorized)),
    (result is Conflict) == ((route is Direct) && same_ref && !same_commit),
    (result is CheckWorkflow) == ((route is ManualDev) && authorized),
    (result is Compare) == ((route is Direct) && same_ref && same_commit),
))]
fn prior_action(route: &Publisher, authorized: bool, same_ref: bool, same_commit: bool) -> Prior {
    match route {
        Publisher::Reject => Prior::Skip,
        Publisher::ManualDev => {
            if authorized {
                Prior::CheckWorkflow
            } else {
                Prior::Skip
            }
        }
        Publisher::Direct => {
            if !same_ref {
                Prior::Skip
            } else if !same_commit {
                Prior::Conflict
            } else {
                Prior::Compare
            }
        }
    }
}

enum Ancestry {
    Accept,
    Skip,
    Invalid,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Skip) == unrelated,
    (result is Accept) == (!unrelated && forward && same_base),
    (result is Invalid) == (!unrelated && !(forward && same_base)),
))]
fn ancestry(unrelated: bool, forward: bool, same_base: bool) -> Ancestry {
    if unrelated {
        Ancestry::Skip
    } else if forward && same_base {
        Ancestry::Accept
    } else {
        Ancestry::Invalid
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::publication_policy::{clean_checkout, commit_id};
    use crate::sparse_select::runtime::output;
    use serde_json::Value;
    use std::{env, fs, process::Command};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const REPO: &str = "the-omega-institute/trureturing";
    const DEV: &str = "refs/heads/dev";
    const BAD_RUN: &str = "rolling base requires the protected publisher workflow and run identity";
    const BAD_COMMIT: &str = "source commit must be a nonzero immutable 40-hex SHA";

    #[derive(Debug)]
    pub struct Source {
        pub verification: bool,
        pub reference: String,
        pub commit: String,
    }

    impl Source {
        fn workflow(&self) -> &'static str {
            if self.verification {
                ".github/workflows/ci-publication-verify.yml"
            } else {
                ".github/workflows/lean-cache-publish.yml"
            }
        }

        fn publisher(&self, event: &str) -> Publisher {
            publisher(
                self.verification,
                event == "push",
                event == "schedule",
                event == "workflow_dispatch",
            )
        }
    }

    fn suffix(value: &str) -> bool {
        !value.is_empty()
            && value
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"._/-".contains(&c))
    }

    fn verification_ref(reference: &str) -> bool {
        reference
            .strip_prefix("refs/heads/integration-ci-")
            .and_then(|part| part.strip_suffix("-tests"))
            .is_some_and(suffix)
    }

    fn manual_ref(reference: &str) -> bool {
        reference == DEV
            || reference
                .strip_prefix("refs/heads/integration-")
                .is_some_and(suffix)
    }

    fn positive(value: &str) -> bool {
        matches!(value.as_bytes().first(), Some(b'1'..=b'9'))
            && value.bytes().all(|c| c.is_ascii_digit())
    }

    fn publisher_run(
        source: &Source,
        run: &str,
        attempt: &str,
        request: &mut impl FnMut(&str) -> Result<Value>,
    ) -> Result<Value> {
        if !positive(run) || !positive(attempt) {
            return Err("rolling base requires a valid publisher run and attempt".into());
        }
        let record = request(&format!(
            "repos/{REPO}/actions/runs/{run}/attempts/{attempt}"
        ))?;
        if !matches_run(
            record["id"]
                .as_u64()
                .is_some_and(|id| id.to_string() == run),
            record["run_attempt"]
                .as_u64()
                .is_some_and(|id| id.to_string() == attempt),
            record["repository"]["full_name"] == REPO,
            record["path"] == source.workflow(),
        ) {
            return Err(BAD_RUN.into());
        }
        Ok(record)
    }

    fn comparison(record: &Value, expected: &str) -> Ancestry {
        let status = record["status"].as_str();
        ancestry(
            matches!(status, Some("behind" | "diverged")),
            matches!(status, Some("ahead" | "identical")),
            record["merge_base_commit"]["sha"] == expected,
        )
    }

    fn check_commit(value: &str) -> Result<()> {
        if !commit_id(value.as_bytes()) || value.bytes().all(|c| c == b'0') {
            return Err(BAD_COMMIT.into());
        }
        Ok(())
    }

    fn validate_source_ref(
        reference: &str,
        commit: &str,
        request: &mut impl FnMut(&str) -> Result<Value>,
    ) -> Result<()> {
        check_commit(commit)?;
        let branch = reference
            .strip_prefix("refs/heads/")
            .ok_or("source ref must be a full branch ref")?;
        if !output(Command::new("git").args(["check-ref-format", reference]))?
            .status
            .success()
        {
            return Err("source ref must be a full branch ref".into());
        }
        // The admitted branch alphabet contains only unreserved bytes and '/'.
        let encoded = branch.replace('/', "%2F");
        let snapshot = request(&format!("repos/{REPO}/branches/{encoded}"))?;
        if snapshot["name"] != branch || snapshot["protected"] != true {
            return Err("source branch is not protected or its identity differs".into());
        }
        let tip = snapshot["commit"]
            .as_object()
            .ok_or("source branch snapshot is missing its commit")?
            .get("sha")
            .and_then(Value::as_str)
            .ok_or(BAD_COMMIT)?;
        check_commit(tip)?;
        let record = request(&format!("repos/{REPO}/compare/{commit}...{tip}"))?;
        if !matches!(comparison(&record, commit), Ancestry::Accept) {
            return Err("source commit is not on the protected branch snapshot".into());
        }
        Ok(())
    }

    fn authorized(reference: &str, record: &Value) -> Result<bool> {
        // A denied actor ends the check before the next identity is inspected.
        if !manual_ref(reference) {
            return Ok(false);
        }
        for field in ["actor", "triggering_actor"] {
            let login = record
                .get(field)
                .ok_or(field)?
                .get("login")
                .ok_or("login")?;
            if login != "loning" {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn git(args: &[&str]) -> Result<String> {
        let result = output(Command::new("git").arg("--no-optional-locks").args(args))?;
        if !result.status.success() {
            return Err(format!(
                "git {}: {}",
                args[0],
                String::from_utf8_lossy(&result.stderr).trim()
            )
            .into());
        }
        Ok(String::from_utf8(result.stdout)?)
    }

    fn head() -> Result<String> {
        Ok(git(&["rev-parse", "--verify", "HEAD"])?.trim().to_owned())
    }

    fn current_publisher(
        source: &Source,
        get: impl Fn(&str) -> String,
        read_inputs: impl FnOnce() -> Result<Value>,
        request: &mut impl FnMut(&str) -> Result<Value>,
    ) -> Result<()> {
        let reference = get("GITHUB_REF");
        let event = get("GITHUB_EVENT_NAME");
        let route = source.publisher(&event);
        if !source_allowed(
            &route,
            get("GITHUB_ACTIONS") == "true" && get("GITHUB_REF_PROTECTED") == "true",
            get("STRATALINT_CACHE_REPO") == REPO && get("GITHUB_REPOSITORY") == REPO,
            get("GITHUB_WORKFLOW_REF") == format!("{REPO}/{}@{reference}", source.workflow()),
            if source.verification {
                verification_ref(&source.reference)
            } else {
                source.reference == DEV
            },
            reference == source.reference,
        ) {
            return Err("rolling base requires the matching protected Release publisher".into());
        }
        let record = publisher_run(
            source,
            &get("GITHUB_RUN_ID"),
            &get("GITHUB_RUN_ATTEMPT"),
            request,
        )?;
        let manual = matches!(route, Publisher::ManualDev);
        let sha = record["head_sha"]
            .as_str()
            .ok_or("publisher event commit differs from the checked-out source")?;
        if !matches_event(
            record["event"] == event,
            record["head_branch"]
                .as_str()
                .is_some_and(|b| reference == format!("refs/heads/{b}")),
            sha == get("GITHUB_SHA"),
            manual,
            sha == source.commit,
        ) {
            return Err("publisher event commit differs from the checked-out source".into());
        }
        if manual {
            if !manual_allowed(
                manual_ref(&reference),
                get("GITHUB_ACTOR") == "loning",
                get("GITHUB_TRIGGERING_ACTOR") == "loning",
            ) || !authorized(&reference, &record)?
            {
                return Err(
                    "manual dev Release requires the authorized actor and protected workflow ref"
                        .into(),
                );
            }
            let inputs = read_inputs()?;
            if inputs["operation"] != "release"
                || inputs["source_ref"] != source.reference
                || inputs["source_sha"] != source.commit
            {
                return Err("manual Release event does not select the requested dev source".into());
            }
            if reference != source.reference || sha != source.commit {
                validate_source_ref(&reference, sha, request)?;
            }
        }
        Ok(())
    }

    /// Bind the running publisher to a clean checkout and a protected branch snapshot.
    pub fn source(
        verification: bool,
        request: &mut impl FnMut(&str) -> Result<Value>,
    ) -> Result<Source> {
        let (reference, commit) = if verification {
            (env::var("GITHUB_REF")?, env::var("GITHUB_SHA")?)
        } else {
            (DEV.to_owned(), head()?)
        };
        let source = Source {
            verification,
            reference,
            commit,
        };
        current_publisher(
            &source,
            |name| match env::var(name) {
                Ok(value) => value,
                Err(env::VarError::NotPresent) if name == "STRATALINT_CACHE_REPO" => {
                    REPO.to_owned()
                }
                Err(_) => String::new(),
            },
            || {
                let event: Value =
                    serde_json::from_slice(&fs::read(env::var("GITHUB_EVENT_PATH")?)?)?;
                Ok(event["inputs"].clone())
            },
            request,
        )?;
        // Re-read HEAD after authorizing the run, including for a manual dev dispatch.
        let checkout = head()?;
        let status = git(&["status", "--porcelain", "--untracked-files=normal"])?;
        if !clean_checkout(
            source.commit.as_bytes(),
            checkout.as_bytes(),
            status.as_bytes(),
        ) {
            return Err(
                "rolling base requires a clean checkout at the specified source SHA".into(),
            );
        }
        validate_source_ref(&source.reference, &checkout, request)?;
        Ok(source)
    }

    /// Check a validated snapshot manifest. Ineligible candidates allow the scan to continue.
    pub fn producer(
        source: &Source,
        manifest: &Value,
        request: &mut impl FnMut(&str) -> Result<Value>,
    ) -> Result<bool> {
        let producer = manifest["producer_commit_sha"]
            .as_str()
            .ok_or("missing producer_commit_sha")?;
        let eligible = if source.verification {
            manifest["source_ref"] == source.reference
        } else {
            manifest["source_ref"].is_null()
        };
        if !eligible {
            return Ok(false);
        }
        let publication = manifest["publication_id"]
            .as_str()
            .ok_or("missing publication_id")?;
        if publication.starts_with("ci-") {
            let prior = publisher_run(
                source,
                manifest["workflow_run_id"].as_str().ok_or(BAD_RUN)?,
                manifest["workflow_run_attempt"].as_str().ok_or(BAD_RUN)?,
                request,
            )?;
            let event = prior.get("event").ok_or("missing publisher event")?;
            let route = source.publisher(event.as_str().unwrap_or_default());
            if matches!(route, Publisher::Reject) {
                return Ok(false);
            }
            let branch = prior["head_branch"]
                .as_str()
                .ok_or("missing publisher branch")?;
            let reference = format!("refs/heads/{branch}");
            let allowed = matches!(route, Publisher::ManualDev) && authorized(&reference, &prior)?;
            match prior_action(
                &route,
                allowed,
                reference == source.reference,
                prior["head_sha"] == producer,
            ) {
                Prior::Skip => return Ok(false),
                Prior::Conflict => {
                    return Err("published manifest producer differs from its workflow run".into());
                }
                Prior::CheckWorkflow => {
                    // Historical dispatch inputs are unavailable. Check the workflow
                    // branch independently of the manifest's dev ancestor.
                    validate_source_ref(
                        &reference,
                        prior["head_sha"].as_str().ok_or(BAD_COMMIT)?,
                        request,
                    )?;
                }
                Prior::Compare => {}
            }
        } else if source.verification {
            return Ok(false);
        }
        if !commit_id(producer.as_bytes()) {
            return Err("invalid rolling base ancestry comparison".into());
        }
        let record = request(&format!(
            "repos/{REPO}/compare/{producer}...{}",
            source.commit
        ))?;
        match comparison(&record, producer) {
            Ancestry::Accept => Ok(true),
            Ancestry::Skip => Ok(false),
            Ancestry::Invalid => Err("invalid rolling base ancestry comparison".into()),
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        const SHA: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const HEAD: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        const RUN: &str = "repos/the-omega-institute/trureturing/actions/runs/41/attempts/2";
        const BRANCH: &str = "integration-ci-topic/one-tests";

        fn dev() -> Source {
            Source {
                verification: false,
                reference: DEV.into(),
                commit: HEAD.into(),
            }
        }

        fn manifest() -> Value {
            json!({"producer_commit_sha": SHA, "publication_id": "ci-41-2",
                   "workflow_run_id": "41", "workflow_run_attempt": "2"})
        }

        fn run(source: &Source, event: &str, branch: &str) -> Value {
            json!({"id": 41, "run_attempt": 2, "repository": {"full_name": REPO},
                   "path": source.workflow(), "event": event, "head_branch": branch,
                   "head_sha": SHA, "actor": {"login": "loning"}, "triggering_actor": {"login": "loning"}})
        }

        fn dispatch(name: &str) -> String {
            match name {
                "GITHUB_ACTIONS" | "GITHUB_REF_PROTECTED" => "true".into(),
                "STRATALINT_CACHE_REPO" | "GITHUB_REPOSITORY" => REPO.into(),
                "GITHUB_WORKFLOW_REF" => format!("{REPO}/{}@refs/heads/{BRANCH}", dev().workflow()),
                "GITHUB_REF" => format!("refs/heads/{BRANCH}"),
                "GITHUB_EVENT_NAME" => "workflow_dispatch".into(),
                "GITHUB_ACTOR" | "GITHUB_TRIGGERING_ACTOR" => "loning".into(),
                "GITHUB_RUN_ID" => "41".into(),
                "GITHUB_RUN_ATTEMPT" => "2".into(),
                "GITHUB_SHA" => SHA.into(),
                _ => panic!("unexpected field {name}"),
            }
        }

        #[test]
        fn publisher_rejects_in_order() {
            for (field, reason) in [
                (
                    "GITHUB_REF_PROTECTED",
                    "matching protected Release publisher",
                ),
                (
                    "STRATALINT_CACHE_REPO",
                    "matching protected Release publisher",
                ),
                ("GITHUB_RUN_ATTEMPT", "valid publisher run and attempt"),
            ] {
                let rejected = current_publisher(
                    &dev(),
                    |key| {
                        if key == field {
                            "0".into()
                        } else {
                            dispatch(key)
                        }
                    },
                    || panic!("unexpected event access"),
                    &mut |path| panic!("unexpected request {path}"),
                );
                assert!(rejected.unwrap_err().to_string().ends_with(reason));
            }
            for (field, value, reason) in [
                ("run_attempt", json!(1), BAD_RUN),
                ("id", json!("41"), BAD_RUN),
                ("path", json!("other"), BAD_RUN),
                (
                    "event",
                    json!("push"),
                    "publisher event commit differs from the checked-out source",
                ),
                (
                    "triggering_actor",
                    json!({"login":"other"}),
                    "manual dev Release requires the authorized actor and protected workflow ref",
                ),
            ] {
                let mut prior = run(&dev(), "workflow_dispatch", BRANCH);
                prior[field] = value;
                let error = current_publisher(
                    &dev(),
                    dispatch,
                    || panic!("event read before authorization"),
                    &mut |path| {
                        assert_eq!(path, RUN);
                        Ok(prior.take())
                    },
                )
                .unwrap_err();
                assert_eq!(error.to_string(), reason);
            }
        }

        #[test]
        fn manual_dispatch_checks_inputs_before_workflow_snapshot() -> Result<()> {
            crate::sparse_select::runtime::test_budget();
            let error = current_publisher(
                &dev(),
                dispatch,
                || Ok(json!({"operation":"release","source_ref":DEV,"source_sha":SHA})),
                &mut |path| {
                    assert_eq!(path, RUN);
                    Ok(run(&dev(), "workflow_dispatch", BRANCH))
                },
            )
            .unwrap_err();
            assert_eq!(
                error.to_string(),
                "manual Release event does not select the requested dev source"
            );

            let mut paths = Vec::new();
            current_publisher(
                &dev(),
                dispatch,
                || Ok(json!({"operation":"release","source_ref":DEV,"source_sha":HEAD})),
                &mut |path| {
                    paths.push(path.to_owned());
                    Ok(match paths.len() {
                        1 => run(&dev(), "workflow_dispatch", BRANCH),
                        2 => json!({"name":BRANCH,"protected":true,"commit":{"sha":HEAD}}),
                        3 => json!({"status":"ahead","merge_base_commit":{"sha":SHA}}),
                        _ => panic!("unexpected request {path}"),
                    })
                },
            )?;
            assert_eq!(
                paths,
                [
                    RUN.to_owned(),
                    format!("repos/{REPO}/branches/integration-ci-topic%2Fone-tests"),
                    format!("repos/{REPO}/compare/{SHA}...{HEAD}"),
                ]
            );
            Ok(())
        }

        #[test]
        fn verification_filters_before_checking_the_prior_sha() -> Result<()> {
            let source = Source {
                verification: true,
                reference: format!("refs/heads/{BRANCH}"),
                commit: HEAD.into(),
            };
            let mut candidate = manifest();
            assert!(!producer(&source, &candidate, &mut |_| panic!(
                "wrong scope"
            ))?);
            candidate["source_ref"] = json!(source.reference);
            for (event, branch) in [("schedule", BRANCH), ("push", "dev")] {
                assert!(!producer(&source, &candidate, &mut |path| {
                    assert_eq!(path, RUN);
                    let mut record = run(&source, event, branch);
                    record["head_sha"] = json!(HEAD);
                    Ok(record)
                })?);
            }
            let error = producer(&source, &candidate, &mut |path| {
                assert_eq!(path, RUN);
                let mut record = run(&source, "workflow_dispatch", BRANCH);
                record["head_sha"] = json!(HEAD);
                Ok(record)
            })
            .unwrap_err();
            assert_eq!(
                error.to_string(),
                "published manifest producer differs from its workflow run"
            );
            Ok(())
        }

        #[test]
        fn historical_unknown_events_skip_but_missing_evidence_fails() {
            let mut record = run(&dev(), "push", "dev");
            record["event"] = Value::Null;
            assert!(!producer(&dev(), &manifest(), &mut |_| Ok(record.clone())).unwrap());
            record.as_object_mut().unwrap().remove("event");
            assert!(producer(&dev(), &manifest(), &mut |_| Ok(record.clone())).is_err());
        }

        #[test]
        fn historical_dispatch_stops_at_the_first_denial() -> Result<()> {
            let mut denied = run(&dev(), "workflow_dispatch", BRANCH);
            denied["actor"]["login"] = json!("other");
            denied["triggering_actor"] = Value::Null;
            assert!(!producer(&dev(), &manifest(), &mut |path| {
                assert_eq!(path, RUN);
                Ok(denied.clone())
            })?);
            denied["actor"]["login"] = json!("loning");
            assert!(
                producer(&dev(), &manifest(), &mut |path| {
                    assert_eq!(path, RUN);
                    Ok(denied.clone())
                })
                .is_err()
            );
            Ok(())
        }

        #[test]
        fn prior_dispatch_has_independent_workflow_and_producer_ancestry() -> Result<()> {
            crate::sparse_select::runtime::test_budget();
            let mut prior = run(&dev(), "workflow_dispatch", BRANCH);
            prior["head_sha"] = json!(HEAD);
            let mut calls = 0;
            assert!(producer(&dev(), &manifest(), &mut |path| {
                calls += 1;
                match calls {
                    1 => {
                        assert_eq!(path, RUN);
                        Ok(prior.take())
                    }
                    2 => Ok(json!({"name":BRANCH,"protected":true,"commit":{"sha":HEAD}})),
                    3 => {
                        assert_eq!(path, format!("repos/{REPO}/compare/{HEAD}...{HEAD}"));
                        Ok(json!({"status":"identical","merge_base_commit":{"sha":HEAD}}))
                    }
                    4 => {
                        assert_eq!(path, format!("repos/{REPO}/compare/{SHA}...{HEAD}"));
                        Ok(json!({"status":"ahead","merge_base_commit":{"sha":SHA}}))
                    }
                    _ => panic!("unexpected request {path}"),
                }
            })?);
            assert_eq!(calls, 4);
            Ok(())
        }

        #[test]
        fn ancestry_distinguishes_misses_from_bad_evidence() -> Result<()> {
            let legacy = json!({"producer_commit_sha": SHA, "publication_id": "local-aaaaaaaaaaaa-20260101T010101000000Z"});
            for status in ["behind", "diverged"] {
                assert!(!producer(&dev(), &legacy, &mut |_| Ok(
                    json!({"status":status})
                ))?);
            }
            for record in [
                json!({"status":"ahead","merge_base_commit":{"sha":HEAD}}),
                json!({"status":"unknown","merge_base_commit":{"sha":SHA}}),
            ] {
                assert!(producer(&dev(), &legacy, &mut |_| Ok(record.clone())).is_err());
            }
            Ok(())
        }
    }
}
