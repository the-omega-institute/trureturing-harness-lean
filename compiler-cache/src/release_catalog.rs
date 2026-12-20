#![cfg_attr(verus_keep_ghost, allow(dead_code))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay == if status == 500 || status == 502 || status == 503 || status == 504 {
        if attempt == 0 { 1u8 } else if attempt == 1 { 2u8 } else if attempt == 2 { 4u8 } else { 0u8 }
    } else { 0u8 }
))]
fn get_retry_delay(status: u16, attempt: u8) -> u8 {
    match (status, attempt) {
        (500 | 502 | 503 | 504, 0) => 1,
        (500 | 502 | 503 | 504, 1) => 2,
        (500 | 502 | 503 | 504, 2) => 4,
        _ => 0,
    }
}

#[derive(Clone, Copy)]
enum Stage {
    Lookup,
    Create,
    Reread,
}

enum FailureAction {
    Create,
    Reread,
    KeepCreateError,
    ReturnError,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (matches!(action, FailureAction::Create) == (matches!(stage, Stage::Lookup) && http_failure && missing))
    && (matches!(action, FailureAction::Reread) == (matches!(stage, Stage::Create) && http_failure))
    && (matches!(action, FailureAction::KeepCreateError) == (matches!(stage, Stage::Reread) && http_failure && missing))
    && (matches!(action, FailureAction::ReturnError) == !(http_failure && (matches!(stage, Stage::Create) || missing)))
))]
fn after_failure(stage: Stage, http_failure: bool, missing: bool) -> FailureAction {
    match (stage, http_failure, missing) {
        (Stage::Lookup, true, true) => FailureAction::Create,
        (Stage::Create, true, _) => FailureAction::Reread,
        (Stage::Reread, true, true) => FailureAction::KeepCreateError,
        _ => FailureAction::ReturnError,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(open => ensures open == (same_tag && !draft && !prerelease)))]
fn regular_release(same_tag: bool, draft: bool, prerelease: bool) -> bool {
    same_tag && !draft && !prerelease
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn get_retries_only_transient_statuses_and_stops_after_the_fourth_attempt() {
        for status in [500, 502, 503, 504] {
            assert_eq!(
                [0, 1, 2, 3].map(|attempt| get_retry_delay(status, attempt)),
                [1, 2, 4, 0]
            );
        }
        for status in [200, 302, 403, 404, 422, 429, 501, 505] {
            assert_eq!(
                [0, 1, 2, 3].map(|attempt| get_retry_delay(status, attempt)),
                [0; 4]
            );
        }
    }

    #[test]
    fn catalog_preserves_create_failure_only_if_the_reread_is_missing() {
        assert!(matches!(
            after_failure(Stage::Lookup, true, true),
            FailureAction::Create
        ));
        assert!(matches!(
            after_failure(Stage::Lookup, true, false),
            FailureAction::ReturnError
        ));
        assert!(matches!(
            after_failure(Stage::Create, true, false),
            FailureAction::Reread
        ));
        assert!(matches!(
            after_failure(Stage::Create, false, false),
            FailureAction::ReturnError
        ));
        assert!(matches!(
            after_failure(Stage::Reread, true, true),
            FailureAction::KeepCreateError
        ));
        assert!(matches!(
            after_failure(Stage::Reread, true, false),
            FailureAction::ReturnError
        ));
    }

    #[test]
    fn catalog_accepts_only_a_regular_release_at_the_requested_tag() {
        assert!(regular_release(true, false, false));
        assert!(!regular_release(false, false, false));
        assert!(!regular_release(true, true, false));
        assert!(!regular_release(true, false, true));
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::publication_policy::commit_id;
    use serde_json::{Value, json};
    use std::env;
    use std::error::Error;
    use std::ffi::OsString;
    use std::path::Path;
    use std::process::{Command, ExitCode, Stdio};
    use std::time::{Duration, Instant};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    struct HttpFailure {
        diagnostic: String,
        message: Option<String>,
    }

    impl HttpFailure {
        fn status(&self) -> u16 {
            self.diagnostic
                .strip_prefix("HTTP ")
                .and_then(|rest| rest.split_once(':'))
                .and_then(|(code, _)| code.parse().ok())
                .unwrap_or(0)
        }

        fn missing(&self) -> bool {
            let body: Option<Value> = self
                .message
                .as_deref()
                .and_then(|body| serde_json::from_str(body).ok());
            match body.as_ref().and_then(|body| body.get("status")) {
                Some(status) => status.as_str() == Some("404") || status.as_i64() == Some(404),
                None => self
                    .diagnostic
                    .match_indices("HTTP 404")
                    .any(|(start, matched)| {
                        let end = start + matched.len();
                        let word = |c: char| c.is_alphanumeric() || c == '_';
                        !self.diagnostic[..start].ends_with(word)
                            && !self.diagnostic[end..].starts_with(word)
                    }),
            }
        }
    }

    enum Failure {
        Http(HttpFailure),
        Other(Box<dyn Error>),
    }

    impl Failure {
        fn action(&self, stage: Stage) -> FailureAction {
            match self {
                Self::Http(error) => {
                    // Creation failures always cause a reread, irrespective of their body.
                    let missing = !matches!(stage, Stage::Create) && error.missing();
                    after_failure(stage, true, missing)
                }
                Self::Other(_) => after_failure(stage, false, false),
            }
        }

        fn diagnostic(&self) -> String {
            match self {
                Self::Http(error) => error.diagnostic.clone(),
                Self::Other(error) => error.to_string(),
            }
        }
    }

    pub(crate) struct Catalog<'a> {
        root: &'a Path,
        repository: String,
        token: String,
        deadline: Instant,
    }

    impl<'a> Catalog<'a> {
        pub(crate) fn start(root: &'a Path) -> Result<Self> {
            let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
            let seconds = crate::operation_budget::operation_timeout(
                timeout.as_ref().map(|s| s.as_encoded_bytes()),
            )
            .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
            let deadline = Instant::now() + Duration::from_secs(u64::from(seconds));
            let repository = match env::var("STRATALINT_CACHE_REPO") {
                Ok(value) => value,
                Err(env::VarError::NotPresent) => "the-omega-institute/trureturing".to_owned(),
                Err(error) => return Err(error.into()),
            };
            let token = ["GH_TOKEN", "GITHUB_TOKEN"]
                .into_iter()
                .find_map(|key| env::var_os(key).filter(|v| !v.is_empty()));
            let token = if let Some(value) = token {
                value
                    .into_string()
                    .map_err(|_| "invalid GitHub credential")?
            } else {
                let output = crate::operation_budget::output_until(
                    Command::new("gh")
                        .args(["auth", "token", "--hostname", "github.com"])
                        .current_dir(root),
                    deadline,
                )?;
                if !output.status.success() {
                    return Err("GitHub authentication failed".into());
                }
                std::str::from_utf8(&output.stdout)?.trim().to_owned()
            };
            Ok(Self {
                root,
                repository,
                token,
                deadline,
            })
        }

        pub(crate) fn deadline(&self) -> Instant {
            self.deadline
        }

        pub(crate) fn lookup(&self, tag: &str) -> Result<Value> {
            match self.get(&format!("releases/tags/{tag}")) {
                Ok(value) => Ok(value),
                Err(Failure::Http(error)) if error.missing() => Ok(Value::Null),
                Err(error) => Err(error.diagnostic().into()),
            }
        }

        pub(crate) fn download(&self, tag: &str, asset: &Value) -> Result<Vec<u8>> {
            crate::staged_asset::runtime::download(
                self.root,
                &self.repository,
                &self.token,
                self.deadline,
                tag,
                asset,
            )
        }

        fn remaining(&self) -> std::result::Result<Duration, Failure> {
            self.deadline
                .checked_duration_since(Instant::now())
                .filter(|v| !v.is_zero())
                .ok_or_else(|| Failure::Other("Release operation deadline exhausted".into()))
        }

        fn request(
            &self,
            path: &str,
            payload: Option<&str>,
        ) -> std::result::Result<Value, Failure> {
            let method = if payload.is_some() { "POST" } else { "GET" };
            for attempt in 0..8 {
                let timeout = self.remaining()?.min(Duration::from_secs(120));
                let response = crate::catalog_transport::runtime::request(
                    self.root,
                    &self.repository,
                    path,
                    &self.token,
                    payload,
                    timeout,
                )
                .map_err(|_| {
                    Failure::Http(HttpFailure {
                        diagnostic: "GitHub connection interrupted".into(),
                        message: None,
                    })
                })?;
                let status = response.status;
                if (200..300).contains(&status) {
                    return serde_json::from_slice(&response.body)
                        .map_err(|e| Failure::Other(e.into()));
                }
                let message =
                    String::from_utf8_lossy(&response.body[..response.body.len().min(8192)])
                        .into_owned();
                let delay = crate::catalog_rate::runtime::retry_delay(
                    status,
                    &response.headers,
                    &message,
                    attempt,
                )
                .map_err(Failure::Other)?;
                let Some(seconds) = delay.filter(|_| attempt < 7) else {
                    return Err(Failure::Http(HttpFailure {
                        diagnostic: format!("HTTP {status}: {message}"),
                        message: Some(message),
                    }));
                };
                let wait = Duration::from_secs(seconds);
                if wait >= self.remaining()? {
                    return Err(Failure::Other(format!(
                        "GitHub rate limit requires {seconds}s beyond the remaining Release budget"
                    ).into()));
                }
                eprintln!("GitHub rate limit: waiting {seconds}s before retrying {method}");
                std::thread::sleep(wait);
            }
            unreachable!()
        }

        fn get(&self, path: &str) -> std::result::Result<Value, Failure> {
            for attempt in 0..4 {
                let error = match self.request(path, None) {
                    Err(Failure::Http(error)) => error,
                    result => return result,
                };
                let delay = get_retry_delay(error.status(), attempt);
                if delay == 0 {
                    return Err(Failure::Http(error));
                }
                if self.remaining()? <= Duration::from_secs(u64::from(delay)) {
                    return Err(Failure::Http(error));
                }
                eprintln!(
                    "Retrying GET {path} in {delay}s after HTTP {}.",
                    error.status()
                );
                std::thread::sleep(Duration::from_secs(u64::from(delay)));
            }
            unreachable!()
        }
    }

    fn truthy(value: &Value) -> bool {
        match value {
            Value::Null | Value::Bool(false) => false,
            Value::Bool(true) => true,
            Value::Number(value) => value.as_f64() != Some(0.0),
            Value::String(value) => !value.is_empty(),
            Value::Array(value) => !value.is_empty(),
            Value::Object(value) => !value.is_empty(),
        }
    }

    fn open(root: &Path) -> Result<()> {
        let output = Command::new("git")
            .args(["rev-parse", "HEAD"])
            .current_dir(root)
            .stderr(Stdio::inherit())
            .output()?;
        if !output.status.success() {
            return Err("git rev-parse HEAD failed".into());
        }
        let source = std::str::from_utf8(&output.stdout)?.trim();
        if !commit_id(source.as_bytes()) {
            return Err("invalid module cache release tag".into());
        }
        let tag = format!("lean-modules-{source}");
        let path = format!("releases/tags/{tag}");
        let observer = Catalog::start(root)?;
        let repo = &observer.repository;
        let release = match observer.get(&path) {
            Ok(release) => release,
            Err(error) if matches!(error.action(Stage::Lookup), FailureAction::Create) => {
                let payload = json!({
                    "tag_name": tag,
                    "name": format!("Lean compilation cache · {}", &source[..8]),
                    "body": format!("CI uses this cache to restore compiled Lean modules. Available after index verification. [Download the latest Truth snapshot and DAG](https://github.com/{repo}/releases/latest)"),
                    "prerelease": false,
                    "target_commitish": source,
                    "make_latest": "false",
                });
                let wire = crate::staged_compiler::runtime::wire_json(&payload)?;
                match observer.request("releases", Some(&wire)) {
                    Ok(release) => release,
                    Err(create)
                        if matches!(create.action(Stage::Create), FailureAction::Reread) =>
                    {
                        match observer.get(&path) {
                            Ok(release) => release,
                            Err(read)
                                if matches!(
                                    read.action(Stage::Reread),
                                    FailureAction::KeepCreateError
                                ) =>
                            {
                                return Err(format!(
                                    "{}\nNo release for {tag} after the failed create request.",
                                    create.diagnostic()
                                )
                                .into());
                            }
                            Err(read) => return Err(read.diagnostic().into()),
                        }
                    }
                    Err(error) => return Err(error.diagnostic().into()),
                }
            }
            Err(error) => return Err(error.diagnostic().into()),
        };
        let same_tag = release["tag_name"] == tag;
        let draft = release.get("draft");
        let draft_truth = match draft {
            Some(value) if same_tag => truthy(value),
            None if same_tag => return Err("missing module Release draft field".into()),
            _ => false,
        };
        if !regular_release(same_tag, draft_truth, truthy(&release["prerelease"])) {
            return Err(format!("unexpected module Release: {tag}").into());
        }
        let assets = release["assets"]
            .as_array()
            .ok_or("invalid module Release assets")?;
        for asset in assets {
            if asset
                .get("name")
                .is_none_or(|name| name.is_array() || name.is_object())
            {
                return Err("invalid module Release asset name".into());
            }
        }
        if release.get("id").is_none() {
            return Err("missing module Release id".into());
        }
        println!("Opened compiler Release {tag} for the pinned plan.");
        Ok(())
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        let [option, root] = args else {
            eprintln!(
                "usage: trureturing-compiler-publication open-release-catalog --repository PATH"
            );
            return ExitCode::FAILURE;
        };
        if option != "--repository" {
            eprintln!("expected --repository PATH");
            return ExitCode::FAILURE;
        }
        match open(Path::new(root)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
}
