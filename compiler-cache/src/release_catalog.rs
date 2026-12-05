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

// The HTTP transport is an external input to the verified retry policy.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn observer_script() -> &'static str {
    include_str!("release_catalog_http.py")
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
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::env;
    use std::error::Error;
    use std::ffi::OsString;
    use std::io::{BufRead, BufReader, Write};
    use std::path::Path;
    use std::process::{Child, ChildStdin, ChildStdout, Command, ExitCode, Stdio};
    use std::time::Duration;

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    #[derive(Deserialize)]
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

    #[derive(Deserialize)]
    #[serde(rename_all = "snake_case")]
    enum Reply {
        Value(Value),
        Http(HttpFailure),
        Error(String),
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

    struct Observer {
        child: Child,
        input: ChildStdin,
        output: BufReader<ChildStdout>,
    }

    impl Observer {
        fn start(root: &Path) -> Result<Self> {
            let exe = env::current_exe()?;
            let bin = exe.parent().ok_or("missing compiler-cache bin directory")?;
            let mut child = Command::new("python3")
                .args(["-u", "-B", "-c", super::observer_script()])
                .arg(bin.join("../lib/publication/tools/scripts/worktree"))
                .current_dir(root)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            Ok(Self {
                input: child.stdin.take().unwrap(),
                output: BufReader::new(child.stdout.take().unwrap()),
                child,
            })
        }

        fn exchange(&mut self, request: Value) -> Result<Reply> {
            serde_json::to_writer(&mut self.input, &request)?;
            self.input.write_all(b"\n")?;
            let mut line = String::new();
            if self.output.read_line(&mut line)? == 0 {
                return Err("Release HTTP observer exited without a reply".into());
            }
            Ok(serde_json::from_str(&line)?)
        }

        fn read(&mut self, request: Value) -> std::result::Result<Value, Failure> {
            match self.exchange(request).map_err(Failure::Other)? {
                Reply::Value(value) => Ok(value),
                Reply::Http(error) => Err(Failure::Http(error)),
                Reply::Error(error) => Err(Failure::Other(error.into())),
            }
        }

        fn get(&mut self, path: &str) -> std::result::Result<Value, Failure> {
            for attempt in 0..4 {
                let error = match self.read(json!(["GET", path])) {
                    Err(Failure::Http(error)) => error,
                    result => return result,
                };
                let delay = get_retry_delay(error.status(), attempt);
                if delay == 0 {
                    return Err(Failure::Http(error));
                }
                let remaining = self.read(json!(["remaining"]))?;
                let seconds = remaining
                    .as_f64()
                    .ok_or_else(|| Failure::Other("invalid Release deadline".into()))?;
                if seconds <= f64::from(delay) {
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

    impl Drop for Observer {
        fn drop(&mut self) {
            let _ = self.child.kill();
            let _ = self.child.wait();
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
        let mut observer = Observer::start(root)?;
        let repo = observer
            .read(json!(["repository"]))
            .map_err(|error| error.diagnostic())?;
        let repo = repo.as_str().ok_or("invalid Release repository")?;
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
                match observer.read(json!(["POST", "releases", payload])) {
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
