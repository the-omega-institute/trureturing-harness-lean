//! Observe a protected Report publisher. A rejected write always starts
//! with a fresh publisher and deployment observation, never a cached POST.

mod lifecycle;
#[cfg(any(test, verus_keep_ghost))]
mod lifecycle_tests;
mod members;
#[cfg(any(test, verus_keep_ghost))]
mod members_tests;
mod progress;
mod sample;
mod summary;
mod transport;
#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::run;
#[cfg(not(verus_keep_ghost))]
use runtime::*;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (host && (schedule || (attempt_event && run > 0 && attempt > 0))),
))]
fn trigger(host: bool, schedule: bool, attempt_event: bool, run: u64, attempt: u64) -> bool {
    host && (schedule || (attempt_event && run > 0 && attempt > 0))
}

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{lifecycle, transport::GitHub, trigger};
    use crate::observation::response;
    use serde_json::{json, Value};
    use std::{env, error::Error, fmt, time::SystemTime};

    pub(crate) type Result<T> = std::result::Result<T, Box<dyn Error>>;
    pub(crate) const REPO: &str = "the-omega-institute/trureturing";
    pub(crate) trait Api {
        fn api(&mut self, path: &str, body: Option<Value>, pages: bool) -> Result<Value>;
        fn download(&mut self, path: &str, release_asset: bool) -> Result<Vec<u8>>;
        fn prefix(&mut self, url: &str) -> Result<Box<dyn std::io::Read>>;
        fn sleep(&mut self, seconds: u64);
        fn quota(&mut self) -> Result<Value>;
        fn now(&self) -> Result<u64> {
            Ok(SystemTime::now()
                .duration_since(SystemTime::UNIX_EPOCH)?
                .as_secs())
        }
    }

    #[derive(Debug)]
    pub(crate) struct ApiFailure {
        pub stderr: String,
        pub operation: String,
    }
    impl fmt::Display for ApiFailure {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(f, "GitHub API failed during {}", self.operation)
        }
    }
    impl Error for ApiFailure {}

    // Old gh responses can encode reset seconds as a decimal string.
    fn signed(v: &Value, reset: bool) -> Option<i64> {
        if let Some(n) = v.as_i64() {
            return Some(n);
        }
        if let Some(b) = v.as_bool() {
            return Some(i64::from(b));
        }
        if reset && v.is_string() {
            return v.as_str()?.trim().parse().ok();
        }
        let n = v.as_f64()?;
        (n >= i64::MIN as f64 && n < -(i64::MIN as f64) && (reset || n.fract() == 0.0))
            .then_some(n as i64)
    }

    pub(super) fn retry<T>(
        api: &mut dyn Api,
        read: bool,
        mut operation: impl FnMut(&mut dyn Api) -> Result<T>,
    ) -> Result<T> {
        let (mut delay, mut attempt) = (60u64, 0u64);
        let (name, mode) = if read {
            ("active publisher listing", "read")
        } else {
            ("publisher reconciliation", "reconcile")
        };
        loop {
            let error = match operation(api) {
                Ok(result) => return Ok(result),
                Err(error) => error,
            };
            let Some(failure) = error.downcast_ref::<ApiFailure>() else {
                return Err(error);
            };
            let decision = response(&json!([mode, failure.to_string(), failure.stderr, attempt]));
            let wait = match decision.as_ref() {
                Some(Value::String(action)) if action == "quota" => {
                    let quota = api.quota().unwrap_or(Value::Null);
                    let Ok(now) = api.now() else {
                        return Err(error);
                    };
                    let request = json!([
                        "quota",
                        delay,
                        signed(&quota["remaining"], false),
                        signed(&quota["reset"], true),
                        now
                    ]);
                    let Some(times) = response(&request) else {
                        return Err(error);
                    };
                    let (Some(wait), Some(next)) = (times[0].as_u64(), times[1].as_u64()) else {
                        return Err(error);
                    };
                    delay = next;
                    println!("GitHub rate limit during {name}. Resampling in {wait}s.");
                    wait
                }
                Some(Value::Array(action))
                    if read && action.first().and_then(Value::as_str) == Some("transient") =>
                {
                    let Some(wait) = action.get(1).and_then(Value::as_u64) else {
                        return Err(error);
                    };
                    attempt += 1;
                    println!("GitHub read interrupted during {name}. Retrying in {wait}s.");
                    wait
                }
                _ => return Err(error),
            };
            api.sleep(wait);
        }
    }

    fn observe(api: &mut dyn Api, run: u64, attempt: u64, sample: bool) -> Result<()> {
        let id = retry(api, false, |client| {
            lifecycle::reconcile_once(client, run, attempt, sample)
        })?;
        let result = id.map(|id| id.to_string()).unwrap_or_else(|| "None".into());
        println!("Report publisher {run}/{attempt}, deployment {result}");
        Ok(())
    }

    pub(super) fn mark_updated() -> Result<()> {
        use std::{fs::OpenOptions, io::Write};
        if let Some(path) = env::var_os("GITHUB_ENV").filter(|v| !v.is_empty()) {
            let mut file = OpenOptions::new().create(true).append(true).open(path)?;
            writeln!(file, "REPORT_OBSERVER_UPDATED=true")?;
        }
        Ok(())
    }

    pub(crate) fn run() -> Result<()> {
        let event = env::var("GITHUB_EVENT_NAME")?;
        let schedule = event == "schedule";
        let id = |name| {
            env::var(name)
                .ok()
                .and_then(|v| v.parse::<u64>().ok())
                .unwrap_or(0)
        };
        let (run, attempt) = (id("REPORT_RUN"), id("REPORT_ATTEMPT"));
        if !trigger(
            env::var("GITHUB_REPOSITORY").as_deref() == Ok(REPO),
            schedule,
            event == "workflow_run",
            run,
            attempt,
        ) {
            return Err("invalid repository or publisher attempt".into());
        }
        let mut api = GitHub;
        if !schedule {
            return observe(&mut api, run, attempt, false);
        }
        let path = "actions/workflows/report-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100";
        let pages = retry(&mut api, true, |client| client.api(path, None, true))?;
        for page in pages.as_array().ok_or("missing publisher pages")? {
            for row in page["workflow_runs"]
                .as_array()
                .ok_or("missing publisher attempts")?
            {
                let run = row["id"].as_u64().ok_or("invalid publisher ID")?;
                let attempt = row["run_attempt"]
                    .as_u64()
                    .ok_or("invalid publisher attempt")?;
                if lifecycle::authorized(row, run, attempt) {
                    observe(&mut api, run, attempt, true)?;
                }
            }
        }
        Ok(())
    }
}
