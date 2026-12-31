//! GitHub transport for the compiler coordinator.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    (next is Some) == (1 <= attempt < 4),
    next is Some ==> next->Some_0 == attempt + 1 && 2 <= next->Some_0 <= 4,
))]
fn next_attempt(attempt: u8) -> Option<u8> {
    if 1 <= attempt && attempt < 4 {
        Some(attempt + 1)
    } else {
        None
    }
}

enum ReadAction {
    Body,
    Cached,
    Refresh,
    Unexpected304,
    Retry(u8, u128),
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Body) == (success == Some(true) && status != 304),
    (action is Cached) == (status == 304 && cached && matching),
    (action is Refresh) == (status == 304 && cached && !matching),
    (action is Unexpected304) == (status == 304 && !cached),
    (action is Retry) == (status != 304 && success != Some(true) && 1 <= attempt < 4
        && (success is None || limit is Some || status == 404 || status == 408
            || status == 500 || status == 502 || status == 503 || status == 504
            || (status == 0 && interrupted))),
    match action {
        ReadAction::Retry(next, seconds) => next == attempt + 1 && next <= 4
            && seconds == if limit is Some && success is Some { limit->Some_0 }
                else if attempt == 1 { 1u128 } else if attempt == 2 { 2u128 } else { 4u128 },
        _ => true,
    },
    (action is Reject) == (!(action is Body) && !(action is Cached) && !(action is Refresh)
        && !(action is Unexpected304) && !(action is Retry)),
))]
fn read_action(
    success: Option<bool>,
    status: u16,
    cached: bool,
    matching: bool,
    limit: Option<u128>,
    interrupted: bool,
    attempt: u8,
) -> ReadAction {
    if status == 304 {
        return if !cached {
            ReadAction::Unexpected304
        } else if matching {
            ReadAction::Cached
        } else {
            ReadAction::Refresh
        };
    }
    if let Some(true) = success {
        return ReadAction::Body;
    }
    let Some(next) = next_attempt(attempt) else {
        return ReadAction::Reject;
    };
    if let (Some(false), Some(seconds)) = (success, limit) {
        return ReadAction::Retry(next, seconds);
    }
    if success.is_none() {
        return ReadAction::Retry(next, backoff(attempt));
    }
    if matches!(status, 404 | 408 | 500 | 502 | 503 | 504) || (status == 0 && interrupted) {
        ReadAction::Retry(next, backoff(attempt))
    } else {
        ReadAction::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures
    seconds == if attempt == 1 { 1u128 } else if attempt == 2 { 2u128 } else { 4u128 },
))]
fn backoff(attempt: u8) -> u128 {
    match attempt {
        1 => 1,
        2 => 2,
        _ => 4,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures
    seconds >= 1 && seconds >= base as u128,
    reset is Some && reset->Some_0 >= now ==> seconds as int >= reset->Some_0 - now + 1,
    seconds == 1 || seconds == base as u128 || (reset is Some && reset->Some_0 >= now
        && seconds as int == reset->Some_0 - now + 1),
))]
fn rate_wait(base: u64, reset: Option<u64>, now: u64) -> u128 {
    let base = if base == 0 { 1 } else { base as u128 };
    if let Some(target) = reset {
        if target >= now {
            let wait = (target as u128) - (now as u128) + 1;
            if wait > base {
                return wait;
            }
        }
    }
    base
}

// A strong ETag is double quoted (34) and contains only ! (33) or # through ~ (35..126).

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (status == 200 && length <= 4194304 && tag.len() >= 2 && tag@[0] == 34u8
        && tag@[tag.len() - 1] == 34u8
        && forall|j: int| 1 <= j < tag.len() - 1 ==>
            (#[trigger] tag@[j]) == 33u8 || 35u8 <= tag@[j] <= 126u8),
))]
fn cacheable(status: u16, length: usize, tag: &[u8]) -> bool {
    if status != 200 || length > 4 * 1024 * 1024 || tag.len() < 2 {
        return false;
    }
    let end = tag.len() - 1;
    if tag[0] != 34u8 || tag[end] != 34u8 {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i <= end, end == tag.len() - 1,
            forall|j: int| 1 <= j < i ==>
                (#[trigger] tag@[j]) == 33u8 || 35u8 <= tag@[j] <= 126u8,
        decreases end - i,
    ))]
    while i < end {
        let byte = tag[i];
        if byte != 33u8 && !(35u8 <= byte && byte <= 126u8) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!(forall|j: int| 1 <= j < end ==>
                    (#[trigger] tag@[j]) == 33u8 || 35u8 <= tag@[j] <= 126u8));
            }
            return false;
        }
        i += 1;
    }
    true
}

enum Reported {
    Run,
    Reject,
    Retry,
    Unknown,
}

enum DispatchAction {
    Run(u64),
    Reject,
    Retry(u8, u64),
    Unconfirmed,
}

// Only a retry explicitly authorized by the pinned classifier permits another POST.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Run) == (reported is Run && number > 0),
    (action is Reject) == (reported is Reject),
    (action is Retry) == (reported is Retry && number > 0 && 1 <= attempt < 4),
    (action is Unconfirmed) == (!(action is Run) && !(action is Reject) && !(action is Retry)),
    match action {
        DispatchAction::Run(id) => id == number,
        DispatchAction::Retry(next, seconds) => next == attempt + 1 && next <= 4 && seconds == number,
        _ => true,
    },
))]
fn dispatch_action(reported: Reported, number: u64, attempt: u8) -> DispatchAction {
    match reported {
        Reported::Run if number > 0 => DispatchAction::Run(number),
        Reported::Reject => DispatchAction::Reject,
        Reported::Retry if number > 0 => match next_attempt(attempt) {
            Some(next) => DispatchAction::Retry(next, number),
            None => DispatchAction::Unconfirmed,
        },
        _ => DispatchAction::Unconfirmed,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::catalog_rate::runtime::retry_delay;
    use crate::catalog_transport::runtime::Response;
    use crate::observer_io::Scratch;
    use crate::operation_budget::capture;
    use serde_json::Value;
    use std::{
        collections::BTreeMap,
        fs::File,
        io::{self, Seek, Write},
        os::{fd::AsRawFd, unix::process::CommandExt},
        path::{Path, PathBuf},
        process::{Command, Output},
        time::{Duration, Instant, SystemTime, UNIX_EPOCH},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Runner = dyn FnMut(&mut Command, Option<&[u8]>, u64) -> Result<Process>;

    enum Process {
        Output(Output),
        TimedOut,
        Interrupted(io::Error),
    }

    // capture supplies null stdin by default. Open the input before spawning and
    // replace that descriptor in the child while retaining capture's deadline.
    fn input(command: &mut Command, bytes: &[u8]) -> Result<()> {
        let scratch = Scratch::create(
            &std::env::temp_dir().join(format!("compiler-github-{}", uuid::Uuid::new_v4())),
        )?;
        let mut file = File::options()
            .read(true)
            .write(true)
            .create_new(true)
            .open(scratch.0.join("stdin"))?;
        file.write_all(bytes)?;
        file.rewind()?;
        if file.as_raw_fd() <= libc::STDERR_FILENO {
            return Err("cannot reserve GitHub command input descriptor".into());
        }
        // SAFETY: the closure owns the open file. Only dup2 and errno access
        // occur in the child before exec. The original file descriptor is CLOEXEC.
        unsafe {
            command.pre_exec(move || {
                if libc::dup2(file.as_raw_fd(), libc::STDIN_FILENO) < 0 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
        Ok(())
    }

    fn execute(command: &mut Command, bytes: Option<&[u8]>, timeout: u64) -> Result<Process> {
        if let Some(bytes) = bytes {
            input(command, bytes)?;
        }
        let deadline = Instant::now() + Duration::from_secs(timeout);
        match capture(command, |_, complete| {
            !complete && Instant::now() >= deadline
        }) {
            Ok((_, true)) => Ok(Process::TimedOut),
            Ok((output, false)) => Ok(Process::Output(output)),
            // These exec errors cannot come from capture's reads of the child
            // pipes or its wait calls. Other I/O errors leave delivery unknown.
            Err(error)
                if matches!(
                    error.raw_os_error(),
                    Some(
                        libc::ENOENT
                            | libc::ENOTDIR
                            | libc::EACCES
                            | libc::ENOEXEC
                            | libc::E2BIG
                            | libc::ETXTBSY
                    )
                ) =>
            {
                Err(error.into())
            }
            Err(error) => Ok(Process::Interrupted(error)),
        }
    }

    struct Validator {
        endpoint: String,
        tag: String,
        body: Vec<u8>,
    }

    struct Classifier {
        profile: PathBuf,
        binary: PathBuf,
    }

    #[derive(Clone, Copy)]
    enum Read {
        Single,
        Pages,
        Conditional,
    }

    pub(crate) struct Api {
        repo: String,
        page_cache: Option<Validator>,
        classifier: Option<Classifier>,
        run: Box<Runner>,
        sleep: Box<dyn FnMut(Duration)>,
        now: fn() -> u64,
    }

    impl Api {
        pub(crate) fn new(repo: &str) -> Self {
            Self {
                repo: repo.to_owned(),
                page_cache: None,
                classifier: None,
                run: Box::new(execute),
                sleep: Box::new(std::thread::sleep),
                now: || {
                    SystemTime::now()
                        .duration_since(UNIX_EPOCH)
                        .unwrap_or_default()
                        .as_secs()
                },
            }
        }

        pub(crate) fn json(&mut self, endpoint: &str) -> Result<Value> {
            decode(&self.get(endpoint, Read::Single)?.body)
        }

        pub(crate) fn pages(&mut self, endpoint: &str) -> Result<Value> {
            let value = decode(&self.get(endpoint, Read::Pages)?.body)?;
            if !value.is_array() {
                return Err(format!("GitHub {endpoint}: expected a slurped page array").into());
            }
            Ok(value)
        }

        pub(crate) fn conditional(&mut self, endpoint: &str) -> Result<Value> {
            decode(&self.get(endpoint, Read::Conditional)?.body)
        }

        pub(crate) fn page(&mut self, endpoint: &str) -> Result<(Value, bool)> {
            let response = self.get(endpoint, Read::Single)?;
            let more = response
                .headers
                .get("link")
                .is_some_and(|link| link.contains("rel=\"next\""));
            Ok((decode(&response.body)?, more))
        }

        pub(crate) fn archive(&mut self, endpoint: &str) -> Result<Vec<u8>> {
            Ok(self.get(endpoint, Read::Single)?.body)
        }

        fn get(&mut self, endpoint: &str, mode: Read) -> Result<Response> {
            let conditional = matches!(mode, Read::Conditional);
            let pages = matches!(mode, Read::Pages);
            let target = format!("repos/{}/{endpoint}", self.repo);
            let mut attempt = 1;
            loop {
                let saved = if conditional {
                    self.page_cache
                        .as_ref()
                        .filter(|saved| saved.endpoint == endpoint)
                } else {
                    None
                };
                let mut gh = Command::new("gh");
                gh.args(["api", "--allow-escape-sequences"]);
                if pages {
                    gh.args(["--paginate", "--slurp"]);
                } else {
                    gh.arg("--include");
                }
                if let Some(saved) = saved {
                    gh.arg("-H").arg(format!("If-None-Match: {}", saved.tag));
                }
                gh.arg(&target);
                let (success, mut response, message) = match (self.run)(&mut gh, None, 120)? {
                    Process::Output(output) => {
                        let success = output.status.success();
                        let message = String::from_utf8_lossy(&output.stderr).trim().to_owned();
                        let response = response(output.stdout, !pages, success, &message)
                            .map_err(|error| format!("GitHub {endpoint}: {error}"))?;
                        (Some(success), response, message)
                    }
                    Process::TimedOut => (
                        None,
                        Response {
                            status: 0,
                            headers: BTreeMap::new(),
                            body: Vec::new(),
                        },
                        "request timed out after 120s".to_owned(),
                    ),
                    Process::Interrupted(error) => {
                        return Err(format!("GitHub {endpoint}: {error}").into());
                    }
                };
                let tag = response.headers.get("etag").map_or("", String::as_str);
                let matching = tag.is_empty()
                    || saved.is_some_and(|saved| weak_tag(tag) == weak_tag(&saved.tag));
                let limit = if success == Some(false) && next_attempt(attempt).is_some() {
                    limit_delay(&response, &message, attempt, self.now)?
                } else {
                    None
                };
                let interrupted = response.status == 0 && interrupted_message(&message);
                match read_action(
                    success,
                    response.status,
                    saved.is_some(),
                    matching,
                    limit,
                    interrupted,
                    attempt,
                ) {
                    ReadAction::Body => {
                        if conditional {
                            self.page_cache = cacheable(
                                response.status,
                                response.body.len(),
                                weak_tag(tag).as_bytes(),
                            )
                            .then(|| Validator {
                                endpoint: endpoint.to_owned(),
                                tag: tag.to_owned(),
                                body: response.body.clone(),
                            });
                        }
                        return Ok(response);
                    }
                    ReadAction::Cached => {
                        response.body = saved.ok_or("missing GitHub page validator")?.body.clone();
                        return Ok(response);
                    }
                    ReadAction::Refresh => {
                        self.page_cache = None;
                        attempt = 1;
                    }
                    ReadAction::Unexpected304 => {
                        return Err(format!("unexpected HTTP 304 for GitHub {endpoint}").into());
                    }
                    ReadAction::Retry(next, seconds) => {
                        let reason = diagnostic(&response, &message);
                        let context = if limit.is_some() {
                            "rate limit"
                        } else {
                            "read failed"
                        };
                        eprintln!(
                            "GitHub {context} for {endpoint}; retry in {seconds}s ({reason})"
                        );
                        let nanos = i64::try_from(seconds * 1_000_000_000).map_err(|_| {
                            format!("GitHub {endpoint}: retry interval out of range ({reason})")
                        })?;
                        (self.sleep)(Duration::from_nanos(nanos as u64));
                        attempt = next;
                    }
                    ReadAction::Reject => {
                        let reason = diagnostic(&response, &message);
                        return Err(format!("GitHub {endpoint}: {reason}").into());
                    }
                }
            }
        }

        pub(crate) fn submit(&mut self, endpoint: &str, payload: &Value) -> Result<Option<u64>> {
            self.submit_from(endpoint, payload, || {
                Ok(Path::new("release-workflow/Meta/publisher-dispatch").canonicalize()?)
            })
        }

        pub(crate) fn submit_from(
            &mut self,
            endpoint: &str,
            payload: &Value,
            profile: impl FnOnce() -> Result<PathBuf>,
        ) -> Result<Option<u64>> {
            if self.classifier.is_none() {
                self.classifier = Some(resolve(&mut *self.run, profile()?)?);
            }
            let classifier = self
                .classifier
                .as_ref()
                .ok_or("missing workflow dispatch classifier")?;
            let payload = crate::observer_io::wire_json(payload)?;
            let target = format!("repos/{}/{endpoint}", self.repo);
            let mut attempt = 1;
            loop {
                let mut gh = Command::new("gh");
                gh.args([
                    "api",
                    "--allow-escape-sequences",
                    "--include",
                    "--method",
                    "POST",
                    "--input",
                    "-",
                ])
                .arg(&target);
                let output = match (self.run)(&mut gh, Some(payload.as_bytes()), 120)? {
                    Process::Output(output) => output,
                    Process::TimedOut => {
                        return unconfirmed(endpoint, "request timed out after 120s");
                    }
                    Process::Interrupted(error) => {
                        return unconfirmed(endpoint, &error.to_string());
                    }
                };
                let stderr = String::from_utf8_lossy(&output.stderr);
                let stderr = stderr.trim();
                let reply = match classify(
                    &mut *self.run,
                    classifier,
                    &output,
                    stderr,
                    attempt,
                    (self.now)(),
                ) {
                    Ok(reply) => reply,
                    Err(error) => {
                        return unconfirmed(endpoint, &combine(&error.to_string(), stderr));
                    }
                };
                let (reported, number) = match reply["action"].as_str() {
                    Some("run") => (Reported::Run, reply["id"].as_u64().unwrap_or_default()),
                    Some("reject") => (Reported::Reject, 0),
                    Some("retry") => (
                        Reported::Retry,
                        reply["seconds"].as_u64().unwrap_or_default(),
                    ),
                    _ => (Reported::Unknown, 0),
                };
                let detail = combine(reply["diagnostic"].as_str().unwrap_or_default(), stderr);
                match dispatch_action(reported, number, attempt) {
                    DispatchAction::Run(id) => return Ok(Some(id)),
                    DispatchAction::Reject => {
                        return Err(format!("GitHub {endpoint}: {detail}").into());
                    }
                    DispatchAction::Unconfirmed => return unconfirmed(endpoint, &detail),
                    DispatchAction::Retry(next, seconds) => {
                        eprintln!(
                            "GitHub rate limit for {endpoint}; retry in {seconds}s ({detail})"
                        );
                        (self.sleep)(Duration::from_secs(seconds));
                        attempt = next;
                    }
                }
            }
        }
    }

    fn weak_tag(tag: &str) -> &str {
        tag.strip_prefix("W/").unwrap_or(tag)
    }

    fn decode(body: &[u8]) -> Result<Value> {
        if body.iter().all(u8::is_ascii_whitespace) {
            Ok(Value::Null)
        } else {
            Ok(serde_json::from_slice(body)?)
        }
    }

    fn interrupted_message(message: &str) -> bool {
        let lower = message.to_lowercase();
        [
            "timed out",
            "i/o timeout",
            "connection reset",
            "unexpected eof",
            "tls handshake",
        ]
        .iter()
        .any(|reason| lower.contains(reason))
    }

    fn response(
        mut stdout: Vec<u8>,
        included: bool,
        success: bool,
        message: &str,
    ) -> Result<Response> {
        if included && stdout.starts_with(b"HTTP/") {
            if stdout.starts_with(b"HTTP/2.0 ") {
                stdout.drain(6..8);
            }
            return crate::catalog_transport::runtime::parse(stdout);
        }
        Ok(Response {
            status: if success {
                0
            } else {
                diagnostic_status(message).unwrap_or_default()
            },
            headers: BTreeMap::new(),
            body: stdout,
        })
    }

    // gh --slurp omits headers and reports a status on stderr instead.
    fn diagnostic_status(message: &str) -> Option<u16> {
        let word = |c: char| c == '_' || c.is_alphanumeric();
        let tokens = message.split_inclusive(|c| !word(c));
        tokens.clone().zip(tokens.skip(1)).find_map(|(key, code)| {
            let code = code.trim_end_matches(|c| !word(c));
            (key == "HTTP " && code.len() == 3 && code.bytes().all(|byte| byte.is_ascii_digit()))
                .then(|| code.parse().ok())
                .flatten()
        })
    }

    fn combine(first: &str, second: &str) -> String {
        [first, second]
            .into_iter()
            .filter(|text| !text.is_empty())
            .collect::<Vec<_>>()
            .join(": ")
    }

    fn diagnostic(response: &Response, message: &str) -> String {
        let mut fields = Vec::new();
        if response.status != 0 {
            fields.push(format!("HTTP {}", response.status));
        }
        for (key, name) in [
            ("retry-after", "Retry-After"),
            ("x-github-request-id", "X-GitHub-Request-Id"),
        ] {
            if let Some(value) = response.headers.get(key).filter(|value| !value.is_empty()) {
                fields.push(format!("{name}: {value}"));
            }
        }
        combine(&fields.join(", "), message)
    }

    fn decimal(value: &str) -> Option<u64> {
        if value.is_empty() || !value.bytes().all(|digit| digit.is_ascii_digit()) {
            return None;
        }
        Some(value.parse().unwrap_or(u64::MAX))
    }

    fn limit_delay(
        response: &Response,
        message: &str,
        attempt: u8,
        now: fn() -> u64,
    ) -> Result<Option<u128>> {
        let headers = &response.headers;
        let exhausted = headers
            .get("x-ratelimit-remaining")
            .is_some_and(|value| value == "0");
        let after = headers.get("retry-after");
        let seconds = after.and_then(|value| decimal(value));
        let mut hints = BTreeMap::new();
        // An empty or malformed Retry-After can establish throttling without
        // supplying a delay. The compiler also uses its own clock for dates.
        if exhausted || after.is_some() {
            hints.insert("x-ratelimit-remaining".to_owned(), "0".to_owned());
        }
        if let Some(value) = after.filter(|_| seconds.is_none()) {
            hints.insert("retry-after".to_owned(), value.clone());
        }
        let base = retry_delay(response.status, &hints, message, attempt - 1).or_else(|_| {
            hints.remove("retry-after");
            retry_delay(response.status, &hints, message, attempt - 1)
        })?;
        let reset = if exhausted {
            headers
                .get("x-ratelimit-reset")
                .and_then(|value| decimal(value))
        } else {
            None
        };
        Ok(base.map(|base| rate_wait(seconds.unwrap_or(base), reset, now())))
    }

    fn resolve(run: &mut Runner, profile: PathBuf) -> Result<Classifier> {
        let mut mise = Command::new("mise");
        mise.args(["-q", "-C"])
            .arg(&profile)
            .args([
                "exec",
                "http:chrono-ci-dispatch",
                "--",
                "/usr/bin/which",
                "chrono-ci",
            ])
            .env("MISE_OVERRIDE_CONFIG_FILENAMES", "mise.toml")
            .env(
                "MISE_CEILING_PATHS",
                profile.parent().ok_or("missing dispatch profile parent")?,
            )
            .env("MISE_TRUSTED_CONFIG_PATHS", profile.join("mise.toml"));
        let output = checked(
            run(&mut mise, None, 120)?,
            "resolve workflow dispatch classifier",
        )?;
        let binary = PathBuf::from(std::str::from_utf8(&output.stdout)?.trim());
        if !binary.is_absolute() {
            return Err("invalid workflow dispatch classifier".into());
        }
        Ok(Classifier { profile, binary })
    }

    fn classify(
        run: &mut Runner,
        classifier: &Classifier,
        output: &Output,
        stderr: &str,
        attempt: u8,
        now: u64,
    ) -> Result<Value> {
        let observation = serde_json::json!({
            "success": output.status.success(), "attempt": attempt, "now": now,
            "stdout": String::from_utf8_lossy(&output.stdout), "stderr": stderr,
        });
        let data = crate::observer_io::wire_json(&observation)?;
        let mut command = Command::new(&classifier.binary);
        command
            .arg("classify-workflow-dispatch")
            .current_dir(&classifier.profile);
        let classified = checked(
            run(&mut command, Some(data.as_bytes()), 30)?,
            "classify workflow dispatch",
        )?;
        let reply: Value = serde_json::from_slice(&classified.stdout)?;
        if !reply.is_object() {
            return Err("invalid workflow dispatch reply".into());
        }
        Ok(reply)
    }

    fn checked(process: Process, step: &str) -> Result<Output> {
        match process {
            Process::Output(output) if output.status.success() => Ok(output),
            Process::Output(output) => Err(format!(
                "{step}: {} ({})",
                String::from_utf8_lossy(&output.stderr).trim(),
                output.status,
            )
            .into()),
            Process::TimedOut => Err(format!("{step}: timed out").into()),
            Process::Interrupted(error) => Err(format!("{step}: {error}").into()),
        }
    }

    fn unconfirmed(endpoint: &str, detail: &str) -> Result<Option<u64>> {
        eprintln!("unconfirmed GitHub {endpoint}: {detail}");
        Ok(None)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::{cell::RefCell, collections::VecDeque, os::unix::process::ExitStatusExt, rc::Rc};

        fn output(code: i32, stdout: impl AsRef<[u8]>, stderr: &str) -> Process {
            Process::Output(Output {
                status: std::process::ExitStatus::from_raw(code << 8),
                stdout: stdout.as_ref().to_vec(),
                stderr: stderr.as_bytes().to_vec(),
            })
        }

        fn mock(run: Box<Runner>) -> (Api, Rc<RefCell<Vec<u64>>>) {
            let mut api = Api::new("owner/repo");
            let waits = Rc::new(RefCell::new(Vec::new()));
            let log = Rc::clone(&waits);
            api.run = run;
            api.now = || 100;
            api.sleep = Box::new(move |duration| log.borrow_mut().push(duration.as_secs()));
            (api, waits)
        }

        fn args(command: &Command) -> Vec<&str> {
            command
                .get_args()
                .map(|arg| arg.to_str().unwrap())
                .collect()
        }

        #[test]
        fn only_conditional_reads_use_the_validator() -> Result<()> {
            let endpoint = "actions/runs?per_page=100";
            let mut replies = VecDeque::from([
                (
                    None,
                    output(0, "HTTP/2.0 200\r\nETag: W/\"one\"\r\n\r\n1", ""),
                ),
                (
                    None,
                    output(
                        0,
                        "HTTP/2 200\r\nLink: <ignored>; rel=\"next\"\r\n\r\n2",
                        "",
                    ),
                ),
                (
                    Some("W/\"one\""),
                    output(1, "HTTP/2 304\r\nETag: \"one\"\r\n\r\n", ""),
                ),
                (
                    Some("W/\"one\""),
                    output(1, "HTTP/2 304\r\nETag: \"other\"\r\n\r\n", ""),
                ),
                (None, output(0, "HTTP/2 200\r\nETag: *\r\n\r\n3", "")),
                (None, output(1, "HTTP/2 304\r\n\r\n", "")),
            ]);
            let (mut api, waits) = mock(Box::new(move |command, data, timeout| {
                assert_eq!(
                    (command.get_program().to_str(), data, timeout),
                    (Some("gh"), None, 120),
                );
                let (validator, response) = replies.pop_front().unwrap();
                let args = args(command);
                assert_eq!(
                    args.last().copied(),
                    Some("repos/owner/repo/actions/runs?per_page=100"),
                );
                assert!(args.contains(&"--include"));
                assert_eq!(
                    args.windows(2)
                        .find(|pair| pair[0] == "-H")
                        .map(|pair| pair[1].to_owned()),
                    validator.map(|value| format!("If-None-Match: {value}")),
                );
                Ok(response)
            }));
            assert_eq!(api.conditional(endpoint)?, json!(1));
            assert_eq!(api.page(endpoint)?, (json!(2), true));
            assert_eq!(api.conditional(endpoint)?, json!(1));
            assert_eq!(api.conditional(endpoint)?, json!(3));
            let error = api.conditional(endpoint).unwrap_err();
            assert!(error.to_string().contains("HTTP 304"));
            assert!(waits.borrow().is_empty());
            Ok(())
        }

        #[test]
        fn reads_preserve_slurp_binary_bodies_and_backoff() -> Result<()> {
            let mut replies = VecDeque::from([
                Process::TimedOut,
                output(1, "[]", "gh: Not Found (HTTP 404)"),
                output(0, "[[1],[2]]", ""),
                output(
                    1,
                    "HTTP/2 403\nX-RateLimit-Remaining: 0\nX-RateLimit-Reset: 701\n\n",
                    "",
                ),
                output(0, b"HTTP/2 200\n\nPK\xff\0", ""),
                output(1, "HTTP/2 403\nX-GitHub-Request-Id: A:B\n\n", "denied"),
            ]);
            let (mut api, waits) = mock(Box::new(move |command, data, timeout| {
                assert_eq!(
                    (command.get_program().to_str(), data, timeout),
                    (Some("gh"), None, 120),
                );
                let args = args(command);
                match args.last().copied().unwrap() {
                    "repos/owner/repo/actions/runs" => {
                        assert_eq!(&args[2..4], ["--paginate", "--slurp"]);
                        assert!(!args.contains(&"--include"));
                    }
                    "repos/owner/repo/actions/artifacts/91/zip"
                    | "repos/owner/repo/actions/runs/92" => {
                        assert!(args.contains(&"--include"));
                    }
                    endpoint => panic!("unexpected endpoint {endpoint}"),
                }
                Ok(replies.pop_front().unwrap())
            }));
            assert_eq!(api.pages("actions/runs")?, json!([[1], [2]]));
            assert_eq!(
                api.archive("actions/artifacts/91/zip")?.as_slice(),
                b"PK\xff\0"
            );
            let error = api.json("actions/runs/92").unwrap_err().to_string();
            assert!(error.contains("HTTP 403, X-GitHub-Request-Id: A:B: denied"));
            assert_eq!(waits.borrow().as_slice(), [1, 2, 602]);
            Ok(())
        }

        #[test]
        fn dispatch_replays_only_an_explicit_classifier_retry() -> Result<()> {
            const PROFILE: &str = "/fixture/release-workflow/Meta/publisher-dispatch";
            const RETRY: &str = r#"{"action":"retry","seconds":17}"#;
            const WIRE: &str = "HTTP/2.0 429\r\nRetry-After: 17\r\n\r\n";
            for (replies, expected, waits_expected) in [
                (vec![RETRY, r#"{"action":"run","id":91}"#], Ok(Some(91)), 1),
                (vec![RETRY; 4], Ok(None), 3),
                (vec!["invalid JSON"], Ok(None), 0),
                (vec![r#"{"action":"retry","seconds":0}"#], Ok(None), 0),
                (
                    vec![r#"{"action":"reject","diagnostic":"HTTP 422"}"#],
                    Err("HTTP 422"),
                    0,
                ),
            ] {
                let mut attempt = 0;
                let mut replies = replies.into_iter();
                let (mut api, waits) =
                    mock(Box::new(move |command, input, timeout| {
                        match command.get_program().to_str().unwrap() {
                            "mise" => {
                                assert_eq!((attempt, timeout, input), (0, 120, None));
                                assert_eq!(
                                    args(command),
                                    [
                                        "-q",
                                        "-C",
                                        PROFILE,
                                        "exec",
                                        "http:chrono-ci-dispatch",
                                        "--",
                                        "/usr/bin/which",
                                        "chrono-ci"
                                    ],
                                );
                                Ok(output(0, "/fixture/chrono-ci\n", ""))
                            }
                            "gh" => {
                                attempt += 1;
                                assert!(attempt <= 4);
                                assert_eq!(timeout, 120);
                                assert_eq!(
                                    args(command),
                                    [
                                        "api",
                                        "--allow-escape-sequences",
                                        "--include",
                                        "--method",
                                        "POST",
                                        "--input",
                                        "-",
                                        "repos/owner/repo/actions/workflows/test/dispatches",
                                    ],
                                );
                                assert_eq!(
                                    serde_json::from_slice::<Value>(input.unwrap())?,
                                    json!({"ref":"dev"}),
                                );
                                Ok(output(1, WIRE, "truncated\n"))
                            }
                            "/fixture/chrono-ci" => {
                                assert_eq!(timeout, 30);
                                assert_eq!(args(command), ["classify-workflow-dispatch"]);
                                assert_eq!(command.get_current_dir(), Some(Path::new(PROFILE)));
                                assert_eq!(
                                    serde_json::from_slice::<Value>(input.unwrap())?,
                                    json!({
                                        "success": false, "attempt": attempt, "now": 100,
                                        "stdout": WIRE, "stderr": "truncated",
                                    }),
                                );
                                Ok(output(0, replies.next().unwrap(), ""))
                            }
                            command => panic!("unexpected command {command}"),
                        }
                    }));
                let result = api.submit_from(
                    "actions/workflows/test/dispatches",
                    &json!({"ref":"dev"}),
                    || Ok(PROFILE.into()),
                );
                match expected {
                    Ok(id) => assert_eq!(result?, id),
                    Err(reason) => assert!(result.unwrap_err().to_string().contains(reason)),
                }
                assert_eq!(*waits.borrow(), vec![17; waits_expected]);
            }
            Ok(())
        }

        #[test]
        fn distinguishes_a_missing_pin_from_a_lost_post_response() -> Result<()> {
            let endpoint = "actions/workflows/test/dispatches";
            for resolved in [false, true] {
                let mut calls = 0;
                let (mut api, waits) = mock(Box::new(move |command, _, _| {
                    calls += 1;
                    match (calls, command.get_program().to_str()) {
                        (1, Some("mise")) if resolved => Ok(output(0, "/fixture/chrono-ci", "")),
                        (1, Some("mise")) => Ok(output(1, "", "missing tool")),
                        (2, Some("gh")) if resolved => Ok(Process::TimedOut),
                        call => panic!("unexpected call {call:?}"),
                    }
                }));
                let result =
                    api.submit_from(endpoint, &Value::Null, || Ok("/fixture/profile".into()));
                if resolved {
                    assert_eq!(result?, None);
                } else {
                    assert!(result.unwrap_err().to_string().contains("missing tool"));
                }
                assert!(waits.borrow().is_empty());
            }
            Ok(())
        }
    }
}
