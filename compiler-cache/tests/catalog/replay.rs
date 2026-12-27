//! Replay the recorded catalog exchanges against the installed publication command.
use crate::{catalog_record, operation_budget};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const RECORD: &str = "6a7c993c5073bd94de3308cd90fede03874ba02082c8b7d2026d5dfc7a5c080c";
const REPO: &str = "the-omega-institute/trureturing";

fn response(code: u16, body: &str) -> String {
    let headers = match code {
        429 => "Retry-After: 1\r\n",
        302 => "Location: https://example.invalid\r\n",
        _ => "",
    };
    format!(
        "HTTP/1.1 {code} fixture response\r\n{headers}Content-Length: {}\r\n\r\n{body}",
        body.len()
    )
}

// Match the recorded compact, sorted ASCII JSON. The middle dot in the
// release name is the only non-ASCII character in the pinned request.
fn payload_wire(v: &Value) -> String {
    v.to_string().replace('·', "\\u00b7")
}

fn request(path: &Path, want: &Value, seconds: u32) {
    let args = fs::read_to_string(path).unwrap();
    let args: Vec<_> = args.split('\0').collect();
    let method = want["method"].as_str().unwrap();
    let url = want["url"].as_str().unwrap();
    let timeout: f64 = args[10].parse().unwrap();
    assert!(timeout > 0.0 && timeout <= f64::from(seconds.min(120)));
    let mut expected = vec![
        "-q",
        "--silent",
        "--globoff",
        "--proto",
        "=https",
        "--max-redirs",
        "0",
        "--suppress-connect-headers",
        "--include",
        "--max-time",
        args[10],
        "--request",
        method,
        "--header",
        "@-",
        "--header",
        "Accept: application/vnd.github+json",
        "--header",
        "User-Agent: trureturing-generation",
    ];
    let wire;
    if method == "POST" {
        wire = payload_wire(&want["payload"]);
        expected.extend([
            "--header",
            "Content-Type: application/json",
            "--data-binary",
            &wire,
        ]);
    } else {
        assert_eq!(method, "GET");
        assert!(want["payload"].is_null());
    }
    expected.extend(["--url", url]);
    assert_eq!(args, expected);
}

struct Driver<'a> {
    binary: &'a Path,
    work: &'a Path,
    commands: PathBuf,
}

impl Driver<'_> {
    fn run(&self, want: &Value, responses: &[String], budget: u32) {
        let name = &want["case"];
        let requests = want["requests"].as_array().unwrap();
        assert_eq!(requests.len(), responses.len(), "{name}");
        let work = self.work;
        for (i, wire) in responses.iter().enumerate() {
            fs::write(work.join(format!("response-{i}")), wire).unwrap();
        }
        let mut cmd = Command::new(self.binary);
        cmd.args(["open-release-catalog", "--repository"])
            .arg(work)
            .current_dir(work)
            .env_clear()
            .env("PATH", &self.commands)
            .env("CATALOG_HEAD", env::var_os("CATALOG_HEAD").unwrap())
            .env("GITHUB_WORKSPACE", work)
            .env("GH_TOKEN", "local-fixture")
            .env("GITHUB_TOKEN", "local-fixture")
            .env("STRATALINT_CACHE_REPO", REPO)
            .env(
                "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS",
                budget.to_string(),
            );
        let out =
            operation_budget::output_until(&mut cmd, Instant::now() + Duration::from_secs(55))
                .unwrap();
        assert_eq!(
            out.status.code().map(i64::from),
            want["exit"].as_i64(),
            "{name}: {out:?}"
        );
        assert_eq!(
            out.stdout,
            want["stdout"].as_str().unwrap().as_bytes(),
            "{name}"
        );
        let stderr = String::from_utf8(out.stderr).unwrap();
        let diagnostics: Vec<_> = want["diagnostic"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| {
                let line = s.as_str().unwrap();
                line.split_once(" stderr: ")
                    .map(|(_, e)| e)
                    .or_else(|| line.strip_prefix("ValueError: "))
                    .unwrap_or(line)
            })
            .collect();
        assert_eq!(stderr.lines().collect::<Vec<_>>(), diagnostics, "{name}");
        fs::remove_file(work.join("head-read")).unwrap();
        for (i, want) in requests.iter().enumerate() {
            let log = work.join(format!("request-{i}"));
            request(&log, want, budget);
            fs::remove_file(log).unwrap();
            fs::remove_file(work.join(format!("response-{i}"))).unwrap();
        }
        assert!(
            !work.join(format!("request-{}", requests.len())).exists(),
            "{name}: extra request"
        );
    }
}

pub(super) fn replay(dir: &Path, binary: &Path) {
    let data = catalog_record();
    assert_eq!(
        format!("{:x}", Sha256::digest(data)),
        RECORD,
        "wrong catalog evidence"
    );
    let record: Value = serde_json::from_slice(data).unwrap();
    let source = record["ordinary"].as_str().unwrap();
    assert_eq!(
        fs::read_to_string(env::var_os("CATALOG_HEAD").unwrap()).unwrap(),
        format!("{source}\n")
    );
    let work = dir.join("checkout");
    fs::create_dir_all(work.join("tools")).unwrap();
    let commands = dir.join("bin");
    fs::create_dir(&commands).unwrap();
    let executable = env::var_os("REPLAY_COMMANDS").expect("set REPLAY_COMMANDS");
    for name in ["git", "curl"] {
        std::os::unix::fs::symlink(&executable, commands.join(name)).unwrap();
    }
    let driver = Driver {
        binary,
        work: &work,
        commands,
    };
    let tag = format!("lean-modules-{source}");
    let regular = json!({"tag_name":tag,"id":1,"draft":false,"prerelease":false,"assets":[]});
    let modified = |field: &str, value: Value| {
        let mut body = regular.clone();
        body[field] = value;
        response(200, &body.to_string())
    };
    let ok = response(200, &regular.to_string());
    let created = response(201, &regular.to_string());
    let missing = response(404, r#"{"status": "404"}"#);
    let conflict = response(422, r#"{"status": "422", "message": "occupied"}"#);
    let denied = response(403, r#"{"status": "403", "message": "denied"}"#);
    let unavailable = response(503, r#"{"status": "503"}"#);
    let rows = record["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 10);
    let matrix = || {
        for row in rows {
            let sequence = match row["case"].as_str().unwrap() {
                "regular-existing" => vec![ok.clone()],
                "new" => vec![missing.clone(), created.clone()],
                "concurrent-create" => vec![missing.clone(), conflict.clone(), ok.clone()],
                "create-rejected" => vec![missing.clone(), conflict.clone(), missing.clone()],
                "unreadable" => vec![denied.clone()],
                "reread-denied" => vec![missing.clone(), conflict.clone(), denied.clone()],
                "wrong-tag" => vec![modified("tag_name", json!(format!("{tag}-part-2")))],
                "draft" => vec![modified("draft", json!(true))],
                "prerelease" => vec![modified("prerelease", json!(true))],
                "transient" => vec![unavailable.clone(), ok.clone()],
                other => panic!("unknown case {other}"),
            };
            driver.run(row, &sequence, 21600);
        }
    };
    matrix();

    // The retained schedules fix the method sequence and exit. The original
    // rows supply both request bodies and success output. Error diagnostics
    // follow the fixed HTTP response and retry schedule.
    let create = rows.iter().find(|row| row["case"] == "new").unwrap();
    let get = &create["requests"][0];
    let post = &create["requests"][1];
    let control = |name: &str,
                   seq: Vec<String>,
                   budget: u32,
                   code: i32,
                   requests: Vec<&Value>,
                   diagnostic: Vec<String>| {
        let stdout = if code == 0 {
            create["stdout"].as_str().unwrap()
        } else {
            ""
        };
        let row = json!({
            "case": name, "exit": code, "stdout": stdout,
            "requests": requests, "diagnostic": diagnostic
        });
        driver.run(&row, &seq, budget);
    };
    control(
        "deadline-disallows-retry",
        vec![unavailable.clone()],
        1,
        1,
        vec![get],
        vec![r#"HTTP 503: {"status": "503"}"#.into()],
    );
    let mut messages: Vec<_> = [(1, 500), (2, 502), (4, 504)]
        .map(|(delay, status)| {
            format!("Retrying GET releases/tags/{tag} in {delay}s after HTTP {status}.")
        })
        .into();
    messages.push(r#"HTTP 503: {"status": "503"}"#.into());
    control(
        "fourth-get-is-final",
        vec![
            response(500, "{}"),
            response(502, "{}"),
            response(504, "{}"),
            unavailable.clone(),
        ],
        15,
        1,
        vec![get; 4],
        messages,
    );
    control(
        "post-unavailable-rereads",
        vec![missing.clone(), unavailable.clone(), ok.clone()],
        10,
        0,
        vec![get, post, get],
        vec![],
    );
    control(
        "rate-limit",
        vec![response(429, "{}"), ok.clone()],
        10,
        0,
        vec![get, get],
        vec!["GitHub rate limit: waiting 1s before retrying GET".into()],
    );
    control(
        "body-missing",
        vec![response(403, r#"{"status": 404}"#), created.clone()],
        10,
        0,
        vec![get, post],
        vec![],
    );
    control(
        "http-404-with-different-status",
        vec![response(404, r#"{"status": 403}"#)],
        10,
        1,
        vec![get],
        vec![r#"HTTP 404: {"status": 403}"#.into()],
    );
    control(
        "invalid-created-json",
        vec![missing.clone(), response(201, "<not-json>")],
        10,
        1,
        vec![get, post],
        vec!["expected value at line 1 column 1".into()],
    );
    control(
        "attempted-redirect",
        vec![response(302, "{}")],
        10,
        1,
        vec![get],
        vec!["HTTP 302: {}".into()],
    );

    fs::remove_dir(work.join("tools")).unwrap();
    matrix();
    eprintln!(
        "catalog {source}: 10 with tools directory, 8 resource controls, 10 without tools directory"
    );
}
