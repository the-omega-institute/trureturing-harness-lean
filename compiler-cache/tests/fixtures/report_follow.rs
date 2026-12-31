//! Exchanges between the installed coordinator, GitHub and the protected Report reader.
use super::{REPO, START, generation_pin, pin_commands};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::io::{self, BufRead, Write};
use std::{env, fs, process};

fn record(token: &str) {
    let mut log = fs::OpenOptions::new().append(true).open("reads").unwrap();
    write!(log, "{token} ").unwrap();
}

fn seen(token: &str) -> bool {
    fs::read_to_string("reads")
        .unwrap()
        .split_whitespace()
        .any(|s| s == token)
}

fn pin(case: &str) -> Vec<u8> {
    let source = if case == "repinned" && seen("history") {
        "b"
    } else {
        "a"
    };
    generation_pin(&source.repeat(40))
}

fn plan_id(case: &str) -> u64 {
    if case == "swapped" && seen("history") {
        92
    } else {
        91
    }
}

fn decision(case: &str, op: &str, request: Value) -> Value {
    match op {
        "report-phase" if request[0] == "current" => {
            record("list");
            if case == "ended" {
                assert_eq!(request, json!(["current", []]));
                return json!("published");
            }
            assert_eq!(request, json!(["current", [[START, 10, 2]]]));
            json!([0])
        }
        "report-phase" => {
            if request == json!(["writer", [2, true, true, null]]) {
                return json!("jobs");
            }
            let owns = case != "locked";
            assert_eq!(request, json!(["writer", [2, true, true, owns]]));
            json!(if owns { "await" } else { "next" })
        }
        "report-writer" => {
            let runner = if case == "locked" { 0 } else { 12 };
            assert_eq!(request, json!([10, 2, [[10, 2, "writer / pin", runner]]]));
            record("writer");
            json!(runner != 0)
        }
        "report-session" => {
            let response = match case {
                "active" => (json!([10, 1, 10, 1, "in_progress", null]), "active"),
                "ended" => (json!([10, 1, 10, 1, "completed", "success"]), "ended"),
                "late" if seen("download") => {
                    (json!([10, 2, 10, 2, "completed", "failure"]), "ended")
                }
                "rollover" if seen("download") => {
                    (json!([10, 2, 10, 3, "in_progress", null]), "changed")
                }
                "failed-latest" | "disconnect" if seen("latest-error") => {
                    (json!([10, 2, 10, 3, "in_progress", null]), "changed")
                }
                "failed-history" if request[1] == 1 => {
                    (json!([10, 1, 10, 1, "completed", "success"]), "ended")
                }
                "failed-history" if seen("history-error") => {
                    (json!([10, 2, 10, 2, "completed", "failure"]), "ended")
                }
                "expired-rollover" if seen("invalid-plan") => {
                    (json!([10, 2, 10, 3, "in_progress", null]), "changed")
                }
                _ if request[1] == 1 => (json!([10, 1, 10, 2, "in_progress", null]), "changed"),
                _ => (json!([10, 2, 10, 2, "in_progress", null]), "active"),
            };
            assert_eq!(request, response.0);
            record(response.1);
            json!(response.1)
        }
        "report-plan-job" => {
            let history = case == "history";
            let produced = if history { 1 } else { 2 };
            assert_eq!(
                request,
                json!([
                    10,
                    2,
                    history,
                    [
                        ["writer / publish / coordinate", 10, 2, null, "in_progress"],
                        [
                            "writer / publish / plan",
                            10,
                            produced,
                            "success",
                            "completed"
                        ]
                    ]
                ])
            );
            record("job");
            json!(1)
        }
        "report-plan-artifact" => {
            let digest = env::var("PLAN_DIGEST").unwrap();
            let id = plan_id(case);
            let expired = matches!(case, "expired" | "expired-rollover");
            let row = json!({"name":"module-plan-10","id":id,"digest":digest,
                "created":1_767_225_660_123_456_i64,"expired":expired});
            let rows = if case == "duplicate" {
                json!([row, row])
            } else {
                json!([row])
            };
            assert_eq!(
                request,
                json!([
                    10,
                    1_767_225_600_000_000_i64,
                    1_767_225_660_123_456_i64,
                    rows
                ])
            );
            record("artifact");
            if expired || case == "duplicate" {
                return Value::Null;
            }
            json!({"artifact_id":id,"digest":digest})
        }
        "report-plan-source" => {
            let source = "a".repeat(40);
            let actual = if case == "foreign" {
                "b".repeat(40)
            } else {
                source.clone()
            };
            assert_eq!(
                request,
                json!([
                    source,
                    "lean-module-shards-v1",
                    actual,
                    format!("lean-modules-{actual}"),
                    "compiler",
                    true
                ])
            );
            record("source");
            json!(case != "foreign")
        }
        _ => panic!("unexpected Report check {op} {request}"),
    }
}

pub(super) fn run(name: &str, args: &[&str], case: &str) {
    std::panic::set_hook(Box::new(|error| {
        fs::write("unexpected", error.to_string()).unwrap()
    }));
    if name == "git" {
        return pin_commands::run(name, args);
    }
    if name != "gh" {
        assert_eq!(args, ["report-archive-checks"]);
        for line in io::stdin().lock().lines() {
            let (op, request): (String, Value) = serde_json::from_str(&line.unwrap()).unwrap();
            let answer = decision(case, &op, request);
            println!("{answer}");
            io::stdout().flush().unwrap();
        }
        if case == "reader-failed" {
            // A complete final frame cannot hide a failed reader process.
            process::exit(1);
        }
        return;
    }
    assert_eq!(io::read_to_string(io::stdin()).unwrap(), "");
    let path = match args {
        ["api", "-H", "Accept: application/octet-stream", endpoint]
            if case == "corrupt" && *endpoint == format!("repos/{REPO}/releases/assets/1") =>
        {
            record("corrupt");
            print!("{{}}");
            return;
        }
        ["api", "--include", endpoint] => endpoint.strip_prefix(&format!("repos/{REPO}/")).unwrap(),
        ["api", endpoint] if *endpoint == format!("repos/{REPO}/actions/artifacts/73/zip") => {
            record("pin");
            io::stdout().write_all(&pin(case)).unwrap();
            return;
        }
        ["api", endpoint] if *endpoint == format!("repos/{REPO}/actions/artifacts/91/zip") => {
            record("download");
            io::stdout()
                .write_all(&fs::read("plan.zip").unwrap())
                .unwrap();
            if case == "interrupted" {
                eprintln!("download interrupted");
                process::exit(1);
            }
            return;
        }
        _ => return pin_commands::run(name, args),
    };
    if matches!(case, "quota" | "secondary" | "denied") {
        record("refused");
        let (code, diagnostic) = match case {
            "quota" => (429, "Too Many Requests"),
            "secondary" => (403, "secondary rate limit"),
            _ => (403, "Resource not accessible by integration"),
        };
        print!("HTTP/2.0 {code} Error\r\n");
        if case != "denied" {
            print!("Retry-After: 3901\r\n");
        }
        print!("\r\n{{}}");
        eprintln!("gh: {diagnostic} (HTTP {code})");
        process::exit(1);
    }
    let mut row = json!({"id":10,"run_attempt":2,"run_started_at":START,"status":"in_progress",
        "conclusion":null,"path":".github/workflows/cache-release-publish.yml",
        "event":"push","head_branch":"dev","repository":{"full_name":REPO},
        "head_repository":{"full_name":REPO}});
    let mut next = false;
    let data = match path {
        _ if case.starts_with("recorded-") => {
            next = match path {
                "actions/runs/10/artifacts?per_page=100" => true,
                "actions/runs/10/artifacts?per_page=100&page=2" => false,
                _ => panic!("unexpected backfill read {path}"),
            };
            record(if next { "first" } else { "second" });
            let expired = (next && case != "recorded-duplicate") || case == "recorded-expired";
            let digest = if case == "recorded-corrupt" {
                "0".repeat(64)
            } else {
                format!("{:x}", Sha256::digest(pin(case)))
            };
            json!({"artifacts":[{"name":"generation-pin-10","id":if next {72} else {73},
                "expired":expired, "digest":format!("sha256:{digest}")}]})
        }
        "actions/workflows/cache-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100"
            if case != "ended" =>
        {
            if case == "cancelled-get" {
                use std::time::{Duration, Instant};

                record("blocked-get");
                fs::write("blocked-get.tmp", process::id().to_string()).unwrap();
                fs::rename("blocked-get.tmp", "blocked-get.pid").unwrap();
                // Hold the GET open through cancellation, with a backstop if the test fails.
                let deadline = Instant::now() + Duration::from_secs(30);
                while Instant::now() < deadline && std::path::Path::new("blocked-get.pid").exists()
                {
                    std::thread::sleep(Duration::from_millis(10));
                }
                process::exit(1);
            }
            json!({"workflow_runs":[row]})
        }
        "actions/workflows/cache-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100"
        | "actions/workflows/cache-release-publish.yml/runs?branch=dev&status=waiting&per_page=100" =>
        {
            json!({"workflow_runs":[]})
        }
        "actions/runs/10" => {
            let prior = case == "failed-history" && !seen("prior");
            if prior {
                record("prior");
            }
            if prior || matches!(case, "active" | "ended") {
                row["run_attempt"] = json!(1);
            }
            if prior
                || case == "ended"
                || (case == "late" && seen("download"))
                || (case == "failed-history" && seen("history-error"))
            {
                row["status"] = json!("completed");
                row["conclusion"] = json!(if prior || case == "ended" {
                    "success"
                } else {
                    "failure"
                });
            } else if (case == "rollover" && seen("download"))
                || (matches!(case, "failed-latest" | "disconnect") && seen("latest-error"))
                || (case == "expired-rollover" && seen("invalid-plan"))
            {
                row["run_attempt"] = json!(3);
            }
            row
        }
        "actions/runs/10/attempts/2/jobs?per_page=100" => {
            let runner = if case == "locked" { 0 } else { 12 };
            json!({"jobs":[{"name":"writer / pin","run_id":10,"run_attempt":2,"runner_id":runner}]})
        }
        "actions/runs/10/jobs?filter=latest&per_page=100"
            if matches!(
                case,
                "history" | "not-found" | "failed-latest" | "failed-history" | "disconnect"
            ) =>
        {
            record("latest-error");
            if case == "disconnect" {
                eprintln!("gh: connection closed");
                process::exit(1);
            }
            let status = if matches!(case, "history" | "failed-history") {
                502
            } else {
                404
            };
            print!("HTTP/2.0 {status} Error\r\n\r\n{{}}");
            // A misleading diagnostic cannot authorize history on HTTP 404.
            let diagnostic = if case == "not-found" { 502 } else { status };
            eprintln!("gh: upstream proxy failed (HTTP {diagnostic})");
            process::exit(1);
        }
        "actions/runs/10/jobs?filter=latest&per_page=100"
        | "actions/runs/10/jobs?filter=all&per_page=20" => {
            assert_eq!(
                path.contains("filter=all"),
                matches!(case, "history" | "failed-history")
            );
            next = true;
            json!({"jobs":[{"name":"writer / publish / coordinate","run_id":10,
                "run_attempt":2,"status":"in_progress"}]})
        }
        "actions/runs/10/jobs?filter=all&per_page=20&page=2" if case == "failed-history" => {
            record("history-error");
            print!("HTTP/2.0 503 Error\r\n\r\n{{}}");
            eprintln!("gh: service unavailable (HTTP 503)");
            process::exit(1);
        }
        "actions/runs/10/jobs?filter=latest&per_page=100&page=2"
        | "actions/runs/10/jobs?filter=all&per_page=20&page=2" => {
            assert_eq!(
                path.contains("filter=all"),
                matches!(case, "history" | "failed-history")
            );
            let attempt = if case == "history" { 1 } else { 2 };
            json!({"jobs":[{"name":"writer / publish / plan","run_id":10,"run_attempt":attempt,
                "status":"completed","conclusion":"success","started_at":START,
                "completed_at":"2026-01-01T00:01:00.123456Z"}]})
        }
        "actions/runs/10/artifacts?per_page=100"
        | "actions/runs/10/artifacts?per_page=100&page=2" => {
            let pin = json!({"name":"generation-pin-10","id":73,"expired":false,
                "digest":format!("sha256:{:x}",Sha256::digest(pin(case)))});
            let id = plan_id(case);
            let plan = json!({"name":"module-plan-10","id":id,"expired":matches!(case, "expired" | "expired-rollover"),
                "digest":env::var("PLAN_DIGEST").unwrap(),"created_at":"2026-01-01T01:01:00.123456+01:00"});
            next = !path.ends_with("&page=2");
            if !next {
                if case == "expired-rollover" && seen("pin") {
                    record("invalid-plan");
                }
                json!({"artifacts":[plan]})
            } else if case == "duplicate" {
                json!({"artifacts":[pin,plan]})
            } else {
                json!({"artifacts":[pin]})
            }
        }
        _ if case == "missing"
            && path == format!("git/matching-refs/tags/lean-modules-{}", "a".repeat(40)) =>
        {
            record("missing");
            json!([])
        }
        _ if case == "staged"
            && path == format!("releases/tags/lean-modules-{}", "a".repeat(40)) =>
        {
            record("staged");
            json!({"tag_name":format!("lean-modules-{}", "a".repeat(40)),
                "draft":false, "prerelease":false, "assets":[{"id":1,
                "name":"candidate-index.json","state":"uploaded","size":2,
                "digest":format!("sha256:{:x}",Sha256::digest(b"{}"))}]})
        }
        _ => return pin_commands::run(name, args),
    };
    print!("HTTP/2.0 200 OK\r\n");
    if next {
        print!("Link: <https://api.github.com/repos/{REPO}/{path}&page=2>; rel=\"next\"\r\n");
    }
    print!("\r\n{data}");
}
