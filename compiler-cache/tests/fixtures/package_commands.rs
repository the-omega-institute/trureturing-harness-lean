//! Private command boundaries for the installed publication CLI.
mod pin_commands;

use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::env;
use std::fs;
use std::io::{self, BufRead, Read, Write};
use std::path::Path;

fn git(args: &[&str]) {
    assert_eq!(args, ["rev-parse", "HEAD"]);
    fs::File::create_new("head-read").unwrap();
    print!(
        "{}",
        fs::read_to_string(env::var_os("CATALOG_HEAD").unwrap()).unwrap()
    );
}

fn curl(args: &[&str]) {
    let index = (0..)
        .find(|n| !Path::new(&format!("request-{n}")).exists())
        .unwrap();
    let mut log = fs::File::create_new(format!("request-{index}")).unwrap();
    assert!(env::var_os("GH_TOKEN").is_none() && env::var_os("GITHUB_TOKEN").is_none());
    let mut auth = String::new();
    io::stdin().read_to_string(&mut auth).unwrap();
    assert_eq!(auth, "Authorization: Bearer local-fixture\n");
    log.write_all(args.join("\0").as_bytes()).unwrap();
    io::stdout()
        .write_all(&fs::read(format!("response-{index}")).unwrap())
        .unwrap();
}

const REPO: &str = "the-omega-institute/trureturing";
const START: &str = "2026-01-01T00:00:00Z";

// Fixed reader exchanges. Require a single stream for both phase and session.
fn report_checks(case: &str) {
    let current = json!(["report-phase", ["current", [[START, 10, 1]]]]);
    let active = json!(["report-session", [10, 1, 10, 1, "in_progress", null]]);
    let admit = json!(["report-phase", ["writer", [1, true, true, null]]]);
    let replies = match case {
        "empty-current" | "retry" => {
            vec![(json!(["report-phase", ["current", []]]), json!("published"))]
        }
        "empty-backlog" => vec![(
            json!(["report-phase", ["backlog", [[], [], null]]]),
            json!([]),
        )],
        "invalid-reply" => vec![(json!(["report-phase", ["current", []]]), Value::Null)],
        "active" => vec![
            (current.clone(), json!([0])),
            (
                json!(["report-phase", ["writer", [1, null, null, null]]]),
                json!("pin"),
            ),
            (
                json!(["report-phase", ["writer", [1, true, null, null]]]),
                json!("session"),
            ),
            (active.clone(), json!("active")),
            (admit.clone(), json!("admit")),
            // Observe the owner again after checking the exact Report tag.
            (current, json!([0])),
            (active, json!("active")),
            (admit, json!("admit")),
        ],
        _ => Vec::new(),
    };
    let mut lines = io::stdin().lock().lines();
    if !replies.is_empty() {
        fs::File::create_new("reader").unwrap();
    }
    let mut replies = replies.into_iter().peekable();
    while let Some((request, reply)) = replies.next() {
        let line = lines.next().expect("missing reader request").unwrap();
        assert_eq!(serde_json::from_str::<Value>(&line).unwrap(), request);
        if replies.peek().is_none() {
            fs::File::create_new("reader-done").unwrap();
        }
        println!("{reply}");
        io::stdout().flush().unwrap();
    }
    assert!(lines.next().is_none(), "unexpected reader request");
}

fn generation_pin() -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut zip = rawzip::ZipArchiveWriter::new(&mut bytes);
    let (mut entry, config) = zip
        .new_file("source")
        .compression_method(rawzip::CompressionMethod::STORE)
        .start()
        .unwrap();
    let mut writer = config.wrap(&mut entry);
    writeln!(writer, "{}", "a".repeat(40)).unwrap();
    let descriptor = writer.finish().unwrap().1;
    entry.finish(descriptor).unwrap();
    zip.finish().unwrap();
    bytes
}

fn report_pin(name: &str, args: &[&str], case: &str) {
    std::panic::set_hook(Box::new(|error| {
        fs::write("unexpected", error.to_string()).unwrap()
    }));
    if !matches!(name, "git" | "gh") {
        assert_eq!(args, ["report-archive-checks"]);
        return report_checks(case);
    }
    if name == "git" {
        return pin_commands::run(name, args);
    }
    assert_eq!(io::read_to_string(io::stdin()).unwrap(), "");
    let source = "a".repeat(40);
    let tag = format!("lean-modules-{source}");
    // The existing publication fixture serves the Report at asset 1.
    let compiler = || {
        json!({"schema":"lean-module-shards-v1","kind":"compiler",
        "source":source,"version":tag})
        .to_string()
    };
    let path = match args {
        [
            "run",
            "download",
            "97123",
            "-R",
            REPO,
            "-n",
            "report-pin-current-97123",
            "--dir",
            dir,
        ] => {
            assert!(matches!(case, "partial" | "restore"));
            let dir = Path::new(dir);
            assert!(dir.starts_with(env::var_os("RUNNER_TEMP").unwrap()));
            assert!(fs::read_dir(dir).unwrap().next().is_none());
            let saved = if case == "partial" {
                "b".repeat(40)
            } else {
                source.clone()
            };
            fs::write(
                dir.join("selection.json"),
                json!({"parent_run":null, "source":saved}).to_string(),
            )
            .unwrap();
            fs::File::create_new(case).unwrap();
            if case == "partial" {
                eprintln!("incomplete Report download");
                std::process::exit(1);
            }
            return;
        }
        ["api", endpoint] if *endpoint == format!("repos/{REPO}/actions/artifacts/73/zip") => {
            assert_eq!(case, "active");
            io::stdout()
                .write_all(&fs::read("generation.zip").unwrap())
                .unwrap();
            return;
        }
        ["api", "-H", "Accept: application/octet-stream", endpoint]
            if *endpoint == format!("repos/{REPO}/releases/assets/2") =>
        {
            assert!(case.starts_with("backfill"));
            fs::File::create_new("compiler-index").unwrap();
            print!("{}", compiler());
            return;
        }
        ["api", "--include", endpoint] => endpoint.strip_prefix(&format!("repos/{REPO}/")).unwrap(),
        _ => return pin_commands::run(name, args),
    };
    let mut next = false;
    let data = match path {
        "actions/runs/97123/artifacts?per_page=100" => {
            let pin = json!({"name":"report-pin-current-97123", "expired":case == "expired"});
            let items = match case {
                "lost" | "retry" => json!([{"name":"report-pin-backlog-97123", "expired":false}]),
                "duplicate" => json!([pin, pin]),
                "expired" | "partial" | "restore" => json!([pin]),
                _ => panic!("unexpected pin inventory"),
            };
            json!({"artifacts":items})
        }
        "actions/runs/97123/jobs?filter=all&per_page=100" if matches!(case, "lost" | "retry") => {
            next = true;
            json!({"jobs":[{"name":"backlog / pin","conclusion":"success"}]})
        }
        "actions/runs/97123/jobs?filter=all&per_page=100&page=2"
            if matches!(case, "lost" | "retry") =>
        {
            fs::File::create_new("prior-job").unwrap();
            let conclusion = if case == "lost" { "success" } else { "failure" };
            json!({"jobs":[{"name":"writer / current / pin","conclusion":conclusion}]})
        }
        "actions/workflows/cache-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100"
        | "actions/runs/10"
            if case == "active" =>
        {
            let row = json!({"id":10,"run_attempt":1,"run_started_at":START,"status":"in_progress",
                "conclusion":null,"path":".github/workflows/cache-release-publish.yml",
                "event":"push","head_branch":"dev","repository":{"full_name":REPO},
                "head_repository":{"full_name":REPO}});
            if path == "actions/runs/10" {
                row
            } else {
                json!({"workflow_runs":[row]})
            }
        }
        "actions/workflows/cache-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100"
        | "actions/workflows/cache-release-publish.yml/runs?branch=dev&status=waiting&per_page=100"
            if matches!(case, "active" | "empty-current" | "invalid-reply" | "retry") =>
        {
            json!({"workflow_runs":[]})
        }
        "actions/runs/10/artifacts?per_page=100" if case == "active" => {
            let bytes = generation_pin();
            let digest = format!("sha256:{:x}", Sha256::digest(&bytes));
            fs::write("generation.zip", bytes).unwrap();
            json!({"artifacts":[{"name":"generation-pin-10","id":73,"expired":false,"digest":digest}]})
        }
        "git/matching-refs/tags/lean-modules-" if case == "empty-backlog" => json!([]),
        "git/matching-refs/tags/lean-modules-?per_page=100"
            if matches!(case, "empty-current" | "retry") =>
        {
            json!([])
        }
        "git/matching-refs/heads/lean-modules-published" => json!([]),
        _ if case == "active" && path == format!("git/matching-refs/tags/{tag}-report") => {
            json!([])
        }
        _ if case.starts_with("backfill") && path == format!("git/matching-refs/tags/{tag}") => {
            if case == "backfill-missing" {
                json!([])
            } else {
                json!([{"ref":format!("refs/tags/{tag}"),"object":{"type":"commit","sha":source}}])
            }
        }
        _ if case.starts_with("backfill") && path == format!("releases/tags/{tag}") => {
            let bytes = compiler();
            json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[{
                "id":2,"name":"index.json","label":"verified-compiler-index","state":"uploaded",
                "size":bytes.len(),"digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))
            }]})
        }
        _ => return pin_commands::run(name, args),
    };
    print!("HTTP/2.0 200 OK\r\n");
    if next {
        print!("Link: <https://api.github.com/repos/{REPO}/{path}&page=2>; rel=\"next\"\r\n");
    }
    print!("\r\n{data}");
}

fn main() {
    let argv: Vec<_> = env::args().collect();
    let args: Vec<_> = argv[1..].iter().map(String::as_str).collect();
    let name = Path::new(&argv[0]).file_name().unwrap().to_str().unwrap();
    if let Ok(case) = env::var("REPORT_PIN_CASE") {
        return report_pin(name, &args, &case);
    }
    match name {
        name @ ("gh" | "git") if env::var_os("PIN_CASE").is_some() => {
            pin_commands::run(name, &args)
        }
        "git" => git(&args),
        "curl" => curl(&args),
        name if name.starts_with("package_commands-") => {
            if let ["--stage", destination] = args.as_slice() {
                fs::copy(env::current_exe().unwrap(), destination).unwrap();
            }
        }
        _ => panic!("unexpected command"),
    }
}
