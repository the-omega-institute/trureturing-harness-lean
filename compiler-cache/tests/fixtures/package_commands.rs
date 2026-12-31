//! Private command boundaries for the installed publication CLI.
mod layer_commands;
mod pin_commands;
mod report_follow;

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

fn owners(case: &str) -> String {
    let minimum = if case == "stale" { 2 } else { 1 };
    let mut layout = json!({"schema":"report-progress-v1", "source":"a".repeat(40),
        "compiler_parent":{"run":10, "attempt":minimum}});
    layout["metadata"] = (0..130).fold(Value::Null, |value, _| Value::Array(vec![value]));
    match env::var("REPORT_PIN_OWNER_PARENT").as_deref() {
        Ok("absent") => {
            layout.as_object_mut().unwrap().remove("compiler_parent");
            layout.to_string()
        }
        Ok("null") => {
            layout["compiler_parent"] = Value::Null;
            layout.to_string()
        }
        Ok("overflow") => {
            layout["compiler_parent"] = Value::Null;
            layout.to_string().replacen(
                r#""compiler_parent":null"#,
                &format!(r#""compiler_parent":{}"#, "9".repeat(400)),
                1,
            )
        }
        Err(env::VarError::NotPresent) => layout.to_string(),
        value => panic!("unexpected owner parent fixture {value:?}"),
    }
}

// Fixed reader exchanges. Require a single stream for both phase and session.
fn report_checks(case: &str) {
    let current = json!(["report-phase", ["current", [[START, 10, 1]]]]);
    let active = json!(["report-session", [10, 1, 10, 1, "in_progress", null]]);
    let admit = json!(["report-phase", ["writer", [1, true, true, null]]]);
    let replies = match case {
        "empty-current" | "retry" => {
            vec![(json!(["report-phase", ["current", []]]), json!("published"))]
        }
        "empty-backlog" | "extra-reply" => vec![(
            json!(["report-phase", ["backlog", [[], [], null]]]),
            json!([]),
        )],
        "pending" | "stale" => {
            let history = ["d", "c", "b", "a"].map(|s| s.repeat(40));
            let source = &history[3];
            let owner_parent = env::var("REPORT_PIN_OWNER_PARENT");
            let (min, decision) = if case == "stale" {
                (2, "stale")
            } else {
                (1, "compiler-active")
            };
            let saved = if owner_parent.is_ok() {
                Value::Null
            } else {
                json!([10, min])
            };
            let mut reads = vec![
                (
                    json!(["report-phase", ["backlog", [history, [source], null]]]),
                    json!([source]),
                ),
                (
                    json!(["report-phase", ["release", ["missing", false, null]]]),
                    json!("plan"),
                ),
                (
                    json!(["report-phase", ["release", ["missing", true, "missing"]]]),
                    json!("parent"),
                ),
                (current.clone(), json!([0])),
                (active.clone(), json!("active")),
                (admit.clone(), json!("admit")),
                (
                    json!([
                        "report-phase",
                        ["pending", ["missing", saved, [10, 1, "in_progress", null]]]
                    ]),
                    json!(decision),
                ),
            ];
            if matches!(owner_parent.as_deref(), Ok("overflow")) {
                reads.truncate(2);
            } else if case == "pending" {
                reads.extend([
                    (current, json!([0])),
                    (active, json!("active")),
                    (admit, json!("admit")),
                ]);
            }
            reads
        }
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
    if case == "extra-reply" {
        println!("[]");
    }
}

fn generation_pin(source: &str) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut zip = rawzip::ZipArchiveWriter::new(&mut bytes);
    let (mut entry, config) = zip
        .new_file("source")
        .compression_method(rawzip::CompressionMethod::STORE)
        .start()
        .unwrap();
    let mut writer = config.wrap(&mut entry);
    writeln!(writer, "{source}").unwrap();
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
            let dir = Path::new(dir);
            assert!(dir.starts_with(env::var_os("RUNNER_TEMP").unwrap()));
            assert!(fs::read_dir(dir).unwrap().next().is_none());
            let saved = match case {
                "array-pin" => json!(["", null]),
                "empty-pin" => json!({"parent_run":null, "source":""}),
                "partial" => json!({"parent_run":null, "source":"b".repeat(40)}),
                "restore" => json!({"parent_run":null, "source":source}),
                _ => panic!("unexpected pin download"),
            };
            fs::write(dir.join("selection.json"), saved.to_string()).unwrap();
            fs::File::create_new(case).unwrap();
            if case == "partial" {
                eprintln!("incomplete Report download");
                std::process::exit(1);
            }
            return;
        }
        ["api", endpoint] if *endpoint == format!("repos/{REPO}/actions/artifacts/73/zip") => {
            assert!(matches!(case, "active" | "pending" | "stale"));
            io::stdout()
                .write_all(&fs::read("generation.zip").unwrap())
                .unwrap();
            return;
        }
        ["api", "-H", "Accept: application/octet-stream", endpoint]
            if *endpoint == format!("repos/{REPO}/releases/assets/3") =>
        {
            assert!(matches!(case, "pending" | "stale"));
            print!("{}", owners(case));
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
                "expired" | "partial" | "restore" | "array-pin" | "empty-pin" => json!([pin]),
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
            if matches!(case, "active" | "pending" | "stale") =>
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
            if matches!(
                case,
                "active" | "pending" | "stale" | "empty-current" | "invalid-reply" | "retry"
            ) =>
        {
            json!({"workflow_runs":[]})
        }
        "actions/runs/10/artifacts?per_page=100"
            if matches!(case, "active" | "pending" | "stale") =>
        {
            let bytes = generation_pin(&"a".repeat(40));
            let digest = format!("sha256:{:x}", Sha256::digest(&bytes));
            fs::write("generation.zip", bytes).unwrap();
            json!({"artifacts":[{"name":"generation-pin-10","id":73,"expired":false,"digest":digest}]})
        }
        "git/matching-refs/tags/lean-modules-"
            if matches!(case, "empty-backlog" | "extra-reply") =>
        {
            json!([])
        }
        "git/matching-refs/tags/lean-modules-" if matches!(case, "pending" | "stale") => {
            json!([{"ref":format!("refs/tags/{tag}-report"),"object":{"type":"commit","sha":source}}])
        }
        _ if matches!(case, "pending" | "stale")
            && path == format!("releases/tags/{tag}-report") =>
        {
            let bytes = owners(case);
            json!({"tag_name":format!("{tag}-report"), "draft":false, "prerelease":false,
                "assets":[{"id":3, "name":"report-compiler-owners-v1.json","state":"uploaded",
                    "size":bytes.len(),"digest":format!("sha256:{:x}", Sha256::digest(bytes.as_bytes()))}]})
        }
        _ if matches!(case, "pending" | "stale")
            && path == format!("git/matching-refs/tags/{tag}") =>
        {
            json!([])
        }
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
    if env::var_os("LAYER_COMMANDS").is_some() {
        return layer_commands::run(name, &args);
    }
    if let Ok(case) = env::var("REPORT_FOLLOW_CASE") {
        return report_follow::run(name, &args, &case);
    }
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
