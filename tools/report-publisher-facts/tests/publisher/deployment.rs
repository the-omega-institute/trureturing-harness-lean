//! Run the installed observer against process substitutes for both external commands.
#![cfg(not(verus_keep_ghost))]

use flate2::{Compression, GzBuilder};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{self, Cursor, Write},
    os::unix::fs::symlink,
    path::Path,
    process::Command,
};
use zip::{write::SimpleFileOptions, ZipWriter};

const HOST: &str = "the-omega-institute/trureturing";
const SOURCE: &str = "0123456789abcdef0123456789abcdef01234567";
const MODULE: &str = "D5.Root.Unit";
const WHEN: &str = "2026-11-29T20:00:00Z";
const SAMPLE: &str = "report-deployment";
const ACTIVE: &str =
    "actions/workflows/report-release-publish.yml/runs?branch=dev&status=in_progress&per_page=100";
const ARTIFACTS: &str = "actions/runs/7/artifacts?per_page=100";
const STATUS: &str = "deployments/41/statuses";
const JOBS: &str = "actions/runs/7/attempts/2/jobs?per_page=100";
const PATH: &str = "actions/runs/7/attempts/2";

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
fn layout(split: bool) -> Value {
    if split {
        return json!({"schema":"report-progress-v1","source":SOURCE,"groups":{
            "a":{"asset":"a","members":{"A":"key","B":"key"}},
            "b":{"asset":"b","members":{"C":"key"}},
            "c":{"asset":"c","members":{"D":"key"}}
        }});
    }
    let mut owners = json!({"schema":"report-progress-v1","layout_kind":"compiler-owners","source":SOURCE,
           "mathlib":"f".repeat(40),"mathlib_version":"v4",
           "groups":{"D5.Root":{"members":{(MODULE):"1".repeat(64),"D5.Root.Other":"2".repeat(64)}}}});
    owners["metadata"] = (0..130).fold(Value::Null, |value, _| Value::Array(vec![value]));
    owners
}
fn row() -> Value {
    json!({"id":7,"run_attempt":2,"head_sha":SOURCE,"head_branch":"dev","event":"workflow_run",
           "name":"Report Release Publish","path":".github/workflows/report-release-publish.yml",
           "repository":{"full_name":HOST},"head_repository":{"full_name":HOST},
           "status":"in_progress","conclusion":null})
}
fn write_call(name: &str) {
    let mut file = fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open("calls")
        .unwrap();
    writeln!(file, "{name}").unwrap();
}
fn part() -> Vec<u8> {
    let wire = json!([
        ["lean-module-shards-v1", "report"],
        "f".repeat(40),
        [[MODULE, "1".repeat(64)]]
    ]);
    let gz = GzBuilder::new()
        .filename(digest(wire.to_string().as_bytes()))
        .write(Vec::new(), Compression::fast());
    let mut tar = tar::Builder::new(gz);
    let data = json!({(MODULE):{}}).to_string();
    let mut header = tar::Header::new_gnu();
    header.set_size(data.len() as u64);
    header.set_cksum();
    tar.append_data(&mut header, "shard-members.json", data.as_bytes())
        .unwrap();
    tar.into_inner().unwrap().finish().unwrap()
}

pub(super) fn curl(args: &[String]) {
    assert_eq!(
        args,
        [
            "--disable",
            "--silent",
            "--fail",
            "--location",
            "--proto",
            "=https",
            "--max-time",
            "20",
            "--range",
            "0-8388607",
            "--url",
            "https://example.invalid/shard"
        ]
    );
    assert!(env::var_os("GH_TOKEN").is_none() && env::var_os("GITHUB_TOKEN").is_none());
    write_call("range");
    io::stdout().write_all(&part()).unwrap();
}

fn pages(page: u64) -> Value {
    let key = |key: &str| format!("lean-report-facet-v1-{key}-{}-40-{SOURCE}", "a".repeat(64));
    let version = digest(b"lean-report-facet-v1/raw-singleton-tar.gz");
    let row = json!({"ref":"refs/heads/dev","created_at":WHEN,"version":version,"key":key(&"1".repeat(64))});
    let mut later_page = row.clone();
    later_page["key"] = json!(key(&"2".repeat(64)));
    later_page["created_at"] = json!("2026-11-29T19:00:00Z");
    let mut bad = later_page.clone();
    bad["created_at"] = json!("2026-11-29T21:00:00Z");
    bad["ref"] = json!("refs/pull/1/merge");
    let mut other = later_page.clone();
    other["created_at"] = json!("2026-11-29T22:00:00Z");
    other["version"] = json!("old");
    let mut missing = row.clone();
    missing["key"] = json!(key(&"3".repeat(64)));
    let rows = if page >= 7 {
        vec![later_page]
    } else {
        (0..25)
            .flat_map(|_| [row.clone(), bad.clone(), other.clone(), missing.clone()])
            .collect()
    };
    json!({"actions_caches":rows})
}

pub(super) fn gh(args: &[String]) {
    let case = env::var("CASE").unwrap();
    let split = case == "split";
    assert_eq!(env::var("GH_TOKEN").unwrap(), "mock");
    assert_eq!(args[0], "api");
    if args[1] == "--allow-escape-sequences" {
        if args.len() == 3 {
            assert_eq!(args[2], format!("repos/{HOST}/actions/artifacts/11/zip"));
            write_call("selection");
            let mut zip = ZipWriter::new(Cursor::new(vec![]));
            zip.start_file("selection.json", SimpleFileOptions::default())
                .unwrap();
            write!(zip, "{}", json!({"source":SOURCE})).unwrap();
            io::stdout()
                .write_all(&zip.finish().unwrap().into_inner())
                .unwrap();
        } else {
            assert_eq!(&args[2..4], ["-H", "Accept: application/octet-stream"]);
            assert_eq!(args[4], format!("repos/{HOST}/releases/assets/23"));
            write_call("owners");
            print!("{}", layout(split));
        }
        return;
    }
    let endpoint = args[1].strip_prefix(&format!("repos/{HOST}/")).unwrap();
    write_call(endpoint);
    if matches!(endpoint, ACTIVE | JOBS) || endpoint.starts_with("deployments?") {
        assert_eq!(&args[2..], ["--paginate", "--slurp"]);
    } else if endpoint == STATUS {
        assert_eq!(&args[2..], ["--method", "POST", "--input", "-"]);
        let body: Value = serde_json::from_reader(io::stdin()).unwrap();
        assert_eq!(body["auto_inactive"], false);
        assert_eq!(body["log_url"], format!("https://github.com/{HOST}/{PATH}"));
        fs::write("write.json", body.to_string()).unwrap();
        if case == "interrupted" {
            eprintln!("GitHub connection interrupted");
            std::process::exit(1);
        }
    } else {
        assert_eq!(args.len(), 2);
    }
    let tag = format!("lean-modules-{SOURCE}-report");
    let pin = if split {
        "report-pin-backlog-7"
    } else {
        "report-pin-current-7"
    };
    let job = if split {
        "writer / backlog / progress (17)"
    } else {
        "writer / current / pin"
    };
    let stamp = "2026-11-29T20:58:33Z";
    let asset = |name: &str, state: &str, time: &str| {
        json!({"name":name,"state":state,"size":12,
        "digest":format!("sha256:{}","f".repeat(64)),"created_at":time})
    };
    let metadata = json!({"state":"uploaded","name":if split {"report-progress-v1.json"} else {"report-compiler-owners-v1.json"},
        "id":23,"digest":format!("sha256:{}",digest(layout(split).to_string().as_bytes()))});
    let result=match endpoint {
        ACTIVE=>{
            let mut foreign=row();
            foreign["id"]=json!(8);
            foreign["head_repository"]["full_name"]=json!("other/repository");
            json!([{"workflow_runs":[foreign]},{"workflow_runs":[row()]}])
        },
        "branches/dev"=>json!({"name":"dev","protected":true}),
        PATH=>row(),
        JOBS=>json!([{"jobs":[{"run_id":7,"run_attempt":2,"name":job,"status":"queued"}]}]),
        "deployments/41/statuses?per_page=1"=>json!([]),
        STATUS=>json!({}),
        path if path==format!("deployments?environment=report-release&task=lean-report-publish&sha={SOURCE}&per_page=100")=>
            json!([[{"sha":SOURCE,"environment":"report-release","task":"lean-report-publish","id":41,
               "payload":{"workflow_run_id":7,"run_attempt":2}}]]),
        path if path==format!("actions/runs/7/artifacts?name={pin}&per_page=100")=>
            json!({"artifacts":[{"id":11,"name":pin,"expired":false,"workflow_run":{"id":7}}]}),
        path if path==format!("git/matching-refs/tags/{tag}")=>
            if split {
                json!([{"object":{"type":"commit","sha":SOURCE},"ref":format!("refs/tags/{tag}")},
                       {"object":{"type":"commit","sha":SOURCE},"ref":format!("refs/tags/{tag}-part-2")},
                       {"object":{"type":"commit","sha":"b".repeat(40)},"ref":format!("refs/tags/{tag}-part-3")}])
            } else { json!([{"object":{"type":"commit","sha":SOURCE},"ref":format!("refs/tags/{tag}")}]) },
        path if split && path==format!("releases/tags/{tag}")=>json!({"draft":false,"tag_name":tag,"assets":[metadata,asset("a","uploaded",WHEN)]}),
        path if split && path==format!("releases/tags/{tag}-part-2")=>json!({"draft":false,"tag_name":format!("{tag}-part-2"),"assets":[
            asset("a","uploaded",stamp),asset("b","uploaded",WHEN),asset("unknown","uploaded",stamp),asset("c","starter",stamp)]}),
        path if path==format!("releases/tags/{tag}")=>json!({"draft":false,"tag_name":tag,"assets":[
            metadata,
            {"state":"uploaded","name":"v4-D5.tar.gz-report","size":part().len(),
            "digest":format!("sha256:{}",digest(&part())),"created_at":WHEN,"browser_download_url":"https://example.invalid/shard"}
        ]}),
        ARTIFACTS=>{
            let entry=|attempt:u64,batch:u64,source:&str|json!({"name":format!("report-work-current-{attempt}-{batch}-source-{source}-ready-2-cached-1-modules-1-shards-{batch}"),
                "workflow_run":{"id":7},"expired":false,"created_at":WHEN});
            let mut items=vec![entry(1,9,SOURCE),entry(2,8,&"8".repeat(40))];
            if case=="units" {items.extend([entry(2,3,SOURCE),entry(2,1,SOURCE)]);}
            json!({"artifacts":items})
        },
        path if path.starts_with("actions/caches?ref=refs%2Fheads%2Fdev&key=lean-report-facet-v1-&sort=created_at&direction=desc&per_page=100&page=")=>{
            pages(path.rsplit('=').next().unwrap().parse().unwrap())
        }
        _=>panic!("unexpected request {endpoint}")
    };
    print!("{result}");
}

pub(super) fn check(root: &Path, program: &Path) {
    let dir = root.join("observer");
    fs::create_dir(&dir).unwrap();
    for cmd in ["gh", "curl"] {
        symlink(env::current_exe().unwrap(), dir.join(cmd)).unwrap();
    }
    for event in ["push", "workflow_run", "schedule"] {
        for case in if event == "schedule" {
            &["modules", "resume", "units", "split"][..]
        } else {
            &["interrupted", "direct"][..]
        } {
            for file in ["calls", "write.json", "summary", "exports"] {
                let _ = fs::remove_file(dir.join(file));
            }
            let out = Command::new(program)
                .arg(SAMPLE)
                .current_dir(&dir)
                .env_clear()
                .env("PATH", &dir)
                .env("CASE", case)
                .env("GITHUB_REPOSITORY", HOST)
                .env("GITHUB_EVENT_NAME", event)
                .env("REPORT_RUN", if event == "schedule" { "" } else { "7" })
                .env("REPORT_ATTEMPT", if event == "schedule" { "" } else { "2" })
                .env("GITHUB_RUN_ID", "55")
                .env("GH_TOKEN", "mock")
                .env("GITHUB_TOKEN", "mock")
                .env("GITHUB_STEP_SUMMARY", "summary")
                .env("REPORT_OBSERVER_CACHE", "cache")
                .env("GITHUB_ENV", "exports")
                .output()
                .unwrap();
            if event == "push" {
                assert_eq!(out.status.code(), Some(1));
                assert!(!dir.join("calls").exists() && out.stdout.is_empty());
                continue;
            }
            let calls = fs::read_to_string(dir.join("calls")).unwrap();
            assert_eq!(
                calls.lines().filter(|s| *s == ACTIVE).count(),
                usize::from(event == "schedule")
            );
            assert!(!calls.contains("actions/runs/8/"));
            assert_eq!(calls.lines().filter(|s| *s == STATUS).count(), 1, "{out:?}");
            assert_eq!(calls.lines().filter(|s| *s == PATH).count(), 2);
            if *case == "interrupted" {
                assert_eq!(out.status.code(), Some(1));
                assert!(out.stdout.is_empty());
                assert!(
                    String::from_utf8_lossy(&out.stderr).contains("GitHub connection interrupted")
                );
                continue;
            }
            assert!(out.status.success() && out.stderr.is_empty(), "{out:?}");
            assert_eq!(out.stdout, b"Report publisher 7/2, deployment 41\n");
            let status: Value =
                serde_json::from_slice(&fs::read(dir.join("write.json")).unwrap()).unwrap();
            assert_eq!(status["state"], "in_progress");
            if event == "workflow_run" {
                assert!(!calls.contains(ARTIFACTS) && !dir.join("summary").exists());
                assert_eq!(status["description"], "Report Release Publish in progress");
                continue;
            }
            if *case == "split" {
                let tag = format!("lean-modules-{SOURCE}-report");
                assert_eq!(
                    status["environment_url"],
                    format!("https://github.com/{HOST}/releases/tag/{tag}")
                );
                assert_eq!(status["description"],"backlog/progress 0123456 | 2/3 early groups | 3/4 modules | last upload 2026-11-29T20:58:33Z");
                assert!(calls.contains(&format!("releases/tags/{tag}-part-2")));
                assert!(!calls.contains("-part-3") && !calls.contains("actions/caches?"));
                assert!(!dir.join("exports").exists());
                continue;
            }
            assert_eq!(
                status["environment_url"],
                format!("https://github.com/{HOST}/actions/runs/55#summary")
            );
            let summary = fs::read_to_string(dir.join("summary")).unwrap();
            assert!(summary.contains("Release 已见 1/2") && summary.contains("Release 已覆盖 0/1"));
            let pages: Vec<_> = calls
                .lines()
                .filter(|s| s.starts_with("actions/caches?"))
                .map(|s| s.rsplit('=').next().unwrap())
                .collect();
            assert_eq!(
                calls.lines().filter(|s| *s == "range").count(),
                usize::from(*case == "modules")
            );
            match *case {
                "modules" => assert_eq!(pages, ["1", "2", "3", "4", "5", "6"]),
                "resume" => assert_eq!(pages, ["1", "7"]),
                _ => {
                    assert!(pages.is_empty() && !dir.join("exports").exists());
                }
            }
            if *case == "units" {
                assert!(summary.contains("已核验 3 分片") && summary.contains("派工 20:00:00Z"));
            } else {
                let first = *case == "modules";
                let count = if first { 1 } else { 2 };
                assert!(
                    summary.contains(&format!("CI 缓存已见 {count}/2"))
                        && summary.contains("cache 20:00:00Z")
                );
                assert_eq!(
                    fs::read_to_string(dir.join("exports")).unwrap(),
                    "REPORT_OBSERVER_UPDATED=true\n".repeat(if first { 2 } else { 1 })
                );
                let prior: Value = serde_json::from_slice(
                    &fs::read(dir.join("cache").join(SOURCE).join("report-cache.json")).unwrap(),
                )
                .unwrap();
                assert_eq!(
                    prior["seen"],
                    if first {
                        json!(["1".repeat(64)])
                    } else {
                        json!(["1".repeat(64), "2".repeat(64)])
                    }
                );
                assert_eq!(prior["newest"], json!([WHEN, MODULE]));
                assert_eq!(prior["cursor"], if *case == "modules" { 7 } else { 2 });
            }
        }
    }
}
