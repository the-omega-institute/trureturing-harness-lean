//! Compiler pinning walks D -> C -> B -> A, with A published and new plans
//! at B and C on the second listing. Exact release checks request A directly.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{env, fs, io, io::Write, path::Path, process};

const REPO: &str = "the-omega-institute/trureturing";
const PIN: &str = "generation-pin-97123";

fn commit(id: usize) -> String {
    ["a", "b", "c", "d"][id - 1].repeat(40)
}

fn asset(id: usize, case: &str) -> String {
    let source = commit(id);
    let mut index = json!({
        "kind": "compiler", "schema": "lean-module-shards-v1",
        "version": format!("lean-modules-{source}"), "source": source,
    });
    if case == "compiler-legacy" {
        index.as_object_mut().unwrap().remove("kind");
    } else if case.starts_with("report-") {
        index["kind"] = json!("report");
        index["version"] = json!(format!("lean-modules-{source}-report"));
        let compiler = if case == "report-foreign-compiler" {
            commit(2)
        } else {
            source
        };
        index["compiler_version"] = json!(format!("lean-modules-{compiler}"));
    }
    index.to_string()
}

fn uploaded(id: usize, name: &str, label: &str, data: &str) -> Value {
    json!({
        "id": id, "name": name, "label": label, "state": "uploaded",
        "size": data.len(), "digest": format!("sha256:{:x}", Sha256::digest(data.as_bytes())),
    })
}

fn record(step: &str) {
    let mut log = fs::OpenOptions::new().append(true).open("reads").unwrap();
    write!(log, "{step} ").unwrap();
}

fn publication(path: &str, case: &str) -> Value {
    let source = commit(1);
    let suffix = if case.starts_with("report-") {
        "-report"
    } else {
        ""
    };
    let tag = format!("lean-modules-{source}{suffix}");
    if path == "branches/dev" {
        record("branch");
        return api(path, case);
    }
    if path == format!("compare/{source}...{}?per_page=1", commit(4)) {
        record("compare");
        return api(path, case);
    }
    if path == format!("git/matching-refs/tags/{tag}") {
        record("refs");
        let extra = if case == "report-prefix" {
            "-other"
        } else {
            ""
        };
        return json!([{"ref":format!("refs/tags/{tag}{extra}"),
            "object":{"type":"commit","sha":source}}]);
    }
    if path == format!("git/matching-refs/heads/lean-modules-published{suffix}") {
        record("marker");
        if case == "report-marker" {
            return json!([{"ref":"refs/heads/lean-modules-published-report",
                "object":{"type":"commit","sha":source}}]);
        }
        return json!([]);
    }
    assert_eq!(path, format!("releases/tags/{tag}"));
    record("release");
    let (name, label) = match case {
        "report-staged" => ("candidate-index.json", ""),
        "report-receipt" | "report-marker" | "report-unconfirmed" => ("index.json", ""),
        _ if suffix.is_empty() => ("index.json", "verified-compiler-index"),
        _ => ("index.json", "verified-report-index"),
    };
    let index = uploaded(1, name, label, &asset(1, case));
    let mut assets = vec![index];
    if matches!(case, "report-conflict" | "report-receipt") {
        // A verified label must not mask an equally sized receipt for another index.
        let mut receipt = json!({"index_digest":assets[0]["digest"], "version":tag});
        if case == "report-conflict" {
            receipt["index_digest"] = json!(format!("sha256:{}", "0".repeat(64)));
        }
        assets.push(uploaded(2, "published.json", "", &receipt.to_string()));
    }
    json!({"tag_name":tag, "draft":false, "prerelease":false, "assets":assets})
}

fn api(path: &str, case: &str) -> Value {
    match path {
        "branches/dev" => {
            json!({"protected":case != "report-unprotected", "commit":{"sha":commit(4)}})
        }
        "actions/runs/97123/artifacts?per_page=100" => {
            if matches!(case, "lost" | "queued") {
                return json!({"artifacts":[]});
            }
            json!({"artifacts":[{"name":PIN, "expired":case=="expired"}]})
        }
        "actions/runs/97123/jobs?filter=all&per_page=100" => {
            print!("Link: <https://api.github.com/repos/{REPO}/{path}&page=2>; rel=\"next\"\r\n");
            json!({"jobs":[{"name":"publish / plan","conclusion":"skipped"}]})
        }
        "actions/runs/97123/jobs?filter=all&per_page=100&page=2" => {
            fs::File::create_new("prior-job").unwrap();
            let result = if case == "queued" {
                "success"
            } else {
                "skipped"
            };
            json!({"jobs":[{"name":"publish / pin","conclusion":"success","steps":[
                {"name":"Record superseded compiler workflow","conclusion":result}]}]})
        }
        "git/matching-refs/heads/lean-modules-published" => json!([]),
        "git/matching-refs/tags/lean-modules-?per_page=100" => {
            if case == "tip" {
                return json!([]);
            }
            let last = if Path::new("first-walk").exists() {
                3
            } else {
                1
            };
            (1..=last)
                .map(|id| {
                    json!({
                        "ref": format!("refs/tags/lean-modules-{}", commit(id)),
                        "object": {"type": "commit", "sha": commit(id)},
                    })
                })
                .collect()
        }
        _ if path.starts_with("releases/tags/lean-modules-") => {
            let tag = path.strip_prefix("releases/tags/").unwrap();
            let id = (1..=3)
                .find(|&i| tag == format!("lean-modules-{}", commit(i)))
                .unwrap();
            let (name, label) = if id == 1 {
                ("index.json", "verified-compiler-index")
            } else {
                ("compiler-plan-v2.json", "")
            };
            json!({
                "tag_name": tag, "draft": false, "prerelease": false,
                "assets": [uploaded(id, name, label, &asset(id, case))],
            })
        }
        _ => {
            let (base, head) = [(1, 4), (2, 4), (3, 4), (1, 2), (1, 3)]
                .into_iter()
                .find(|&(i, j)| path == format!("compare/{}...{}?per_page=1", commit(i), commit(j)))
                .unwrap();
            json!({"merge_base_commit":{"sha":commit(base)}, "ahead_by":head-base, "status":"ahead"})
        }
    }
}

pub fn run(name: &str, args: &[&str]) {
    std::panic::set_hook(Box::new(|error| {
        fs::write("unexpected", error.to_string()).unwrap()
    }));
    assert_eq!(io::read_to_string(io::stdin()).unwrap(), "");
    let case = env::var("PIN_CASE").unwrap();
    if case.starts_with("history-") {
        assert_eq!(
            name, "git",
            "Report history must use the supplied comparison"
        );
    }
    let exact = case.starts_with("compiler-") || case.starts_with("report-");
    let temp = env::var_os("RUNNER_TEMP").unwrap();
    let scratch = |dir: &str| {
        let path = Path::new(dir);
        assert_eq!(path.parent(), Some(Path::new(&temp)));
        assert!(path.is_dir());
    };
    match (name, args) {
        ("gh", ["api", "--include", endpoint]) => {
            if matches!(case.as_str(), "absent-release" | "broken-release")
                && *endpoint == format!("repos/{REPO}/releases/tags/lean-modules-{}", commit(2))
            {
                fs::File::create_new("observed-404").unwrap();
                print!("HTTP/2.0 404 Not Found\r\n\r\n");
                if case == "broken-release" {
                    eprintln!("unexpected EOF");
                } else {
                    print!("{{\"message\":\"Not Found\"}}");
                    eprintln!("gh: Not Found (HTTP 404)");
                }
                process::exit(1);
            }
            print!("HTTP/2.0 200 OK\r\n");
            let path = endpoint.strip_prefix(&format!("repos/{REPO}/")).unwrap();
            let data = if exact {
                publication(path, &case)
            } else {
                api(path, &case)
            };
            print!("\r\n{data}");
        }
        ("gh", ["api", "-H", "Accept: application/octet-stream", path]) => {
            let id = path
                .strip_prefix(&format!("repos/{REPO}/releases/assets/"))
                .unwrap();
            if exact {
                assert_eq!(id, "1");
                record("index");
            }
            print!("{}", asset(id.parse().unwrap(), &case));
        }
        ("gh", ["run", "download", run, "-R", repo, "-n", pin, "--dir", dir]) => {
            assert!(!exact);
            assert_eq!((*run, *repo, *pin), ("97123", REPO, PIN));
            scratch(dir);
            fs::File::create_new("download").unwrap();
            let source = commit(match case.as_str() {
                "published" => 1,
                "superseded" => 3,
                _ => 2,
            });
            fs::write(Path::new(dir).join("source"), format!("{source}\n")).unwrap();
            if case == "failed-download" {
                // A valid-looking file must not survive a failed extraction.
                eprintln!("incomplete artifact download");
                process::exit(1);
            }
        }
        ("git", ["init", "--bare", "--quiet", dir]) => {
            scratch(dir);
            if case.starts_with("history-") {
                record("init");
            }
        }
        ("git", ["-C", dir, "fetch", opts @ .., url, tip]) => {
            scratch(dir);
            assert_eq!(*url, format!("https://github.com/{REPO}.git"));
            assert_eq!(*tip, commit(4));
            let mut expected = vec!["--quiet", "--no-tags", "--filter=tree:0"];
            let unbounded = matches!(
                env::var("REPORT_PIN_CASE").as_deref(),
                Ok("pending" | "stale")
            ) && !Path::new("first-walk").exists();
            if case.starts_with("history-") {
                record("fetch");
                if case != "history-all" {
                    expected.push("--depth=4");
                }
            } else if unbounded {
                fs::File::create_new("first-walk").unwrap();
            } else if exact || Path::new("first-walk").exists() {
                expected.push("--depth=4");
            }
            assert_eq!(*opts, expected);
            if case == "history-failed" {
                process::exit(128);
            }
            if case == "history-timeout" {
                std::thread::sleep(std::time::Duration::from_secs(6));
            }
            fs::File::create_new(Path::new(dir).join("fetched")).unwrap();
        }
        ("git", ["-C", dir, "rev-list", "--first-parent", tip]) => {
            scratch(dir);
            assert_eq!(*tip, commit(4));
            assert!(Path::new(dir).join("fetched").is_file());
            if case.starts_with("history-") {
                record("history");
                for index in match case.as_str() {
                    "history-side" => &[4, 3, 2][..],
                    "history-wrong-tip" => &[3, 2, 1],
                    "history-malformed" => &[4, 0, 1],
                    _ => &[4, 3, 2, 1],
                } {
                    println!(
                        "{}",
                        if *index == 0 {
                            "bad".into()
                        } else {
                            commit(*index)
                        }
                    );
                }
                return;
            }
            let second = Path::new("first-walk").exists();
            if exact {
                record("history");
            } else {
                fs::File::create_new(if second { "second-walk" } else { "first-walk" }).unwrap();
            }
            let end = if case == "compiler-off-chain" || (case == "truncated" && second) {
                2
            } else {
                1
            };
            for id in (end..=4).rev() {
                println!("{}", commit(id));
            }
        }
        _ => panic!("unexpected {name} {args:?}"),
    }
}
