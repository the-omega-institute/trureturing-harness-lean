//! Rust substitutes for the layer supervisor, source queries and artifact SDK.
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{self, BufRead, Write},
    path::Path,
    process,
};

const HEAD: &str = "0123456789abcdef0123456789abcdef01234567";
const PINS: &str = "100644 blob aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\tlake-manifest.json\n100644 blob bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb\tlean-toolchain\n";
const PROFILE: &str = "build/reg-interface-workflow/Meta/compiler-supervisor";
const TOOL: &str = "http:trureturing-report-supervisor";

fn var(key: &str) -> String {
    env::var(key).unwrap()
}

fn record(event: &str) {
    let mut file = fs::OpenOptions::new().append(true).open("events").unwrap();
    file.write_all(format!("{event}\n").as_bytes()).unwrap();
}

fn seeds() -> Value {
    let project = format!(r#"["{HEAD}","{}",[]]"#, var("STAGE"));
    json!({
        "PROJECT_SEED": format!("{:x}", Sha256::digest(project.as_bytes())),
        "DEPENDENCY_SEED": format!("{:x}", Sha256::digest(PINS.as_bytes())),
    })
}

fn build(args: &[&str], case: &str) {
    let root = var("GITHUB_WORKSPACE");
    let stage = var("STAGE");
    let selector = format!("{root}/Meta/compile-layer-build-selector");
    let archives = format!("{}/lean-compile", var("RUNNER_TEMP"));
    assert_eq!(
        args,
        [
            ".github/actions/lean-compile-layer/measure.sh",
            &format!("{root}/bin/supervisor"),
            "--host-root",
            &root,
            "--role",
            &format!("lean-layer-{stage}"),
            "--",
            "env",
            "MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml",
            &format!("MISE_CEILING_PATHS={root}/Meta"),
            &format!("MISE_TRUSTED_CONFIG_PATHS={selector}"),
            "mise",
            "-C",
            &selector,
            "exec",
            "http:trureturing-compiled-judge-runtime",
            "--",
            "trureturing-compiled-judge-runtime",
            "--host-root",
            &root,
            "checkpoint-stage-build",
            "--stage",
            &stage,
            "--artifacts",
            &archives,
        ]
    );
    assert!(Path::new(&archives).is_dir());
    assert_eq!(var("STRATALINT_ACCEPT_COLD_BUILD"), "1");
    let expected = seeds();
    for key in ["PROJECT_SEED", "DEPENDENCY_SEED"] {
        assert_eq!(expected[key], var(key));
    }
    let events = fs::read_to_string("events").unwrap();
    let round = 1 + events
        .lines()
        .filter(|line| line.starts_with("build "))
        .count();
    record(&format!(
        "build {}",
        var("STRATALINT_BUILD_TIMEOUT_SECONDS")
    ));
    let id = match (case, round) {
        ("failure", _) => process::exit(17),
        ("rounds", 2) => 82,
        ("rounds", 10) => 30,
        ("rounds", 1..=9) => process::exit(124),
        ("later" | "zero" | "error", 1) => 54,
        ("resume", 1) => {
            for id in [82, 30, 54] {
                assert_eq!(
                    fs::read_to_string(format!(".lake/build/bin/tool-{id}")).unwrap(),
                    format!("compiled {id}")
                );
            }
            111
        }
        _ => return,
    };
    // The actual progress scanner must discover this complete group after mark.
    let path = format!(".lake/build/bin/tool-{id}");
    fs::create_dir_all(".lake/build/bin").unwrap();
    fs::write(&path, format!("compiled {id}")).unwrap();
    fs::write(format!("{path}.hash"), "0123456789abcdef\n").unwrap();
    fs::write(
        format!("{path}.trace"),
        br#"{"outputs":"0123456789abcdef.exe"}"#,
    )
    .unwrap();
    process::exit(124)
}

fn transfer(from: &Path, to: &Path) {
    fs::create_dir_all(to).unwrap();
    for file in ["manifest.json", "outputs.tar.gz"] {
        fs::copy(from.join(file), to.join(file)).unwrap();
    }
}

fn sdk(request: Value, case: &str) -> Value {
    let directory = Path::new(request["directory"].as_str().unwrap());
    assert!(directory.is_absolute());
    if matches!(case, "products" | "duplicate") {
        let name = request["name"].as_str().unwrap();
        assert_eq!(directory, Path::new(&var("CURRENT_PRODUCT_DIR")).join(name));
        assert_eq!(
            request,
            json!({"op":"upload","name":name,"directory":directory,
            "files":["manifest.json","compiler.tar.gz"],"retention":1})
        );
        for file in ["manifest.json", "compiler.tar.gz"] {
            assert_eq!(fs::read_to_string(directory.join(file)).unwrap(), name);
        }
        record(name);
        return match name {
            "current-omega-product-11-0-1" if case == "duplicate" => json!({"id":70}),
            "current-omega-product-11-1-9" => json!({"error":"offline"}),
            "current-omega-product-11-10-1" => json!({"id":71}),
            "current-omega-product-11-2-0" => json!({"id":72}),
            "current-omega-product-11-3-2" => json!({"id":0}),
            _ if name.starts_with("current-omega-product-11-4-") => {
                let id = name.rsplit('-').next().unwrap().parse::<u64>().unwrap();
                json!({"id":id})
            }
            _ => panic!("unexpected product {name}"),
        };
    }
    assert!(directory.starts_with(var("RUNNER_TEMP")));
    if request["op"] == "download" {
        let id = request["id"].as_u64().unwrap();
        assert!(directory.ends_with(format!("input-{id}")));
        assert_eq!(
            request,
            json!({"op":"download","id":id,"directory":directory,
            "digest":format!("sha256:{id:064x}")})
        );
        record(&format!("download {id}"));
        transfer(&Path::new("saved").join(id.to_string()), directory);
        return json!({"digestMismatch":case == "mismatch"});
    }
    let name = request["name"].as_str().unwrap();
    assert!(directory.ends_with(format!("round-{}", name.rsplit('-').next().unwrap())));
    assert_eq!(
        request,
        json!({"op":"upload","name":name,"directory":directory,
        "files":["manifest.json","outputs.tar.gz"],"retention":7})
    );
    let manifest: Value =
        serde_json::from_slice(&fs::read(directory.join("manifest.json")).unwrap()).unwrap();
    assert_eq!(manifest["seeds"], seeds());
    assert_eq!(manifest["groups"], 1);
    assert_eq!(manifest["files"], 3);
    let payload = fs::read(directory.join("outputs.tar.gz")).unwrap();
    assert_eq!(
        manifest["sha256"],
        format!("{:x}", Sha256::digest(&payload))
    );
    record(name);
    match case {
        "zero" => return json!({"id":0}),
        "error" => return json!({"error":"upload refused"}),
        _ => {}
    }
    let id = match name {
        "lean-compile-progress-123-3-2-2" => 82,
        "lean-compile-progress-123-3-2-10" => 30,
        "lean-compile-progress-123-3-10-1" => 54,
        "lean-compile-progress-123-3-11-1" => 111,
        _ => panic!("unexpected checkpoint {name}"),
    };
    transfer(directory, &Path::new("saved").join(id.to_string()));
    json!({"id":id})
}

pub(super) fn run(name: &str, args: &[&str]) {
    // A mock assertion must never be mistaken for an expected publisher refusal.
    let root = var("GITHUB_WORKSPACE");
    let unexpected = Path::new(&root).join("unexpected");
    let previous = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let _ = fs::write(&unexpected, info.to_string());
        previous(info);
    }));
    let case = var("LAYER_COMMANDS");
    assert_eq!(env::current_dir().unwrap(), Path::new(&root));
    match (name, args) {
        ("git", ["rev-parse", "HEAD"]) => {
            record("head");
            println!("{HEAD}");
        }
        (
            "git",
            [
                "ls-tree",
                "HEAD",
                "--",
                "lean-toolchain",
                "lake-manifest.json",
            ],
        ) => {
            record("pins");
            print!("{PINS}");
        }
        ("mise", ["-C", PROFILE, "install", TOOL]) => record("install"),
        (
            "mise",
            [
                "-C",
                PROFILE,
                "which",
                "trureturing-report-supervisor",
                "--tool",
                TOOL,
            ],
        ) => {
            record("which");
            println!("{root}/bin/supervisor");
        }
        (
            "gh",
            [
                "api",
                "--paginate",
                "--slurp",
                "repos/owner/repo/actions/runs/123/artifacts?per_page=100",
            ],
        ) => {
            assert_eq!(var("GH_TOKEN"), "mock-token");
            record("list");
            print!("{}", fs::read_to_string("pages").unwrap());
        }
        ("bash", _) => build(args, &case),
        ("node", [script]) => {
            assert_eq!(*script, format!("{root}/artifact sdk.mjs"));
            record("node");
            let mut out = io::stdout().lock();
            let mut previous = None;
            for (seq, line) in (1u64..).zip(io::stdin().lock().lines()) {
                let mut request: Value = serde_json::from_str(&line.unwrap()).unwrap();
                assert_eq!(
                    request.as_object_mut().unwrap().remove("seq"),
                    Some(json!(seq))
                );
                if !matches!(case.as_str(), "products" | "duplicate") {
                    if let Some(ref path) = previous {
                        assert!(!Path::new(path).exists(), "previous transfer still staged");
                    }
                    previous = Some(request["directory"].as_str().unwrap().to_owned());
                }
                let mut reply = sdk(request, &case);
                reply["seq"] = json!(if case == "wrong-seq" { seq + 1 } else { seq });
                let mut bytes = serde_json::to_vec(&reply).unwrap();
                bytes.push(b'\n');
                if case == "duplicate" && seq == 1 {
                    bytes.extend_from_within(..);
                }
                if let Err(error) = out.write_all(&bytes).and_then(|_| out.flush()) {
                    // The stale receipt can close the pipe before the second error is delivered.
                    if case == "duplicate" && seq == 2 && error.kind() == io::ErrorKind::BrokenPipe
                    {
                        return;
                    }
                    panic!("cannot write SDK response {seq}: {error}");
                }
            }
            record("eof");
        }
        _ => panic!("unexpected layer command {name} {args:?}"),
    }
}
