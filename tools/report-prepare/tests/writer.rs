#![cfg(not(verus_keep_ghost))]

//! Exercise the writer's four command boundaries with this test binary as all three tools.
use rustix::process::{getpid, kill_process, Signal};
use serde_json::{json, Value};
use std::env;
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::os::unix::fs::symlink;
use std::path::{Path, PathBuf};
use std::process::{self, Command};

const MANIFEST: &str = "lean-report-inputs.json";
const LOADER: &str = "tools/scripts/report/lean-report-selection.py";
const REG: &str = "tools/lean-inspector-reg";
const LOCK: &str = "git common/stratalint-lean-build.lock";
const TOOLS: [&str; 3] = [
    "TRURETURING_COMPILER_PUBLICATION",
    "LAKE_BIN",
    "STRATALINT_LEAN_SCOPE_SELECTOR",
];
const GIT: [(&str, &str); 5] = [
    ("GIT_CONFIG_COUNT", "2"),
    ("GIT_CONFIG_KEY_0", "example.staged"),
    ("GIT_CONFIG_VALUE_0", "original value"),
    ("GIT_CONFIG_KEY_1", "diff.autoRefreshIndex"),
    ("GIT_CONFIG_VALUE_1", "false"),
];
const STAGES: [&str; 4] = ["utility", "discovery", "selector", "build"];
const UTILITY_ARGS: [&str; 3] = ["report-utility-workspace", "--targets", "D5.A D5.C"];
const UTILITY: &str = concat!(
    r#"[{"claimGid": "D5/B.x", "claimModule": "D5.B", "claimSelector": "x", "#,
    r#""claimSourcePath": "D5/B.lean", "claimSourceSha256": "sha256:e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855", "#,
    r#""modulePath": "D5/A.lean", "resultGid": "D5/A.y", "resultModule": "D5.A", "resultSelector": "y"}]"#,
    "\n"
);
const INPUTS: &str = "[{\"inputModules\": [\"D5.A\", \"D5.B\"], \"modulePath\": \"D5/A.lean\"}]\n";

fn paths(patterns: &[&str]) -> Value {
    let include: Vec<_> = patterns
        .iter()
        .map(|p| json!({"pattern":p,"optional":false}))
        .collect();
    json!({"include":include, "exclude":[]})
}

fn fixture(root: &Path, case: &str) {
    fs::create_dir_all(root.join(REG)).unwrap();
    for path in [
        LOADER,
        "D5/A.lean",
        "D5/B.lean",
        "D5/C.lean",
        "D5/D.lean",
        "D5/Unused.lean",
        "lean-toolchain",
    ] {
        let file = root.join(path);
        fs::create_dir_all(file.parent().unwrap()).unwrap();
        fs::write(file, "").unwrap();
    }
    let files = if case == "registration" {
        paths(&[MANIFEST])
    } else {
        paths(&[MANIFEST, LOADER])
    };
    let declaration = json!({
        "schema_version":1, "report_modules":paths(&["D5/**/*.lean"]),
        "inspector_sources":paths(&[]), "config_inputs":paths(&[]),
        "producer_scopes":{"lean-report":files,"scribe-content":paths(&[])}
    });
    fs::write(root.join(MANIFEST), declaration.to_string()).unwrap();
}

// B is an independent utility input. D is imported by A but omitted by the selector.
fn scope(case: &str) -> String {
    let rows = ["A", "B", "C", "D"].map(|m| {
        json!({
            "module":format!("D5.{m}"), "source_path":format!("D5/{m}.lean"),
            "imports":if m == "A" {vec!["D5.D"]} else {vec![]}
        })
    });
    let mut result = json!({"roots":["D5.A","D5.C"],"modules":rows,"dependencies":rows});
    if case == "membership" {
        result["modules"].as_array_mut().unwrap().remove(1);
    }
    serde_json::to_string_pretty(&result).unwrap() + "\n"
}

fn contender(dir: &Path) -> File {
    File::options().append(true).open(dir.join(LOCK)).unwrap()
}

fn supplied(key: &str) -> PathBuf {
    PathBuf::from(env::var_os(key).unwrap())
}

fn append(path: PathBuf, line: &str) {
    let mut file = File::options().append(true).open(path).unwrap();
    writeln!(file, "{line}").unwrap();
}

fn shim(case: &str) {
    let dir = supplied("WRITER_DIR");
    let host = dir.join("host");
    let args: Vec<_> = env::args().collect();
    let (exe, args) = args.split_first().unwrap();
    let (stage, tool) = match args[0].as_str() {
        "report-utility-workspace" => ("utility", TOOLS[0]),
        "-d" if args[2] == "script" => ("discovery", TOOLS[1]),
        "--preparation-targets" => ("selector", TOOLS[2]),
        "-d" => ("build", TOOLS[1]),
        _ => panic!("unexpected arguments: {args:?}"),
    };
    append(dir.join("calls"), stage);
    assert_eq!(env::current_dir().unwrap(), host);
    assert_eq!(Path::new(exe), dir.join(tool));
    assert_eq!(supplied(tool), dir.join(tool));
    assert_eq!(supplied("GIT_COMMON_DIR"), dir.join("git common"));
    for (key, value) in GIT {
        assert_eq!(env::var(key).unwrap(), value);
    }
    assert_eq!(env::var("FULL_BUILD").unwrap(), "0");
    assert!(matches!(
        contender(&dir).try_lock(),
        Err(fs::TryLockError::WouldBlock)
    ));

    let reg = host.join(REG);
    let reg = reg.to_str().unwrap();
    match stage {
        "utility" => assert_eq!(args, UTILITY_ARGS),
        "discovery" => {
            assert_eq!(args.len(), 7);
            assert_eq!(
                &args[..5],
                ["-d", reg, "script", "run", "leanInspector/reportScope"]
            );
            let (request, out) = (&args[5], &args[6]);
            for file in [request, out] {
                let parent = Path::new(file).parent().unwrap().canonicalize().unwrap();
                assert!(parent.starts_with(&dir));
            }
            let data: Value = serde_json::from_slice(&fs::read(request).unwrap()).unwrap();
            assert_eq!(
                data,
                json!({
                    "roots":["D5.A","D5.C"], "modules":["D5.A","D5.B","D5.C","D5.D","D5.Unused"],
                    "utilities": serde_json::from_str::<Value>(UTILITY).unwrap(),
                    "utility_inputs": serde_json::from_str::<Value>(INPUTS).unwrap()
                })
            );
            fs::write(dir.join("paths"), format!("{request}\n{out}\n")).unwrap();
        }
        "selector" => {
            assert_eq!(args, ["--preparation-targets"]);
            let mut bytes = Vec::new();
            io::stdin().read_to_end(&mut bytes).unwrap();
            assert_eq!(bytes, scope(case).as_bytes());
        }
        "build" => {
            assert_eq!(
                args,
                [
                    "-d",
                    reg,
                    "--log-level=error",
                    "build",
                    "leanInspector/inputDiscovery",
                    "leanInspector/reportInspector",
                    "leanInspector/reportWorkspace",
                    "+D5.A",
                    "+D5.B",
                    "+D5.C"
                ]
            );
            let selected = supplied("STRATALINT_INSPECTOR_SCOPE_FILE");
            let utility = supplied("STRATALINT_INSPECTOR_UTILITY_INPUT");
            assert!(selected.is_absolute() && utility.is_absolute());
            let paths = fs::read_to_string(dir.join("paths")).unwrap();
            assert_eq!(selected, Path::new(paths.lines().nth(1).unwrap()));
            assert_eq!(fs::read(selected).unwrap(), scope(case).as_bytes());
            assert_eq!(fs::read(&utility).unwrap(), UTILITY.as_bytes());
            append(dir.join("paths"), utility.to_str().unwrap());
        }
        _ => unreachable!(),
    }

    if case == format!("large {stage}") {
        io::stderr().write_all(&vec![b'e'; 262144]).unwrap();
        io::stdout().write_all(&vec![b'o'; 262144]).unwrap();
        process::exit(37);
    }
    if case == format!("text {stage}") {
        io::stderr().write_all(b"err\xff\r").unwrap();
        io::stdout().write_all(b"out\r\ntail\r").unwrap();
        process::exit(37)
    }
    if case == stage {
        // Deliberately emit stderr first to distinguish replay from a merged pipe.
        io::stderr().write_all(b"child err\n").unwrap();
        io::stdout().write_all(b"child out\n").unwrap();
        if env::var("FAILURE").unwrap() == "143" {
            kill_process(getpid(), Signal::TERM).unwrap();
        }
        process::exit(37);
    }

    // Remove only a fixture symlink, after any initial executable preflight.
    match (stage, case) {
        ("utility", "missing lake") | ("selector", "missing build") => {
            fs::remove_file(dir.join(TOOLS[1])).unwrap()
        }
        ("discovery", "missing selector") => fs::remove_file(dir.join(TOOLS[2])).unwrap(),
        _ => (),
    }
    match stage {
        "utility" => {
            let rows: Value = serde_json::from_str(UTILITY).unwrap();
            let mut data = json!({
                "modules":["D5.A","D5.B","D5.C","D5.D"],
                "utilities":{"D5/A.lean":rows[0]},
                "scope_inputs":{"D5/A.lean":["D5.A","D5.B"]}
            });
            match case {
                "bad utilities" => data["utilities"] = json!([]),
                "bad inputs" => data["scope_inputs"] = json!([]),
                "missing member" => data["modules"] = json!(["D5.A", "D5.B"]),
                "unordered modules" => data["modules"] = json!(["D5.C", "D5.A"]),
                "repeated module" => data["modules"] = json!(["D5.A", "D5.A", "D5.C"]),
                "wrong path" => data["utilities"]["D5/A.lean"]["modulePath"] = json!("D5/B.lean"),
                "extra field" => data["unexpected"] = json!(true),
                "invalid module" => data["scope_inputs"]["D5/A.lean"] = json!(["D5..B"]),
                "bad fields" => data["utilities"]["D5/A.lean"] = json!({"modulePath":"D5/A.lean"}),
                "unordered inputs" => data["scope_inputs"]["D5/A.lean"] = json!(["D5.B", "D5.A"]),
                _ => (),
            }
            match case {
                "duplicate" => println!(
                    "{}",
                    data.to_string()
                        .replace("claimGid", "claimGid\":\"old\",\"claimGid")
                ),
                "extra line" => println!("{data}\n[]"),
                "two arrays" => print!("{UTILITY}{INPUTS}"),
                _ => println!("{data}"),
            }
        }
        "discovery" if case == "scope symlink" => {
            fs::write(dir.join("outside"), scope(case)).unwrap();
            symlink(dir.join("outside"), &args[6]).unwrap();
        }
        "discovery" if case == "scope FIFO" => {
            let fifo = std::ffi::CString::new(args[6].as_bytes()).unwrap();
            // SAFETY: the NUL-terminated path remains valid throughout mkfifo.
            assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
        }
        "discovery" if case != "missing output" => {
            let data = if case == "bad scope" {
                "{".to_owned()
            } else {
                scope(case)
            };
            fs::write(&args[6], data).unwrap();
        }
        "selector" => match case {
            "bad targets" => print!("["),
            "foreign target" => print!(r#"["+D5.A","+D5.C","+Other"]"#),
            "missing root" => print!(r#"["+D5.A"]"#),
            _ => println!(r#"["+D5.A","+D5.B","+D5.C"]"#),
        },
        "build" => println!("build complete"),
        _ => (),
    }
}

fn check(binary: &Path, case: &str, count: usize, code: i32) {
    let temp = tempfile::Builder::new()
        .prefix("scope writer ")
        .tempdir()
        .unwrap();
    let dir = temp.path().canonicalize().unwrap();
    let host = dir.join("host");
    fixture(&host, case);
    fs::create_dir(dir.join("git common")).unwrap();
    fs::create_dir(dir.join("tmp")).unwrap();
    fs::write(dir.join("calls"), "").unwrap();
    let roots = match case {
        "invalid root" => "D5..A",
        "unregistered" => "D5.Absent",
        _ => " D5.C\tD5.A\u{1f}D5.C ",
    };
    let mut cmd = Command::new(binary);
    cmd.current_dir(&host)
        .env_clear()
        .env("WRITER_CASE", case)
        .env("WRITER_DIR", &dir)
        .env("FAILURE", code.to_string())
        .env("PATH", dir.join("empty"))
        .env("TMPDIR", dir.join("tmp"))
        .env("GIT_COMMON_DIR", dir.join("git common"))
        .envs(GIT)
        .env("FULL_BUILD", "0")
        .args(["compile-scope-with-writer", "--targets", roots]);
    for tool in TOOLS {
        let path = dir.join(tool);
        if case != "missing publication" || tool != TOOLS[0] {
            symlink(env::current_exe().unwrap(), &path).unwrap();
        }
        if case == "lake unavailable" && tool == TOOLS[1] {
            fs::remove_file(&path).unwrap();
        }
        if case == "unresolved lake" && tool == TOOLS[1] {
            continue;
        }
        cmd.env(tool, path);
    }
    let parent = File::create_new(dir.join(LOCK)).unwrap();
    parent.try_lock().unwrap();
    let result = cmd.output().unwrap();
    let other = contender(&dir);
    assert!(matches!(
        other.try_lock(),
        Err(fs::TryLockError::WouldBlock)
    ));
    parent.unlock().unwrap();
    other.try_lock().unwrap();

    let calls = fs::read_to_string(dir.join("calls")).unwrap();
    assert_eq!(
        calls.lines().collect::<Vec<_>>(),
        &STAGES[..count],
        "{case}: {result:?}"
    );
    assert_eq!(result.status.code(), Some(code), "{case}: {result:?}");
    let large = vec![b'o'; 262144];
    let stdout: &[u8] = match case {
        "large build" => &large,
        "build" => b"child out\n",
        "build without receipt" => b"build complete\n",
        _ => b"",
    };
    assert_eq!(result.stdout, stdout, "{case}: {result:?}");
    let stderr = std::str::from_utf8(&result.stderr)
        .unwrap()
        .split_inclusive('\n')
        .filter(|line| !line.starts_with("LEAN_INSPECTOR_PHASE "))
        .collect::<String>();
    match case {
        "large utility" | "large discovery" => {
            assert_eq!(stderr.as_bytes(), [large, vec![b'e'; 262144]].concat())
        }
        "large selector" | "large build" => assert_eq!(stderr.as_bytes(), vec![b'e'; 262144]),
        "text utility" | "text discovery" => assert_eq!(stderr, "out\ntail\nerr\u{fffd}\n"),
        "utility" | "discovery" => assert_eq!(stderr, "child out\nchild err\n", "{case}"),
        "selector" | "build" => assert_eq!(stderr, "child err\n", "{case}"),
        _ => assert!(
            !stderr.is_empty() && !stderr.contains("panicked"),
            "{case}: {result:?}"
        ),
    }
    if count >= 2 {
        let files = fs::read_to_string(dir.join("paths")).unwrap();
        for path in files.lines() {
            assert!(!host.join(path).exists(), "{case}: leaked {path}");
        }
    }
    assert_eq!(fs::read_dir(dir.join("tmp")).unwrap().count(), 0, "{case}");
    assert!(!host
        .join(".lake/build/lean-inspector/producer/report-program-hashes.json")
        .exists());
}

fn main() {
    let exe = PathBuf::from(env::args_os().next().unwrap());
    if TOOLS.iter().any(|tool| exe.ends_with(tool)) || env::var_os("WRITER_CASE").is_some() {
        return shim(&env::var("WRITER_CASE").unwrap());
    }
    let binary = env::var_os("REPORT_PREPARE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
    let binary = fs::canonicalize(binary).unwrap();
    for (i, stage) in STAGES.iter().enumerate() {
        check(&binary, &format!("large {stage}"), i + 1, 37);
        for code in [37, 143] {
            check(&binary, stage, i + 1, code);
        }
    }
    check(&binary, "text utility", 1, 37);
    check(&binary, "text discovery", 2, 37);
    let cases: &[&[&str]] = &[
        &[
            "invalid root",
            "lake unavailable",
            "unresolved lake",
            "unregistered",
            "registration",
            "missing publication",
        ],
        &[
            "bad utilities",
            "bad inputs",
            "duplicate",
            "invalid module",
            "missing member",
            "unordered modules",
            "repeated module",
            "wrong path",
            "extra field",
            "two arrays",
            "extra line",
            "bad fields",
            "unordered inputs",
            "missing lake",
        ],
        &[
            "bad scope",
            "scope symlink",
            "scope FIFO",
            "missing output",
            "membership",
            "missing selector",
        ],
        &[
            "bad targets",
            "foreign target",
            "missing root",
            "missing build",
        ],
        &["build without receipt"],
    ];
    for (count, group) in cases.iter().enumerate() {
        for case in *group {
            check(&binary, case, count, 2);
        }
    }
    println!(
        "writer: {} subprocess cases passed",
        3 * STAGES.len() + 2 + cases.iter().map(|g| g.len()).sum::<usize>()
    );
}
