#![cfg(not(verus_keep_ghost))]

//! Check writer receipts with a private toolchain and a JSONL workspace reader.
use serde_json::{json, Value};
use std::env;
use std::fs;
use std::io::{self, BufRead, Write};
use std::num::Wrapping;
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::process::{self, Command};
use std::time::Instant;

const BUILD: &str = ".lake/build/lean-inspector/producer";
const REG: &str = "tools/lean-inspector-reg";
const PRIVATE_REG: &str = ".lean-build-report/lean-inspector-reg";
const NEXT_PRIVATE_REG: &str = ".lean-build-next/lean-inspector-reg";
const MEMO: &str = "report-program-hashes.json";
const PROGRAMS: [(&str, &str); 3] = [
    ("reportWorkspace", "ReportWorkspace"),
    ("reportInspector", "Inspector"),
    (
        "inputDiscovery",
        "LeanInformationAudit.Contract.InputDiscovery",
    ),
];

const NIL: u64 = 0x6bb;
const MIX: Wrapping<u64> = Wrapping(0xc6a4_a793_5bd1_e995);
const LEAN: u64 = 0x11;
const PLATFORM: u64 = 0x22;
const C_ARGS: u64 = 0x33;
const LINK: u64 = 0x44;
const EXE: u64 = 0x55;
const FLAGS: &str = "traceArgs: #[-DLEAN_EXPORTING]";

// Compute fixture digests without importing the preparer's trace implementation.
fn mix(parts: &[u64]) -> u64 {
    let mut hash = Wrapping(NIL);
    for &part in parts {
        let k = Wrapping(part) * MIX;
        hash = (hash ^ k ^ (k >> 47) ^ MIX) * MIX;
    }
    hash.0
}

fn digest(bytes: &[u8]) -> u64 {
    let mut hash = Wrapping(11) ^ (Wrapping(bytes.len() as u64) * MIX);
    for chunk in bytes.chunks(8) {
        let mut word = [0; 8];
        word[..chunk.len()].copy_from_slice(chunk);
        let mut k = Wrapping(u64::from_le_bytes(word));
        if chunk.len() == 8 {
            k *= MIX;
            k = (k ^ (k >> 47)) * MIX;
        }
        hash = (hash ^ k) * MIX;
    }
    hash = (hash ^ (hash >> 47)) * MIX;
    mix(&[(hash ^ (hash >> 47)).0])
}

fn hex(n: u64) -> String {
    format!("{n:016x}")
}

fn file_hash(path: &Path) -> String {
    hex(digest(&fs::read(path).unwrap()))
}

fn binary(root: &Path, name: &str) -> PathBuf {
    root.join(BUILD).join("bin").join(name)
}

fn source(root: &Path, module: &str) -> PathBuf {
    root.join("tools/lean-inspector")
        .join(module.replace('.', "/"))
        .with_extension("lean")
}

fn olean(root: &Path, module: &str) -> PathBuf {
    root.join(BUILD)
        .join("lib/lean")
        .join(module.replace('.', "/"))
        .with_extension("olean")
}

fn c_file(root: &Path, module: &str) -> PathBuf {
    root.join(BUILD)
        .join("ir")
        .join(module.replace('.', "/"))
        .with_extension("c")
}

fn write(path: &Path, data: impl AsRef<[u8]>) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, data).unwrap();
}

fn lean_row() -> Value {
    json!(["Lean 4.35.0, commit test", hex(LEAN)])
}

fn platform_row() -> Value {
    json!(["x86_64-unknown-linux-gnu", hex(PLATFORM)])
}

fn link_hash(objects: &[u64]) -> String {
    hex(mix(&[mix(&[mix(objects), NIL, LINK]), EXE, LEAN, PLATFORM]))
}

fn install(root: &Path, name: &str, module: &str) {
    let bin = binary(root, name);
    if name == "reportWorkspace" {
        fs::copy(env::current_exe().unwrap(), &bin).unwrap();
    } else {
        // These two executables are only ever inspected as opaque byte strings.
        write(&bin, format!("program {name}\n"));
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
    }
    let src = format!("prelude\n-- {module}\n");
    write(&source(root, module), &src);
    let compiled = olean(root, module);
    write(&compiled, format!("compiled {module}"));
    let c = c_file(root, module);
    let c_hash = digest(format!("C {module}").as_bytes());
    let obj_hash = digest(format!("object {module}").as_bytes());
    // Single-part legacy compiler archive with no imports or native libraries.
    let compiler = mix(&[
        mix(&[mix(&[NIL]), NIL]),
        mix(&[NIL; 4]),
        LEAN,
        digest(src.as_bytes()),
        NIL,
        2,
        digest(module.as_bytes()),
        3,
        4,
    ]);
    let descriptor = format!("{}.olean", file_hash(&compiled));
    write(
        &compiled.with_extension("trace"),
        json!({
            "schemaVersion":"2025-09-10", "depHash":hex(compiler),
            "outputs":{"m":false, "o":[descriptor], "c":format!("{c_hash:016x}.c")}
        })
        .to_string(),
    );
    // Ordinary object inputs bind captions too. The link trace omits its tree.
    let object = mix(&[mix(&[c_hash, LEAN]), LEAN, C_ARGS, PLATFORM]);
    write(
        &c.with_extension("c.o.export.trace"),
        json!({
            "schemaVersion":"2025-09-10", "log":[], "synthetic":false, "depHash":hex(object),
            "outputs":format!("{obj_hash:016x}.o"),
            "inputs":[
                [format!("{module}:c"), [[c.strip_prefix(root).unwrap(),hex(c_hash)],lean_row()]],
                lean_row(), [FLAGS,hex(C_ARGS)], platform_row()
            ]
        })
        .to_string(),
    );
    let output = file_hash(&bin);
    write(&bin.with_extension("hash"), &output);
    write(
        &bin.with_extension("trace"),
        json!({
            "schemaVersion":"2025-09-10", "log":[], "synthetic":true, "inputs":[],
            "outputs":output, "depHash":link_hash(&[obj_hash])
        })
        .to_string(),
    );
}

fn event(line: &str) {
    let mut log = fs::OpenOptions::new().append(true).open("events").unwrap();
    writeln!(log, "{line}").unwrap();
}

fn workspace(root: &Path, case: &str) -> PathBuf {
    if case == "writer private next" {
        root.join(NEXT_PRIVATE_REG)
    } else if case.starts_with("writer private") {
        root.join(PRIVATE_REG)
    } else {
        root.join(REG)
    }
}

fn selected_source(root: &Path, module: &str, case: &str) -> PathBuf {
    if case == "writer private host source" && module == "Inspector" {
        return source(root, module);
    }
    workspace(root, case)
        .with_file_name("lean-inspector")
        .join(module.replace('.', "/"))
        .with_extension("lean")
}

fn response(root: &Path, request: Value, case: &str) -> Value {
    let modern = case.starts_with("modern");
    let query = request.as_array().unwrap();
    let op = query[0].as_str().unwrap();
    let arg = || query[1].as_str().unwrap();
    match op {
        "configuration-files" => {
            assert_eq!(query.len(), 1);
            event(op);
            let dir = workspace(root, case);
            json!([
                [dir.join("lakefile.toml"), dir.join("lake-manifest.json")],
                dir.join(".lake/package-overrides.json")
            ])
        }
        "lookup" | "compiler-config" => {
            let module = arg();
            if module == "Init" && modern {
                assert_eq!(op, "lookup");
                event("lookup Init");
                return json!({"workspace":false,"target":false,"source":null,"olean":null});
            }
            assert!(PROGRAMS.iter().any(|&(_, m)| module == m));
            event(&format!("{op} {module}"));
            if op == "lookup" {
                assert_eq!(query.len(), 2);
                json!({"workspace":true, "target":true, "source":selected_source(root,module,case),
                       "olean":olean(root,module)})
            } else {
                let full = modern && module == "Inspector";
                assert_eq!(request, json!(["compiler-config", module, full]));
                json!([
                    full.then(|| hex(PLATFORM)),
                    [
                        hex(LEAN),
                        hex(NIL),
                        hex(2),
                        hex(digest(module.as_bytes())),
                        hex(3),
                        hex(4)
                    ]
                ])
            }
        }
        "header" => {
            assert_eq!(query.len(), 2);
            let (_, module) = PROGRAMS
                .into_iter()
                .find(|&(_, m)| olean(root, m) == Path::new(arg()))
                .unwrap();
            event(&format!("header {module}"));
            if modern && module == "Inspector" {
                json!([
                    true,
                    [
                        ["Init", false, false, false],
                        ["ReportWorkspace", true, false, false]
                    ]
                ])
            } else {
                json!([false, []])
            }
        }
        "hashes" => {
            assert_eq!(query.len(), 3);
            let hashes = |paths: &Value, text: bool| -> Vec<String> {
                paths
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|p| {
                        let path = Path::new(p.as_str().unwrap());
                        assert!(
                            PROGRAMS.iter().any(|&(program, module)| if text {
                                selected_source(root, module, case)
                                    .canonicalize()
                                    .is_ok_and(|p| path == p)
                            } else {
                                path == olean(root, module)
                                    || (modern
                                        && module == "Inspector"
                                        && PARTS.iter().any(|ext| {
                                            path == olean(root, module).with_extension(ext)
                                        }))
                                    || (program != "reportWorkspace"
                                        && path == binary(root, program))
                            }),
                            "unexpected hash request {p}"
                        );
                        event(&format!(
                            "hash {}",
                            path.strip_prefix(root).unwrap().display()
                        ));
                        file_hash(path)
                    })
                    .collect()
            };
            let mut binary = hashes(&query[1], false);
            let text = hashes(&query[2], true);
            if case == "short hashes" {
                binary.pop().unwrap();
            }
            json!([binary, text])
        }
        "native-config" => {
            let program = arg();
            let (_, module) = PROGRAMS
                .into_iter()
                .find(|&(name, _)| name == program)
                .unwrap();
            let extra = modern && module == "Inspector";
            let deps = if extra {
                vec!["ReportWorkspace"]
            } else {
                vec![]
            };
            assert_eq!(request, json!(["native-config", program, deps]));
            event(&format!("native-config {program}"));
            if case == "transient override" && program == "inputDiscovery" {
                // Present at workspace admission but absent again after EOF.
                // A check performed only after the child exits will miss it.
                write(&root.join(REG).join(".lake/package-overrides.json"), b"[]");
            }
            let c = c_file(root, module);
            let mut objects = json!([[
                module,
                c,
                c.with_extension("c.o.export"),
                FLAGS,
                hex(C_ARGS)
            ]]);
            if extra {
                let f = c_file(root, "ReportWorkspace");
                objects.as_array_mut().unwrap().push(json!([
                    "ReportWorkspace",
                    f,
                    f.with_extension("c.o.export"),
                    FLAGS,
                    hex(C_ARGS)
                ]));
            }
            if case == "missing root object" && program == "reportInspector" {
                objects = json!([]);
            }
            json!({"root":module, "file":binary(root,program), "objects":objects,
                   "tail":[lean_row(),platform_row()],
                   "link":["Module.moreLinkArgs: #[]",hex(LINK)],
                   "exe":["LeanExe.exeOnlyLinkArgs: #[]",hex(EXE)]})
        }
        _ => panic!("unexpected workspace query {request}"),
    }
}

fn emit(value: Value) {
    println!("{value}");
    io::stdout().flush().unwrap();
}

fn shim(lean: bool) {
    let root = PathBuf::from(env::var_os("HOST").unwrap());
    let prefix = root.join("tool chain");
    let case = env::var("CASE").unwrap();
    inputs();
    assert_eq!(env::current_dir().unwrap(), root);
    let args: Vec<_> = env::args_os().skip(1).map(PathBuf::from).collect();
    if lean {
        assert_eq!(args, [PathBuf::from("--print-prefix")]);
        event("prefix");
        if case == "prefix failure" {
            process::exit(37);
        }
        println!("{}", prefix.display());
        return;
    }
    let selected = workspace(&root, &case);
    assert_eq!(args, [selected.clone(), prefix]);
    for name in ["lakefile.toml", "lake-manifest.json"] {
        assert!(selected.join(name).is_file());
    }
    event("reader");
    emit(json!({"search_path":[root.join(BUILD).join("lib/lean")],
                "executable":binary(&root,"reportInspector"), "discovery":binary(&root,"inputDiscovery")}));
    for line in io::stdin().lock().lines() {
        let request = serde_json::from_str(&line.unwrap()).unwrap();
        let reply = response(&root, request, &case);
        if case == "early EOF" {
            process::exit(37);
        }
        emit(reply);
    }
    inputs();
    for name in ["lakefile.toml", "lake-manifest.json"] {
        assert!(selected.join(name).is_file());
    }
    event("EOF");
    match case.as_str() {
        "reader exit" | "writer reader exit" | "writer private reader exit" => process::exit(37),
        "trailing reply" => emit(json!([])),
        "transient override" => {
            fs::remove_file(root.join(REG).join(".lake/package-overrides.json")).unwrap()
        }
        "stalled tail" => {
            // Send an unsolicited byte and hold the pipe open. The recorder
            // must reject the byte and collect this reader without waiting
            // for another frame. Bound the fixture if that regresses.
            write(&root.join("reader-pid"), process::id().to_string());
            io::stdout().write_all(b"[").unwrap();
            io::stdout().flush().unwrap();
            std::thread::sleep(std::time::Duration::from_secs(5));
            event("reader watchdog expired");
        }
        "late executable" => {
            let program = binary(&root, "reportInspector");
            let next = program.with_extension("replacement");
            fs::copy(&program, &next).unwrap();
            fs::rename(next, program).unwrap();
        }
        "config changed" | "writer private changed" => {
            write(&selected.join(".lake/package-overrides.json"), b"[]")
        }
        _ => (),
    }
}

fn memo_record(path: &Path) -> String {
    let m = fs::metadata(path).unwrap();
    let ns = |sec: i64, sub: i64| sec * 1_000_000_000 + sub;
    format!(
        "[[{}, {}, {}, {}, {}], \"{}\"]",
        m.dev(),
        m.ino(),
        m.len(),
        ns(m.mtime(), m.mtime_nsec()),
        ns(m.ctime(), m.ctime_nsec()),
        file_hash(path)
    )
}

fn expected_memo(root: &Path) -> String {
    format!(
        "{{\"inputDiscovery\": {}, \"reportInspector\": {}}}\n",
        memo_record(&binary(root, "inputDiscovery")),
        memo_record(&binary(root, "reportInspector"))
    )
}

fn check_events(root: &Path, events: &[&str], rehashed: &[&str], case: &str) {
    assert!(events.starts_with(&["prefix", "reader", "configuration-files"]));
    assert_eq!(events.last(), Some(&"EOF"));
    let mut expected = Vec::new();
    for (program, module) in PROGRAMS {
        for query in ["lookup", "header", "compiler-config"] {
            expected.push(format!("{query} {module}"));
        }
        expected.push(format!("native-config {program}"));
        for file in [selected_source(root, module, case), olean(root, module)] {
            expected.push(format!(
                "hash {}",
                file.strip_prefix(root).unwrap().display()
            ));
        }
    }
    if case.starts_with("modern") {
        expected.push("lookup Init".to_owned());
        for ext in PARTS {
            expected.push(format!("hash {BUILD}/lib/lean/Inspector.{ext}"));
        }
    }
    for name in rehashed {
        expected.push(format!("hash {BUILD}/bin/{name}"));
    }
    let mut actual = events[3..events.len() - 1].to_vec();
    actual.sort_unstable();
    expected.sort_unstable();
    assert_eq!(actual, expected);
}

// None requires a diagnostic and preservation of the original memo, including
// its identity. Some lists exactly the executable hashes a success may request.
fn check(root: &Path, case: &str, rehashed: Option<&[&str]>) {
    let dir = root.join(BUILD);
    let memo = dir.join(MEMO);
    let snapshot = || {
        memo.is_file()
            .then(|| (memo_record(&memo), fs::read(&memo).unwrap()))
    };
    let before = snapshot();
    let log = root.join("events");
    write(&log, b"");
    let candidate = env::var_os("REPORT_PREPARE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
    let start = Instant::now();
    let mut cmd = Command::new(fs::canonicalize(candidate).unwrap());
    cmd.current_dir(root)
        .env_clear()
        .env("HOST", root)
        .env("PATH", root.join("empty"))
        .env("LEAN", root.join("tool chain/bin/lean"))
        .env("CASE", case);
    let double = env::current_exe().unwrap();
    cmd.args(["compile-scope-with-writer", "--targets", "A"])
        .env("TRURETURING_COMPILER_PUBLICATION", &double)
        .env("LAKE_BIN", &double)
        .env("STRATALINT_LEAN_SCOPE_SELECTOR", &double)
        .env("FULL_BUILD", "1")
        .env(SCOPE, "old")
        .env(UTILITY, "old");
    if case.starts_with("writer private") {
        cmd.env("TRURETURING_REPORT_WORKSPACE", workspace(root, case));
    }
    let result = cmd.output().unwrap();
    let elapsed = start.elapsed();
    {
        let paths = root.join("build-inputs");
        assert!(paths.is_file(), "{case}: {result:?}");
        for path in fs::read_to_string(&paths).unwrap().lines() {
            assert!(!Path::new(path).exists(), "leaked {path}");
        }
        fs::remove_file(paths).unwrap();
    }
    let log = fs::read_to_string(log).unwrap();
    let events: Vec<_> = log.lines().collect();
    let code = if rehashed.is_some() { 0 } else { 2 };
    assert_eq!(
        result.status.code(),
        Some(code),
        "{case}: {result:?}\n{log}"
    );
    assert!(result.stdout.is_empty(), "{case}: {result:?}");
    if let Some(executables) = rehashed {
        assert!(result.stderr.is_empty(), "{case}: {result:?}");
        assert_eq!(
            fs::read_to_string(&memo).unwrap(),
            expected_memo(root),
            "{case}"
        );
        check_events(root, &events, executables, case);
    } else {
        let error = String::from_utf8_lossy(&result.stderr);
        assert!(
            error.starts_with("lean-report build: ") && !error.contains("panicked"),
            "{case}: {result:?}"
        );
        assert_eq!(snapshot(), before, "{case}");
        match case {
            "writer private host source" | "writer private redirected" => {
                assert!(
                    error.contains("unexpected executable source for Inspector"),
                    "{error}"
                );
            }
            "bootstrap mismatch" | "writer stale" => assert!(events.is_empty()),
            "prefix failure" => assert_eq!(events, ["prefix"]),
            "early EOF" => assert_eq!(events, ["prefix", "reader", "configuration-files"]),
            "writer rename" => {
                check_events(root, &events, &["reportInspector", "inputDiscovery"], case)
            }
            "stalled tail" => {
                assert!(
                    !log.contains("watchdog"),
                    "recorder waited for the reader watchdog: {log}"
                );
                check_events(root, &events, &[], case);
                let pid = fs::read_to_string(root.join("reader-pid"))
                    .unwrap()
                    .parse::<i32>()
                    .unwrap();
                assert!(pid > 0);
                // Signal 0 queries the process table without sending a signal.
                assert_eq!(unsafe { libc::kill(pid, 0) }, -1);
                assert_eq!(io::Error::last_os_error().raw_os_error(), Some(libc::ESRCH));
            }
            "transient override" => {
                assert!(events.contains(&"native-config inputDiscovery"));
                assert!(
                    error.contains("changed program input")
                        && error.contains("package-overrides.json"),
                    "{error}"
                );
            }
            "late executable" => {
                check_events(root, &events, &[], case);
                assert!(
                    error.contains("changed program input") && error.contains("reportInspector"),
                    "{error}"
                );
            }
            "writer reader exit" | "reader exit" | "trailing reply" | "config changed" => {
                check_events(root, &events, &[], case)
            }
            "missing root object" | "missing C descriptor" | "relabelled object" => {
                assert!(
                    events.contains(&"native-config reportInspector"),
                    "{case}: {error}"
                );
            }
            "memo digest mismatch" | "replaced program" => {
                assert!(
                    events
                        .contains(&"hash .lake/build/lean-inspector/producer/bin/reportInspector"),
                    "{case}: {error}"
                );
            }
            _ => assert!(events.contains(&"reader"), "{case}: {error}"),
        }
    }
    for entry in fs::read_dir(dir).unwrap() {
        assert!(
            !entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with("report-program-hashes.json."),
            "{case}"
        );
    }
    let entry = "compile-scope-with-writer";
    println!("{entry} {case} exit={code} elapsed={elapsed:?}");
}

fn damaged(root: &Path, case: &str, file: &Path, bytes: &[u8]) {
    let good = fs::read(file).unwrap();
    assert_ne!(bytes, good.as_slice(), "ineffective mutation: {case}");
    write(file, bytes);
    check(root, case, None);
    write(file, good);
}

fn main() {
    let command = PathBuf::from(env::args_os().next().unwrap());
    if command.ends_with("lean") || command.ends_with("reportWorkspace") {
        return shim(command.ends_with("lean"));
    }
    if env::var_os("CASE").is_some() {
        return build_tool();
    }
    let temp = tempfile::Builder::new()
        .prefix("prepared report ")
        .tempdir()
        .unwrap();
    let root = &temp.path().canonicalize().unwrap();
    let dir = root.join(BUILD);
    fs::create_dir_all(dir.join("bin")).unwrap();
    fs::create_dir_all(root.join("tool chain/bin")).unwrap();
    fs::create_dir_all(root.join("tool chain/lib/lean")).unwrap();
    fs::copy(
        env::current_exe().unwrap(),
        root.join("tool chain/bin/lean"),
    )
    .unwrap();
    write(&root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n");
    write(&root.join(REG).join("lakefile.toml"), "name = \"test\"\n");
    write(
        &root.join(REG).join("lake-manifest.json"),
        r#"{"packages":[]}"#,
    );
    for (name, module) in PROGRAMS {
        install(root, name, module);
    }
    let declaration = "lean-report-inputs.json";
    let loader = "tools/scripts/report/lean-report-selection.py";
    for file in [loader, "A.lean"] {
        write(&root.join(file), b"");
    }
    let files = |names: &[&str]| json!({"include":names.iter().map(|p|json!({"pattern":p,"optional":false})).collect::<Vec<_>>(),"exclude":[]});
    write(&root.join(declaration),json!({
        "schema_version":1,"report_modules":files(&["A.lean"]),
        "inspector_sources":files(&[]),"config_inputs":files(&[]),
        "producer_scopes":{"lean-report":files(&[declaration,loader]),"scribe-content":files(&[])}
    }).to_string());
    let parent = fs::File::create_new(root.join("writer.lock")).unwrap();
    parent.try_lock().unwrap();
    let both = ["reportInspector", "inputDiscovery"];
    check(root, "prefix failure", None);
    check(root, "cold", Some(&both));
    check(root, "hot", Some(&[]));

    // Sidecar and metadata agree with one another, but not with the bytes.
    for (name, case) in [
        ("reportWorkspace", "bootstrap mismatch"),
        ("reportInspector", "memo digest mismatch"),
    ] {
        let bin = binary(root, name);
        let hash = file_hash(&bin);
        let trace = bin.with_extension("trace");
        let old = fs::read_to_string(&trace).unwrap();
        write(&bin.with_extension("hash"), hex(0));
        damaged(root, case, &trace, old.replace(&hash, &hex(0)).as_bytes());
        write(&bin.with_extension("hash"), hash);
    }
    let reader = binary(root, "reportWorkspace");
    let inspector = binary(root, "reportInspector");
    let discovery = binary(root, "inputDiscovery");
    let obj = c_file(root, "Inspector").with_extension("c.o.export.trace");
    let changed = fs::read_to_string(&obj)
        .unwrap()
        .replace("Inspector:c", "Other:c");
    damaged(root, "relabelled object", &obj, changed.as_bytes());
    let compiler = olean(root, "Inspector").with_extension("trace");
    let mut incomplete: Value = serde_json::from_slice(&fs::read(&compiler).unwrap()).unwrap();
    incomplete["outputs"]
        .as_object_mut()
        .unwrap()
        .remove("c")
        .unwrap();
    damaged(
        root,
        "missing C descriptor",
        &compiler,
        incomplete.to_string().as_bytes(),
    );
    // A consistent hash for an empty object list must not authorize an
    // executable whose root was dropped from the native configuration.
    let link = inspector.with_extension("trace");
    let mut empty: Value = serde_json::from_slice(&fs::read(&link).unwrap()).unwrap();
    empty["depHash"] = json!(link_hash(&[]));
    damaged(
        root,
        "missing root object",
        &link,
        empty.to_string().as_bytes(),
    );
    damaged(
        root,
        "broken executable trace",
        &inspector.with_extension("trace"),
        b"{",
    );
    damaged(
        root,
        "wrong sidecar",
        &discovery.with_extension("hash"),
        b"0000000000000000",
    );
    damaged(
        root,
        "stale compiler input",
        &source(root, "ReportWorkspace"),
        b"prelude\n",
    );
    damaged(
        root,
        "stale artifact",
        &olean(root, "Inspector"),
        b"changed",
    );
    let trace = reader.with_extension("trace");
    let mut stale: Value = serde_json::from_slice(&fs::read(&trace).unwrap()).unwrap();
    stale["depHash"] = json!(hex(0));
    damaged(root, "stale link", &trace, stale.to_string().as_bytes());
    fs::rename(&discovery, root.join("saved")).unwrap();
    check(root, "missing program", None);
    fs::rename(root.join("saved"), &discovery).unwrap();

    // Keep the original inode allocated so that an equal-size replacement
    // deterministically invalidates just one memo entry, even on coarse clocks.
    let original = fs::read(&inspector).unwrap();
    fs::rename(&inspector, root.join("old")).unwrap();
    write(&inspector, vec![b'X'; original.len()]);
    fs::set_permissions(&inspector, fs::Permissions::from_mode(0o755)).unwrap();
    check(root, "replaced program", None);
    write(&inspector, original);
    write(&dir.join(MEMO), b"{");
    check(root, "malformed memo", Some(&both));
    fs::rename(&inspector, root.join("prior")).unwrap();
    fs::copy(root.join("prior"), &inspector).unwrap();
    check(root, "one new inode", Some(&["reportInspector"]));
    for case in [
        "early EOF",
        "short hashes",
        "reader exit",
        "trailing reply",
        "config changed",
    ] {
        check(root, case, None);
    }
    fs::remove_file(root.join(REG).join(".lake/package-overrides.json")).unwrap();
    check(root, "restored", Some(&[]));
    check(root, "transient override", None);
    // Rejection can collect the child before its EOF cleanup runs.
    let overrides = root.join(REG).join(".lake/package-overrides.json");
    if overrides.exists() {
        fs::remove_file(overrides).unwrap();
    }
    check(root, "override restored", Some(&[]));
    check(root, "stalled tail", None);
    check(root, "tail restored", Some(&[]));
    check(root, "late executable", None);
    check(root, "late executable restored", Some(&["reportInspector"]));
    exercise_writer(root);
    modern_trace(root);
    parent.unlock().unwrap();
}

const UTILITY: &str = "STRATALINT_INSPECTOR_UTILITY_INPUT";
const SCOPE: &str = "STRATALINT_INSPECTOR_SCOPE_FILE";

fn selected() -> String {
    let rows = json!([{"module":"A","source_path":"A.lean","imports":[]}]);
    json!({"roots":["A"],"modules":rows,"dependencies":rows}).to_string() + "\n"
}

fn inputs() {
    let read = |key: &str| fs::read_to_string(env::var_os(key).unwrap()).unwrap();
    assert_eq!(read(UTILITY), "[]\n");
    assert_eq!(read(SCOPE), selected());
    assert_eq!(env::var("FULL_BUILD").unwrap(), "0");
    let paths = [SCOPE, UTILITY]
        .map(|key| env::var(key).unwrap())
        .join("\n");
    assert_eq!(fs::read_to_string("build-inputs").unwrap(), paths);
    let lock = fs::File::open("writer.lock").unwrap();
    assert!(matches!(lock.try_lock(), Err(fs::TryLockError::WouldBlock)));
}

fn build_tool() {
    let args: Vec<_> = env::args().skip(1).collect();
    let case = env::var("CASE").unwrap();
    if case == "writer invalid workspace" {
        event("unexpected external command");
        process::exit(37);
    }
    if args.first().is_some_and(|a| a == "-d") {
        let root = PathBuf::from(env::var_os("HOST").unwrap());
        assert_eq!(Path::new(&args[1]), workspace(&root, &case));
    }
    if args.first().is_some_and(|a| a == "-d") && args[2] == "--log-level=error" {
        assert_eq!(args.last().unwrap(), "+A");
        fs::write(
            "build-inputs",
            [SCOPE, UTILITY]
                .map(|key| env::var(key).unwrap())
                .join("\n"),
        )
        .unwrap();
        inputs();
        if env::var("CASE").unwrap() == "writer stale" {
            fs::write(env::var_os(SCOPE).unwrap(), "{}").unwrap();
        }
        return;
    }
    assert!(env::var_os(SCOPE).is_none() && env::var_os(UTILITY).is_none());
    match args[0].as_str() {
        "report-utility-workspace" => {
            assert_eq!(args, ["report-utility-workspace", "--targets", "A"]);
            println!(r#"{{"modules":["A"],"utilities":{{}},"scope_inputs":{{}}}}"#);
        }
        "-d" => fs::write(&args[6], selected()).unwrap(),
        "--preparation-targets" => println!(r#"["+A"]"#),
        _ => panic!("unexpected writer invocation {args:?}"),
    }
}

fn reject_workspace(root: &Path, workspace: &Path) {
    let memo = root.join(BUILD).join(MEMO);
    let before = (memo_record(&memo), fs::read(&memo).unwrap());
    write(&root.join("events"), b"");
    let candidate = env::var_os("REPORT_PREPARE_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
    let double = env::current_exe().unwrap();
    let result = Command::new(fs::canonicalize(candidate).unwrap())
        .current_dir(root)
        .env_clear()
        .env("HOST", root)
        .env("PATH", root.join("empty"))
        .env("LEAN", root.join("tool chain/bin/lean"))
        .env("CASE", "writer invalid workspace")
        .env("TRURETURING_REPORT_WORKSPACE", workspace)
        .env("TRURETURING_COMPILER_PUBLICATION", &double)
        .env("LAKE_BIN", &double)
        .env("STRATALINT_LEAN_SCOPE_SELECTOR", &double)
        .args(["compile-scope-with-writer", "--targets", "A"])
        .output()
        .unwrap();
    assert_eq!(result.status.code(), Some(2), "{workspace:?}: {result:?}");
    assert!(result.stdout.is_empty());
    assert!(!result.stderr.is_empty());
    assert_eq!(fs::read(root.join("events")).unwrap(), b"");
    assert_eq!((memo_record(&memo), fs::read(&memo).unwrap()), before);
}

fn private_workspace(root: &Path, reg: &str) {
    for (_, module) in PROGRAMS {
        let file = source(root, module);
        let staged = root
            .join(reg)
            .parent()
            .unwrap()
            .join(file.strip_prefix(root.join("tools")).unwrap());
        write(&staged, fs::read(file).unwrap());
    }
    for name in ["lakefile.toml", "lake-manifest.json"] {
        write(
            &root.join(reg).join(name),
            fs::read(root.join(REG).join(name)).unwrap(),
        );
    }
}

fn exercise_writer(root: &Path) {
    let memo = root.join(BUILD).join(MEMO);
    let old = root.join("original");
    fs::rename(&memo, &old).unwrap();
    check(
        root,
        "writer cold",
        Some(&["reportInspector", "inputDiscovery"]),
    );
    check(root, "writer stale", None);
    check(root, "writer reader exit", None);
    check(root, "writer recovery", Some(&[]));
    private_workspace(root, PRIVATE_REG);
    check(root, "writer private workspace", Some(&[]));
    check(root, "writer private host source", None);
    let local = selected_source(root, "Inspector", "writer private workspace");
    fs::remove_file(&local).unwrap();
    check(root, "writer private missing", None);
    let host_source = source(root, "Inspector");
    std::os::unix::fs::symlink(&host_source, &local).unwrap();
    check(root, "writer private redirected", None);
    fs::remove_file(&local).unwrap();
    fs::copy(host_source, local).unwrap();
    check(root, "writer private reader exit", None);
    check(root, "writer private changed", None);
    fs::remove_file(root.join(PRIVATE_REG).join(".lake/package-overrides.json")).unwrap();
    check(root, "writer private recovery", Some(&[]));
    fs::remove_dir_all(root.join(".lean-build-report")).unwrap();
    private_workspace(root, NEXT_PRIVATE_REG);
    check(root, "writer private next", Some(&[]));
    assert!(!fs::read_to_string(&memo).unwrap().contains(".lean-build-"));
    reject_workspace(root, Path::new(""));
    reject_workspace(root, Path::new(PRIVATE_REG));
    reject_workspace(root, &root.join(".lean-build-missing/lean-inspector-reg"));
    reject_workspace(root, &root.join(REG));
    reject_workspace(root, &root.join(".lean-build-report/wrong-name"));
    reject_workspace(
        root,
        &root.join(".lean-build-next/nested/lean-inspector-reg"),
    );
    reject_workspace(root, &root.parent().unwrap().join(NEXT_PRIVATE_REG));
    write(&root.join(".lean-build-file"), b"not a directory");
    reject_workspace(root, &root.join(".lean-build-file/lean-inspector-reg"));
    write(
        &root.join(".lean-build-leaf-file/lean-inspector-reg"),
        b"not a directory",
    );
    reject_workspace(root, &root.join(".lean-build-leaf-file/lean-inspector-reg"));
    let linked = root.join(".lean-build-linked");
    std::os::unix::fs::symlink(root.join(".lean-build-next"), &linked).unwrap();
    reject_workspace(root, &linked.join("lean-inspector-reg"));
    fs::create_dir(root.join(".lean-build-leaf-link")).unwrap();
    let linked = root.join(".lean-build-leaf-link/lean-inspector-reg");
    std::os::unix::fs::symlink(root.join(NEXT_PRIVATE_REG), &linked).unwrap();
    reject_workspace(root, &linked);
    // A directory at the destination forces a real failure of the final rename.
    let prior = root.join("before-rename");
    fs::rename(&memo, &prior).unwrap();
    write(&memo.join("sentinel"), b"preserve");
    check(root, "writer rename", None);
    assert_eq!(fs::read(memo.join("sentinel")).unwrap(), b"preserve");
    fs::rename(&memo, root.join("saved-directory")).unwrap();
    fs::rename(&prior, &memo).unwrap();
    check(root, "writer restored", Some(&[]));
}

// Change one root to an ordinary five-part module. Use a second known
// program as the workspace dependency and an untracked toolchain import.
const PARTS: [&str; 4] = ["olean.server", "olean.private", "ir.sig", "ir"];

fn modern_trace(root: &Path) {
    let module = "Inspector";
    let dep = "ReportWorkspace";
    let path = olean(root, module);
    let extra = PARTS.map(|suffix| {
        let part = path.with_extension(suffix);
        write(&part, suffix);
        format!("{}.{suffix}", file_hash(&part))
    });
    let art = mix(&[digest(&fs::read(olean(root, dep)).unwrap())]);
    let libs = mix(&[NIL; 4]);
    let src = digest(&fs::read(source(root, module)).unwrap());
    let name = digest(module.as_bytes());
    let compiler = mix(&[
        mix(&[mix(&[NIL]), mix(&[NIL, art])]),
        libs,
        PLATFORM,
        LEAN,
        src,
        NIL,
        2,
        name,
        3,
        4,
    ]);
    let trace = path.with_extension("trace");
    let old: Value = serde_json::from_slice(&fs::read(&trace).unwrap()).unwrap();
    let input = json!([
        [
            "deps",
            [
                ["extra", hex(mix(&[NIL]))],
                [
                    "imports",
                    [
                        ["ReportWorkspace transitive imports (public)", hex(NIL)],
                        ["ReportWorkspace:importArts", hex(art)]
                    ]
                ]
            ]
        ],
        ["libs", hex(libs)],
        platform_row(),
        lean_row(),
        ["Inspector.lean", hex(src)],
        ["options", hex(NIL)],
        ["mode", hex(2)],
        ["Module.name: Inspector", hex(name)],
        ["package", hex(3)],
        ["args", hex(4)]
    ]);
    let full = json!({"schemaVersion":"2025-09-10", "log":[], "synthetic":false,
        "depHash":hex(compiler),"inputs":input,
        "outputs":{"m":true,"o":[old["outputs"]["o"][0],extra[0],extra[1]],
            "rs":extra[2],"r":extra[3],"c":old["outputs"]["c"]}});
    write(&trace, full.to_string());
    let link = binary(root, "reportInspector").with_extension("trace");
    let mut document: Value = serde_json::from_slice(&fs::read(&link).unwrap()).unwrap();
    document["depHash"] = json!(link_hash(&[
        digest(b"object Inspector"),
        digest(b"object ReportWorkspace")
    ]));
    write(&link, document.to_string());
    check(root, "modern", Some(&[]));
    damaged(
        root,
        "modern private",
        &path.with_extension("olean.private"),
        b"stale",
    );
    damaged(
        root,
        "modern edge",
        &trace,
        full.to_string()
            .replace("ReportWorkspace:importArts", "Other:importArts")
            .as_bytes(),
    );
    check(root, "modern restored", Some(&[]));
}
