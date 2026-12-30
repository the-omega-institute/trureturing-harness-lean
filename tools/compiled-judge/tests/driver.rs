//! Run the real binary. Each external command resolves to this Rust test executable.
#![cfg(not(verus_keep_ghost))]

use std::env;
use std::fs::{self, DirBuilder};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{symlink, DirBuilderExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output, Stdio};

const CHECKOUT_FD: &str = "TRURETURING_JUDGE_CHECKOUT_FD";

const BUILD: &str = ".lake/build/lean-inspector";
const PREFIX: &str = "LeanInformationAuditRegTests.NativeCapacity";

fn child(program: &str) {
    use serde_json::json;
    use sha2::{Digest, Sha256};
    assert!(env::var_os(CHECKOUT_FD).is_none());
    let base = PathBuf::from(env::var_os("BASE").unwrap());
    let host = base.join("host with spaces");
    let scratch = base.join("capacity");
    assert!(matches!(
        fs::File::open(&host).unwrap().try_lock_shared(),
        Err(fs::TryLockError::WouldBlock)
    ));
    let args: Vec<_> = env::args().skip(1).collect();
    let fail = env::var("FAIL").unwrap_or_default();
    assert_eq!(env::var("INHERITED").unwrap(), "value with spaces");
    if program == "lake" {
        assert_eq!(env::current_dir().unwrap(), host);
        assert_eq!(args.len(), 5);
        assert_eq!(
            args[..4],
            ["-d", "tools/lean-inspector-reg", "env", "printenv"]
        );
        if args[4] == "LEAN_SYSROOT" {
            if fail == "empty-path" || fail == "sysroot-error" {
                process::exit(41);
            }
            if fail == "sysroot" {
                println!("relative");
            } else if fail == "sysroot-multiple" {
                println!("/first\n/other");
            } else {
                println!("/lean toolchain");
            }
            return;
        }
        assert_eq!(args[4], "LEAN_PATH");
        let mut input = String::new();
        std::io::stdin().read_to_string(&mut input).unwrap();
        assert_eq!(input, "inherited stdin\n");
        if fail == "signal" {
            // SAFETY: signal the mock itself.
            unsafe { libc::raise(libc::SIGTERM) };
        }
        if fail == "lake" {
            process::exit(41);
        }
        if fail == "empty-path" {
            println!();
        } else {
            println!("lib with spaces:/other");
        }
        return;
    }
    assert_eq!(env::current_dir().unwrap(), scratch);
    assert_eq!(env::var("LEAN_SYSROOT").unwrap(), "/lean toolchain");
    assert_eq!(
        env::var("LEAN_PATH").unwrap(),
        format!("{}/lib with spaces:/other", host.display())
    );
    assert!(env::var_os("STRATALINT_NATIVE_DOTNET_CLI").is_none());
    if program == "inputDiscovery" {
        assert_eq!(args.len(), 3);
        let name = &args[0];
        assert_eq!(fs::read_to_string(&args[1]).unwrap(), *name);
        if fail == "discovery" {
            process::exit(43);
        }
        let inputs = if fail == "empty" {
            json!([])
        } else {
            json!([{"type":"LeanInformationAudit.Contract.Registration","owner":name,"name":"claim"}])
        };
        fs::write(
            &args[2],
            json!({"schema":"stratalint-judge-input-projection-v1","module":name,"inputs":inputs})
                .to_string(),
        )
        .unwrap();
        return;
    }
    assert_eq!(program, "reportInspector");
    assert_eq!(env::var_os("PATH").unwrap(), base.join("writer"));
    assert_eq!(args[0], "--request-file");
    let request: Vec<String> = serde_json::from_slice(&fs::read(&args[1]).unwrap()).unwrap();
    let mut it = request.iter().map(String::as_str).peekable();
    let index = it
        .next_if_eq(&"--generated-index")
        .map(|_| it.next().unwrap());
    let precheck = it.next_if_eq(&"--check-batch-constants").is_some();
    assert_eq!(it.next(), Some("--output"));
    let output = it.next().unwrap();
    assert_eq!(it.next(), Some("--material-spool"));
    let spool = Path::new(it.next().unwrap());
    assert_eq!(it.next(), Some("--utility-input"));
    assert_eq!(fs::read_to_string(it.next().unwrap()).unwrap().trim(), "[]");
    let mut protocol = Vec::new();
    let mut rows = vec![];
    let mut names = vec![];
    for (i, triple) in it.collect::<Vec<_>>().chunks(3).enumerate() {
        let &[module, src, sha] = triple else {
            panic!("invalid module request")
        };
        names.push(module.rsplit('.').next().unwrap());
        assert_eq!(
            sha,
            format!("sha256:{:x}", Sha256::digest(fs::read(src).unwrap()))
        );
        let file = format!("{i}.statement.gz");
        let body = if fail == "material" && index.is_some() {
            "Bool"
        } else {
            "Nat"
        };
        if fail != "no-statements" {
            write!(protocol, "chunks\n{}\n{body}0\n", body.len()).unwrap();
        }
        let key = json!({"root":module, "registration_module":module,
            "theorem":"t", "catalog":"c", "object_arena":"a"});
        let mut row = json!({"module":module,"source_path":src,"source_sha256":sha,"imports":[],
            "declarations":[{"name":"d","name_key":"d","kind":"theorem","include_in_statement":true,"axioms":[],"material_file":file}],
            "information_templates":{"inventory":[key],"registered":[key],"records":[{"bridge_kind":"source-equivalence","state":"declared_validated","key":key,"registration_source_path":src}],"schema_version":1}});
        if fail == "no-statements" {
            row["declarations"] = json!([]);
        }
        if fail == "inventory" {
            row["information_templates"]["inventory"] = json!([]);
        }
        if fail == "registered" {
            row["information_templates"]["registered"][0]["theorem"] = json!("wrong");
        }
        if fail == "duplicate" {
            let evidence = &mut row["information_templates"];
            for field in ["records", "inventory", "registered"] {
                let duplicate = evidence[field][0].clone();
                evidence[field].as_array_mut().unwrap().push(duplicate);
            }
        }
        if fail == "root" || fail == "unnamed" {
            let mut bad_key = key;
            if fail == "root" {
                bad_key["root"] = json!("other");
            } else {
                bad_key["catalog"] = json!("");
            }
            let evidence = &mut row["information_templates"];
            evidence["inventory"][0] = bad_key.clone();
            evidence["registered"][0] = bad_key.clone();
            evidence["records"][0]["key"] = bad_key;
        }
        if fail == "owner" {
            row["information_templates"]["records"][0]["key"]["registration_module"] =
                json!("Other");
        }
        if fail == "path" {
            row["information_templates"]["records"][0]["registration_source_path"] =
                json!("Other.lean");
        }
        if fail == "records" {
            row["information_templates"]["records"] = json!([]);
        }
        if fail == "state" {
            row["information_templates"]["records"][0]["state"] = json!("unresolved");
        }
        if fail == "bridge" {
            row["information_templates"]["records"][0]["bridge_kind"] = json!("other");
        }
        if fail == "source" {
            row["source_sha256"] = json!(format!("sha256:{}", "a".repeat(64)));
        }
        if fail == "report" && index.is_some() {
            row["imports"] = json!(["Other"]);
        }
        rows.push(row);
    }
    let mut log = fs::OpenOptions::new()
        .append(true)
        .create(true)
        .open(base.join("calls"))
        .unwrap();
    writeln!(
        log,
        "{} {}",
        if precheck {
            "check"
        } else if index.is_some() {
            "split"
        } else {
            "full"
        },
        names.join(",")
    )
    .unwrap();
    if precheck {
        assert!(index.is_none());
        if fail == "precheck" {
            process::exit(1);
        }
        return;
    }
    let mut writer = Command::new("python3")
        .args(["-I", "tools/lean-inspector/materials.py", "stream"])
        .arg(spool)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    if fail != "truncated" {
        protocol.extend_from_slice(b"done\n");
    }
    writer.stdin.take().unwrap().write_all(&protocol).unwrap();
    let reply = writer.wait_with_output().unwrap();
    if !reply.status.success() {
        process::exit(1);
    }
    assert_eq!(
        reply.stdout,
        format!(
            "{}done\n",
            "ok\n".repeat(if fail == "no-statements" {
                0
            } else {
                rows.len()
            })
        )
        .as_bytes()
    );
    let mut prior = vec![];
    if let Some(path) = index {
        prior = serde_json::from_slice::<Vec<(String, String)>>(&fs::read(path).unwrap()).unwrap();
    }
    let conflict = (names.contains(&"ConflictRight") && names.contains(&"Left"))
        || (names == ["Left"] && prior.iter().any(|(owner, _)| owner == "ConflictRight"));
    if conflict && fail != "miss" {
        if fail == "index" {
            if let Some(path) = index {
                fs::write(path, b"[]").unwrap();
            }
        }
        if fail == "overwrite" {
            fs::write(scratch.join("Left.zip"), "damaged").unwrap();
        }
        if fail != "diagnostic" {
            eprintln!(
                "lean-inspector: incomplete_closure:dtr.generated_target:NativeCapacity.shared{}",
                if fail == "near" { "Right" } else { "" }
            );
        }
        if index.is_some() {
            fs::write(scratch.join("collision"), "").unwrap();
        }
        process::exit(if fail == "exit" { 3 } else { 1 });
    }
    if let Some(path) = index {
        if fail != "no-index" {
            prior.push((names[0].to_owned(), "id".to_owned()));
            fs::write(path, serde_json::to_vec(&prior).unwrap()).unwrap();
        }
    }
    if scratch.join("collision").exists() {
        assert!(!scratch.join("Left.zip").exists() && !scratch.join("Right.zip").exists());
        if fail == "retry" {
            return;
        }
    }
    fs::write(
        output,
        json!({"schema":"stratalint-lean-inspector-spool-v1","modules":rows}).to_string(),
    )
    .unwrap();
}

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

impl Fixture {
    fn new() -> Self {
        let base = env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("judge-{}", process::id()));
        DirBuilder::new().mode(0o700).create(&base).unwrap();
        let fixture = Self(base);
        for dir in ["caller", "bin", "writer"] {
            fs::create_dir_all(fixture.0.join(dir)).unwrap();
        }
        symlink(env::current_exe().unwrap(), fixture.0.join("bin/lake")).unwrap();
        symlink(
            env!("CARGO_BIN_EXE_trureturing-compiled-judge"),
            fixture.0.join("writer/python3"),
        )
        .unwrap();
        let host = fixture.0.join("host with spaces");
        let bin = host.join(BUILD).join("producer/bin");
        fs::create_dir_all(&bin).unwrap();
        for program in ["inputDiscovery", "reportInspector"] {
            symlink(env::current_exe().unwrap(), bin.join(program)).unwrap();
        }
        let dir = PREFIX.replace('.', "/");
        let source = host.join("tools/lean-inspector");
        let lib = host.join(BUILD).join("reg/lib/lean");
        fs::create_dir_all(source.join(&dir)).unwrap();
        fs::create_dir_all(lib.join(&dir)).unwrap();
        fs::write(source.join("Inspector.lean"), "Inspector").unwrap();
        for side in ["Source", "Left", "Right", "ConflictRight", "SharedRight"] {
            let name = format!("{PREFIX}.{side}");
            fs::write(source.join(&dir).join(format!("{side}.lean")), &name).unwrap();
            fs::write(lib.join(&dir).join(format!("{side}.olean")), name).unwrap();
        }
        fixture
    }

    fn command(&self) -> Command {
        let checkout = fs::File::open(self.0.join("host with spaces")).unwrap();
        checkout.try_lock().unwrap();
        self.with_guard(checkout)
    }

    fn with_guard(&self, guard: fs::File) -> Command {
        let mut cmd = self.bare();
        cmd.env(CHECKOUT_FD, guard.as_raw_fd().to_string());
        // SAFETY: keep the file alive through spawn and only clear CLOEXEC in the child.
        unsafe {
            cmd.pre_exec(move || {
                if libc::fcntl(guard.as_raw_fd(), libc::F_SETFD, 0) == -1 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        cmd
    }

    fn bare(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiled-judge"));
        cmd.env_clear()
            .current_dir(self.0.join("caller"))
            .env("PATH", self.0.join("bin"))
            .env("BASE", &self.0)
            .env("TRURETURING_JUDGE_SCRATCH", self.0.join("capacity"))
            .env("STRATALINT_NATIVE_DOTNET_CLI", "unused")
            .env("STRATALINT_NATIVE_WINDOW_SCRATCH", "/missing")
            .env("PWD", self.0.join("caller"))
            .env("OLDPWD", &self.0)
            .env("INHERITED", "value with spaces");
        cmd
    }

    fn run(&self, mut cmd: Command, expected: i32) {
        let mut child = cmd
            .args(["--typed-capacity-root", "../host with spaces"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(b"inherited stdin\n")
            .unwrap();
        let output = child.wait_with_output().unwrap();
        check(&output, expected);
        if expected == 0 {
            assert!(String::from_utf8_lossy(&output.stderr).contains("Retry passed"));
        }
        fs::remove_dir_all(self.0.join("capacity")).unwrap();
    }
}

fn check(output: &Output, code: i32) {
    assert_eq!(output.status.code(), Some(code), "{output:?}");
}

fn main() {
    let exe = env::args_os().next().unwrap();
    let name = Path::new(&exe).file_name().unwrap().to_str().unwrap();
    if matches!(name, "lake" | "inputDiscovery" | "reportInspector") {
        return child(name);
    }
    let f = Fixture::new();
    for bad in [
        ["-I", "other.py", "stream", "out"],
        ["-I", "tools/lean-inspector/materials.py", "compact", "out"],
    ] {
        check(
            &Command::new(f.0.join("writer/python3"))
                .args(bad)
                .current_dir(&f.0)
                .output()
                .unwrap(),
            2,
        );
        assert!(!f.0.join("out").exists());
    }
    for args in [
        &[][..],
        &["--typed-capacity-root"],
        &["--typed-capacity-root", ""],
        &["wrong"],
        &["--host-root", "../host with spaces"],
        &["--typed-capacity-root", "--help"],
        &["--typed-capacity-root", "../host with spaces", "extra"],
    ] {
        let output = f.command().args(args).output().unwrap();
        check(&output, 2);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.starts_with(b"Usage:"));
    }
    for flag in ["--help", "--version"] {
        let output = f.command().arg(flag).output().unwrap();
        check(&output, 0);
        assert!(!output.stdout.is_empty() && output.stderr.is_empty());
    }
    check(
        &f.command()
            .args(["--typed-capacity-root", "missing"])
            .output()
            .unwrap(),
        1,
    );
    let reject = |mut cmd: Command| {
        let output = cmd
            .args(["--typed-capacity-root", "../host with spaces"])
            .output()
            .unwrap();
        check(&output, 1);
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("checkout guard"));
    };
    reject(f.bare());
    let mut invalid = f.bare();
    invalid.env(CHECKOUT_FD, "2147483647");
    reject(invalid);
    let root = f.0.join("host with spaces");
    reject(f.with_guard(fs::File::open(&root).unwrap()));
    {
        let owner = fs::File::open(&root).unwrap();
        owner.try_lock().unwrap();
        reject(f.with_guard(fs::File::open(&root).unwrap()));
        let other = fs::File::open(f.0.join("caller")).unwrap();
        other.try_lock().unwrap();
        reject(f.with_guard(other));
    }
    f.run(f.command(), 0);
    let calls = fs::read_to_string(f.0.join("calls")).unwrap();
    assert_eq!(
        calls,
        concat!(
            "full Left\nfull Right\nfull ConflictRight\n",
            "full Left,Right\ncheck Left,Right\nsplit Left\nsplit Right\n",
            "full Left,SharedRight\ncheck Left,SharedRight\nsplit Left\nsplit SharedRight\n",
            "full ConflictRight,Left\ncheck ConflictRight,Left\nsplit ConflictRight\nsplit Left\n",
            "check Left,Right\nsplit Left\nsplit Right\n"
        )
    );
    for (fail, code) in [
        ("lake", 41),
        ("signal", 143),
        ("empty-path", 1),
        ("sysroot-error", 41),
        ("sysroot", 1),
        ("sysroot-multiple", 1),
        ("discovery", 43),
        ("empty", 1),
        ("owner", 1),
        ("path", 1),
        ("near", 1),
        ("retry", 1),
        ("truncated", 1),
        ("records", 1),
        ("inventory", 1),
        ("registered", 1),
        ("duplicate", 1),
        ("root", 1),
        ("unnamed", 1),
        ("no-statements", 1),
        ("state", 1),
        ("bridge", 1),
        ("source", 1),
        ("material", 1),
        ("report", 1),
        ("precheck", 1),
        ("diagnostic", 1),
        ("exit", 1),
        ("miss", 1),
        ("overwrite", 1),
        ("index", 1),
        ("no-index", 1),
    ] {
        let mut cmd = f.command();
        cmd.env("FAIL", fail);
        f.run(cmd, code);
    }
    let lake = f.0.join("bin/lake");
    fs::remove_file(&lake).unwrap();
    f.run(f.command(), 127);
    fs::write(&lake, b"not executable").unwrap();
    f.run(f.command(), 126);
    fs::remove_file(&lake).unwrap();
    symlink(env::current_exe().unwrap(), &lake).unwrap();
    let olean = root
        .join(BUILD)
        .join("reg/lib/lean")
        .join(PREFIX.replace('.', "/"))
        .join("Right.olean");
    let saved = fs::read(&olean).unwrap();
    fs::remove_file(&olean).unwrap();
    f.run(f.command(), 1);
    fs::write(&olean, saved).unwrap();
    f.run(f.command(), 0);
    println!("Typed capacity checks passed");
}
