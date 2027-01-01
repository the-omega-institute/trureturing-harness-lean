#![cfg(not(verus_keep_ghost))]

//! Exercise the publication binary with a private PATH containing only Rust mocks.
#[path = "fixtures/checkout.rs"]
mod fixture_dir;
#[path = "fixtures/inspector.rs"]
mod inspector;
#[path = "fixtures/worker.rs"]
mod worker;

use fixture_dir::Fixture;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env,
    ffi::OsStr,
    fs,
    io::{self, Read, Write},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{self, Command},
};

const REPO: &str = "the-omega-institute/trureturing";
const SOURCE: &str = "1234567890abcdef1234567890abcdef12345678";
const PLAN: &str = "compiler-plan-v2.json";
const LAYOUT: &str = "publication-layout.json";
const PLAN_ACTION: &str = "module-plan-action";
const PUBLISHER: &str = env!("CARGO_BIN_EXE_trureturing-compiler-publication");

mod checkout {
    use super::{Fixture, fs, json};

    pub(super) fn workspace(d: &Fixture) {
        for (dir, name) in [
            ("Reg", "reg"),
            ("tools/lean-inspector-interface", "leanInspectorInterface"),
            ("tools/lean-inspector-reg", "regInspector"),
        ] {
            fs::create_dir_all(d.0.join(dir)).unwrap();
            d.file(
                &format!("{dir}/lakefile.toml"),
                format!(
                    "name='{name}'\nbuildDir='{}{}.lake/build/{name}'",
                    "../",
                    if dir == "Reg" { "" } else { "../" }
                ),
            );
        }
        for folder in ["D5", "src", "Meta"] {
            fs::create_dir(d.0.join(folder)).unwrap();
        }
        d.file("lakefile.toml", "name='trureturing'");
        d.file("lean-toolchain", "leanprover/lean4:v4.35.0");
    }

    // The fixtures pin Lean and clear ELAN_TOOLCHAIN. Both ARM hosts share one ordered partition set.
    pub(super) fn environment(revision: &str) -> serde_json::Value {
        let hosts: &[&str] = match (std::env::consts::OS, std::env::consts::ARCH) {
            ("linux", "x86_64") => &["linux-x64"],
            ("macos" | "linux", "aarch64") => &["darwin-arm64", "linux-arm64"],
            _ => panic!("missing checkout environment for this platform"),
        };
        let partitions: Vec<_> = hosts
            .iter()
            .map(|host| format!("{revision}/{host}"))
            .collect();
        json!(["leanprover/lean4:v4.35.0", partitions, ""])
    }

    pub(super) fn sources(d: &Fixture) {
        workspace(d);
        let mathlib = json!({"name":"mathlib","rev":"a".repeat(40)});
        d.file(
            "lake-manifest.json",
            json!({"packages":[mathlib]}).to_string(),
        );
        d.file("D5/Root.lean", "import Leaf");
        d.file("D5/Other.lean", "");
        d.file("src/Leaf.lean", "");
    }
}

fn fixture(case: &str) -> Fixture {
    let d = Fixture::new(case);
    for name in ["git", "gh", "node", "lean", "mise", "inventory"] {
        symlink(env::current_exe().unwrap(), d.0.join(name)).unwrap();
    }
    d
}

fn command(d: &Fixture, op: &str) -> Command {
    program_command(d, op, PUBLISHER)
}

fn program_command(d: &Fixture, op: &str, program: impl AsRef<OsStr>) -> Command {
    let mut cmd = Command::new(program);
    cmd.current_dir(&d.0)
        .arg(op)
        .env_clear()
        .env("PATH", &d.0)
        .env("HOME", &d.0)
        .env("TMPDIR", &d.0)
        .env("RUNNER_TEMP", &d.0);
    cmd
}

fn key_output(out: &std::process::Output) -> Value {
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let data: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert!(data["external"].is_object(), "missing external imports");
    assert_eq!(data.as_object().unwrap().len(), 3);
    assert!(data["modules"].is_object() && data["targets"].is_object());
    assert!(
        data["external"]
            .as_object()
            .unwrap()
            .keys()
            .eq(data["targets"].as_object().unwrap().keys())
    );
    data
}

fn bound_interface_keys() {
    let d = fixture("reg-interface");
    checkout::workspace(&d);
    for dir in [".config/mise/conf.d", "bound/src", "bound/config"] {
        fs::create_dir_all(d.0.join(dir)).unwrap();
    }
    d.file(".config/mise/conf.d/reg-interface.toml", "");
    d.file("Trureturing.lean", "import Contract");
    d.file(
        "lake-manifest.json",
        json!({"packages":[{"name":"mathlib","rev":"a".repeat(40)}]}).to_string(),
    );
    d.file("tools/lean-inspector-interface/Contract.lean", "-- legacy");
    d.file("bound/src/Contract.lean", "-- selected");
    d.file("bound/config/lakefile.lean", "-- package");
    let binding = json!({"revision":"a".repeat(40),"source_dir":"bound/src","config_dir":"bound/config",
        "build":"lean-inspector/reg-interface","sources":["bound/src/Contract.lean"]});
    d.file("binding", binding.to_string());
    let reader = d.0.join("inventory");
    let run = |explicit: bool, ok: bool| {
        let visits = d.file("visits", "");
        let mut cmd = command(&d, "compiler-source-keys");
        if explicit {
            cmd.env("TRURETURING_INTERFACE_INVENTORY", &reader);
        }
        let result = cmd.output().unwrap();
        if !ok {
            assert_eq!(result.status.code(), Some(1));
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        assert_eq!(
            fs::read_to_string(visits).unwrap(),
            if explicit {
                "inventory\n"
            } else {
                "mise\ninventory\n"
            }
        );
        let data = key_output(&result);
        assert_eq!(
            data["modules"]["Contract"]["source"],
            "bound/src/Contract.lean"
        );
        assert_eq!(
            data["modules"]["Contract"]["package"],
            "leanInspectorInterface"
        );
        assert_eq!(data["modules"]["Contract"]["build"], binding["build"]);
        data
    };
    let first = run(true, true);
    assert_eq!(first["targets"]["Trureturing"]["deps"], json!(["Contract"]));
    d.file("bound/config/lakefile.lean", "-- changed");
    assert_ne!(first["targets"], run(false, true)["targets"]);
    for sources in [
        json!([]),
        json!(["bound/src/Contract.lean", "bound/src/Contract.lean"]),
        json!(["tools/lean-inspector-interface/Contract.lean"]),
        json!(["bound/src/../src/Contract.lean"]),
        json!(["bound/src/Missing.lean"]),
    ] {
        let mut bad = binding.clone();
        bad["sources"] = sources;
        d.file("binding", bad.to_string());
        run(true, false);
    }
    d.file("binding", binding.to_string());
    let error = d.file("inventory-error", "");
    run(true, false);
    fs::remove_file(error).unwrap();
    d.file("bound/config/lakefile.lean", "-- package");
    assert_eq!(run(true, true), first);
}

fn source_pin(d: &Fixture, planner: bool) -> PathBuf {
    let (profile, bin, prefix, query) = if planner {
        (
            "publication-planner",
            "trureturing-compiler-publication",
            "compiler-publication-",
            "",
        )
    } else {
        (
            "omegamath-verifier",
            "trureturing-omega-release",
            "",
            "?chrono_refresh={{ now(timestamp=true) }}",
        )
    };
    let name = format!("Meta/{profile}");
    fs::create_dir_all(d.0.join(&name)).unwrap();
    let tool = format!("tools.'http:{bin}'");
    let mut config = format!("[{tool}]\nversion='0.1.0-alpha.1'\nbin='{bin}'\n");
    for (platform, target) in [
        ("linux-arm64", "linux-aarch64"),
        ("linux-x64", "linux-x86_64"),
        ("macos-arm64", "macos-aarch64"),
    ] {
        config += &format!(
            "[{tool}.platforms.{platform}]\nurl='https://github.com/the-omega-institute/trureturing-harness-lean/releases/download/{prefix}v0.1.0-alpha.1/{bin}-{target}{query}'\nchecksum='sha256:{}'\n",
            "d".repeat(64)
        );
    }
    d.file(&format!("{name}/mise.toml"), config)
}

fn native_source() {
    let d = fixture("native-source");
    checkout::sources(&d);
    let keys =
        || key_output(&command(&d, "compiler-source-keys").output().unwrap())["targets"].take();
    let request = |kind, writes| {
        let out = publication_with(&d, "module-request", kind, PUBLISHER)
            .arg("module-plan")
            .env(
                "STRATALINT_CACHE_WRITES",
                if writes { "true" } else { "false" },
            )
            .output()
            .unwrap();
        assert_eq!(out.status.success(), writes, "{out:?}");
        if !writes {
            assert!(out.stdout.is_empty());
            return false;
        }
        let response: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert!(response.get("checkout").is_none() || response["checkout"] == true);
        response["checkout"] == true
    };
    let capable = || request("compiler", true);
    let baseline = keys();
    let repo = "the-omega-institute/omegamath";
    let configure = |rev: &str| {
        d.file("lakefile.toml", format!(
            "name='trureturing'\n[[require]]\nname='omegamath'\ngit='https://github.com/{repo}'\nrev='{rev}'"
        ));
        d.file(
            "Meta/omegamath-release.json",
            json!({
                "source":rev, "repository":repo, "toolchain":"leanprover/lean4:v4.35.0"
            })
            .to_string(),
        );
        for (path, inherited) in [
            ("lake-manifest.json", false),
            ("Reg/lake-manifest.json", true),
        ] {
            let mut packages = vec![
                json!({"name":"mathlib","rev":"a".repeat(40),"inherited":inherited}),
                json!({"name":"omegamath","type":"git","url":format!("https://github.com/{repo}.git"),
                    "rev":rev,"inputRev":rev,"subDir":null,"inherited":inherited}),
            ];
            if inherited {
                packages.push(json!({"name":"trureturing","type":"path","dir":".."}));
            }
            d.file(path, json!({"packages":packages}).to_string());
        }
    };
    d.file(
        "Reg/lakefile.toml",
        "name='reg'\nbuildDir='../.lake/build/reg'\n[[require]]\nname='trureturing'\npath='..'",
    );
    d.file("Reg/Two.lean", "import Mathlib.Data");
    let first = "b".repeat(40);
    configure(&first);
    let full = keys();
    let planner = source_pin(&d, true);
    assert_eq!(keys(), full);
    assert!(capable());
    assert!(!request("compiler", false));
    assert!(!request("report", true));
    assert!(!d.0.join("outputs").exists());
    fs::remove_file(&planner).unwrap();

    let verifier = source_pin(&d, false);
    assert!(!capable());
    let isolated = keys();
    assert_ne!(full["Leaf"], isolated["Leaf"]);
    assert_ne!(full["Reg.Two"], isolated["Reg.Two"]);
    assert_eq!(full["D5.Other"], isolated["D5.Other"]);
    assert_eq!(baseline["D5.Other"], isolated["D5.Other"]);
    fs::create_dir_all(d.0.join("src/D5Checks")).unwrap();
    let script = d.file("src/D5Checks/host_lake.py", "historical");
    assert_eq!(keys(), isolated);
    assert!(capable());
    fs::remove_file(&script).unwrap();
    source_pin(&d, true);
    assert!(capable());
    assert_eq!(keys(), isolated);
    let custom = d.file("omega-import", "");
    let consumer = keys();
    configure(&"c".repeat(40));
    assert_ne!(consumer["Leaf"], keys()["Leaf"]);
    fs::remove_file(custom).unwrap();
    assert_eq!(keys(), isolated);

    configure(&first);
    for (path, from, to) in [
        (
            "Meta/omegamath-release.json",
            "the-omega-institute",
            "other",
        ),
        ("Meta/omegamath-release.json", "4.35.0", "4.36.0"),
        (
            "Meta/omegamath-release.json",
            "\"source\":",
            "\"source\":null,\"source\":",
        ),
        ("lakefile.toml", first.as_str(), "wrong"),
        ("lakefile.toml", "git=", "path="),
        ("lakefile.toml", "git=", "subDir='other'\ngit="),
        ("Reg/lake-manifest.json", first.as_str(), "wrong"),
        (
            "Reg/lake-manifest.json",
            "\"subDir\":null",
            "\"subDir\":\"other\"",
        ),
        ("Reg/lake-manifest.json", "true", "false"),
        ("Reg/lake-manifest.json", &"a".repeat(40), "wrong"),
    ] {
        let file = d.0.join(path);
        let saved = fs::read_to_string(&file).unwrap();
        assert!(saved.contains(from));
        fs::write(&file, saved.replace(from, to)).unwrap();
        assert_ne!(keys()["Leaf"], isolated["Leaf"], "{path} {to}");
        assert!(capable());
        fs::write(file, saved).unwrap();
    }

    for (pin, is_planner) in [(&planner, true), (&verifier, false)] {
        let saved = fs::read_to_string(pin).unwrap();
        for (from, to) in [
            ("github.com", "example.com"),
            ("0.1.0-alpha.1", "latest"),
            ("macos-aarch64", "linux-x86_64"),
            ("sha256:", "sha256:g"),
            ("bin=", "other="),
            ("checksum=", "bin='other'\nchecksum="),
        ] {
            fs::write(pin, saved.replace(from, to)).unwrap();
            assert_eq!(capable(), !is_planner);
            assert_eq!(&keys(), if is_planner { &isolated } else { &full });
        }
        let other = d.file("moved.toml", &saved);
        fs::remove_file(pin).unwrap();
        symlink(&other, pin).unwrap();
        assert_eq!(capable(), !is_planner);
        assert_eq!(keys()["Leaf"] == isolated["Leaf"], is_planner);
        fs::remove_file(pin).unwrap();
        fs::write(pin, saved).unwrap();
    }
    let receipt = d.0.join("Meta/omegamath-release.json");
    fs::remove_file(&receipt).unwrap();
    assert_eq!(keys(), full);
    configure(&first);
    let archive = d.file("Meta/tools-release.json", "{}");
    assert!(!capable());
    fs::remove_file(archive).unwrap();
    symlink("absent", &script).unwrap();
    assert!(!capable());
    assert_eq!(keys(), full);
    fs::remove_file(script).unwrap();
    fs::create_dir_all(d.0.join("src/OmegaChecks")).unwrap();
    let overlay = d.file("src/OmegaChecks/strict_lake.py", "overlay");
    assert!(!capable());
    let rejected = command(&d, "compiler-source-keys").output().unwrap();
    assert_eq!(rejected.status.code(), Some(1));
    assert!(rejected.stdout.is_empty());
    assert!(String::from_utf8_lossy(&rejected.stderr).contains("require the overlay planner"));
    fs::remove_file(overlay).unwrap();
    assert!(capable());
    assert_eq!(keys(), isolated);
}

fn compiler_source_keys() {
    let d = fixture("compiler-keys");
    checkout::sources(&d);
    let archive = d.file("archive-import", "");
    let output = key_output(&command(&d, "compiler-source-keys").output().unwrap());
    assert_eq!(
        output["external"],
        json!({
            "D5.Other":["Init"], "D5.Root":["Init"], "Leaf":["Archive.A","Archive.Z","Mathlib.Data"]
        })
    );
    assert_eq!(output["targets"]["D5.Root"]["deps"], json!(["Leaf"]));
    fs::remove_file(archive).unwrap();
    let extra = command(&d, "compiler-source-keys")
        .arg("D5.Root")
        .output()
        .unwrap();
    assert_eq!(extra.status.code(), Some(1));
    assert!(extra.stdout.is_empty());
    let mathlib = json!({"name":"mathlib","rev":"a".repeat(40)});
    let run = |key: &str, value: &str, ok: bool| {
        let out = command(&d, "compiler-source-keys")
            .env(key, value)
            .output()
            .unwrap();
        if ok {
            key_output(&out)["targets"].take()
        } else {
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            Value::Null
        }
    };
    let ordinary = || run("ELAN_TOOLCHAIN", "", true);
    let original = ordinary();
    assert_eq!(original["D5.Root"]["deps"], json!(["Leaf"]));
    assert_eq!(original["Leaf"]["key"].as_str().unwrap().len(), 64);
    d.file("src/Leaf.lean", "-- changed");
    let changed = ordinary();
    for n in ["D5.Root", "Leaf"] {
        assert_ne!(original[n], changed[n]);
    }
    assert_eq!(original["D5.Other"], changed["D5.Other"]);
    d.file("src/Leaf.lean", "");
    let alternate = run("ELAN_TOOLCHAIN", "fixture", true);
    for n in ["D5.Root", "Leaf", "D5.Other"] {
        assert_ne!(original[n], alternate[n]);
    }
    run("LEAN_OPTS", "-Dfoo=true", false);
    let omega = json!({"name":"omegamath","type":"git","url":"https://github.com/the-omega-institute/omegamath.git","rev":"b".repeat(40)});
    d.file(
        "lake-manifest.json",
        json!({"packages":[omega,mathlib]}).to_string(),
    );
    fs::create_dir(d.0.join("src/D5Checks")).unwrap();
    d.file("src/D5Checks/host_lake.py", "");
    for (pin, matches) in [("b", true), ("c", false)] {
        d.file(
            "Meta/omegamath-release.json",
            json!({"repository":"the-omega-institute/omegamath","source":pin.repeat(40)})
                .to_string(),
        );
        let observed = ordinary();
        assert_eq!(observed["Leaf"] == original["Leaf"], matches);
        assert_eq!(observed["D5.Root"] == original["D5.Root"], matches);
        assert_eq!(observed["D5.Other"], original["D5.Other"]);
    }
    d.file(
        "lake-manifest.json",
        json!({"packages":[mathlib,{"name":"sample","type":"git","rev":"example"}]}).to_string(),
    );
    let resolved = ordinary();
    assert_ne!(original["Leaf"], resolved["Leaf"]);
    assert_eq!(original["D5.Other"], resolved["D5.Other"]);
    d.file(
        "lakefile.toml",
        "name='trureturing'\n[[lean_lib]]\nname='D5'\nmoreLeanArgs=['-j2']",
    );
    let configured = ordinary();
    assert_ne!(resolved["D5.Other"], configured["D5.Other"]);
    assert_eq!(resolved["Leaf"], configured["Leaf"]);
    let cycle = d.file("cycle", "");
    run("ELAN_TOOLCHAIN", "", false);
    fs::remove_file(cycle).unwrap();
    d.file(
        "lake-manifest.json",
        json!({"packages":[mathlib,mathlib]}).to_string(),
    );
    run("ELAN_TOOLCHAIN", "", false);
}

fn module_inventory() {
    let d = fixture("inventory");
    checkout::sources(&d);
    fs::create_dir(d.0.join("tools/lean-inspector")).unwrap();
    let inspector = "tools/lean-inspector/Bound.lean";
    let installed = d.file(inspector, "");
    d.file("tools/lean-inspector-reg/lakefile.toml",
        "name='regInspector'\nbuildDir='../../.lake/build/regInspector'\n[[lean_lib]]\nname='Bound'");
    d.file("Reg/Two.lean", "import Leaf");
    let mut tracked = String::from("D5/Root.lean\0D5/Other.lean\0Reg/Two.lean\0src/Leaf.lean\0");
    d.file("tracked", &tracked);
    let run = || command(&d, "compiler-source-keys").output().unwrap();
    let keys = || key_output(&run());
    let reject = |reason: &str| {
        let out = run();
        assert_eq!(out.status.code(), Some(1));
        assert!(out.stdout.is_empty());
        assert!(
            String::from_utf8_lossy(&out.stderr).contains(reason),
            "{out:?}"
        );
    };
    let initial = keys();
    assert_eq!(initial["modules"]["Bound"]["package"], "regInspector");
    assert_eq!(initial["targets"]["Reg.Two"]["deps"], json!(["Leaf"]));
    assert_eq!(initial["targets"].as_object().unwrap().len(), 4);
    assert!(initial["targets"].get("Bound").is_none());

    fs::remove_file(d.0.join("src/Leaf.lean")).unwrap();
    reject("missing or redirected source src/Leaf.lean");
    d.file("src/Leaf.lean", "");
    assert_eq!(keys(), initial);
    let duplicate = d.file("src/Bound.lean", "");
    d.file("tracked", format!("{tracked}src/Bound.lean\0"));
    reject("ambiguous module ownership: Bound");
    fs::remove_file(duplicate).unwrap();
    d.file("tracked", &tracked);
    assert_eq!(keys(), initial);
    for (flag, reason) in [
        ("parse-error", "invalid Lean header: D5.Root"),
        ("truncate", "wrong number of Lean headers"),
    ] {
        let fault = d.file(flag, "");
        reject(reason);
        fs::remove_file(fault).unwrap();
        assert_eq!(keys(), initial);
    }

    let mut archive = tar::Builder::new(flate2::write::GzEncoder::new(
        Vec::new(),
        flate2::Compression::fast(),
    ));
    archive
        .append_path_with_name(&installed, inspector)
        .unwrap();
    let bytes = archive.into_inner().unwrap().finish().unwrap();
    let sha = digest(&bytes);
    fs::create_dir_all(d.0.join("build/tools-releases")).unwrap();
    let pin = d.file("Meta/tools-release.json", json!({"sha256":sha}).to_string());
    let bundle = d.file(&format!("build/tools-releases/{sha}.tar.gz"), &bytes);
    assert_eq!(keys(), initial);
    fs::write(&installed, "import Init").unwrap();
    reject("changed Inspector input");
    fs::write(installed, "").unwrap();
    fs::write(&bundle, "damaged").unwrap();
    reject("incorrect release archive");
    fs::write(bundle, bytes).unwrap();
    assert_eq!(keys(), initial);
    fs::remove_file(pin).unwrap();

    // D5.Root and Reg.Two share Leaf. Read it once after the last root batch.
    for roots in 4..=513 {
        let path = format!("D5/Batch{roots}.lean");
        d.file(&path, "");
        tracked.push_str(&path);
        tracked.push('\0');
        if roots >= 512 {
            d.file("tracked", &tracked);
            let batches = d.file("batches", "");
            let result = keys();
            assert_eq!(result["targets"].as_object().unwrap().len(), roots + 1);
            assert_eq!(result["targets"]["Leaf"], initial["targets"]["Leaf"]);
            assert_eq!(
                fs::read_to_string(batches).unwrap(),
                if roots == 512 {
                    "512\n1\n"
                } else {
                    "512\n1\n1\n"
                }
            );
        }
    }
}

fn publication(d: &Fixture, op: &str, kind: &str) -> Command {
    publication_with(d, op, kind, PUBLISHER)
}

fn publication_with(d: &Fixture, op: &str, kind: &str, program: impl AsRef<OsStr>) -> Command {
    let workflow = if kind == "compiler" {
        "cache"
    } else {
        "report"
    };
    let mut cmd = program_command(d, op, program);
    if op == PLAN_ACTION {
        cmd.env("LEAN_MODULE_ACTIONS_CACHE", "1").env(
            "LEAN_REPORT_PLAN_CHECKOUT",
            if kind == "report" { "true" } else { "false" },
        );
    }
    cmd.env("GITHUB_REPOSITORY", REPO)
        .env("GITHUB_REF", "refs/heads/dev")
        .env("GITHUB_REF_PROTECTED", "true")
        .env("GITHUB_EVENT_NAME", "workflow_dispatch")
        .env(
            "GITHUB_WORKFLOW_REF",
            format!("{REPO}/.github/workflows/{workflow}-release-publish.yml@refs/heads/dev"),
        )
        .env("INPUT_KIND", kind)
        .env("STRATALINT_CACHE_WRITES", "true")
        .env("GITHUB_OUTPUT", d.0.join("outputs"));
    cmd
}

fn plan_checkout_source(d: &Fixture, pending: bool) -> (String, String, PathBuf) {
    checkout::workspace(d);
    let rev = "1".repeat(40);
    d.file(
        "lake-manifest.json",
        json!({"packages":[{"name":"mathlib","rev":rev,"inputRev":"v4.35.0"}]}).to_string(),
    );
    let root = d.file("Trureturing.lean", "");
    if pending {
        let empty = json!({"include":[],"exclude":[]});
        d.file("lean-report-inputs.json",json!({
                "schema_version":1,"config_inputs":empty,"inspector_sources":empty,
                "report_modules":{"include":[{"pattern":"Trureturing.lean","optional":false}],"exclude":[]},
                "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
                {"pattern":"lean-report-inputs.json","optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}}).to_string());
    }
    (format!("lean-modules-{SOURCE}"), rev, root)
}

fn check_plan_registration(d: &Fixture, op: &str, command: &impl Fn(&str) -> Command) {
    fs::create_dir_all(d.0.join("Meta/checkpoint-workspace")).unwrap();
    d.file(
        "Meta/checkpoint-workspace/mise.toml",
        "# exact source profile",
    );
    d.file("workspace-runtime", "");
    let run = |fail: bool| {
        command(op)
            .env("FAIL_REGISTER", if fail { "1" } else { "0" })
            .env(
                "TRURETURING_CACHE_RUNTIME_HOST",
                d.0.canonicalize().unwrap(),
            )
            .env(
                "TRURETURING_CACHE_RUNTIME_FILES",
                "tools/lean-inspector/Poison.lean",
            )
            .env("TRURETURING_CACHE_RUNTIME_PACKAGE", "/untrusted")
            .output()
            .unwrap()
    };
    let registered = d.0.join("registrations");
    let archive = d.file("Meta/tools-release.json", "invalid historical pin");
    assert!(!run(false).status.success());
    assert!(!registered.exists());
    fs::remove_file(archive).unwrap();
    std::os::unix::fs::symlink("absent", d.0.join("Meta/tools-release.json")).unwrap();
    assert!(!run(false).status.success());
    assert!(!registered.exists());
    fs::remove_file(d.0.join("Meta/tools-release.json")).unwrap();
    let failed = run(true);
    assert!(!failed.status.success());
    assert_eq!(fs::read_to_string(&registered).unwrap(), "registered\n");
    assert!(
        String::from_utf8_lossy(&failed.stderr).contains("cannot register the source Inspector")
    );
    let manifest = d.file("runtime-files.txt", "");
    assert!(!run(false).status.success());
    fs::write(&manifest, "tools/lean-inspector/Missing.lean\n").unwrap();
    assert!(!run(false).status.success());
    assert_eq!(fs::read_to_string(&registered).unwrap().lines().count(), 3);
    fs::create_dir_all(d.0.join("tools/lean-inspector")).unwrap();
    d.file(".gitignore", "/tools/lean-inspector/\n");
    d.file("tools/lean-inspector/Registered.lean", "");
    fs::write(manifest, "tools/lean-inspector/Registered.lean\n").unwrap();
}

fn report_registry_inputs() {
    let d = fixture("report-registry");
    plan_checkout_source(&d, true);
    let registry = "LeanInformationAudit.TemplateEnrollment";
    let registration = "LeanInformationAuditInterface.Contract.Registration";
    let mut request = json!({
        "targets":{
            "Trureturing":{"key":"compiler","deps":["Bridge"]},
            "Bridge":{"key":"bridge","deps":[registration]},
            (registration):{"key":"register","deps":[]}
        },
        "requested":["Trureturing"],"scope_roots":[]
    });
    let run = |req: &Value| {
        command(&d, "checkout-report-targets")
            .arg(d.file("request", req.to_string()))
            .output()
            .unwrap()
    };
    let missing = run(&request);
    assert_eq!(missing.status.code(), Some(1));
    assert!(missing.stdout.is_empty());
    assert!(String::from_utf8_lossy(&missing.stderr).contains(registry));
    // A transitive registration binds the enrollment key even outside the import closure.
    request["targets"][registry] = json!({"key":"enrollment","deps":[]});
    let out = run(&request);
    assert!(out.status.success(), "{out:?}");
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    let address = json!([
        "report-v1",
        "Trureturing",
        "stratalint-raw-lean-report-v4",
        null,
        [[registry, "enrollment"], ["Trureturing", "compiler"]]
    ]);
    request["targets"]["Trureturing"] = json!({
        "compiler_input":"compiler","deps":["Bridge"],"key":digest(address.to_string().as_bytes()),
        "report_inputs":[registry,"Trureturing"]
    });
    assert_eq!(
        result,
        json!({"targets":request["targets"],"reported":{"Trureturing":"Trureturing.lean"},
        "utilities":{},"scope_roots":[]})
    );
}

fn report_expectations(tag: &str, rev: &str, compiler_key: Option<&Value>) -> (Value, Value) {
    let version = format!("{tag}-report");
    let mut plan = json!({
        "schema":"lean-module-shards-v1","source":SOURCE,"version":version,
        "kind":"report","mathlib":rev,"mathlib_version":"v4.35.0","base_version":null,
        "compiler_version":tag,"source_only":true,"capacity":268435456,
        "targets":{},"shards":{},"inherited":{},"lanes":[]
    });
    let mut layout = json!({
        "version":version,"kind":"report","mathlib_version":"v4.35.0",
        "base_version":null,"capacity":268435456,"partials":{},"groups":{}
    });
    // One compiler member owns the entire report shard and the layout has the same inputs.
    let mut members = json!([]);
    if let Some(key) = compiler_key {
        let address = json!([
            "report-v1",
            "Trureturing",
            "stratalint-raw-lean-report-v4",
            null,
            [["Trureturing", key]]
        ]);
        let report_key = digest(address.to_string().as_bytes());
        plan["targets"]["Trureturing"] = json!({
            "compiler_input":key,"deps":[],"key":report_key,"report_inputs":["Trureturing"],"shard":"A"
        });
        plan["lanes"] = json!([["A"]]);
        layout["groups"]["A"] = json!(["Trureturing"]);
        members = json!([["Trureturing", report_key]]);
    }
    let inputs = json!([["lean-module-shards-v1", "report"], rev, members]);
    layout["fingerprint"] = json!(digest(inputs.to_string().as_bytes()));
    if compiler_key.is_some() {
        plan["shards"]["A"] = json!({"key":"k-report","asset":"k-report","members":["Trureturing"],
            "artifact_kind":"report","fingerprint":layout["fingerprint"]});
    }
    (plan, layout)
}

fn plan_report_checkout(program: &str, op: &str) {
    for pending in [true, false] {
        let d = fixture(if pending {
            "pending-checkout"
        } else {
            "complete-checkout"
        });
        let source = SOURCE;
        let (tag, rev, root) = plan_checkout_source(&d, pending);
        let command = |op: &str| publication_with(&d, op, "report", program);
        let keys = command("compiler-source-keys").output().unwrap();
        let mut response = key_output(&keys);
        assert_eq!(response["external"], json!({"Trureturing":[]}));
        let targets = response["targets"].take();
        let index = json!({"schema":"lean-module-shards-v1","kind":"compiler","source":source,"version":tag,"mathlib":rev,
            "targets":{"Trureturing":{"shard":"A","key":targets["Trureturing"]["key"]}},
            "shards":{"A":{"key":"k","members":["Trureturing"],"version":tag,
                "asset":"A.tar.gz","sha256":"c".repeat(64),"bytes":32}}});
        let asset = |id: u8, name: &str, data: &str| {
            json!({"id":id,"name":name,"state":"uploaded","size":data.len(),
            "digest":format!("sha256:{:x}",Sha256::digest(data.as_bytes()))})
        };
        let publish_compiler = |index: &Value| {
            let index = index.to_string();
            d.file("index", &index);
            let mut item = asset(1, "index.json", &index);
            item["label"] = json!("verified-compiler-index");
            d.file(
                "compiler",
                json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[item]})
                    .to_string(),
            );
        };
        publish_compiler(&index);
        let catalog = |assets: Value| {
            json!({"tag_name":format!("{tag}-report"),"draft":false,"prerelease":false,"assets":assets}).to_string()
        };
        d.file("current", catalog(json!([])));
        let (mut expected, layout) = report_expectations(
            &tag,
            &rev,
            pending.then_some(&targets["Trureturing"]["key"]),
        );
        let data = layout.to_string();
        let stored = asset(2, LAYOUT, &data);
        d.file("stored", catalog(json!([stored])));
        if pending {
            check_plan_registration(&d, op, &command);
        }
        let file = d.file("module-plan.json", "old");
        let outputs = d.file("outputs", "");
        let writes = d.file("writes", "");
        if op == PLAN_ACTION {
            for flag in [None, Some(""), Some("false"), Some("TRUE"), Some("1")] {
                let mut cmd = command(op);
                match flag {
                    Some(value) => cmd.env("LEAN_REPORT_PLAN_CHECKOUT", value),
                    None => cmd.env_remove("LEAN_REPORT_PLAN_CHECKOUT"),
                };
                let out = cmd.output().unwrap();
                assert_eq!(out.status.code(), Some(1), "{flag:?}: {out:?}");
                assert!(out.stdout.is_empty());
            }
        }
        for (key, value) in [
            ("INPUT_KIND", "compiler"),
            ("SHARD_MIB", "2048"),
            ("SHARD_MIB", "0"),
            ("GITHUB_REF_PROTECTED", "false"),
            ("GITHUB_REPOSITORY", "other/repo"),
            ("STRATALINT_CACHE_WRITES", "false"),
        ] {
            let out = command(op).env(key, value).output().unwrap();
            assert!(!out.status.success() && out.stdout.is_empty());
        }
        fs::write(&root, "-- changed").unwrap();
        assert!(!command(op).output().unwrap().status.success());
        fs::write(&root, "").unwrap();
        assert_eq!(fs::read_to_string(&file).unwrap(), "old");
        assert_eq!(fs::read_to_string(&writes).unwrap(), "");
        assert_eq!(fs::read_to_string(&outputs).unwrap(), "");
        if pending {
            let check = |candidate: &Value, reason: &str| {
                publish_compiler(candidate);
                let out = command(op).output().unwrap();
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                assert!(out.stdout.is_empty(), "{out:?}");
                assert_eq!(
                    out.stderr,
                    format!("report publication: {reason}\n").as_bytes()
                );
                assert_eq!(fs::read_to_string(&file).unwrap(), "old");
                assert_eq!(fs::read_to_string(&writes).unwrap(), "");
                assert_eq!(fs::read_to_string(&outputs).unwrap(), "");
            };
            let ambiguous = "ambiguous compiler shard membership";
            let mismatch = "compiler publication differs from report target Trureturing";
            let mut input = index.clone();
            for value in [Value::Null, json!("")] {
                input["targets"]["Trureturing"]["compiler_input"] = value;
                check(&input, mismatch);
            }

            let mut duplicate = index.clone();
            duplicate["shards"]["A"]["members"] = json!(["Trureturing", "Trureturing"]);
            check(&duplicate, ambiguous);

            let mut overlap = index.clone();
            overlap["shards"]["B"] = index["shards"]["A"].clone();
            check(&overlap, ambiguous);
            // Duplicate owners precede input errors. With exactly one owner,
            // both the input and the declared shard have to match.
            overlap["targets"]["Trureturing"]["compiler_input"] = json!("wrong");
            check(&overlap, ambiguous);
            overlap["shards"]["B"]["members"] = json!([]);
            check(&overlap, mismatch);
            overlap["targets"]["Trureturing"]["compiler_input"] = Value::Null;
            overlap["shards"]["B"]["members"] = json!(["Trureturing"]);
            check(&overlap, ambiguous);
            let mut overlap = index.clone();
            overlap["shards"]["B"] = json!({"key":"k2","members":[]});
            overlap["targets"]["Trureturing"]["shard"] = json!("B");
            check(&overlap, mismatch);
            overlap["shards"]["A"]["members"] = json!([]);
            check(&overlap, "missing compiler shard member");
            overlap["targets"] = json!({});
            check(&overlap, "missing compiler target");

            // Repeated compiler-only names must leave the exact plan unchanged.
            let mut extra = index.clone();
            extra["shards"]["A"]["members"] = json!(["Other", "Trureturing", "Other"]);
            extra["targets"]["Other"] = json!({"key":"other","compiler_input":null,"shard":"A"});
            extra["targets"]["Trureturing"]["compiler_input"] =
                index["targets"]["Trureturing"]["key"].clone();
            publish_compiler(&extra);
        }
        // The remote upload survives a local rename failure. A fresh process must reuse it.
        fs::remove_file(&file).unwrap();
        fs::create_dir(&file).unwrap();
        let interrupted = command(op).output().unwrap();
        assert!(!interrupted.status.success() && interrupted.stdout.is_empty());
        assert!(file.is_dir());
        assert_eq!(fs::read_to_string(&writes).unwrap(), "upload\n");
        assert_eq!(fs::read_to_string(&outputs).unwrap(), "");
        assert!(!fs::read_dir(&d.0).unwrap().any(|p| {
            p.unwrap()
                .file_name()
                .to_string_lossy()
                .ends_with(".partial")
        }));
        fs::remove_dir(&file).unwrap();
        assert_eq!(fs::read_to_string(d.0.join(LAYOUT)).unwrap(), data);
        let mut damaged = layout.clone();
        damaged["fingerprint"] = json!("0".repeat(64));
        d.file(LAYOUT, damaged.to_string());
        let corrupt = command(op).output().unwrap();
        assert!(
            String::from_utf8_lossy(&corrupt.stderr)
                .contains("Release asset readback differs from metadata"),
            "{corrupt:?}"
        );
        assert!(
            !corrupt.status.success() && corrupt.stdout.is_empty(),
            "{corrupt:?}"
        );
        if pending {
            // An intact layout can still reassign a member to the wrong compiler shard.
            let mut changed = layout.clone();
            changed["groups"] = json!({"B":["Trureturing"]});
            let bytes = changed.to_string();
            d.file(LAYOUT, &bytes);
            d.file("current", catalog(json!([asset(2, LAYOUT, &bytes)])));
            let conflict = command(op).output().unwrap();
            assert_eq!(conflict.status.code(), Some(1), "{conflict:?}");
            assert!(conflict.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&conflict.stderr)
                    .contains("saved report layout differs from compiler groups"),
                "{conflict:?}"
            );
            d.file("current", catalog(json!([stored])));
        }
        assert!(!file.exists());
        assert_eq!(fs::read_to_string(&outputs).unwrap(), "");
        assert_eq!(fs::read_to_string(&writes).unwrap(), "upload\n");
        d.file(LAYOUT, &data);
        for capacity in ["256", "128"] {
            d.file("outputs", "");
            let out = command(op).env("SHARD_MIB", capacity).output().unwrap();
            assert!(out.status.success(), "{out:?}");
            assert!(out.stdout.is_empty());
            assert_eq!(fs::read_to_string(&file).unwrap(), format!("{expected}\n"));
            assert_eq!(
                fs::read_to_string(&outputs).unwrap(),
                if pending {
                    "matrix={\"lane\": [0]}\nhas_work=true\n"
                } else {
                    "matrix={\"lane\": []}\nhas_work=false\n"
                }
            );
        }
        if pending {
            // A historical index omits compiler_input. It must reuse the same layout.
            publish_compiler(&index);
            // Only a shard matching this checkout's fingerprint can discharge its lane.
            let mut shard = asset(3, "k-report", "report bytes");
            shard["label"] = layout["fingerprint"].clone();
            let mut row = expected["shards"]["A"].clone();
            row["version"] = expected["version"].clone();
            row["bytes"] = shard["size"].clone();
            row["sha256"] = json!(digest(b"report bytes"));
            expected["inherited"]["A"] = row;
            expected["lanes"] = json!([]);
            d.file("current", catalog(json!([stored, shard])));
            d.file("outputs", "");
            let recovered = command(op).output().unwrap();
            assert!(recovered.status.success(), "{recovered:?}");
            assert_eq!(fs::read_to_string(&file).unwrap(), format!("{expected}\n"));
            assert_eq!(
                fs::read_to_string(&outputs).unwrap(),
                "matrix={\"lane\": []}\nhas_work=false\n"
            );
        }
        assert_eq!(fs::read_to_string(&writes).unwrap(), "upload\n");
    }
}

// Fixed receipt addresses for the checkout above (domain, module key, domain with Reg lock).
fn addresses() -> (&'static str, &'static str, &'static str) {
    match (env::consts::OS, env::consts::ARCH) {
        ("linux", "x86_64") => (
            "42ebfd0566d88f2cd41c3b8fbb37752a0fe222c0fd071b1a8c85f222308b9dbf",
            "8f0245a07898eabaac03f974430f512a64c875955f3cc6d2aa8949ed6e9bb5df",
            "95b131fbfc704f73e399314ea0a36528bb0f808f6bbae1c5c2ffbf7af727dfae",
        ),
        ("macos" | "linux", "aarch64") => (
            "facc8074c05e658571c1065ee1891906c6e89db8dff38cc0daa44858454a3f1c",
            "7d21a059f75697ea4544859eed3eef4059f4082b8400d61f134ce89effcc3fd1",
            "b5cdc9934b801feaec59d2b17a65baac6517bf55e9fb60e505a8bbc9feaba495",
        ),
        _ => panic!("missing checkout vector for this platform"),
    }
}

fn digest(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn history(d: &Fixture, mode: &str) -> Value {
    let (domain, key, _) = addresses();
    let volume = "5".repeat(64);
    let row = json!({"key":key,"deps":[],"sha256":"5".repeat(64),"volume":volume,
            "paths":["Trureturing.olean"],"offset":0,"bytes":1234});
    let mut expected =
        json!({"source":SOURCE,"targets":{"Trureturing":row},"volumes":{(volume.clone()):1234}});
    let mut receipt = expected.clone();
    receipt["producer"] = json!({"run":"42","attempt":"1"});
    let bytes = receipt.to_string();
    let sha = digest(bytes.as_bytes());
    d.file("receipt", &bytes);
    let tag = "lean-cache-objects-v1";
    d.file("bucket", json!({"id":44,"tag_name":tag,"draft":false,"assets":[
        {"id":41,"name":format!("checkpoint-{sha}"),"digest":format!("sha256:{sha}"),"size":bytes.len(),"state":"uploaded"},
        {"name":volume,"state":"starter","size":0}]}).to_string());
    let size = if mode == "changed" { 1233 } else { 1234 };
    let child = if mode == "missing" {
        json!([])
    } else {
        json!([{"id":42,"name":volume,"digest":format!("sha256:{volume}"),"size":size,"state":"uploaded"}])
    };
    d.file(
        "child",
        json!({"id":45,"tag_name":format!("{tag}-5"),"draft":false,"assets":child}).to_string(),
    );
    let desc = |name: &str| {
        json!({"name":format!("lean-checkpoint-v1-{domain}-{sha}"),
        "target":{"message":json!([name]).to_string(),"target":{"oid":SOURCE}}})
    };
    d.file("first", page(json!([{}, desc(&"0".repeat(64))]), true));
    let nodes = if matches!(mode, "empty" | "cursor") {
        json!([])
    } else {
        json!([desc(key), desc(key)])
    };
    d.file("second", page(nodes, mode == "cursor"));
    if matches!(mode, "empty" | "missing" | "lock" | "require" | "scoped") {
        expected["targets"] = json!({});
        expected["volumes"] = json!({});
    }
    expected
}

fn page(nodes: Value, next: bool) -> String {
    json!({"data":{"repository":{"refs":{"nodes":nodes,"pageInfo":{"endCursor":"more","hasNextPage":next}}}}}).to_string()
}

fn compiler_checkout_with_history(mode: &str) {
    let d = fixture(mode);
    let (_, _, root) = plan_checkout_source(&d, mode == "no-contract");
    let command = |op: &str| publication(&d, op, "compiler");
    let op = "plan-compiler-checkout";
    let miss = command("replay-compiler-plan").output().unwrap();
    assert_eq!(miss.status.code(), Some(3), "{miss:?}");
    assert!(miss.stdout.is_empty());
    let expected = if mode == "unavailable" {
        check_plan_registration(&d, op, &command);
        Value::Null
    } else if mode == "no-contract" {
        Value::Null
    } else {
        let empty = json!({"include":[],"exclude":[]});
        d.file("lean-report-inputs.json",json!({"schema_version":1,
            "inspector_sources":empty,"config_inputs":{"include":[{"pattern":"lean-toolchain","optional":false}],"exclude":[]},
            "report_modules":{"include":[{"pattern":"Trureturing.lean","optional":false}],"exclude":[]},
            "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
                {"pattern":"lean-report-inputs.json","optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}},
            "report_execution":{"tools":["lake","lean"],"platform":["system","machine"],
                "environment":["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"],"toolchain":"lean-toolchain"}
        }).to_string());
        fs::create_dir_all(d.0.join("tools/scripts/report")).unwrap();
        if mode != "no-loader" {
            d.file("tools/scripts/report/lean-report-selection.py", "");
        }
        fs::create_dir_all(d.0.join("tools/lean-inspector")).unwrap();
        d.file("tools/lean-inspector/lakefile.lean", "-- inspector");
        match mode {
            "lock" => {
                d.file("Reg/lake-manifest.json", r#"{"packages":[]}"#);
            }
            "require" => {
                d.file(
                    "lakefile.toml",
                    "name='trureturing'\n[[require]]\nname='local'",
                );
            }
            "scoped" | "other" => {
                let name = if mode == "scoped" {
                    "Trureturing"
                } else {
                    "Other"
                };
                d.file(
                    "lakefile.toml",
                    format!(
                        "name='trureturing'\n[[lean_lib]]\nname='{name}'\nmoreLeanArgs=['-j2']"
                    ),
                );
            }
            _ => (),
        }
        history(&d, mode)
    };
    if mode == "hit" {
        for (key, value) in [
            ("GITHUB_REF_PROTECTED", "false"),
            ("LEAN_COMPILER_WORKERS", "0"),
            ("SHARD_MIB", "2048"),
            ("INPUT_KIND", "report"),
        ] {
            let result = command(op).env(key, value).output().unwrap();
            assert!(!result.status.success() && result.stdout.is_empty());
        }
        fs::write(&root, "changed").unwrap();
        assert!(!command(op).output().unwrap().status.success());
        fs::write(root, "").unwrap();
        let interrupted = command(op).env("INTERRUPT", "catalog").output().unwrap();
        assert!(!interrupted.status.success() && interrupted.stdout.is_empty());
        assert!(!d.0.join("outputs").exists());
        assert!(!fs::read_dir(&d.0).unwrap().any(|e| {
            e.unwrap()
                .file_name()
                .to_string_lossy()
                .ends_with(".partial")
        }));
        assert!(!d.0.join("writes").exists() && !d.0.join("module-plan.json").exists());
        d.file("calls", "");
    }
    let result = command(op).output().unwrap();
    assert!(result.status.success(), "{mode}: {result:?}");
    let stderr = String::from_utf8(result.stderr).unwrap();
    let read = |name: &str| fs::read_to_string(d.0.join(name)).unwrap();
    let calls = fs::read_to_string(d.0.join("calls")).unwrap_or_default();
    let failure = match mode {
        "unavailable" => Some("missing report registration"),
        "no-contract" => Some("missing report execution contract"),
        "no-loader" => {
            Some("missing required registration tools/scripts/report/lean-report-selection.py")
        }
        "changed" => Some("changed generation volume"),
        "cursor" => Some("repeated checkpoint cursor"),
        _ => None,
    };
    if let Some(reason) = failure {
        assert!(
            stderr.contains(&format!(
                "Compiler checkpoints unavailable; continuing with Lake: {reason}"
            )),
            "{stderr}"
        );
    } else {
        assert!(!stderr.contains("checkpoints unavailable"), "{stderr}");
    }
    let sequence = match mode {
        "unavailable" | "no-contract" | "no-loader" => "",
        "empty" | "cursor" | "lock" | "require" | "scoped" => "first\nsecond\n",
        _ => "first\nsecond\nbucket\nproducer\nchild\n",
    };
    assert_eq!(calls, sequence, "{mode}");
    let data = read("module-plan.json");
    assert_eq!(data, format!("{}\n", read("compiler-plan-v2.json")));
    let plan: Value = serde_json::from_str(&data).unwrap();
    assert_eq!(plan["source"], SOURCE);
    assert_eq!(plan["compiler_dag"]["names"], json!(["Trureturing"]));
    assert_eq!(
        plan["compiler_dag"]["environment"],
        checkout::environment(&"1".repeat(40))
    );
    let layout: Value = serde_json::from_str(&read("publication-layout.json")).unwrap();
    if failure.is_some() {
        assert!(plan["legacy"].is_null() && layout["legacy"].is_null());
    } else {
        assert_eq!(plan["legacy"], expected);
        assert_eq!(layout["legacy"], expected);
    }
    let dag = &plan["compiler_dag"];
    assert!(dag.get("catalog").is_none());
    assert_eq!(dag["coherent"], true);
    assert_eq!(dag["files"], json!({}));
    assert_eq!(
        dag["modules"]["Trureturing"],
        json!(["trureturing", "Trureturing.lean", ".", [], false, [], false])
    );
    let units = dag["units"].as_object().unwrap();
    assert_eq!(units.len(), 1);
    let (key, unit) = units.iter().next().unwrap();
    assert_eq!(unit["members"], json!(["Trureturing"]));
    assert_eq!(unit["roots"], unit["members"]);
    assert_eq!(unit["deps"], json!([]));
    assert_eq!(unit["rank"], 1);
    let catalog: Value = serde_json::from_str(&read("catalog")).unwrap();
    assert_eq!(
        catalog,
        json!({"format":"compiler-checkpoints-v3","mathlib":plan["mathlib"],
        "units":{(key):{"inputs":{"Trureturing":plan["targets"]["Trureturing"]["key"]},
            "context":unit["context"],"deps":[]}}})
    );
    assert_eq!(
        read("writes"),
        "catalog\npublication-layout.json\ncompiler-plan-v2.json\n"
    );
    assert_eq!(read("outputs"), "matrix={\"lane\": []}\nhas_work=true\n");
    let registrations = fs::read(d.0.join("registrations")).ok();
    if mode == "unavailable" {
        assert!(registrations.as_ref().unwrap().len() > "registered\n".len() * 3);
    }
    let replay = command("replay-compiler-plan").output().unwrap();
    assert_eq!(registrations, fs::read(d.0.join("registrations")).ok());
    assert!(replay.status.success(), "{replay:?}");
    assert_eq!(replay.stdout, read("compiler-plan-v2.json").as_bytes());
    assert_eq!(
        fs::read_to_string(d.0.join("calls")).unwrap_or_default(),
        calls
    );
    if mode == "hit" {
        // A saved layout survives a failed plan upload and fixes the capacity on retry.
        fs::remove_file(d.0.join(PLAN)).unwrap();
        fs::remove_file(d.0.join(LAYOUT)).unwrap();
        d.file("module-plan.json", "previous");
        d.file("outputs", "");
        for (asset, writes) in [
            (LAYOUT, "catalog\n"),
            (PLAN, "catalog\npublication-layout.json\n"),
        ] {
            d.file("writes", "");
            let interrupted = command(op).env("INTERRUPT", asset).output().unwrap();
            assert_eq!(interrupted.status.code(), Some(1), "{interrupted:?}");
            assert!(interrupted.stdout.is_empty() && read("outputs").is_empty());
            assert_eq!(read("writes"), writes);
            assert!(!d.0.join(asset).exists());
            assert_eq!(read("module-plan.json"), "previous");
            assert!(!fs::read_dir(&d.0).unwrap().any(|e| {
                e.unwrap()
                    .file_name()
                    .to_string_lossy()
                    .ends_with(".partial")
            }));
        }
        let miss = command("replay-compiler-plan").output().unwrap();
        assert_eq!(miss.status.code(), Some(3), "{miss:?}");
        d.file("writes", "");
        let reject = |reason: &str| {
            let failed = command(op).output().unwrap();
            assert_eq!(failed.status.code(), Some(1));
            assert!(
                String::from_utf8_lossy(&failed.stderr).contains(reason),
                "{failed:?}"
            );
            assert!(failed.stdout.is_empty() && read("writes").is_empty());
            assert_eq!(read("module-plan.json"), "previous");
        };
        let saved = read(LAYOUT);
        let mut conflict = layout.clone();
        conflict["groups"] = json!({"A":["Trureturing", "Trureturing"]});
        d.file(LAYOUT, conflict.to_string());
        reject("incomplete or overlapping publication groups");
        assert!(read("outputs").is_empty());
        d.file(LAYOUT, &saved);

        // A mixed index is checked before checkout rejects the historical planner.
        let mut index = json!({"schema":plan["schema"],"source":SOURCE,"version":plan["version"],
            "targets":plan["targets"],"shards":plan["shards"]});
        let candidate = d.file("candidate-index.json", index.to_string());
        reject("historical compiler index requires its original planner");
        assert_eq!(
            read("outputs"),
            format!(
                "candidate_sha256={}\n",
                digest(index.to_string().as_bytes())
            )
        );
        d.file("outputs", "");
        index["targets"]["Trureturing"]["compiler_input"] = json!("changed");
        d.file("candidate-index.json", index.to_string());
        reject("historical module publication differs from current compiler inputs");
        assert!(read("outputs").is_empty());
        fs::remove_file(candidate).unwrap();

        let resumed = command(op).env("SHARD_MIB", "32").output().unwrap();
        assert!(resumed.status.success(), "{resumed:?}");
        assert_eq!(read("writes"), "catalog\ncompiler-plan-v2.json\n");
        assert_eq!(read(LAYOUT), saved);
        assert_eq!(read("module-plan.json"), data);
        assert_eq!(read("outputs"), "matrix={\"lane\": []}\nhas_work=true\n");
        let restored = command("replay-compiler-plan").output().unwrap();
        assert!(restored.status.success(), "{restored:?}");
        assert_eq!(restored.stdout, replay.stdout);
        let pending = command("compiler-pending-shards")
            .args([PLAN, "--resume"])
            .output()
            .unwrap();
        assert!(pending.status.success(), "{pending:?}");
        let result: Value = serde_json::from_slice(&pending.stdout).unwrap();
        assert_eq!(result["resume_plan"], plan);
        assert_eq!(result["pending"]["lane_units"], json!({"0":[key]}));
    }
}

fn pending_compiler_lanes(program: &Path) {
    let dir = fixture("pending-compiler");
    dir.file("Trureturing.lean", "");
    let source = SOURCE;
    let tag = format!("lean-modules-{source}");
    dir.file(
        "release",
        json!({"tag_name":tag,"draft":false,"assets":[]}).to_string(),
    );
    let run = |plan: &Value, resume: bool, success: bool| {
        let mut cmd = program_command(&dir, "compiler-pending-shards", program);
        cmd.arg(dir.file("plan", plan.to_string()));
        if resume {
            cmd.arg("--resume");
        }
        let result = cmd.output().unwrap();
        assert_eq!(result.status.success(), success, "{result:?}");
        if !success {
            assert!(result.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let mut plan = json!({"source":source,"version":tag,"schema":"lean-module-shards-v1","kind":"compiler",
        "mathlib":"mathlib","targets":{},"shards":{},"inherited":{},"lanes":[["A"],["B"],["C"]],
        "compiler_dag":{"units":{},"seeds":{"owners":{},"rows":{}}}});
    for (name, deps) in [("A", json!([])), ("B", json!(["A"])), ("C", json!(["B"]))] {
        let key = format!("mathlib-{name}.tar.gz");
        plan["targets"][name] = json!({"shard":name,"key":name});
        plan["shards"][name] =
            json!({"key":key,"asset":key,"members":[name],"fingerprint":"b".repeat(64)});
        plan["compiler_dag"]["units"][name] = json!({"deps":deps,"members":[name]});
    }
    let mut warm = plan["shards"]["B"].clone();
    warm["version"] = json!(tag);
    warm["sha256"] = json!("c".repeat(64));
    warm["bytes"] = json!(120);
    plan["inherited"]["B"] = warm.clone();
    let mut task = plan.clone();
    task["lanes"] = json!([["B"], ["A"]]);
    task["compiler_dag"]["coherent"] = json!(true);
    let batch = |input: &Value, assignment: Value, expected: bool| {
        let receipt = dir.0.join("batch-result.json");
        let prior = fs::read(&receipt).ok();
        let out = program_command(&dir, "run-compiler-shard-batch", program)
            .arg(dir.file("batch-plan", input.to_string()))
            .arg(dir.file("batch-assignment", assignment.to_string()))
            .arg(dir.file("receipts", "{}"))
            .arg(&receipt)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), expected, "{out:?}");
        if expected {
            let result = json!({"lanes":assignment});
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                result
            );
            assert_eq!(
                serde_json::from_slice::<Value>(&fs::read(&receipt).unwrap()).unwrap(),
                result
            );
            fs::remove_file(receipt).unwrap();
        } else {
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            assert_eq!(fs::read(&receipt).ok(), prior);
        }
    };
    batch(&task, json!([0]), true);
    for invalid in [
        json!([0, 1]),
        json!([]),
        json!([0, 0]),
        json!([0, 2]),
        json!([-1]),
        json!(["0"]),
    ] {
        batch(&task, invalid, false);
    }
    let mut missing = task.clone();
    missing["compiler_dag"]
        .as_object_mut()
        .unwrap()
        .remove("coherent");
    batch(&missing, json!([0]), false);
    for value in [json!(false), Value::Null, json!("true")] {
        let mut invalid = task.clone();
        invalid["compiler_dag"]["coherent"] = value;
        batch(&invalid, json!([0]), false);
    }
    batch(&plan, json!([0]), false);
    for lanes in [
        json!([["B"], ["B"]]),
        json!([["B", "B"]]),
        json!([["unknown"]]),
        json!([["C"]]),
        json!([["B", "C"]]),
    ] {
        let mut invalid = task.clone();
        invalid["lanes"] = lanes;
        batch(&invalid, json!([0]), false);
    }
    let existing = dir.file("batch-result.json", "original");
    batch(&task, json!([0]), false);
    fs::remove_file(existing).unwrap();
    batch(&task, json!([0]), true);
    let pending =
        json!({"lanes":[0,2],"units":["A","B","C"],"lane_units":{"0":["A"],"2":["A","B","C"]}});
    assert_eq!(run(&plan, false, true), pending);
    let resumed = run(&plan, true, true);
    assert_eq!(
        resumed["pending"],
        json!({"lanes":[0,2],"units":["A","C"],"lane_units":{"0":["A"],"2":["A","C"]}})
    );
    let dag = &resumed["resume_plan"]["compiler_dag"];
    assert_eq!(dag["units"]["C"]["deps"], json!(["A"]));
    assert_eq!(dag["units"]["A"]["next"], json!(["C"]));
    assert!(dag["units"].get("B").is_none());
    let owner = format!("{tag}/mathlib-B.tar.gz");
    assert_eq!(dag["seeds"]["owners"]["B"], owner);
    assert_eq!(dag["seeds"]["rows"][owner], warm);
    let historical = plan.clone();
    plan["compiler_dag"]["coherent"] = json!(true);
    let resumed = run(&plan, true, true);
    assert_eq!(resumed["resume_plan"], plan);
    let mut coherent = pending;
    coherent["receipts"] = json!({});
    assert_eq!(resumed["pending"], coherent);
    prepare_compiler_resume(&dir, program, historical, &plan);
    plan["compiler_dag"]["units"]["A"]["deps"] = json!(["C"]);
    run(&plan, true, false);
    plan["compiler_dag"]["coherent"] = json!(false);
    run(&plan, true, false);
    plan["source"] = json!("b".repeat(40));
    run(&plan, false, false);
}

fn prepare_compiler_resume(dir: &Fixture, program: &Path, mut historical: Value, coherent: &Value) {
    let runner = dir.0.join("runner");
    let resume = runner.join("compiler-resume");
    let input = runner.join("module-plan.json");
    let resumed_plan = resume.join("module-plan.json");
    let pending = resume.join("pending.json");
    let calls = dir.0.join("resume-calls");
    fs::create_dir(&runner).unwrap();
    // The runner directory is separate from the source checkout and its Rust mocks.
    dir.file("module-plan.json", historical.to_string());
    let prepare = || {
        let mut cmd = publication_with(dir, "prepare-compiler-resume", "compiler", program);
        cmd.env("RUNNER_TEMP", &runner);
        cmd
    };
    let invoke = |cmd: &mut Command| {
        fs::write(&calls, "").unwrap();
        cmd.env("TRACE_COMPILER_RESUME", "1").output().unwrap()
    };
    let reject = |cmd: &mut Command| {
        let out = invoke(cmd);
        assert_eq!(out.status.code(), Some(1), "{cmd:?}: {out:?}");
        assert!(out.stdout.is_empty(), "{cmd:?}: {out:?}");
        String::from_utf8_lossy(&out.stderr).into_owned()
    };
    for (key, value) in [
        ("GITHUB_REPOSITORY", ""),
        ("GITHUB_REF", "refs/heads/topic"),
        ("GITHUB_REF_PROTECTED", "false"),
        ("STRATALINT_CACHE_WRITES", "false"),
        ("GITHUB_EVENT_NAME", "workflow_run"),
        ("GITHUB_EVENT_NAME", "pull_request"),
        (
            "GITHUB_WORKFLOW_REF",
            concat!(
                "the-omega-institute/trureturing/",
                ".github/workflows/report-release-publish.yml@refs/heads/dev"
            ),
        ),
    ] {
        let reason = reject(prepare().env(key, value).env_remove("RUNNER_TEMP"));
        assert!(
            reason.contains("protected dev Release publisher"),
            "{reason}"
        );
        assert_eq!(fs::read_to_string(&calls).unwrap(), "");
        assert!(!resume.exists());
    }
    reject(&mut prepare()); // Missing runner input, even with a valid plan in the checkout.
    fs::write(&input, historical.to_string()).unwrap();
    for runner_temp in [None, Some(""), Some("runner")] {
        let mut cmd = prepare();
        match runner_temp {
            Some(path) => cmd.env("RUNNER_TEMP", path),
            None => cmd.env_remove("RUNNER_TEMP"),
        };
        reject(&mut cmd);
        assert_eq!(fs::read_to_string(&calls).unwrap(), "");
    }
    reject(prepare().arg(&input));
    for (field, value) in [
        ("kind", "report"),
        ("schema", "lean-module-shards-v0"),
        ("version", "unexpected-release"),
        ("source", "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"),
    ] {
        let mut invalid = historical.clone();
        invalid[field] = json!(value);
        if field == "source" {
            invalid["version"] = json!(format!("lean-modules-{value}"));
        }
        fs::write(&input, invalid.to_string()).unwrap();
        reject(&mut prepare());
    }
    fs::write(&input, "{").unwrap();
    reject(&mut prepare());
    fs::write(&input, historical.to_string()).unwrap();
    dir.file("Trureturing.lean", "changed");
    assert!(reject(&mut prepare()).contains("compiler inputs differ"));
    dir.file("Trureturing.lean", "");
    assert!(!resumed_plan.exists() && !pending.exists());

    let unicode = "é雪😀\u{7f}";
    let units = historical["compiler_dag"]["units"].as_object_mut().unwrap();
    let last = units.remove("C").unwrap();
    units.insert(unicode.into(), last);
    let prior_version = format!("lean-modules-{}", "a".repeat(40));
    historical["inherited"]["B"]["version"] = json!(prior_version);
    let fingerprint = "d".repeat(64);
    historical["shards"]["A"]["key"] = json!("v4-A.tar.gz");
    historical["shards"]["A"]["asset"] = json!(format!("compiler-shard-{fingerprint}.tar.gz"));
    historical["shards"]["A"]["fingerprint"] = json!(fingerprint);

    let query = |resume: bool| {
        let mut cmd = program_command(dir, "compiler-pending-shards", program);
        cmd.arg(&input).env("RUNNER_TEMP", &runner);
        if resume {
            cmd.arg("--resume");
        }
        let out = invoke(&mut cmd);
        assert!(out.status.success(), "{cmd:?}: {out:?}");
        let data: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(out.stdout, serde_json::to_vec(&data).unwrap());
        data
    };
    let assert_files = |expected: &Value| {
        for (path, field) in [(&resumed_plan, "resume_plan"), (&pending, "pending")] {
            // The historical coordinator used compact Python JSON with ensure_ascii enabled.
            let bytes = expected[field]
                .to_string()
                .replace('é', r"\u00e9")
                .replace('雪', r"\u96ea")
                .replace('😀', r"\ud83d\ude00")
                .replace('\u{7f}', r"\u007f");
            assert_eq!(fs::read(path).unwrap(), bytes.as_bytes(), "{path:?}");
        }
    };
    let prepare_once = |event: &str, selection_calls: &str| {
        let out = invoke(prepare().env("GITHUB_EVENT_NAME", event));
        assert!(
            out.status.success() && out.stdout.is_empty(),
            "{event}: {out:?}"
        );
        let actual = fs::read_to_string(&calls).unwrap();
        assert_eq!(actual, selection_calls, "{event} selection calls");
    };
    let producer = runner.join("compiler-producer");
    fs::create_dir(&producer).unwrap();
    fs::write(producer.join("marker"), "producer").unwrap();
    let source = format!("{}\n", serde_json::to_string_pretty(&historical).unwrap());
    fs::write(&input, &source).unwrap();
    assert_eq!(
        query(false),
        json!({"lanes":[0,2],"units":["A","B",unicode],"lane_units":{"0":["A"],"2":["A","B",unicode]}})
    );
    let legacy = query(true);
    let selection_calls = fs::read_to_string(&calls).unwrap();
    assert!(selection_calls.lines().any(|name| name == "gh"));
    assert_eq!(
        legacy["pending"],
        json!({"lanes":[0,2],"units":["A",unicode],"lane_units":{"0":["A"],"2":["A",unicode]}})
    );
    let seeds = &legacy["resume_plan"]["compiler_dag"]["seeds"];
    let inherited_owner = format!("{prior_version}/mathlib-B.tar.gz");
    assert!(seeds["owners"].get("A").is_none());
    assert_eq!(seeds["owners"]["B"], inherited_owner);
    assert_eq!(
        seeds["rows"][&inherited_owner],
        historical["inherited"]["B"]
    );

    prepare_once("schedule", &selection_calls);
    assert_files(&legacy);

    // The current Release advertises the legacy archive name for the planned shard.
    let archive = resume_shard_archive(&fingerprint);
    let archive_sha = digest(&archive);
    let asset = "mathlib-A.tar.gz";
    assert!(!source.contains(asset));
    dir.file("asset-1", &archive);
    let release_assets = dir.file(
        "worker-assets",
        json!([{"id":1,"name":asset,"state":"uploaded",
            "size":archive.len(),"digest":format!("sha256:{archive_sha}")}])
        .to_string(),
    );
    assert_eq!(
        query(false),
        json!({"lanes":[2],"units":["A","B",unicode],"lane_units":{"2":["A","B",unicode]}})
    );
    let legacy = query(true);
    let selection_calls = fs::read_to_string(&calls).unwrap();
    assert_eq!(
        legacy["pending"],
        json!({"lanes":[2],"units":[unicode],"lane_units":{"2":[unicode]}})
    );
    let dag = &legacy["resume_plan"]["compiler_dag"];
    assert!(dag["units"].get("A").is_none() && dag["units"].get("B").is_none());
    assert_eq!(dag["units"][unicode]["deps"], json!([]));
    let current = &historical["version"];
    let recovered_owner = format!("{}/{asset}", current.as_str().unwrap());
    assert_eq!(
        dag["seeds"],
        json!({"owners":{"A":recovered_owner,"B":inherited_owner},"rows":{
            (recovered_owner.clone()):{"asset":asset,"key":"mathlib-A","members":["A"],
                "fingerprint":fingerprint,"version":current,"sha256":archive_sha,"bytes":archive.len()},
            (inherited_owner):historical["inherited"]["B"]
        }})
    );
    prepare_once("schedule", &selection_calls);
    assert_files(&legacy);
    assert_eq!(fs::read_to_string(&input).unwrap(), source);
    assert_eq!(
        fs::read_to_string(producer.join("marker")).unwrap(),
        "producer"
    );
    assert!(!resume.join("compiler-producer").exists());

    // Block each write in turn. A directory collision is deterministic even for root.
    fs::remove_file(&resumed_plan).unwrap();
    fs::create_dir(&resumed_plan).unwrap();
    fs::write(&pending, "previous pending").unwrap();
    reject(&mut prepare());
    assert!(resumed_plan.is_dir());
    assert_eq!(fs::read_to_string(&pending).unwrap(), "previous pending");
    fs::remove_dir(&resumed_plan).unwrap();
    fs::remove_file(&pending).unwrap();
    fs::create_dir(&pending).unwrap();
    reject(&mut prepare());
    assert!(pending.is_dir());
    assert_eq!(
        serde_json::from_slice::<Value>(&fs::read(&resumed_plan).unwrap()).unwrap(),
        legacy["resume_plan"]
    );
    fs::remove_dir(&pending).unwrap();
    prepare_once("workflow_dispatch", &selection_calls);
    assert_files(&legacy);
    fs::remove_file(release_assets).unwrap();

    fs::write(&input, coherent.to_string()).unwrap();
    let mut plain = query(false);
    let with_receipts = query(true);
    let selection_calls = fs::read_to_string(&calls).unwrap();
    assert_eq!(
        selection_calls
            .lines()
            .filter(|name| *name == "node")
            .count(),
        1
    );
    assert!(plain.get("receipts").is_none());
    plain["receipts"] = json!({});
    assert_eq!(
        with_receipts,
        json!({"pending":plain,"resume_plan":coherent})
    );
    prepare_once("push", &selection_calls);
    assert_files(&with_receipts);

    let mut cached = coherent.clone();
    let context = "e".repeat(64);
    let unit_key = digest(
        json!([
            "lean-compiler-unit-v3",
            cached["mathlib"],
            [["A", cached["targets"]["A"]["key"]]],
            context
        ])
        .to_string()
        .as_bytes(),
    );
    let cache_id = digest(
        json!(["lean-compiler-checkpoint-v3", unit_key, []])
            .to_string()
            .as_bytes(),
    );
    let units = cached["compiler_dag"]["units"].as_object_mut().unwrap();
    let mut unit = units.remove("A").unwrap();
    unit["context"] = json!(context);
    units.insert(unit_key.clone(), unit);
    units.get_mut("B").unwrap()["deps"] = json!([unit_key]);
    let cache_sha = "f".repeat(64);
    let cache_bytes = 143;
    dir.file(
        "resume-cache-units",
        json!([{"id":cache_id,"sha256":cache_sha,"bytes":cache_bytes}]).to_string(),
    );
    fs::write(&input, cached.to_string()).unwrap();
    let mut pending_with_cache = query(false);
    assert!(pending_with_cache.get("receipts").is_none());
    let unit_asset = format!("compiler-unit-{unit_key}.tar.gz");
    pending_with_cache["receipts"] = json!({(unit_key.clone()):{
        "artifact_kind":"compiler","asset":unit_asset,"bytes":cache_bytes,"cache_id":cache_id,
        "fingerprint":unit_key,"key":unit_asset,"members":["A"],"sha256":cache_sha,
        "version":"actions-cache"
    }});
    let expected = json!({"pending":pending_with_cache,"resume_plan":cached});
    assert_eq!(query(true), expected);
    let selection_calls = fs::read_to_string(&calls).unwrap();
    prepare_once("push", &selection_calls);
    assert_files(&expected);
}

fn resume_shard_archive(fingerprint: &str) -> Vec<u8> {
    let gzip = flate2::GzBuilder::new()
        .filename(fingerprint)
        .write(Vec::new(), flate2::Compression::fast());
    let mut archive = tar::Builder::new(gzip);
    let manifest = br#"{"A":{"build":".","paths":["lib/lean/A.olean"]}}"#;
    for (path, data) in [
        ("shard-members.json", &manifest[..]),
        ("lib/lean/A.olean", &b"fixture compiler output"[..]),
    ] {
        let mut header = tar::Header::new_gnu();
        header.set_mode(0o644);
        header.set_size(data.len() as u64);
        archive.append_data(&mut header, path, data).unwrap();
    }
    archive.into_inner().unwrap().finish().unwrap()
}

fn compiler_unit_receipts() {
    let dir = fixture("unit-receipts");
    let source = SOURCE;
    let version = format!("lean-modules-{source}");
    let invoke = |plan: &Value| {
        command(&dir, "compiler-receipts")
            .arg(dir.file("plan", plan.to_string()))
            .output()
            .unwrap()
    };
    let run = |plan: &Value| {
        let result = invoke(plan);
        assert!(result.status.success(), "{result:?}");
        serde_json::from_slice::<Value>(&result.stdout).unwrap()
    };
    let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler","version":version,"source":source});
    dir.file("Trureturing.lean", "changed");
    let dirty = invoke(&plan);
    assert_eq!(dirty.status.code(), Some(1));
    assert!(dirty.stdout.is_empty());
    assert!(String::from_utf8_lossy(&dirty.stderr).contains("compiler inputs differ"));
    dir.file("Trureturing.lean", "");
    assert_eq!(run(&plan), json!({}));
    plan["compiler_dag"] = json!({"units":{},"coherent":true});
    assert_eq!(run(&plan), json!({}));
    let key = "e".repeat(64);
    let asset = format!("compiler-unit-{key}.tar.gz");
    let tag = format!("{version}-part-10000009");
    let digest = "b".repeat(64);
    plan["compiler_dag"] =
        json!({"units":{(key.clone()):{"asset":asset,"members":["C","A"],"part":10000002}}});
    dir.file(
        "receipt-units",
        json!([{"id":key,"sha256":digest,"bytes":12}]).to_string(),
    );
    let mut row = json!({"key":asset,"asset":asset,"fingerprint":key,"members":["A","C"],"artifact_kind":"compiler","version":"actions-cache","sha256":digest,"bytes":12});
    assert_eq!(run(&plan), json!({(key.clone()):row}));
    dir.file("receipt-units", "invalid");
    let invalid = invoke(&plan);
    assert_eq!(invalid.status.code(), Some(1));
    assert!(invalid.stdout.is_empty());
    dir.file("receipt-units", "[]");
    dir.file(
        "receipt-tags",
        json!([{"ref":format!("refs/tags/{tag}")}]).to_string(),
    );
    dir.file("release",json!({"tag_name":tag,"draft":false,"assets":[{"name":asset,"digest":format!("sha256:{digest}"),"state":"uploaded","size":52}]}).to_string());
    row["version"] = json!(tag);
    row["bytes"] = json!(52);
    for part in [10000009, 10000002, 10000001] {
        plan["compiler_dag"]["units"][&key]["part"] = json!(part);
        assert_eq!(
            run(&plan),
            if part == 10000001 {
                json!({})
            } else {
                json!({(key.clone()):row})
            }
        );
    }
}

fn check_action_inputs(d: &Fixture, compiler: &impl Fn() -> Command) {
    // A valid saved plan is available if any of these checks is skipped.
    let extra = compiler().arg("--unexpected").output().unwrap();
    assert!(
        matches!(extra.status.code(), Some(1 | 2)) && extra.stdout.is_empty(),
        "{extra:?}"
    );
    for (key, value) in [
        ("INPUT_KIND", None),
        ("INPUT_KIND", Some("")),
        ("INPUT_KIND", Some("other")),
        ("GITHUB_EVENT_NAME", Some("pull_request")),
        ("GITHUB_REF", Some("refs/heads/topic")),
        ("STRATALINT_CACHE_WRITES", Some("false")),
        ("LEAN_COMPILER_WORKERS", Some("0")),
        ("LEAN_COMPILER_WORKERS", Some("9007199254740992")),
    ] {
        let mut cmd = compiler();
        if let Some(value) = value {
            cmd.env(key, value);
        } else {
            cmd.env_remove(key);
        }
        let out = cmd.output().unwrap();
        assert_eq!(out.status.code(), Some(1), "{key}={value:?}: {out:?}");
        assert!(out.stdout.is_empty());
    }
    assert!(!d.0.join("calls").exists());
    assert!(fs::read(d.0.join("outputs")).unwrap().is_empty());
}

fn replay_saved_compiler_plan(program: &str, op: &str) {
    let source = SOURCE;
    let tag = format!("lean-modules-{source}");
    let action = op == PLAN_ACTION;
    let mut cases = vec![
        ("work", 0),
        ("empty", 0),
        ("absent", 3),
        ("no-asset", 3),
        ("starter", 3),
        ("unprotected", 1),
        ("wrong-kind", 1),
        ("wrong-tag", 1),
        ("wrong-source", 1),
        ("wrong-schema", 1),
        ("bad-lanes", 1),
        ("bad-shards", 1),
        ("occupied", 1),
        ("corrupt", 1),
        ("failed", 1),
        ("bad-release", 1),
        ("bad-capacity", 1),
        ("dirty", 1),
        ("moved", 1),
        ("during-download", 1),
    ];
    if action {
        cases.extend([
            ("denied", 1),
            ("asset-error", 1),
            ("truncated", 1),
            ("short-json", 1),
            ("duplicate", 1),
            ("no-newline", 0),
        ]);
    }
    for (case, code) in cases {
        let dir = fixture(&format!("replay-{case}"));
        let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler",
            "source":source,"version":tag,"shards":{"a":{}},"lanes":[["a"]]});
        match case {
            "empty" => plan["lanes"] = json!([]),
            "wrong-kind" => plan["kind"] = json!("report"),
            "wrong-source" => plan["source"] = json!("b".repeat(40)),
            "wrong-tag" => plan["version"] = json!("other"),
            "wrong-schema" => plan["schema"] = json!("old"),
            "bad-lanes" => plan["lanes"] = json!(null),
            "bad-shards" => plan["shards"] = json!([]),
            _ => {}
        }
        // Preserve whitespace and field order even when replacing a longer local file.
        let bytes = match case {
            "work" if action => {
                plan["shards"]["b"] = json!({});
                plan["lanes"] = json!([["a", "b"]]);
                format!("  {plan:#} \t\r\n\n\r")
            }
            "no-newline" => format!("\t{plan} "),
            "short-json" => format!("{plan}").trim_end_matches('}').to_owned(),
            _ => format!("{plan}\n"),
        };
        dir.file("saved", &bytes);
        let mut asset = json!({"name":PLAN,"id":17,"state":"uploaded",
            "size":bytes.len(),"digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))});
        if matches!(case, "occupied" | "starter") {
            asset["state"] = json!("starter");
        }
        if case == "starter" {
            asset["size"] = json!(0);
        }
        let assets = match case {
            "no-asset" => vec![],
            "duplicate" => vec![asset.clone(), asset],
            _ => vec![asset],
        };
        dir.file(
            "release",
            json!({"tag_name":tag,"draft":false,"prerelease":false,
            "assets":assets})
            .to_string(),
        );
        dir.file(
            "reference",
            json!({"ref":format!("refs/tags/{tag}"),
            "object":{"type":"commit","sha":if case=="bad-release" {"other"} else {source}}})
            .to_string(),
        );
        dir.file("replay-case", case);
        let output = dir.file("outputs", "");
        let runner = dir.0.join("runner temp");
        let local = runner.join("module-plan.json");
        let run = || {
            let mut cmd = publication_with(&dir, op, "compiler", program);
            if action {
                cmd.env("RUNNER_TEMP", &runner);
            }
            cmd
        };
        let prior = "previous".repeat(128);
        if action {
            fs::create_dir(&runner).unwrap();
            fs::write(&local, &prior).unwrap();
            if case == "work" {
                check_action_inputs(&dir, &run);
                assert_eq!(fs::read_to_string(&local).unwrap(), prior);
            }
            // Replay takes precedence on current, mixed and absent checkout layouts.
            if matches!(case, "work" | "duplicate" | "bad-release") {
                source_pin(&dir, true);
            } else if code == 1 || matches!(case, "empty" | "no-newline") {
                fs::create_dir_all(dir.0.join("src/D5Checks")).unwrap();
                dir.file("src/D5Checks/host_lake.py", "");
            }
            if case == "empty" {
                fs::create_dir_all(dir.0.join("src/OmegaChecks")).unwrap();
                dir.file("src/OmegaChecks/strict_lake.py", "");
            }
        }
        let result = run()
            .env(
                "GITHUB_REF_PROTECTED",
                if case == "unprotected" {
                    "false"
                } else {
                    "true"
                },
            )
            .env(
                "SHARD_MIB",
                if case == "bad-capacity" {
                    "2048"
                } else {
                    "256"
                },
            )
            .output()
            .unwrap();
        assert_eq!(
            result.status.code(),
            Some(if action && code == 3 { 1 } else { code }),
            "{op} {case}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        let requests = match case {
            "unprotected" | "bad-capacity" | "dirty" | "moved" => 0,
            "absent" | "failed" | "denied" => 1,
            "bad-release" | "no-asset" | "starter" | "occupied" | "duplicate" => 2,
            _ => 3,
        };
        let calls = dir.0.join("calls");
        if requests == 0 {
            assert!(!calls.exists(), "{case}");
        } else {
            let expected = [
                format!("releases/tags/{tag}"),
                format!("git/ref/tags/{tag}"),
                "releases/assets/17".to_owned(),
            ];
            let actual = fs::read_to_string(calls).unwrap();
            assert!(
                actual
                    .lines()
                    .eq(expected[..requests].iter().map(String::as_str)),
                "{case}: {actual}"
            );
        }
        if code == 0 {
            if action {
                let expected = format!("{}\n", bytes.trim_end_matches(['\r', '\n']));
                assert_eq!(fs::read(&local).unwrap(), expected.as_bytes(), "{case}");
                let shards = plan["shards"].as_object().unwrap().len();
                let lanes = plan["lanes"].as_array().unwrap().len();
                let summary = format!("{{\"shards\":{shards},\"lanes\":{lanes}}}\n");
                assert_eq!(result.stdout, summary.as_bytes(), "{case}");
            } else {
                assert_eq!(result.stdout, bytes.as_bytes());
            }
            assert_eq!(
                fs::read_to_string(output).unwrap(),
                format!("matrix={{\"lane\": []}}\nhas_work={}\n", case != "empty")
            );
        } else {
            assert!(result.stdout.is_empty(), "{case}");
            assert!(fs::read(output).unwrap().is_empty(), "{case}");
            if action {
                assert_eq!(fs::read_to_string(&local).unwrap(), prior, "{case}");
            }
        }
        assert!(!dir.0.join("writes").exists(), "{case}");
    }
}

fn cold_plan_action(program: &str) {
    for miss in ["absent", "no-asset", "starter"] {
        let d = fixture(&format!("cold-{miss}"));
        plan_checkout_source(&d, true);
        let run = || publication_with(&d, PLAN_ACTION, "compiler", program);
        let file = d.file("module-plan.json", "old");
        let outputs = d.file("outputs", "");
        let writes = d.file("writes", "");
        let read = |path: &Path| fs::read_to_string(path).unwrap();
        let host = d.0.join("src/D5Checks/host_lake.py");
        let overlay = d.0.join("src/OmegaChecks/strict_lake.py");
        fs::create_dir_all(host.parent().unwrap()).unwrap();
        fs::create_dir_all(overlay.parent().unwrap()).unwrap();
        if miss == "no-asset" {
            for strict in [false, true] {
                if strict {
                    fs::write(&host, "").unwrap();
                    fs::write(&overlay, "").unwrap();
                }
                let out = run().output().unwrap();
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                assert!(out.stdout.is_empty());
                assert_eq!(read(&file), "old");
                assert!(read(&outputs).is_empty() && read(&writes).is_empty());
            }
            fs::remove_file(&overlay).unwrap();
        }
        let capability = if miss == "starter" {
            source_pin(&d, true)
        } else {
            fs::write(&host, "").unwrap();
            host
        };
        if miss == "no-asset" {
            // The upload of the plan fails after the layout has been published.
            let interrupted = run().env("INTERRUPT", PLAN).output().unwrap();
            assert_eq!(interrupted.status.code(), Some(1), "{interrupted:?}");
            assert!(interrupted.stdout.is_empty() && read(&outputs).is_empty());
            assert_eq!(read(&file), "old");
            assert_eq!(read(&writes), "catalog\npublication-layout.json\n");
            assert!(!d.0.join(PLAN).exists());
            fs::write(&writes, "").unwrap();
        }

        // After the first lookup, the ordinary fake Release serves metadata
        // and reads back the assets written by the real cold planner.
        let lookup = d.file("first-lookup", miss);
        // Both Git readers now see a clean, valid B after the lookup for A.
        let changed = run().env("MOVE_AFTER_MISS", "1").output().unwrap();
        assert!(!lookup.exists());
        assert_eq!(changed.status.code(), Some(1), "{miss}: {changed:?}");
        let message = String::from_utf8_lossy(&changed.stderr);
        assert!(
            message.contains("compiler inputs differ from the checked-out commit"),
            "{miss}: {message}"
        );
        assert!(changed.stdout.is_empty());
        assert_eq!(read(&file), "old");
        assert!(read(&outputs).is_empty() && read(&writes).is_empty());
        fs::write(&lookup, miss).unwrap();
        let start = std::time::Instant::now();
        let cold = run().output().unwrap();
        let cold_us = start.elapsed().as_micros();
        assert!(cold.status.success(), "{miss}: {cold:?}");
        assert!(!lookup.exists());
        let saved = read(&d.0.join(PLAN));
        assert_eq!(read(&file), format!("{saved}\n"));
        let plan: Value = serde_json::from_str(&saved).unwrap();
        assert_eq!(plan["source"], SOURCE);
        assert_eq!(plan["compiler_dag"]["names"], json!(["Trureturing"]));
        let shards = plan["shards"].as_object().unwrap().len();
        let lanes = plan["lanes"].as_array().unwrap().len();
        assert_eq!((shards, lanes), (1, 1));
        assert_eq!(
            serde_json::from_slice::<Value>(&cold.stdout).unwrap(),
            json!({"shards":shards,"lanes":lanes})
        );
        let published = if miss == "no-asset" {
            "catalog\ncompiler-plan-v2.json\n"
        } else {
            "catalog\npublication-layout.json\ncompiler-plan-v2.json\n"
        };
        let matrix = "matrix={\"lane\": []}\nhas_work=true\n";
        assert_eq!(read(&writes), published);
        assert_eq!(read(&outputs), matrix);

        // A completed upload can be replayed after checkout support is lost.
        fs::remove_file(&capability).unwrap();
        fs::remove_file(&file).unwrap();
        fs::write(&outputs, "earlier=kept\n").unwrap();
        if miss == "no-asset" {
            fs::create_dir(&file).unwrap();
            let blocked = run().output().unwrap();
            assert_eq!(blocked.status.code(), Some(1), "{blocked:?}");
            assert!(blocked.stdout.is_empty() && file.is_dir());
            assert_eq!(read(&outputs), "earlier=kept\n");
            assert!(!fs::read_dir(&d.0).unwrap().any(|entry| {
                entry
                    .unwrap()
                    .file_name()
                    .to_string_lossy()
                    .ends_with(".partial")
            }));
            fs::remove_dir(&file).unwrap();
            let denied = run().env("GITHUB_OUTPUT", &d.0).output().unwrap();
            assert_eq!(denied.status.code(), Some(1), "{denied:?}");
        }
        let start = std::time::Instant::now();
        let replay = run().output().unwrap();
        let replay_us = start.elapsed().as_micros();
        assert!(replay.status.success(), "{replay:?}");
        assert_eq!(replay.stdout, b"{\"shards\":1,\"lanes\":1}\n");
        assert_eq!(read(&file), format!("{saved}\n"));
        assert_eq!(read(&outputs), format!("earlier=kept\n{matrix}"));
        assert_eq!(read(&writes), published);
        println!(
            "Compiler plan fixture miss={miss} shards={shards} lanes={lanes} checkout_us={cold_us} replay_us={replay_us}"
        );
    }
}

fn plan_action(program: &str) {
    replay_saved_compiler_plan(program, PLAN_ACTION);
    cold_plan_action(program);
    plan_report_checkout(program, PLAN_ACTION);
}

mod restore {
    use super::*;
    use std::io::BufRead;

    const OTHER: &str = "D5.S0.Foo.Other";
    pub(super) const FILE: &str = "D5/S0/Foo/Other.lean";
    pub(super) const CATALOG: &str =
        "tools/lean-inspector-interface/LeanInformationAuditInterface/Contract/Catalog.lean";
    pub(super) const REGISTRY: &str =
        "tools/lean-inspector/LeanInformationAudit/TemplateEnrollment.lean";
    pub(super) const DRIVER: &str = "trureturing-compiled-judge-runtime";

    fn consumer(d: &Fixture, case: &str, op: &str, program: &str) -> Command {
        let mut cmd = program_command(d, op, program);
        cmd.env("RESTORE_CASE", case);
        cmd
    }

    pub(super) fn release(case: &str, path: &str, tag: &str, companion: &str) {
        append("release-reads", path);
        if path == format!("releases/tags/{tag}") {
            send("compiler-release");
        } else if path == format!("releases/tags/{companion}") {
            if case.starts_with("mixed") && case != "mixed-paired" {
                eprintln!("gh: Not Found (HTTP 404)");
                process::exit(1);
            }
            send("report-release");
        } else {
            let id = path
                .strip_prefix("releases/assets/")
                .expect("unexpected restore request");
            assert!(matches!(id, "12" | "13" | "14" | "15" | "16"));
            if id == "14" && case == "changed" {
                append("src/Leaf.lean", "changed");
            }
            send(&format!("asset-{id}"));
        }
    }

    pub(super) fn checks(args: &[&str]) {
        assert_eq!(args, ["report-archive-checks"]);
        for line in io::stdin().lock().lines() {
            let request: Value = serde_json::from_str(&line.unwrap()).unwrap();
            let op = request[0].as_str().unwrap();
            let input = &request[1];
            append(".lake/calls", op);
            let reply = match op {
                "report-shard" => {
                    assert_eq!(fs::read(input[0].as_str().unwrap()).unwrap(), b"report");
                    assert_eq!(input[4], json!([OTHER]));
                    assert_eq!(input[5], json!([OTHER]));
                    json!({"members":{(OTHER):[format!("lean-inspector/modules/{OTHER}.zip")]},"proofs":{}})
                }
                "report-projection-shard" => {
                    assert_eq!(input[1], json!([OTHER]));
                    json!({"members":{},"proofs":{}})
                }
                "report-traces" => {
                    assert_eq!(input[2], json!([OTHER]));
                    json!([{(OTHER):"hash"},{},[]])
                }
                "report-source" => {
                    assert_eq!(input[2], OTHER);
                    assert_eq!(input[3], FILE);
                    let zip = Path::new(input[1].as_str().unwrap());
                    assert!(zip.ends_with(format!("lean-inspector/modules/{OTHER}.zip")));
                    if env::var("RESTORE_CASE").as_deref() == Ok("mixed") {
                        assert!(zip.is_file());
                    }
                    json!(env::var("RESTORE_CASE").unwrap() != "bad-source")
                }
                "report-hash-stream" => json!([]),
                "report-install" => {
                    assert!(input[2][OTHER].is_array());
                    assert_eq!(input[3], json!([]));
                    json!([OTHER])
                }
                "report-projections" => {
                    assert_eq!(input[2], json!([OTHER]));
                    json!(true)
                }
                _ => panic!("unexpected report request {request}"),
            };
            println!("{reply}");
            io::stdout().flush().unwrap();
        }
    }

    fn archive(case: &str) -> Vec<u8> {
        let mut manifest = json!({});
        for name in ["Leaf", "D5.Root", OTHER] {
            if case == "pair-same" && name == "D5.Root" {
                continue;
            }
            let stem = name.replace('.', "/");
            let mut paths = vec![format!("lib/lean/{stem}.trace")];
            let mut files = vec![
                format!("lib/lean/{stem}.olean"),
                format!("lib/lean/{stem}.ilean"),
                format!("ir/{stem}.c"),
            ];
            if case == "bitcode" && name == "D5.Root" {
                files.push(format!("ir/{stem}.bc"));
            }
            for path in files {
                paths.push(format!("{path}.hash"));
                paths.push(path);
            }
            if name == OTHER && case.starts_with("mixed") && case != "mixed-missing" {
                for ext in ["zip", "zip.hash", "zip.trace"] {
                    paths.push(format!("lean-inspector/modules/{OTHER}.{ext}"));
                }
                manifest[name]["report"] = json!(true);
            }
            manifest[name]["build"] = json!(".");
            manifest[name]["paths"] = json!(paths);
        }
        let mut tar = tar::Builder::new(flate2::write::GzEncoder::new(
            Vec::new(),
            flate2::Compression::fast(),
        ));
        let mut add = |path: &str, bytes: &[u8]| {
            let mut header = tar::Header::new_gnu();
            header.set_mode(0o644);
            header.set_size(bytes.len() as u64);
            tar.append_data(&mut header, path, bytes).unwrap();
        };
        add("shard-members.json", manifest.to_string().as_bytes());
        for member in manifest.as_object().unwrap().values() {
            for path in member["paths"].as_array().unwrap() {
                let path = path.as_str().unwrap();
                add(
                    path,
                    if path.starts_with("lib/lean/") && path.ends_with(".trace") {
                        br#"{"outputs":{"o":["a"],"i":"i","c":"c"}}"#
                    } else if path.ends_with(".hash") {
                        b"2097dbbab075d7a5"
                    } else {
                        b"example"
                    },
                );
            }
        }
        tar.into_inner().unwrap().finish().unwrap()
    }

    fn asset(d: &Fixture, id: u8, name: &str, bytes: impl AsRef<[u8]>) -> Value {
        let data = bytes.as_ref();
        d.file(&format!("asset-{id}"), data);
        let label = match id {
            12 => "verified-compiler-index",
            15 => "verified-report-index",
            _ => "",
        };
        json!({"id":id,"name":name,"label":label,"state":"uploaded","size":data.len(),
               "digest":format!("sha256:{}",digest(data))})
    }

    fn hosted(d: &Fixture, cmd: &mut Command) {
        cmd.env(
            "TRURETURING_CACHE_RUNTIME_HOST",
            d.0.canonicalize().unwrap(),
        )
        .env(
            "TRURETURING_CACHE_RUNTIME_FILES",
            fs::read_to_string(d.0.join("runtime-files.txt")).unwrap(),
        );
    }

    fn releases(d: &Fixture, case: &str, paired: bool, tag: &str, program: &str) {
        let mut producer = consumer(d, case, "compiler-source-keys", program);
        let registry = matches!(case, "registered" | "hosted");
        if registry {
            hosted(d, &mut producer);
        }
        let keys = key_output(&producer.output().unwrap());
        let mut targets = keys["targets"].clone();
        let mixed = case.starts_with("mixed");
        let overlap = matches!(case, "pair-same" | "pair-overlap" | "pair-both");
        let name = if overlap { "D5.Root" } else { OTHER };
        let mut report = Value::Null;
        if paired {
            d.file("scope",json!({"targets":targets,"requested":["D5.Root"],"scope_roots":["D5.Root"],"restore_only":true}).to_string());
            let output = consumer(d, case, "checkout-report-targets", program)
                .arg("scope")
                .output()
                .unwrap();
            assert!(output.status.success(), "{case} {output:?}");
            let scope: Value = serde_json::from_slice(&output.stdout).unwrap();
            if registry {
                assert!(
                    scope["targets"]["D5.Root"]["report_inputs"]
                        .as_array()
                        .unwrap()
                        .contains(&json!("LeanInformationAudit.TemplateEnrollment"))
                );
            }
            report = scope["targets"][name].clone();
            assert!(report["key"].is_string(), "{case} {name}");
            report["shard"] = json!("one");
            if mixed {
                targets[OTHER] = report.clone();
                if case == "mixed-wrong-key" {
                    targets[OTHER]["key"] = json!("f".repeat(64));
                }
                if case == "mixed-no-inputs" {
                    targets[OTHER]
                        .as_object_mut()
                        .unwrap()
                        .remove("report_inputs");
                }
            }
        }
        // This release contains only the root and the two restorable dependencies.
        targets
            .as_object_mut()
            .unwrap()
            .retain(|name, _| matches!(name.as_str(), "D5.Root" | "Leaf" | OTHER));
        for row in targets.as_object_mut().unwrap().values_mut() {
            row["shard"] = json!("one");
        }
        targets["D5.Root"]["key"] = json!("d".repeat(64));
        if case == "miss" {
            targets["Leaf"]["key"] = json!("e".repeat(64));
        }
        let schema = "lean-module-shards-v1";
        let mathlib = "a".repeat(40);
        let bytes = archive(case);
        let mut index = json!({"schema":schema,"source":SOURCE,"version":tag,"mathlib":mathlib,
            "targets":targets,"shards":{"one":{"version":tag,"key":"one","asset":"one.tar.gz",
            "sha256":digest(&bytes),"bytes":bytes.len(),"members":[OTHER,"D5.Root","Leaf"]}}});
        // Root's compiler key misses, so it is absent from the compiler
        // assignments. Only Report pairing can detect this second owner.
        if case == "pair-same" {
            index["shards"]["one"]["members"] = json!([OTHER, "Leaf"]);
            index["shards"]["two"] = json!({"key":"two","members":[name,name]});
            index["targets"][name]["shard"] = json!("two");
            report["shard"] = json!("two");
        } else if overlap {
            index["shards"]["two"] = json!({"key":"two","members":["D5.Root"]});
        }
        if case == "pair-null" {
            // Outside the checkout closure, so only the full Report pairing sees this input.
            index["targets"]["Other"] = json!({"shard":"two","key":"legacy","compiler_input":null});
            index["shards"]["two"] = json!({"key":"two","members":["Other"]});
        }
        if !mixed {
            index["kind"] = json!("compiler");
            index["shards"]["one"]["artifact_kind"] = json!("compiler");
        }
        let plan = json!({"schema":schema,"source":SOURCE,"version":tag,"kind":"compiler","mathlib":mathlib,
            "compiler_dag":{"environment":checkout::environment(&mathlib)}});
        let assets = [
            asset(d, 12, "index.json", index.to_string()),
            asset(d, 13, PLAN, plan.to_string()),
            asset(d, 14, "one.tar.gz", bytes),
        ];
        d.file(
            "compiler-release",
            json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":assets}).to_string(),
        );
        if case == "corrupt" {
            d.file("asset-14", b"broken");
        }
        if paired && (!mixed || case == "mixed-paired") {
            if case == "projection" {
                report["key"] = json!("f".repeat(64));
            }
            if overlap {
                report["compiler_input"] = index["targets"][name]["key"].clone();
            }
            if matches!(case, "pair-input" | "pair-both") {
                report["compiler_input"] = json!("wrong");
            }
            let fingerprint = digest(
                json!([[schema, "report"], mathlib, [[name, report["key"]]]])
                    .to_string()
                    .as_bytes(),
            );
            let companion = format!("{tag}-report");
            let group = report["shard"].as_str().unwrap();
            let asset_name = format!("{group}-report");
            let mut index = json!({"schema":schema,"kind":"report","version":companion,"compiler_version":tag,
                "source":SOURCE,"mathlib":mathlib,"targets":{(name):report},"shards":{(group):{
                "key":asset_name,"asset":asset_name,"version":companion,"members":[name],
                "fingerprint":fingerprint,"artifact_kind":"report","bytes":6,"sha256":digest(b"report")}}});
            if case == "pair-null" {
                index["targets"]["Other"] =
                    json!({"shard":"two","key":"report","compiler_input":"legacy"});
                let inputs = json!([[schema, "report"], mathlib, [["Other", "report"]]]);
                index["shards"]["two"] = json!({"key":"two-report","asset":"two-report",
                    "artifact_kind":"report","members":["Other"],
                    "fingerprint":digest(inputs.to_string().as_bytes())});
            }
            if case == "pair-version" {
                index["compiler_version"] = json!(format!("lean-modules-{}", "e".repeat(40)));
            }
            if case == "pair-fingerprint" {
                index["shards"]["one"]["fingerprint"] = json!("b".repeat(64));
            }
            let assets = [
                asset(d, 15, "index.json", index.to_string()),
                asset(d, 16, &asset_name, b"report"),
            ];
            d.file(
                "report-release",
                json!({"tag_name":companion,"draft":false,"prerelease":false,"assets":assets})
                    .to_string(),
            );
            if case == "bad-report" {
                d.file("asset-16", b"damage");
            }
        }
    }

    fn registration(d: &Fixture) {
        for path in [
            "Meta/checkpoint-workspace/mise.toml",
            CATALOG,
            REGISTRY,
            "tools/lean-inspector/lakefile.lean",
        ] {
            fs::create_dir_all(d.0.join(path).parent().unwrap()).unwrap();
            d.file(path, "");
        }
        d.file("runtime-files.txt", format!("{REGISTRY}\n{CATALOG}\n"));
        d.file("workspace-runtime", "");
    }

    fn published(case: &str, program: &str) {
        let d = fixture(case);
        checkout::sources(&d);
        fs::create_dir_all(d.0.join("D5/S0/Foo")).unwrap();
        fs::rename(d.0.join("D5/Other.lean"), d.0.join(FILE)).unwrap();
        let registered = matches!(case, "registered" | "hosted");
        let paired = case.starts_with("pair-")
            || case.starts_with("mixed")
            || registered
            || matches!(case, "paired" | "projection" | "bad-source" | "bad-report");
        let expanded = paired || case == "report";
        if expanded || case == "bad-registration" {
            let empty = json!({"include":[],"exclude":[]});
            let manifest = "lean-report-inputs.json";
            d.file(manifest,json!({"schema_version":1,"config_inputs":empty,"inspector_sources":empty,
                "report_modules":{"include":[{"pattern":"D5/**/*.lean","optional":false}],"exclude":[]},
                "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
                {"pattern":manifest,"optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}}).to_string());
            d.file("D5/Root.lean","/- GID: D5/Root\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis=consumer=D5/S0/Foo/Other.u\n   digest: bound -/\nimport Leaf\n");
        }
        if case == "bad-registration" {
            d.file("lean-report-inputs.json", "{}");
        }
        let tag = format!("lean-modules-{SOURCE}");
        if registered {
            registration(&d);
        }
        releases(&d, case, paired, &tag, program);
        let lake = d.0.join(".lake");
        let lib = lake.join("build/lib/lean");
        if case == "unsafe" {
            symlink(&d.0, &lake).unwrap();
        } else {
            fs::create_dir_all(&lib).unwrap();
        }
        if case == "conflict" {
            fs::write(lib.join("Leaf.olean"), "keep").unwrap();
        }
        d.file("roots", "D5.Root\n");
        let mut cmd = consumer(&d, case, "restore-published-compiler", program);
        cmd.args([&tag, "roots"]);
        if case == "hosted" {
            hosted(&d, &mut cmd);
        }
        if matches!(case, "seed" | "bitcode") {
            cmd.arg("--lake-seed");
        }
        if paired {
            symlink(env::current_exe().unwrap(), d.0.join(DRIVER)).unwrap();
            cmd.args(["--reports", DRIVER]);
        }
        let output = cmd.output().unwrap();
        if case == "bad-registration" {
            assert!(
                String::from_utf8_lossy(&output.stderr).contains("Report scope unavailable"),
                "{output:?}"
            );
        }
        let ok = !matches!(case, "corrupt" | "changed" | "unsafe");
        assert_eq!(output.status.success(), ok, "{case} {output:?}");
        assert_eq!(
            lib.join("D5/S0/Foo/Other.olean").exists(),
            expanded,
            "{case} {output:?}"
        );
        assert_eq!(lib.join("D5/Root.olean").exists(), case == "seed", "{case}");
        if !ok {
            assert_eq!(output.status.code(), Some(1));
            let expected = match case {
                "corrupt" => "compiler asset length differs",
                "unsafe" => "unsafe Lake directory",
                "changed" => "compiler inputs differ",
                _ => unreachable!(),
            };
            assert!(
                String::from_utf8_lossy(&output.stderr).contains(expected),
                "{case} {output:?}"
            );
            assert!(output.stdout.is_empty() && !lib.join("Leaf.olean").exists());
            return;
        }
        let value: Value = serde_json::from_slice(&output.stdout).unwrap();
        let hit = !matches!(case, "conflict" | "miss");
        assert_eq!(
            value["restored"],
            if expanded {
                json!([OTHER, "Leaf"])
            } else if hit {
                json!(["Leaf"])
            } else {
                json!([])
            },
            "{case}"
        );
        assert_eq!(
            value["seeded"],
            if case == "seed" {
                json!(["D5.Root"])
            } else {
                json!([])
            },
            "{case}"
        );
        assert_eq!(lib.join("Leaf.trace").exists(), hit, "{case}");
        if case == "conflict" {
            assert_eq!(fs::read(lib.join("Leaf.olean")).unwrap(), b"keep");
        }
        if registered {
            assert_eq!(d.0.join("registrations").exists(), case == "registered");
        }
        if paired {
            let calls = fs::read_to_string(lake.join("calls")).unwrap_or_default();
            if case.starts_with("pair-") || case == "paired" {
                assert!(
                    !d.0.join("writes").exists(),
                    "{case} unexpectedly published"
                );
                let mut reads = format!(
                    "releases/tags/{tag}\nreleases/assets/12\nreleases/tags/{tag}\nreleases/assets/14\nreleases/tags/{tag}-report\nreleases/assets/15\n"
                );
                if case == "paired" {
                    reads.push_str(&format!("releases/tags/{tag}-report\nreleases/assets/16\n"));
                }
                assert_eq!(
                    fs::read_to_string(d.0.join("release-reads")).unwrap(),
                    reads,
                    "{case}"
                );
                for file in ["D5/S0/Foo/Other.olean", "Leaf.olean"] {
                    assert_eq!(fs::read(lib.join(file)).unwrap(), b"example", "{case}");
                }
                if let Some(reason) = pair_error(case) {
                    assert_eq!(value["report_error"], reason);
                    assert!(value.get("reports").is_none());
                    assert!(calls.is_empty());
                    assert_eq!(
                        String::from_utf8(output.stderr).unwrap(),
                        format!("Module report restore failed: {reason}\n")
                    );
                    return;
                }
                assert!(output.stderr.is_empty(), "{case} {output:?}");
            }
            let expected = &[
                "report-traces",
                "report-source",
                "report-hash-stream",
                "report-install",
            ];
            let steps = match case {
                "mixed" => expected.to_vec(),
                "paired" | "mixed-paired" | "registered" | "hosted" => {
                    [&["report-shard"][..], expected].concat()
                }
                "projection" => vec!["report-projection-shard", "report-projections"],
                "bad-source" => vec!["report-shard", "report-traces", "report-source"],
                "bad-report" | "mixed-wrong-key" | "mixed-no-inputs" | "mixed-missing" => vec![],
                _ => unreachable!(),
            };
            assert_eq!(calls.lines().collect::<Vec<_>>(), steps, "{case} {value}");
            let error = match case {
                "mixed-missing" => Some("missing combined report member"),
                "bad-source" => Some("source differs"),
                "bad-report" => Some("digest mismatch"),
                _ => None,
            };
            if let Some(reason) = error {
                assert!(
                    value["report_error"]
                        .as_str()
                        .is_some_and(|e| e.contains(reason)),
                    "{case} {value}"
                );
            } else {
                assert!(
                    value.get("report_error").is_none(),
                    "{case} {value} {output:?}"
                );
            }
            if steps.contains(&"report-install") {
                assert_eq!(value["reports"], json!([OTHER]));
            }
        }
    }

    fn pair_error(case: &str) -> Option<&'static str> {
        match case {
            "pair-input" => Some("compiler publication differs from report target D5.S0.Foo.Other"),
            "pair-null" => Some("compiler publication differs from report target Other"),
            "pair-same" | "pair-overlap" | "pair-both" => {
                Some("ambiguous compiler shard membership")
            }
            "pair-version" | "pair-fingerprint" => {
                Some("report publication differs from paired compiler release")
            }
            _ => None,
        }
    }

    pub(super) fn report_pair(program: &str) {
        for case in [
            "pair-input",
            "pair-null",
            "pair-same",
            "pair-overlap",
            "pair-both",
            "pair-version",
            "pair-fingerprint",
            "paired",
        ] {
            published(case, program);
        }
    }

    pub(super) fn exercise() {
        for case in [
            "mixed",
            "mixed-wrong-key",
            "mixed-no-inputs",
            "mixed-paired",
            "mixed-missing",
            "registered",
            "hosted",
            "exact",
            "seed",
            "bitcode",
            "corrupt",
            "conflict",
            "unsafe",
            "changed",
            "miss",
            "report",
            "bad-registration",
            "projection",
            "bad-source",
            "bad-report",
        ] {
            published(case, PUBLISHER);
        }
        report_pair(PUBLISHER);
    }
}

fn append(file: &str, line: &str) {
    writeln!(
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(file)
            .unwrap(),
        "{line}"
    )
    .unwrap();
}

fn send(file: &str) {
    io::stdout().write_all(&fs::read(file).unwrap()).unwrap();
}

fn checkout_report_targets() {
    let d = fixture("checkout-report-targets");
    let run = |request: &Value, ok: bool| {
        let out = command(&d, "checkout-report-targets")
            .arg(d.file("request", request.to_string()))
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let root = "D5.S0.Foo.Root";
    let other = "D5.S0.Foo.Other";
    let targets = json!({(root):{"key":"first","deps":[]},(other):{"key":"second","deps":[]}});
    let mut req = json!({"targets":targets});
    assert_eq!(run(&req, true)["targets"], targets);
    d.file("workspace-index", b"");
    d.file(
        "workspace-others",
        "D5/S0/Foo/Root.lean\0D5/S0/Foo/Other.lean\0",
    );
    let manifest = "lean-report-inputs.json";
    let empty = json!({"include":[],"exclude":[]});
    d.file(manifest,json!({
        "schema_version":1,"config_inputs":empty,"inspector_sources":empty,
        "report_modules":{"include":[{"pattern":"D5/**/*.lean","optional":false}],"exclude":[]},
        "producer_scopes":{"scribe-content":empty,"lean-report":{"include":[
        {"pattern":manifest,"optional":false},{"pattern":"tools/scripts/report/lean-report-selection.py","optional":false}],"exclude":[]}}}).to_string());
    fs::create_dir_all(d.0.join("D5/S0/Foo")).unwrap();
    let path = "D5/S0/Foo/Root.lean";
    let header = "/- GID: D5/S0/Foo/Root\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis=";
    d.file(
        path,
        format!("{header}consumer=D5/S0/Foo/Other.u\n   digest: bound -/\n"),
    );
    d.file("D5/S0/Foo/Other.lean", "");
    let original = fs::read(d.0.join(path)).unwrap();
    let all = run(&req, true);
    assert_eq!(all["targets"][root]["compiler_input"], "first");
    assert_eq!(all["targets"][other]["report_inputs"], json!([other]));
    assert!(all["targets"][root]["key"].is_string());
    req["requested"] = json!([root]);
    let one = run(&req, true);
    assert_eq!(one["targets"][root], all["targets"][root]);
    assert_eq!(one["targets"][other]["key"], Value::Null);
    req["scope_roots"] = json!([]);
    let expanded = run(&req, true);
    assert_eq!(expanded["targets"], all["targets"]);
    assert_eq!(expanded["scope_roots"], json!([other]));
    for field in [
        "utilities",
        "reported",
        "scope_inputs",
        "selected",
        "utility_error",
    ] {
        let mut bad = req.clone();
        bad[field] = json!({});
        run(&bad, false);
    }
    d.file(path,format!("{header}refutes=task:D5-T0001; result=D5/S0/Foo/Root.r; claim=D5/S0/Foo/Absent.c\n   digest: bound -/\n"));
    run(&req, false);
    req["restore_only"] = json!(true);
    let restored = run(&req, true);
    assert_eq!(restored["utilities"], json!({}));
    assert_eq!(restored["targets"][root]["compiler_input"], "first");
    assert_eq!(restored["targets"][root]["key"], Value::Null);
    req["requested"] = json!([]);
    req["restore_only"] = json!(false);
    let nothing = run(&req, true);
    for name in [root, other] {
        assert_eq!(nothing["targets"][name]["key"], Value::Null);
        assert_eq!(
            nothing["targets"][name]["compiler_input"],
            targets[name]["key"]
        );
    }
    d.file(path, original);
    assert_eq!(run(&json!({"targets":targets}), true), all);
}

fn without_writer(path: &Path, mut command: Command) -> process::Output {
    use std::process::Stdio;
    use std::time::{Duration, Instant};
    let fifo = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
    // SAFETY: the NUL-terminated name remains live throughout mkfifo.
    assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
    let mut child = command
        .stderr(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let start = Instant::now();
    while child.try_wait().unwrap().is_none() {
        if start.elapsed() > Duration::from_secs(10) {
            let _ = child.kill();
            let _ = child.wait();
            panic!("Inspector waited for a FIFO writer");
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    let output = child.wait_with_output().unwrap();
    assert_eq!(output.status.code(), Some(1));
    assert!(output.stdout.is_empty());
    output
}

fn inspector_prepare(program: &str) {
    use std::os::unix::{fs::MetadataExt, process::CommandExt};

    let d = fixture("prepare");
    let state = d.0.join(".lake/build/lean-inspector");
    let format = state.join("report-format");
    let inputs = state.join("module-inputs.json");
    let cmd = || {
        let mut command = program_command(&d, "inspector-prepare", program);
        command
            .current_dir(d.0.parent().unwrap())
            .arg(&d.0)
            .env("EXPECT_FULL_INVENTORY", "1");
        command
    };
    let run = |mut command: Command, code| {
        let out = command.output().unwrap();
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        assert!(out.stdout.is_empty(), "{out:?}");
        assert_eq!(out.stderr.is_empty(), code == 0, "{out:?}");
        if code != 0 {
            assert!(
                out.stderr.starts_with(b"lean-inspector-native: "),
                "{out:?}"
            );
        }
        String::from_utf8(out.stderr).unwrap()
    };
    let manifest = "lean-report-inputs.json";
    let loader = "tools/scripts/report/lean-report-selection.py";
    let root = "D5/S0/Foo/Root.lean";
    let claim = "D5/S0/Foo/Claim.lean";
    fs::create_dir_all(d.0.join("tools/scripts/report")).unwrap();
    fs::create_dir_all(d.0.join("D5/S0/Foo")).unwrap();
    let paths = |names: &[&str]| {
        json!({
            "include":names.iter().map(|name|json!({"pattern":name,"optional":false})).collect::<Vec<_>>(),
            "exclude":[]
        })
    };
    let declaration = json!({
        "schema_version":1,
        "config_inputs":paths(&["z.cfg","*.cfg","a.cfg"]),
        "inspector_sources":paths(&["Inspector.lean"]),
        "dependency_sources":paths(&[claim]),
        "report_modules":paths(&[root,"D5/**/*.lean"]),
        "producer_scopes":{"lean-report":paths(&[manifest,loader]),"scribe-content":paths(&[])}
    });
    d.file("workspace-index", format!("100644 {SOURCE} 0\t{root}\0"));
    d.file("workspace-others", format!("{claim}\0"));
    for name in [
        loader,
        "Inspector.lean",
        "z.cfg",
        "b.cfg",
        "a.cfg",
        root,
        claim,
    ] {
        d.file(name, "");
    }
    // Relative phase paths belong to the caller, including after chdir.
    let outside = d.0.join("elsewhere");
    fs::create_dir(&outside).unwrap();
    let phased = |success: bool| {
        let mut request = cmd();
        request
            .current_dir(&outside)
            .env("STRATALINT_INSPECTOR_PHASES", "phases");
        run(request, if success { 0 } else { 1 });
        let log = outside.join("phases");
        let events: Vec<Value> = fs::read_to_string(&log)
            .unwrap()
            .lines()
            .map(|line| serde_json::from_str(line).unwrap())
            .collect();
        fs::remove_file(log).unwrap();
        assert!(!d.0.join("phases").exists());
        let mut expected = vec![
            ("native-prepare", None),
            ("native-inputs", None),
            ("native-input-selection", None),
            ("native-input-selection", Some(success)),
        ];
        if success {
            for phase in ["native-utility-input", "native-input-files"] {
                expected.extend([(phase, None), (phase, Some(true))]);
            }
        }
        expected.extend([
            ("native-inputs", Some(success)),
            ("native-prepare", Some(success)),
        ]);
        assert_eq!(events.len(), expected.len());
        for (row, (phase, result)) in events.iter().zip(expected) {
            assert_eq!(row["phase"], phase);
            assert_eq!(
                row["boundary"],
                if result.is_some() { "finish" } else { "start" }
            );
            assert_eq!(row["success"].as_bool(), result);
        }
    };
    phased(false);
    d.file(manifest, declaration.to_string());
    symlink(&outside, d.0.join(".lake")).unwrap();
    run(cmd(), 1);
    assert_eq!(fs::read_dir(&outside).unwrap().count(), 0);
    fs::remove_file(d.0.join(".lake")).unwrap();
    phased(true);
    let plain =
        |path| format!("{{\"claims\": [], \"source_path\": \"{path}\", \"utilities\": []}}\n");
    let expected = |row: String| {
        format!(
            "{{\"configs\": [\"z.cfg\", \"a.cfg\", \"b.cfg\"], \"modules\": [\"D5.S0.Foo.Claim\", \"D5.S0.Foo.Root\"], \"records\": {{\"D5.S0.Foo.Claim\": {}, \"D5.S0.Foo.Root\": {}}}}}\n",
            json!(plain(claim)),
            json!(row)
        )
    };
    let original = expected(plain(root));
    assert_eq!(fs::read_to_string(&inputs).unwrap(), original);
    assert_eq!(
        fs::read(&format).unwrap(),
        b"stratalint-raw-lean-report-v4\n"
    );
    // The worker supplies a producer path. Preparation only reads the image
    // headers, so the fixture needs neither a managed build nor an executable.
    let producer = "STRATALINT_LEAN_PRODUCER_DLL";
    let managed = d.0.join("managed");
    fs::create_dir(&managed).unwrap();
    let dll = managed.join("StrataLint.Lean.dll");
    let cfg = dll.with_extension("runtimeconfig.json");
    let images = [
        dll.clone(),
        managed.join("StrataLint.Engine.dll"),
        managed.join("StrataLint.Engineering.dll"),
        managed.join("StrataLint.Runtime.dll"),
        managed.join("Trureturing.Truth.dll"),
    ];
    let with_path = |path: &Path| {
        let mut command = cmd();
        command.env(producer, path);
        command
    };
    let prior = |path: &Path| {
        let m = path.metadata().unwrap();
        (m.ino(), m.modified().unwrap(), fs::read(path).unwrap())
    };
    let saved = (prior(&format), prior(&inputs));
    let paired = |code| {
        let message = run(with_path(&dll), code);
        assert_eq!((prior(&format), prior(&inputs)), saved);
        message
    };
    run(with_path(Path::new("")), 0);
    let invalid = "candidate Lean producer must be an existing absolute path";
    assert!(paired(1).contains(invalid));
    assert!(run(with_path(&managed), 1).contains(invalid));
    let mut image = [0u8; 264];
    image[..2].copy_from_slice(b"MZ");
    image[60..64].copy_from_slice(&260u32.to_le_bytes());
    image[260..].copy_from_slice(b"PE\0\0");
    for path in &images {
        fs::write(path, image).unwrap();
    }
    assert!(run(with_path(Path::new("managed/StrataLint.Lean.dll")), 1).contains(invalid));
    let policy = managed.join(format!(
        "{}hostpolicy.{}",
        env::consts::DLL_PREFIX,
        env::consts::DLL_EXTENSION
    ));
    assert!(paired(1).contains("is unavailable"));
    fs::write(&policy, "").unwrap();
    paired(0);
    fs::write(&cfg, "broken").unwrap();
    assert!(paired(1).contains("expected value at line 1 column 1"));
    fs::remove_file(policy).unwrap();
    fs::write(&cfg, r#"{"runtimeOptions":{"frameworks":[]}}"#).unwrap();
    paired(0);
    fs::write(&cfg, r#"{"runtimeOptions":{"framework":{}}}"#).unwrap();
    let alias = d.0.join("producer");
    symlink(&dll, &alias).unwrap();
    run(with_path(&alias), 0);
    for path in &images[1..] {
        fs::remove_file(path).unwrap();
        let msg = paired(1);
        assert!(
            msg.contains("[Errno 2]") && msg.contains(path.to_str().unwrap()),
            "{msg}"
        );
        fs::write(path, image).unwrap();
    }
    {
        let engine = &images[1];
        fs::remove_file(engine).unwrap();
        let output = without_writer(engine, with_path(&dll));
        assert!(String::from_utf8_lossy(&output.stderr).contains("Bad IL format"));
        assert_eq!((prior(&format), prior(&inputs)), saved);
        fs::remove_file(engine).unwrap();
        fs::write(engine, image).unwrap();
    }
    for at in [0, 1, 60, 61, 62, 63, 260, 261, 262, 263] {
        let mut bad = image;
        bad[at] ^= 1;
        fs::write(&dll, bad).unwrap();
        assert!(paired(1).contains("Bad IL format"));
    }
    fs::write(&dll, &image[..63]).unwrap();
    for path in &images[1..] {
        fs::write(path, &image[..263]).unwrap();
    }
    // Registration precedes producer validation. All five images precede
    // workspace capture. A later invalid image must not mask an earlier one.
    d.file(manifest, "{");
    assert_eq!(paired(1), run(cmd(), 1));
    d.file(manifest, declaration.to_string());
    d.file("workspace-index", "malformed");
    for path in &images {
        let msg = paired(1);
        assert!(
            msg.contains("Bad IL format") && msg.contains(path.to_str().unwrap()),
            "{msg}"
        );
        fs::write(path, image).unwrap();
    }
    assert_eq!(paired(1), run(cmd(), 1));
    d.file("workspace-index", format!("100644 {SOURCE} 0\t{root}\0"));
    paired(0);

    let previous = d.0.join("restored");
    fs::hard_link(&inputs, &previous).unwrap();
    let foreign = state.join("module-inputs.json.tmp");
    fs::write(&foreign, b"foreign").unwrap();
    let identity = |file: &Path| {
        let meta = fs::metadata(file).unwrap();
        (meta.ino(), meta.modified().unwrap())
    };
    let before = (identity(&format), identity(&inputs));
    run(cmd(), 0);
    assert_eq!(before, (identity(&format), identity(&inputs)));

    // Serde's default struct decoder also accepts positional arrays.
    // These have valid field values but are not declaration objects.
    let mut positional = declaration.clone();
    positional["config_inputs"]["include"][0] = json!(["z.cfg", false]);
    let mut group = declaration.clone();
    group["config_inputs"] = json!([declaration["config_inputs"]["include"], []]);
    let mut scopes = declaration.clone();
    scopes["producer_scopes"] = json!([paths(&[manifest, loader]), paths(&[])]);
    let mut dependency = declaration.clone();
    dependency["dependency_sources"] = json!([declaration["dependency_sources"]["include"], []]);
    let mut execution = declaration.clone();
    d.file("lean-toolchain", "pinned");
    execution["config_inputs"] = paths(&["lean-toolchain"]);
    execution["report_execution"] = json!([
        "lean-toolchain",
        ["lake", "lean"],
        ["system", "machine"],
        [
            "LEAN_PATH",
            "LEAN_SRC_PATH",
            "LEAN_SYSROOT",
            "ELAN_TOOLCHAIN",
            "LEAN_OPTS"
        ]
    ]);
    let top = json!([
        1,
        declaration["report_modules"],
        declaration["inspector_sources"],
        declaration["config_inputs"],
        declaration["producer_scopes"],
        declaration["dependency_sources"]
    ]);
    let duplicate = declaration.to_string().replacen(
        "\"pattern\":\"z.cfg\"",
        "\"pattern\":\"z.cfg\",\"patt\\u0065rn\":\"z.cfg\"",
        1,
    );
    for bad in [
        positional.to_string(),
        group.to_string(),
        scopes.to_string(),
        dependency.to_string(),
        execution.to_string(),
        top.to_string(),
        duplicate,
    ] {
        d.file(manifest, bad);
        run(cmd(), 1);
        assert_eq!(before, (identity(&format), identity(&inputs)));
        assert_eq!(fs::read_to_string(&inputs).unwrap(), original);
    }
    d.file(manifest, declaration.to_string());
    run(cmd(), 0);
    assert_eq!(before, (identity(&format), identity(&inputs)));

    let mut valid = declaration.clone();
    valid["config_inputs"] = paths(&["z.cfg", "*.cfg", "a.cfg", "lean-toolchain"]);
    valid["report_execution"] = json!({
        "toolchain":"lean-toolchain","tools":["lake","lean"],"platform":["system","machine"],
        "environment":["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"]
    });
    d.file(manifest, valid.to_string());
    run(cmd(), 0);
    assert_eq!(
        fs::read_to_string(&inputs).unwrap(),
        original.replacen("\"b.cfg\"", "\"b.cfg\", \"lean-toolchain\"", 1)
    );
    d.file(manifest, declaration.to_string());
    run(cmd(), 0);
    assert_eq!(fs::read_to_string(&inputs).unwrap(), original);
    fs::remove_file(&previous).unwrap();
    fs::hard_link(&inputs, &previous).unwrap();
    let before = (identity(&format), identity(&inputs));

    // The module set is built before validating producer paths. With no
    // execution contract, config paths are expanded after producer paths.
    let mut missing = declaration.clone();
    missing["report_modules"] = paths(&["Missing.lean"]);
    missing["inspector_sources"] = paths(&["MissingInspector.lean"]);
    missing["config_inputs"] = paths(&["missing.cfg"]);
    d.file(manifest, missing.to_string());
    assert!(run(cmd(), 1).contains("Missing.lean"));
    missing["report_modules"] = declaration["report_modules"].clone();
    d.file(manifest, missing.to_string());
    assert!(run(cmd(), 1).contains("MissingInspector.lean"));
    missing["config_inputs"] = paths(&["lean-toolchain", "missing.cfg"]);
    missing["report_modules"] = paths(&["Missing.lean"]);
    missing["report_execution"] = valid["report_execution"].clone();
    d.file(manifest, missing.to_string());
    assert!(run(cmd(), 1).contains("missing.cfg"));
    missing["producer_scopes"]["lean-report"] = paths(&[manifest]);
    d.file(manifest, missing.to_string());
    assert!(run(cmd(), 1).contains("missing.cfg"));

    // Inspector reports the first invalid module in declaration order.
    // Existing checkout readers keep their original sorted failure order.
    let mut invalid = declaration.clone();
    invalid["report_modules"] = paths(&["z.cfg", "a.cfg"]);
    d.file(manifest, invalid.to_string());
    assert!(run(cmd(), 1).contains("z.cfg"));
    let args = d.file("request", r#"{"targets":{"Root":{"key":"k","deps":[]}}}"#);
    let out = command(&d, "checkout-report-targets")
        .arg(args)
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("a.cfg"),
        "{out:?}"
    );
    d.file(manifest, declaration.to_string());
    run(cmd(), 0);
    assert_eq!(before, (identity(&format), identity(&inputs)));

    let obligation = "/- GID: D5/S0/Foo/Root\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis=refutes=task:D5-T0001; result=D5/S0/Foo/Root.r; claim=D5/S0/Foo/Claim.c\n   digest: value -/\n";
    d.file(root, obligation);
    for bad in [manifest, loader, "Inspector.lean", "z.cfg", claim] {
        let path = d.0.join(bad);
        let bytes = fs::read(&path).unwrap();
        fs::remove_file(&path).unwrap();
        run(cmd(), 1);
        symlink(&previous, &path).unwrap();
        run(cmd(), 1);
        fs::remove_file(&path).unwrap();
        d.file(bad, bytes);
    }
    d.file(manifest, "{");
    run(cmd(), 1);
    d.file(manifest, declaration.to_string());
    d.file("workspace-others", "");
    run(cmd(), 1);
    d.file("workspace-others", format!("{claim}\0"));
    d.file(claim, [255]);
    run(cmd(), 1);
    d.file(claim, b"claim\r\n");
    d.file(root, obligation.replace("Claim.c", "Claim.α"));
    run(cmd(), 1);
    d.file(root, obligation);
    assert_eq!(before, (identity(&format), identity(&inputs)));
    // Format is published first. A short second write retains the prior table.
    fs::write(&format, "outdated").unwrap();
    let mut limited = cmd();
    // SAFETY: only set the file size limit in this child before exec.
    unsafe {
        limited.pre_exec(|| {
            let limit = libc::rlimit {
                rlim_cur: 64,
                rlim_max: 64,
            };
            if libc::setrlimit(libc::RLIMIT_FSIZE, &limit) == 0 {
                Ok(())
            } else {
                Err(io::Error::last_os_error())
            }
        });
    }
    let error = run(limited, 1);
    assert!(
        error.contains("module-inputs.json")
            && error.contains(&io::Error::from_raw_os_error(libc::EFBIG).to_string()),
        "{error}"
    );
    assert_eq!(
        fs::read(&format).unwrap(),
        b"stratalint-raw-lean-report-v4\n"
    );
    assert_eq!(before.1, identity(&inputs));
    let updated_format = identity(&format);
    assert_eq!(fs::read_to_string(&inputs).unwrap(), original);
    assert_eq!(fs::read_dir(&state).unwrap().count(), 3);
    run(cmd(), 0);
    let hash = Sha256::digest(b"claim\r\n");
    let row = format!(
        concat!(
            "{{\"claims\": [\"D5.S0.Foo.Claim\"], \"source_path\": \"D5/S0/Foo/Root.lean\", \"utilities\": [",
            "{{\"claimGid\": \"D5/S0/Foo/Claim.c\", \"claimModule\": \"D5.S0.Foo.Claim\", \"claimSelector\": \"c\", ",
            "\"claimSourcePath\": \"D5/S0/Foo/Claim.lean\", \"claimSourceSha256\": \"sha256:{:x}\", ",
            "\"modulePath\": \"D5/S0/Foo/Root.lean\", \"resultGid\": \"D5/S0/Foo/Root.r\", ",
            "\"resultModule\": \"D5.S0.Foo.Root\", \"resultSelector\": \"r\"}}]}}\n"
        ),
        hash
    );
    let full = expected(row.clone());
    assert_eq!(fs::read_to_string(&inputs).unwrap(), full);
    assert_eq!(fs::read_to_string(&previous).unwrap(), original);
    assert_eq!(fs::read(&foreign).unwrap(), b"foreign");
    assert_eq!(identity(&format), updated_format);
    // The guarded reader supplies both files. The ordinary worker must
    // ignore even valid ambient paths to the same scoped observations.
    let scope = d.0.join("scope.json");
    let utilities = d.0.join("utilities.json");
    let selected = json!({"module":"D5.S0.Foo.Root","source_path":root});
    let selection = json!({"modules":[selected]});
    let record: Value = serde_json::from_str(&row).unwrap();
    let obligation = &record["utilities"][0];
    fs::write(&scope, selection.to_string()).unwrap();
    fs::write(
        &utilities,
        json!([{"modulePath":claim},obligation]).to_string(),
    )
    .unwrap();
    let scoped = || {
        let mut c = cmd();
        c.arg("--scoped").arg(&scope).arg(&utilities);
        c
    };
    let only = |record: &str| {
        format!(
            "{{\"configs\": [\"z.cfg\", \"a.cfg\", \"b.cfg\"], \"modules\": [\"D5.S0.Foo.Root\"], \"records\": {{\"D5.S0.Foo.Root\": {}}}}}\n",
            json!(record)
        )
    };
    run(scoped(), 0);
    assert_eq!(fs::read_to_string(&inputs).unwrap(), only(&row));
    let saved = prior(&inputs);
    for bad in [
        json!({"modules":[]}),
        json!({"modules":[selected,selected]}),
        json!({"modules":[{"module":"D5.S0.Foo.Root","source_path":claim}]}),
        json!({"modules":[{"module":"Unknown","source_path":root}]}),
    ] {
        fs::write(&scope, bad.to_string()).unwrap();
        assert!(run(scoped(), 1).contains("membership"));
        assert_eq!(prior(&inputs), saved);
    }
    fs::write(&scope, selection.to_string()).unwrap();
    let mut stale = obligation.clone();
    stale["claimSourceSha256"] = json!(format!("sha256:{}", "0".repeat(64)));
    fs::write(&utilities, json!([stale, obligation]).to_string()).unwrap();
    assert!(run(scoped(), 1).contains("stale authoritative claim source"));
    assert_eq!(prior(&inputs), saved);
    fs::write(
        &utilities,
        r#"[{"modulePath":"other","modulePath":"root"}]"#,
    )
    .unwrap();
    assert!(run(scoped(), 1).contains("duplicate JSON field"));
    assert_eq!(prior(&inputs), saved);
    for bad in [
        json!([obligation, obligation]),
        json!([stale]),
        json!([{"modulePath":root}]),
        json!({}),
    ] {
        fs::write(&utilities, bad.to_string()).unwrap();
        run(scoped(), 1);
        assert_eq!(prior(&inputs), saved);
    }
    fs::remove_file(&utilities).unwrap();
    run(scoped(), 1);
    let mut missing = cmd();
    missing.arg("--scoped").arg(&scope);
    run(missing, 1);
    symlink(&scope, &utilities).unwrap();
    run(scoped(), 1);
    fs::remove_file(&utilities).unwrap();
    assert_eq!(prior(&inputs), saved);
    fs::write(&utilities, "[]").unwrap();
    run(scoped(), 0);
    assert_eq!(fs::read_to_string(&inputs).unwrap(), only(&plain(root)));
    let mut worker = cmd();
    worker
        .env("STRATALINT_INSPECTOR_SCOPE_FILE", &scope)
        .env("STRATALINT_INSPECTOR_UTILITY_INPUT", &utilities);
    run(worker, 0);
    assert_eq!(fs::read_to_string(&inputs).unwrap(), full);
    assert_eq!(identity(&format), updated_format);
    assert_eq!(fs::read_to_string(&previous).unwrap(), original);
    fs::remove_file(&inputs).unwrap();
    symlink(&previous, &inputs).unwrap();
    run(cmd(), 1);
    assert_eq!(fs::read_to_string(&previous).unwrap(), original);
    fs::remove_file(&inputs).unwrap();
    d.file(root, "");
    run(cmd(), 0);
    assert_eq!(fs::read_to_string(inputs).unwrap(), original);
}

fn capture_report_workspace() {
    let d = fixture("report-workspace");
    let run = |args: &[&str], ok: bool| {
        let out = command(&d, "report-utility-workspace")
            .args(args)
            .output()
            .unwrap();
        assert_eq!(out.status.success(), ok, "{out:?}");
        if !ok {
            assert!(out.stdout.is_empty());
            return Value::Null;
        }
        serde_json::from_slice(&out.stdout).unwrap()
    };
    let header = |fields: &str| {
        format!(
            "/- GID: D5/S0/Foo/Test\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis={fields}\n   digest: value -/\n"
        )
    };
    fs::create_dir_all(d.0.join("D5/S0/Foo")).unwrap();
    fs::create_dir(d.0.join("Reg")).unwrap();
    let root = "D5/S0/Foo/Root.lean";
    let claim = "D5/S0/Foo/Claim.lean";
    d.file(
        "workspace-index",
        format!("100644 {SOURCE} 0\t{root}\x00100644 {SOURCE} 0\t{claim}\0"),
    );
    d.file(
        "workspace-others",
        "D5/S0/Foo/Input.lean\0D5/S0/Foo/Child.lean\0Reg/Proof.lean\0",
    );
    d.file(claim, "new bytes\r\n");
    d.file("D5/Ignore.lean", [255]);
    d.file(root,header("consumer=D5/S0/Foo/Input.x")+"module\n/- /- import D5.Fake -/ -/\npublic meta import all Reg.\u{ab}Proof\u{bb}\nimport Mathlib\ndef z := \"import D5.Missing\"\n");
    d.file(
        "D5/S0/Foo/Input.lean",
        header("consumer=D5/S0/Foo/Absent.x"),
    );
    d.file("Reg/Proof.lean", "import D5.S0.Foo.Child\n");
    d.file(
        "D5/S0/Foo/Child.lean",
        header("refutes=task:D5-T0001; result=D5/S0/Foo/Other.x; claim=D5/S0/Foo/Claim.c")
            + "import D5.S0.Foo.Root\n",
    );
    let args = ["--targets", "D5.S0.Foo.Root D5.S0.Foo.Root"];
    let original = fs::read(d.0.join(root)).unwrap();
    let scoped = run(&args, true);
    assert_eq!(
        scoped["modules"],
        json!([
            "D5.S0.Foo.Child",
            "D5.S0.Foo.Claim",
            "D5.S0.Foo.Input",
            "D5.S0.Foo.Root",
            "Reg.Proof"
        ])
    );
    assert_eq!(
        scoped["utilities"]["D5/S0/Foo/Child.lean"]["claimSourceSha256"],
        format!("sha256:{:x}", Sha256::digest(b"new bytes\r\n"))
    );
    d.file("workspace-prefix", "D5/\n");
    run(&args, false);
    fs::remove_file(d.0.join("workspace-prefix")).unwrap();
    assert_eq!(run(&args, true), scoped);
    for bad in [
        "",
        "Reg.Missing",
        "D5.S0.Foo.Input",
        "D5.S0.Foo.Child",
        "Mathlib",
        "../",
    ] {
        run(&["--targets", bad], false);
    }
    for invalid in [
        "import Reg.Bad",
        "import Trureturing",
        "import",
        "/- open",
        "import D5.\u{ab}Broken",
    ] {
        d.file(root, invalid);
        run(&args, false);
    }
    d.file(root, "import Reg.Proof");
    fs::remove_file(d.0.join(claim)).unwrap();
    run(&args, false);
    std::os::unix::fs::symlink("Root.lean", d.0.join(claim)).unwrap();
    run(&args, false);
    fs::remove_file(d.0.join(claim)).unwrap();
    d.file(claim, "new bytes\r\n");
    d.file(root, original);
    assert_eq!(run(&args, true), scoped);
}

// Exercise the real catalog command with only Git and curl on PATH.
// The child processes are links to this test binary, never freshly written scripts.
fn catalog_requires_no_python_and_never_creates_on_interruption() {
    for (case, code, requests, reason) in [
        ("interrupted", 1, "GET\n", "GitHub connection interrupted"),
        ("denied", 1, "GET\n", "HTTP 403"),
        ("new", 0, "GET\nPOST\n", ""),
    ] {
        let d = Fixture::new(case);
        for name in ["git", "curl"] {
            symlink(env::current_exe().unwrap(), d.0.join(name)).unwrap();
        }
        let output = command(&d, "open-release-catalog")
            .args(["--repository", "."])
            .env("CATALOG_CASE", case)
            .env("GH_TOKEN", "fixture-secret")
            .env("GITHUB_TOKEN", "lower-precedence")
            .output()
            .unwrap();
        for stream in [&output.stdout, &output.stderr] {
            let text = String::from_utf8_lossy(stream);
            assert!(
                !text.contains("fixture-secret") && !text.contains("lower-precedence"),
                "{case} exposed a fixture credential"
            );
        }
        let stderr = String::from_utf8(output.stderr).unwrap();
        let stages = fs::read_to_string(d.0.join("stages")).unwrap_or_default();
        let trace = fs::read_to_string(d.0.join("requests")).unwrap_or_else(|e| {
            panic!("{case} missing requests ({e}), stages {stages:?}, stderr {stderr}")
        });
        assert_eq!(
            output.status.code(),
            Some(code),
            "{case} {stages:?} {stderr}"
        );
        assert_eq!(trace, requests, "{case} {stages:?} {stderr}");
        let expected = format!(
            "git\n{}",
            "curl\nauthorized\n".repeat(requests.lines().count())
        );
        assert_eq!(stages, expected, "{case} {stderr}");
        assert!(stderr.contains(reason), "{case} {stderr}");
        assert_eq!(output.stdout.is_empty(), code != 0, "{case}");
    }
}

fn catalog_curl(args: &[&str]) {
    append("stages", "curl");
    assert!(env::var_os("GH_TOKEN").is_none() && env::var_os("GITHUB_TOKEN").is_none());
    assert!(
        !args
            .iter()
            .any(|s| s.contains("fixture-secret") || s.contains("lower-precedence"))
    );
    let mut auth = String::new();
    io::stdin().read_to_string(&mut auth).unwrap();
    assert!(auth == "Authorization: Bearer fixture-secret\n");
    append("stages", "authorized");
    let method = args.windows(2).find(|a| a[0] == "--request").unwrap()[1];
    append("requests", method);
    match (env::var("CATALOG_CASE").unwrap().as_str(), method) {
        ("interrupted", "GET") => process::exit(18),
        ("denied", "GET") => print!("HTTP/2 403\r\n\r\n{{\"message\":\"denied\"}}"),
        ("new", "GET") => print!("HTTP/2 404\r\n\r\n{{\"status\":\"404\"}}"),
        ("new", "POST") => {
            let release = json!({"id":7,"tag_name":format!("lean-modules-{SOURCE}"),"draft":false,"assets":[]});
            print!("HTTP/2 201\r\n\r\n{release}");
        }
        _ => panic!("unexpected catalog request"),
    }
}

fn git(args: &[&str]) {
    let replay = fs::read_to_string("replay-case").ok();
    let head = if env::var_os("MOVE_AFTER_MISS").is_some() && !Path::new("first-lookup").exists() {
        "9876543210abcdef9876543210abcdef98765432"
    } else {
        SOURCE
    };
    match args {
        ["rev-parse", "--show-prefix"] if Path::new("workspace-prefix").exists() => {
            send("workspace-prefix")
        }
        ["rev-parse", "--show-prefix"] => println!(),
        [
            "--no-optional-locks",
            "ls-files",
            "-z",
            "--full-name",
            flags @ ..,
        ] => {
            let (options, paths) = flags.split_at(flags.iter().position(|x| *x == "--").unwrap());
            assert!(matches!(
                paths,
                ["--", "D5", "Trureturing.lean", ":(glob)Meta/*"]
                    | ["--", "D5", "Trureturing.lean", ":(glob)Meta/*", "Reg"]
            ));
            if env::var_os("EXPECT_FULL_INVENTORY").is_some() {
                assert_eq!(paths, ["--", "D5", "Trureturing.lean", ":(glob)Meta/*"]);
            }
            if Path::new("workspace-index").exists() {
                return match options {
                    ["--stage"] => send("workspace-index"),
                    ["--others", "--exclude-standard"] => send("workspace-others"),
                    _ => panic!("unexpected inventory options {options:?}"),
                };
            }
            match options {
                ["--stage"] if env::var_os("RESTORE_CASE").is_some() => {
                    print!("100644 {SOURCE} 0\tD5/Root.lean\0");
                    print!("100644 {SOURCE} 0\t{}\0", restore::FILE);
                }
                ["--stage"] => print!("100644 {SOURCE} 0\tTrureturing.lean\0"),
                ["--others", "--exclude-standard"] => (),
                _ => panic!("unexpected ls-files {args:?}"),
            }
        }
        ["rev-parse", "HEAD"] => println!("{head}"),
        ["rev-parse", "--verify", "HEAD"] => {
            if replay.is_some() {
                append("calls", "checkout");
            }
            println!("{head}");
        }
        [
            "--no-optional-locks",
            "-C",
            ".",
            "rev-parse",
            "--verify",
            "HEAD",
        ] => {
            println!(
                "{}",
                if replay.as_deref() == Some("moved") {
                    "other"
                } else {
                    head
                }
            );
        }
        [
            "--no-optional-locks",
            "-C",
            ".",
            "status",
            "--porcelain=v1",
            "--untracked-files=all",
            "--",
            paths @ ..,
        ] => {
            assert!(paths.contains(&"*.lean") && paths.contains(&"lean-report-inputs.json"));
            if let Some(case) = replay {
                assert_eq!(
                    paths,
                    [
                        "*.lean",
                        "lean-toolchain",
                        "*lake-manifest.json",
                        "*lakefile.toml",
                        "Meta/tools-release.json",
                        "Meta/omegamath-release.json",
                        "Meta/omegamath-verifier/mise.toml",
                        "Meta/publication-planner/mise.toml",
                        "lean-report-inputs.json",
                        "src/D5Checks/*.py",
                        "src/OmegaChecks/*.py"
                    ]
                );
                if case == "dirty" || (case == "during-download" && Path::new("calls").exists()) {
                    println!("?? Extra.lean");
                }
            } else if env::var_os("RESTORE_CASE").is_some() {
                if !fs::read("src/Leaf.lean").unwrap().is_empty() {
                    println!(" M src/Leaf.lean");
                }
            } else if !fs::read("Trureturing.lean").unwrap().is_empty() {
                println!(" M Trureturing.lean");
            }
        }
        [
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "D5",
            "Reg",
            "src",
            "Trureturing.lean",
            extra @ ..,
        ] => {
            assert!(matches!(
                extra,
                [] | ["tools/lean-inspector"]
                    | ["tools/lean-inspector", "tools/lean-inspector-interface"]
            ));
            if env::var_os("RESTORE_CASE").is_some() {
                print!("D5/Root.lean\0{}\0src/Leaf.lean\0", restore::FILE);
                if Path::new(restore::CATALOG).is_file() {
                    assert!(extra.is_empty());
                }
            } else if Path::new("tracked").exists() {
                send("tracked");
                if !Path::new("Meta/tools-release.json").exists() {
                    assert_eq!(
                        extra,
                        ["tools/lean-inspector", "tools/lean-inspector-interface"]
                    );
                    print!("tools/lean-inspector/Bound.lean\0");
                } else {
                    assert!(extra.is_empty());
                }
            } else if Path::new("Reg/Two.lean").exists() {
                print!("D5/Root.lean\0D5/Other.lean\0Reg/Two.lean\0src/Leaf.lean\0");
            } else if Path::new("Trureturing.lean").exists() {
                print!("Trureturing.lean\0");
            } else {
                print!("D5/Root.lean\0D5/Other.lean\0src/Leaf.lean\0");
            }
        }
        [
            "-c",
            "protocol.version=2",
            "ls-remote",
            "--tags",
            "https://github.com/the-omega-institute/trureturing.git",
            pattern,
        ] => {
            assert_eq!(
                *pattern,
                if report() {
                    "refs/tags/lean-modules-*-report*"
                } else {
                    "refs/tags/lean-modules-*"
                }
            );
        }
        _ => panic!("unexpected git {args:?}"),
    }
}

fn lean(args: &[&str]) {
    if let ["--run", reader] = args {
        return worker::hashes(reader);
    }
    assert_eq!(args, ["--deps-json", "--stdin"]);
    let mut input = String::new();
    io::stdin().read_to_string(&mut input).unwrap();
    if Path::new("batches").exists() {
        append("batches", &input.lines().count().to_string());
    }
    let mut imports: Vec<_> = input
        .lines()
        .map(|path| {
            let deps = match path {
                "Trureturing.lean" if Path::new("binding").exists() => vec!["Contract"],
                "Trureturing.lean" | "bound/src/Contract.lean" => vec![],
                "D5/Root.lean" if Path::new("parse-error").exists() => {
                    return json!({"errors":["parse"]});
                }
                "D5/Root.lean" => vec!["Leaf", "Init"],
                "Reg/Two.lean" if fs::read_to_string(path).unwrap() == "import Mathlib.Data" => {
                    vec!["Mathlib.Data"]
                }
                "Reg/Two.lean" => vec!["Leaf"],
                name if name.starts_with("D5/Batch") => vec![],
                "D5/Other.lean" | restore::FILE | restore::CATALOG | restore::REGISTRY => {
                    vec!["Init"]
                }
                "src/Leaf.lean"
                    if env::var_os("RESTORE_CASE").is_some()
                        && Path::new(restore::CATALOG).exists() =>
                {
                    vec!["LeanInformationAuditInterface.Contract.Catalog"]
                }
                "src/Leaf.lean" if Path::new("archive-import").exists() => {
                    vec!["Archive.Z", "Mathlib.Data", "Archive.A", "Archive.Z"]
                }
                "src/Leaf.lean" if Path::new("omega-import").exists() => vec!["OmegaMath"],
                "src/Leaf.lean" if Path::new("cycle").exists() => vec!["D5.Root"],
                "src/Leaf.lean" => vec!["Mathlib.Data"],
                _ => panic!("unexpected Lean input {path}"),
            };
            let modules: Vec<_> = deps.iter().map(|m| json!({"module":m})).collect();
            json!({"errors":[],"result":{"imports":modules}})
        })
        .collect();
    if Path::new("truncate").exists() {
        imports.pop();
    }
    println!("{}", json!({"imports":imports}));
}

fn mise(args: &[&str]) {
    let cwd = env::current_dir().unwrap();
    let root = cwd.to_str().unwrap();
    let config = env::var("MISE_OVERRIDE_CONFIG_FILENAMES").unwrap();
    let ceiling = env::var("MISE_CEILING_PATHS").unwrap();
    if config == "reg-interface.toml" {
        assert_eq!(ceiling, format!("{root}/.config/mise"));
        assert_eq!(
            args,
            [
                "-C",
                &format!("{ceiling}/conf.d"),
                "which",
                "trureturing-interface-inventory",
                "--tool",
                "http:trureturing-interface-inventory"
            ]
        );
        append("visits", "mise");
        println!("{root}/inventory");
        return;
    }
    assert_eq!(config, "mise.toml");
    assert_eq!(ceiling, format!("{root}/Meta"));
    for suffix in ["HOST", "FILES", "PACKAGE"] {
        assert!(env::var_os(format!("TRURETURING_CACHE_RUNTIME_{suffix}")).is_none());
    }
    let profile = format!("{ceiling}/checkpoint-workspace");
    let tool = "http:trureturing-compiled-judge-runtime";
    let driver = "trureturing-compiled-judge-runtime";
    if args
        == [
            "-C",
            &profile,
            "exec",
            tool,
            "--",
            driver,
            "--host-root",
            root,
            "register-workspace",
        ]
    {
        append("registrations", "registered");
        if env::var("FAIL_REGISTER").as_deref() == Ok("1") {
            process::exit(1)
        }
    } else {
        assert_eq!(
            args,
            ["-q", "-C", &profile, "which", "--tool", tool, driver]
        );
        println!("{root}/workspace-runtime");
    }
}

fn report() -> bool {
    env::var("INPUT_KIND").as_deref() == Ok("report")
}

fn node(args: &[&str]) {
    match args {
        [
            ".github/actions/lean-cache-shards/run.mjs",
            "compiler-cache-list",
            "unit",
            path,
        ] => {
            let inventory = if env::var_os("TRACE_COMPILER_RESUME").is_some() {
                "resume-cache-units"
            } else {
                "receipt-units"
            };
            if Path::new(inventory).exists() {
                fs::copy(inventory, path).unwrap();
            } else {
                fs::write(path, "[]").unwrap();
            }
        }
        [
            ".github/actions/lean-cache-shards/run.mjs",
            "compiler-cache-put",
            "catalog",
            id,
            sha,
            len,
            path,
        ] => {
            let bytes = fs::read(path).unwrap();
            assert_eq!(id, sha);
            assert_eq!(*sha, digest(&bytes));
            assert_eq!(*len, bytes.len().to_string());
            if env::var("INTERRUPT").as_deref() == Ok("catalog") {
                process::exit(9)
            }
            fs::write("catalog", bytes).unwrap();
            append("writes", "catalog");
        }
        [
            ".github/actions/lean-cache-shards/run.mjs",
            op,
            "unit",
            id,
            rest @ ..,
        ] => worker::cache(op, id, rest),
        _ => panic!("unexpected node {args:?}"),
    }
}

fn gh(args: &[&str]) {
    assert_eq!(env::var("GH_HOST").unwrap(), "github.com");
    assert_eq!(env::var("GH_PROMPT_DISABLED").unwrap(), "1");
    let tag = format!("lean-modules-{SOURCE}");
    let report_tag = format!("{tag}-report");
    match args {
        ["release", "upload", target, "-R", REPO, path] => {
            let name = Path::new(path).file_name().unwrap().to_str().unwrap();
            if report() {
                assert_eq!(*target, report_tag);
                assert_eq!(name, LAYOUT);
                fs::copy(path, LAYOUT).unwrap();
                fs::copy("stored", "current").unwrap();
                append("writes", "upload");
            } else {
                assert_eq!(*target, tag);
                assert!(matches!(name, LAYOUT | PLAN));
                if env::var("INTERRUPT").as_deref() == Ok(name) {
                    process::exit(9);
                }
                fs::copy(path, name).unwrap();
                append("writes", name);
            }
        }
        ["api", "graphql", "-f", query] if query.contains("lean-modules-") => {
            print!("{}", page(json!([]), false))
        }
        ["api", "graphql", "-f", query, "-f", prefix, cursor @ ..] => {
            assert!(query.contains("query:$prefix") && query.contains("after:$cursor"));
            let (base, _, locked) = addresses();
            let domain = if Path::new("Reg/lake-manifest.json").exists() {
                locked
            } else {
                base
            };
            assert_eq!(*prefix, format!("prefix=lean-checkpoint-v1-{domain}-"));
            let name = match cursor {
                [] => "first",
                ["-f", "cursor=more"] => "second",
                _ => panic!("unexpected cursor"),
            };
            append("calls", name);
            send(name);
        }
        ["api", "--allow-escape-sequences", uri, tail @ ..] => {
            let path = uri.strip_prefix(&format!("repos/{REPO}/")).unwrap();
            if Path::new("worker-assets").exists() && path.starts_with("releases/") {
                return worker::release(path, tail, &tag);
            }
            if path.starts_with("releases/assets/") {
                assert_eq!(tail, ["-H", "Accept: application/octet-stream"]);
            } else {
                assert!(tail.is_empty());
            }
            if path.starts_with("releases/") {
                if let Ok(case) = env::var("RESTORE_CASE") {
                    return restore::release(&case, path, &tag, &report_tag);
                }
            }
            if Path::new("receipt-units").exists() {
                if path == format!("git/matching-refs/tags/{tag}-part-") {
                    send("receipt-tags");
                } else {
                    assert_eq!(path, format!("releases/tags/{tag}-part-10000009"));
                    send("release");
                }
                return;
            }
            if let Ok(case) = fs::read_to_string("replay-case") {
                append("calls", path);
                if path == format!("releases/tags/{tag}") {
                    match case.as_str() {
                        "absent" | "denied" | "failed" => {
                            let status = match case.as_str() {
                                "absent" => 404,
                                "denied" => 403,
                                _ => 503,
                            };
                            eprintln!("(HTTP {status})");
                            process::exit(1);
                        }
                        _ => send("release"),
                    }
                } else if path == format!("git/ref/tags/{tag}") {
                    send("reference");
                } else {
                    assert_eq!(path, "releases/assets/17");
                    let mut payload = fs::read("saved").unwrap();
                    match case.as_str() {
                        "corrupt" => payload[0] ^= 1,
                        "truncated" => {
                            payload.pop();
                        }
                        "asset-error" => {
                            eprintln!("(HTTP 404)");
                            process::exit(1);
                        }
                        _ => {}
                    }
                    io::stdout().write_all(&payload).unwrap();
                }
                return;
            }
            match path {
                "releases/tags/lean-cache-objects-v1" => {
                    append("calls", "bucket");
                    send("bucket");
                }
                "releases/tags/lean-cache-objects-v1-5" => {
                    append("calls", "child");
                    send("child");
                }
                "releases/assets/41" => send("receipt"),
                "actions/runs/42/attempts/1" => {
                    append("calls", "producer");
                    print!(
                        "{}",
                        json!({"repository":{"full_name":REPO},"event":"schedule","head_branch":"dev","path":".github/workflows/cache-release-publish.yml"})
                    );
                }
                "releases/assets/1" => send(if report() { "index" } else { LAYOUT }),
                "releases/assets/2" => send(if report() { LAYOUT } else { PLAN }),
                "releases/assets/3" if !report() => send("candidate-index.json"),
                _ if path
                    == format!(
                        "git/matching-refs/tags/{}-part-",
                        if report() { &report_tag } else { &tag }
                    ) =>
                {
                    print!("[]")
                }
                _ if path == format!("git/ref/tags/{tag}")
                    || path == format!("git/ref/tags/{report_tag}") =>
                {
                    print!(
                        "{}",
                        json!({"ref":format!("refs/tags/{}",path.rsplit_once('/').unwrap().1),"object":{"type":"commit","sha":SOURCE}})
                    );
                }
                _ if path == format!("releases/tags/{report_tag}") && report() => send("current"),
                _ if path == format!("releases/tags/{tag}") && report() => send("compiler"),
                _ if path == format!("releases/tags/{tag}") => {
                    let mut assets = vec![];
                    if let Ok(first) = fs::read_to_string("first-lookup") {
                        fs::remove_file("first-lookup").unwrap();
                        match first.as_str() {
                            "absent" => {
                                eprintln!("(HTTP 404)");
                                process::exit(1);
                            }
                            "no-asset" => {}
                            "starter" => {
                                assets.push(json!({"id":2,"name":PLAN,"state":"starter","size":0}))
                            }
                            _ => panic!("unexpected first lookup {first}"),
                        }
                    }
                    for (id, name) in [(1, LAYOUT), (2, PLAN), (3, "candidate-index.json")] {
                        if let Ok(bytes) = fs::read(name) {
                            assets.push(json!({"name":name,"id":id,"size":bytes.len(),"state":"uploaded","digest":format!("sha256:{}",digest(&bytes))}));
                        }
                    }
                    print!(
                        "{}",
                        json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":assets})
                    );
                }
                _ => panic!("unexpected API call {path}"),
            }
        }
        _ => panic!("unexpected gh {args:?}"),
    }
}

// Use the production CLI in a protected-publisher fixture with no external commands.
mod compiler_loop {
    use super::*;
    use base64::{Engine, engine::general_purpose::STANDARD};
    use flate2::read::GzDecoder;

    const WORKFLOW: &str = "actions/workflows/ci-lean-generation-compile.yml";

    fn archive(lane: u64) -> Vec<u8> {
        let mut zip = zip::ZipWriter::new(io::Cursor::new(Vec::new()));
        zip.start_file(
            "result.json",
            zip::write::SimpleFileOptions::default()
                .compression_method(zip::CompressionMethod::Stored),
        )
        .unwrap();
        write!(zip, "{}", json!({"lanes":[lane]})).unwrap();
        zip.finish().unwrap().into_inner()
    }

    fn input() -> Value {
        serde_json::from_reader(io::stdin().lock()).unwrap()
    }

    // Incompressible metadata forces the real workflow envelope limit.
    fn large_receipt() -> (String, Value) {
        let key = "a".repeat(64);
        let asset = format!("mathlib-{key}.tar.gz");
        let body: String = (0u32..2048).map(|i| digest(&i.to_be_bytes())).collect();
        let row = json!({"key":asset,"asset":asset,"fingerprint":key,"members":["A"],
            "artifact_kind":"compiler","version":"actions-cache","sha256":"b".repeat(64),
            "bytes":120,"metadata":body});
        (key, row)
    }

    fn upload(args: &[&str], case: &str) {
        let [
            ".github/actions/lean-cache-shards/run.mjs",
            "compiler-receipts-put",
            sha,
            path,
        ] = args
        else {
            panic!("unexpected cache operation {args:?}")
        };
        let data = fs::read(path).unwrap();
        assert_eq!(digest(&data), *sha);
        let (key, receipt) = large_receipt();
        let bundle = json!({"batches":{
            "1":{"phase":"shards","assignment":[0],"receipts":[key]},
            "2":{"phase":"shards","assignment":[1],"receipts":[]}},
            "receipts":{(&key):receipt}});
        assert_eq!(serde_json::from_slice::<Value>(&data).unwrap(), bundle);
        assert!(!Path::new("dispatch.json").exists());
        fs::write("uploaded", data).unwrap();
        append("loop-calls", "upload");
        if case == "upload-failed" {
            process::exit(17);
        }
    }

    fn validate(payload: &Value, case: &str, root: &Path, retry: bool) {
        let matrix = !matches!(case, "single" | "historical");
        let inputs = &payload["inputs"];
        assert_eq!(payload["ref"], "dev");
        assert_eq!(payload["return_run_details"], true);
        assert_eq!(inputs["source"], SOURCE);
        assert_eq!(inputs["parent_run"], "900");
        assert_eq!(inputs["parent_attempt"], "2");
        assert_eq!(inputs["batch"], if retry { "3" } else { "1" });
        if case == "upload" {
            let hash = digest(&fs::read(root.join("uploaded")).unwrap());
            assert_eq!(inputs["bundle"], format!("sha256:{hash}"));
            assert_eq!(inputs["phase"], "matrix");
            let jobs: Value = serde_json::from_str(inputs["assignment"].as_str().unwrap()).unwrap();
            assert_eq!(
                jobs,
                json!([{"batch":1,"phase":"shards"},{"batch":2,"phase":"shards"}])
            );
            return;
        }
        let data = STANDARD
            .decode(
                inputs[if matrix { "bundle" } else { "receipts" }]
                    .as_str()
                    .unwrap(),
            )
            .unwrap();
        let manifest: Value = serde_json::from_reader(GzDecoder::new(&data[..])).unwrap();
        let assignment: Value =
            serde_json::from_str(inputs["assignment"].as_str().unwrap()).unwrap();
        if retry {
            assert_eq!(inputs["phase"], "matrix");
            assert_eq!(assignment, json!([{"batch":3,"phase":"shards"}]));
            assert_eq!(
                manifest,
                json!({"receipts":{},"batches":{
                    "3":{"phase":"shards","assignment":[1],"receipts":[]}
                }})
            );
            return;
        }
        if matrix {
            assert_eq!(inputs["phase"], "matrix");
            assert_eq!(
                assignment,
                json!([{"batch":1,"phase":"shards"},{"batch":2,"phase":"shards"}])
            );
            assert_eq!(
                manifest,
                json!({"receipts":{},"batches":{
                    "1":{"phase":"shards","assignment":[0],"receipts":[]},
                    "2":{"phase":"shards","assignment":[1],"receipts":[]}
                }})
            );
        } else {
            assert_eq!(inputs["phase"], "shards");
            assert_eq!(assignment, json!([0]));
            assert_eq!(manifest, json!({}));
        }
    }

    pub(super) fn mock(name: &str, args: &[&str], case: &str) {
        let root = PathBuf::from(env::var_os("RUNNER_TEMP").unwrap());
        let object = format!("{SOURCE}:.github/actions/lean-cache-shards/run.mjs");
        if name == "git" && args == ["rev-parse", "--verify", "--end-of-options", object.as_str()] {
            append("loop-calls", "source-action");
            match case {
                "missing-source-action" => {
                    eprintln!("fatal: missing Git object {object}");
                    process::exit(128);
                }
                "malformed-source-action" => println!("{}", "g".repeat(40)),
                "historical" => println!("7e79944422d04e2b7f58beae50b513ee6d982d7c"),
                _ => println!("2ce68b529a7f86d586fc9f89bf889e7582d7e9f3"),
            }
            return;
        }
        let profile = root
            .join("release-workflow/Meta/publisher-dispatch")
            .canonicalize()
            .unwrap();
        let matrix = !matches!(case, "single" | "historical");
        let retry = case == "partial" && root.join("retry.json").exists();
        if name == "node" && matches!(case, "upload" | "upload-failed") {
            return upload(args, case);
        }
        if case == "partial" {
            if name == "git" {
                append("loop-calls", "checkout");
                return git(args);
            }
            if name == "node" {
                append("loop-calls", "inventory");
                return node(args);
            }
            if name == "gh" && args.get(2).is_some_and(|arg| arg.starts_with("repos/")) {
                append("loop-calls", "refresh");
                return gh(args);
            }
        }
        if name == "mise" {
            assert_eq!(
                args,
                [
                    "-q",
                    "-C",
                    profile.to_str().unwrap(),
                    "exec",
                    "http:chrono-ci-dispatch",
                    "--",
                    "/usr/bin/which",
                    "chrono-ci"
                ]
            );
            assert_eq!(
                env::var_os("MISE_TRUSTED_CONFIG_PATHS").unwrap(),
                profile.join("mise.toml")
            );
            println!("{}", root.join("chrono-ci").display());
            return;
        }
        if name == "chrono-ci" {
            assert_eq!(env::current_dir().unwrap(), profile);
            assert_eq!(args, ["classify-workflow-dispatch"]);
            let data = input();
            assert_eq!(data["attempt"], 1);
            assert_eq!(data["success"], !matches!(case, "reject" | "interrupted"));
            let action = match case {
                "lost" | "interrupted" => json!({"action":"unknown"}),
                "reject" => json!({"action":"reject","diagnostic":"HTTP 422"}),
                _ => json!({"action":"run","id":if retry {43}else{42}}),
            };
            println!("{action}");
            return;
        }
        assert_eq!(name, "gh");
        let (target, options) = args.split_last().unwrap();
        let endpoint = target.strip_prefix(&format!("repos/{REPO}/")).unwrap();
        append("loop-calls", endpoint);
        if endpoint == format!("{WORKFLOW}/dispatches") {
            assert_eq!(
                options,
                [
                    "api",
                    "--allow-escape-sequences",
                    "--include",
                    "--method",
                    "POST",
                    "--input",
                    "-"
                ]
            );
            let payload = input();
            let retry = case == "partial" && root.join("dispatch.json").exists();
            validate(&payload, case, &root, retry);
            let file = if retry { "retry.json" } else { "dispatch.json" };
            assert!(!root.join(file).exists());
            fs::write(file, payload.to_string()).unwrap();
            match case {
                "partial" if retry => print!("HTTP/2.0 200 OK\r\n\r\n{{\"workflow_run_id\":43}}"),
                "interrupted" => {
                    eprintln!("connection interrupted");
                    process::exit(1);
                }
                "lost" => print!("HTTP/2.0 204 No Content\r\n\r\n"),
                "reject" => {
                    print!("HTTP/2.0 422 Unprocessable Entity\r\n\r\n");
                    process::exit(1)
                }
                _ => print!("HTTP/2.0 200 OK\r\n\r\n{{\"workflow_run_id\":42}}"),
            }
            return;
        }
        let paged = options == ["api", "--allow-escape-sequences", "--paginate", "--slurp"];
        if !paged {
            assert_eq!(options, ["api", "--allow-escape-sequences", "--include"]);
            print!("HTTP/2.0 200 OK\r\n\r\n");
        }
        let response = if endpoint == WORKFLOW {
            json!({"id":11})
        } else if endpoint.starts_with(&format!(
            "{WORKFLOW}/runs?event=workflow_dispatch&branch=dev&per_page=100&created=%3E%3D"
        )) {
            let phase = if matrix { "matrix" } else { "shards" };
            let first = if retry { 3 } else { 1 };
            let row = json!({"repository":{"full_name":REPO},"head_repository":{"full_name":REPO},
                "workflow_id":11,"id":if retry {43}else{42},"event":"workflow_dispatch","display_title":format!("Compiler release 900/2/{first} {phase}"),
                "actor":{"login":"github-actions[bot]"},"head_branch":"dev","run_attempt":if case=="rerun" {2} else {1},
                "status":"completed","conclusion":"success"});
            json!({"workflow_runs":[row]})
        } else if retry && endpoint == "actions/runs/43/attempts/1/jobs?per_page=100" {
            json!({"jobs":[{"id":1003,"run_id":43,"name":"compiler batch 3","run_attempt":1,"status":"completed","conclusion":"success"}]})
        } else if retry && endpoint == "actions/runs/43/artifacts?name=compiler-result-2-3" {
            json!({"artifacts":[{"name":"compiler-result-2-3","id":135,"expired":false,"workflow_run":{"id":43},
                "digest":format!("sha256:{}",digest(&archive(1)))}]})
        } else if retry && endpoint == "actions/artifacts/135/zip" {
            io::stdout().write_all(&archive(1)).unwrap();
            return;
        } else if endpoint == "actions/runs/42/attempts/1/jobs?per_page=100" {
            let jobs: Vec<_> = (1..=2)
                .map(|i| {
                    json!({"id":1000+i,"run_id":42,
                "name":format!("compiler batch {}", if case=="duplicate" {1} else {i}),
                "run_attempt":1,"status":"completed","conclusion":if case=="partial" && i==2 {"failure"}else{"success"}})
                })
                .collect();
            json!({"jobs":jobs})
        } else if let Some(batch) =
            endpoint.strip_prefix("actions/runs/42/artifacts?name=compiler-result-2-")
        {
            if case == "delayed" && batch == "1" && !root.join("listed").exists() {
                fs::write(root.join("listed"), "").unwrap();
                println!("{{\"artifacts\":[]}}");
                return;
            }
            let id = batch.parse::<u64>().unwrap();
            assert!((1..=2).contains(&id));
            let digest = format!(
                "sha256:{:x}",
                Sha256::digest(archive(if case == "wrong-lane" { 9 } else { id - 1 }))
            );
            json!({"artifacts":[{"name":format!("compiler-result-2-{id}"),"id":132+id,"expired":false,
                "digest":digest,"workflow_run":{"id":42}}]})
        } else if matches!(
            endpoint,
            "actions/artifacts/133/zip" | "actions/artifacts/134/zip"
        ) {
            let lane = if matches!(case, "wrong-lane" | "digest") {
                9
            } else {
                u64::from(endpoint.ends_with("134/zip"))
            };
            io::stdout().write_all(&archive(lane)).unwrap();
            return;
        } else {
            panic!("unexpected compiler request {args:?}")
        };
        if paged {
            println!("[{response}]")
        } else {
            println!("{response}")
        }
    }

    pub(super) fn exercise(program: &Path) {
        let mut single_payload = None;
        for (case, error) in [
            ("single", ""),
            ("historical", ""),
            ("matrix", ""),
            ("idle", ""),
            ("unprotected", "protected dev"),
            (
                "missing-source-action",
                "cannot read compiler source action",
            ),
            (
                "malformed-source-action",
                "cannot read compiler source action",
            ),
            ("reject", "HTTP 422"),
            ("rerun", "untrusted compiler workflow run"),
            ("duplicate", "ambiguous or untrusted job"),
            ("wrong-lane", "compiler result differs"),
            ("digest", "archive digest differs"),
            ("lost", ""),
            ("upload", ""),
            ("upload-failed", "compiler receipt upload failed"),
            ("partial", ""),
            ("delayed", ""),
            ("interrupted", ""),
        ] {
            let d = fixture("compiler-loop");
            symlink(env::current_exe().unwrap(), d.0.join("chrono-ci")).unwrap();
            if case == "single" {
                fs::create_dir(d.0.join("controller")).unwrap();
                symlink("controller", d.0.join("release-workflow")).unwrap();
            }
            fs::create_dir_all(d.0.join("release-workflow/Meta/publisher-dispatch")).unwrap();
            d.file("release-workflow/Meta/publisher-dispatch/mise.toml", "");
            fs::create_dir(d.0.join("compiler-resume")).unwrap();
            let mut plan = json!({"source":SOURCE,"kind":"compiler","version":format!("lean-modules-{SOURCE}"),
                "compiler_dag":{"units":{}},"lanes":[["A"],["B"]],"shards":{"A":{"members":[]},"B":{"members":[]}}});
            if case == "partial" {
                plan["schema"] = json!("lean-module-shards-v1");
                plan["mathlib"] = json!("mathlib");
                plan["inherited"] = json!({});
                plan["compiler_dag"] =
                    json!({"units":{},"coherent":true,"seeds":{"owners":{},"rows":{}}});
                for name in ["A", "B"] {
                    plan["compiler_dag"]["seeds"]["owners"][name] = json!(name);
                    plan["compiler_dag"]["seeds"]["rows"][name] = json!({"sha256":"c".repeat(64)});
                    let key = format!("mathlib-{name}.tar.gz");
                    plan["targets"][name] = json!({"shard":name,"key":name});
                    plan["shards"][name] = json!({"key":key,"asset":key,"members":[name],"fingerprint":"b".repeat(64)});
                }
                d.file("Trureturing.lean", "");
                d.file(
                    "release",
                    json!({"tag_name":plan["version"],"draft":false,"assets":[]}).to_string(),
                );
            }
            let (lanes, deps) = match case {
                "idle" => (json!([]), json!({})),
                "single" | "historical" => (json!([0]), json!({"0":[]})),
                _ => (json!([0, 1]), json!({"0":[],"1":[]})),
            };
            let mut pending = json!({"units":[],"receipts":{},"lanes":lanes,"lane_units":deps});
            if matches!(case, "upload" | "upload-failed") {
                let (key, row) = large_receipt();
                let mut unit = row.clone();
                unit.as_object_mut().unwrap().remove("metadata");
                unit["deps"] = json!([]);
                unit["rank"] = json!(0);
                plan["compiler_dag"]["units"][&key] = unit;
                plan["shards"]["A"]["members"] = json!(["A"]);
                pending["receipts"][&key] = row;
                pending["units"] = json!([key]);
                pending["lane_units"]["0"] = json!([key]);
            }
            let plan_path = d.file("compiler-resume/module-plan.json", plan.to_string());
            let pending_path = d.file("compiler-resume/pending.json", pending.to_string());
            let mut cmd = publication_with(&d, "coordinate-compiler", "compiler", program);
            cmd.env("TRACE_COMPILER_LOOP", case)
                .env("GITHUB_RUN_ID", "900")
                .env("GITHUB_RUN_ATTEMPT", "2")
                .env("GITHUB_STEP_SUMMARY", d.0.join("summary"))
                .env(
                    "COMPILER_DISPATCH_MATRICES",
                    if case == "single" { "false" } else { "true" },
                );
            if case == "unprotected" {
                cmd.env("GITHUB_REF_PROTECTED", "false");
            }
            let result = cmd.output().unwrap();
            let stderr = String::from_utf8_lossy(&result.stderr);
            let stdout = String::from_utf8_lossy(&result.stdout);
            let trace = fs::read_to_string(d.0.join("loop-calls")).unwrap_or_default();
            assert_eq!(
                result.status.success(),
                error.is_empty(),
                "{case}: {stderr} {stdout} {trace}"
            );
            assert!(stderr.contains(error), "{case}: {stderr}");
            let source_reads: Vec<_> = trace
                .lines()
                .enumerate()
                .filter_map(|(index, call)| (call == "source-action").then_some(index))
                .collect();
            let expected_reads: &[usize] = if matches!(case, "unprotected" | "idle" | "single") {
                &[]
            } else {
                &[0]
            };
            assert_eq!(source_reads.as_slice(), expected_reads, "{case}: {trace}");
            if case == "unprotected" {
                assert!(trace.is_empty() && !d.0.join("summary").exists());
                continue;
            }
            let summary = fs::read_to_string(d.0.join("summary")).unwrap();
            let state = if error.is_empty() {
                "complete"
            } else {
                "failed"
            };
            assert!(
                summary.contains(&format!("Compiler scheduling {state} ")),
                "{case}: {summary}"
            );
            if matches!(case, "missing-source-action" | "malformed-source-action") {
                assert_eq!(result.status.code(), Some(1));
                assert_eq!(trace, "source-action\n", "{case}: {trace}");
                for file in ["dispatch.json", "retry.json", "uploaded", "outputs"] {
                    assert!(!d.0.join(file).exists(), "{case}: unexpected {file}");
                }
                assert_eq!(fs::read_to_string(plan_path).unwrap(), plan.to_string());
                assert_eq!(
                    fs::read_to_string(pending_path).unwrap(),
                    pending.to_string()
                );
                continue;
            }
            if case == "idle" {
                assert!(trace.is_empty());
                continue;
            }
            if case == "upload-failed" {
                assert_eq!(trace, format!("source-action\n{WORKFLOW}\nupload\n"));
                assert!(d.0.join("uploaded").is_file());
                assert!(!d.0.join("dispatch.json").exists());
                continue;
            }
            assert_eq!(
                trace.matches("/dispatches").count(),
                if case == "partial" { 2 } else { 1 },
                "{case}: {trace}"
            );
            let payload: Value =
                serde_json::from_slice(&fs::read(d.0.join("dispatch.json")).unwrap()).unwrap();
            validate(&payload, case, &d.0, false);
            match case {
                "single" => single_payload = Some(payload),
                "historical" => assert_eq!(single_payload.as_ref(), Some(&payload)),
                _ => {}
            }
            if case == "partial" {
                let before = trace.rsplit_once("/dispatches").unwrap().0;
                assert!(
                    before.contains("checkout") && before.contains("refresh"),
                    "{trace}"
                );
                assert!(stderr.contains("Compiler run 42 ended failure, 1 of 1 inputs remain"));
                validate(
                    &serde_json::from_slice(&fs::read(d.0.join("retry.json")).unwrap()).unwrap(),
                    case,
                    &d.0,
                    true,
                );
            }
            if case == "delayed" {
                assert_eq!(
                    trace.matches("artifacts?name=compiler-result-2-1").count(),
                    2
                );
                assert_eq!(trace.matches("artifacts/133/zip").count(), 1);
            }
            if case == "reject" {
                assert!(!trace.contains("/runs?"));
            }
            if error.is_empty() {
                if matches!(case, "single" | "historical") {
                    let artifacts: Vec<_> = trace
                        .lines()
                        .filter(|call| call.contains("/artifacts"))
                        .collect();
                    assert_eq!(
                        artifacts,
                        [
                            "actions/runs/42/artifacts?name=compiler-result-2-1",
                            "actions/artifacts/133/zip",
                        ],
                        "{case}: {trace}"
                    );
                } else {
                    assert_eq!(trace.matches("/zip").count(), 2, "{case}: {trace}");
                }
                assert_eq!(
                    trace.matches("/runs?").count(),
                    if matches!(case, "lost" | "interrupted" | "partial") {
                        2
                    } else {
                        1
                    }
                );
                assert!(summary.contains("2/2"), "{summary}");
            }
        }
    }
}

fn main() {
    let argv: Vec<_> = env::args_os().collect();
    let name = Path::new(&argv[0]).file_name().unwrap().to_str().unwrap();
    match &argv[1..] {
        [option, program]
            if name.starts_with("compiler_checkout-") && option == "--installed-resume" =>
        {
            let program = Path::new(program);
            assert!(program.is_absolute() && program.is_file(), "{program:?}");
            compiler_loop::exercise(program);
            pending_compiler_lanes(program);
            println!("Installed compiler pending lanes, resume preparation and scheduling passed");
            return;
        }
        _ => {}
    }
    let args: Vec<_> = argv[1..].iter().map(|arg| arg.to_str().unwrap()).collect();
    if let Ok(case) = env::var("TRACE_COMPILER_LOOP") {
        return compiler_loop::mock(name, &args, &case);
    }
    if env::var_os("TRACE_COMPILER_RESUME").is_some() && matches!(name, "git" | "gh" | "node") {
        append("resume-calls", name);
    }
    match name {
        "inspector" => inspector::inspector(&args),
        "git" if env::var_os("CATALOG_CASE").is_some() => {
            append("stages", "git");
            assert_eq!(args, ["rev-parse", "HEAD"]);
            git(&args);
        }
        "curl" => catalog_curl(&args),
        "git" => git(&args),
        "lean" => lean(&args),
        "node" => node(&args),
        "gh" => gh(&args),
        "bash" => worker::build(&args),
        restore::DRIVER => restore::checks(&args),
        "lake" => worker::plugin(&args),
        "stager" => worker::stage(&args),
        "mise" => mise(&args),
        "inventory" => {
            assert_eq!(args, [env::current_dir().unwrap().to_str().unwrap()]);
            append("visits", "inventory");
            send("binding");
            if Path::new("inventory-error").exists() {
                process::exit(1)
            }
        }
        name if name.starts_with("compiler_checkout-") => {
            if let ["--installed-plan", program] = args.as_slice() {
                let binary = Path::new(program);
                assert!(binary.is_absolute() && binary.is_file());
                plan_action(program);
                restore::report_pair(program);
                println!(
                    "Installed module plan replay, cold planning, Report checkout and pairing passed"
                );
                return;
            }
            if let ["--report-companion", program] = args.as_slice() {
                let binary = Path::new(program);
                assert!(binary.is_absolute() && binary.is_file());
                assert_eq!(
                    binary.file_name().unwrap(),
                    "trureturing-compiler-publication"
                );
                inspector_prepare(program);
                inspector::exercise(program);
                worker::report_shard(program);
                println!("Installed Report preparation, batch and shard passed");
                return;
            }
            assert!(
                args.is_empty(),
                "unexpected checkout test arguments: {args:?}"
            );
            catalog_requires_no_python_and_never_creates_on_interruption();
            println!("Catalog interruption, refusal and creation passed");
            restore::exercise();
            native_source();
            compiler_loop::exercise(Path::new(PUBLISHER));
            pending_compiler_lanes(Path::new(PUBLISHER));
            worker::exercise();
            compiler_unit_receipts();
            replay_saved_compiler_plan(PUBLISHER, "replay-compiler-plan");
            bound_interface_keys();
            compiler_source_keys();
            module_inventory();
            report_registry_inputs();
            let publisher = PUBLISHER;
            inspector_prepare(publisher);
            inspector::exercise(publisher);
            capture_report_workspace();
            checkout_report_targets();
            plan_report_checkout(publisher, "plan-report-checkout");
            plan_action(publisher);
            let cases = [
                "unavailable",
                "no-contract",
                "no-loader",
                "lock",
                "require",
                "scoped",
                "other",
                "empty",
                "hit",
                "cursor",
                "missing",
                "changed",
            ];
            for mode in cases {
                compiler_checkout_with_history(mode);
            }
            println!(
                "Module inventory, source keys, published compiler and Report restores, Inspector preparation, scoped workspace, target projection, report checkout, {} compiler history cases, 20 replay cases, module plan action, shard batches, compiler resume preparation, unit receipts and compiler workers passed",
                cases.len()
            );
        }
        name => panic!("unexpected command {name}"),
    }
}
