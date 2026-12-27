#![cfg(not(verus_keep_ghost))]

//! Exercise the publication binary with a private PATH containing only Rust mocks.
#[path = "fixtures/checkout.rs"]
mod checkout;
#[path = "fixtures/worker.rs"]
mod worker;

use checkout::Fixture;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    io::{self, Read, Write},
    os::unix::fs::symlink,
    path::{Path, PathBuf},
    process::{self, Command},
};

const REPO: &str = "the-omega-institute/trureturing";
const SOURCE: &str = "1234567890abcdef1234567890abcdef12345678";
const PLAN: &str = "compiler-plan-v2.json";
const LAYOUT: &str = "publication-layout.json";

fn fixture(case: &str) -> Fixture {
    let d = Fixture::new(case);
    for name in ["git", "gh", "node", "lean", "mise", "inventory"] {
        symlink(env::current_exe().unwrap(), d.0.join(name)).unwrap();
    }
    d
}

fn command(d: &Fixture, op: &str) -> Command {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiler-publication"));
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
    assert_eq!(data.as_object().unwrap().len(), 2);
    assert!(data["modules"].is_object() && data["targets"].is_object());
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

fn compiler_source_keys() {
    let d = fixture("compiler-keys");
    checkout::sources(&d);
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
    let workflow = if kind == "compiler" {
        "cache"
    } else {
        "report"
    };
    let mut cmd = command(d, op);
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

fn plan_report_checkout() {
    for pending in [true, false] {
        let d = fixture(if pending {
            "pending-checkout"
        } else {
            "complete-checkout"
        });
        let source = SOURCE;
        let (tag, rev, root) = plan_checkout_source(&d, pending);
        let command = |op: &str| publication(&d, op, "report");
        let keys = command("compiler-source-keys").output().unwrap();
        let targets = key_output(&keys)["targets"].take();
        let index=json!({"schema":"lean-module-shards-v1","kind":"compiler","source":source,"version":tag,"mathlib":rev,
            "targets":{"Trureturing":{"shard":"A","key":targets["Trureturing"]["key"]}},
            "shards":{"A":{"key":"k","members":["Trureturing"],"version":tag,
                "asset":"A.tar.gz","sha256":"c".repeat(64),"bytes":32}}}).to_string();
        d.file("index", &index);
        let asset = |id: u8, name: &str, data: &str| {
            json!({"id":id,"name":name,"state":"uploaded","size":data.len(),
            "digest":format!("sha256:{:x}",Sha256::digest(data.as_bytes()))})
        };
        let mut item = asset(1, "index.json", &index);
        item["label"] = json!("verified-compiler-index");
        d.file(
            "compiler",
            json!({"tag_name":tag,"draft":false,"prerelease":false,"assets":[item]}).to_string(),
        );
        if !pending {
            let select = |roots: &str| {
                command("select-published-compiler")
                    .arg(&tag)
                    .arg(d.file("roots", roots))
                    .output()
                    .unwrap()
            };
            let missing = select("Missing");
            assert_eq!(missing.status.code(), Some(1));
            assert!(missing.stdout.is_empty());
            assert!(
                String::from_utf8_lossy(&missing.stderr).contains("unknown Lean module: Missing")
            );
            let found = select("Trureturing\nTrureturing\n");
            assert!(found.status.success(), "{found:?}");
            let selected: Value = serde_json::from_slice(&found.stdout).unwrap();
            assert_eq!(selected["exact"], json!(["Trureturing"]));
        }
        let catalog = |assets: Value| {
            json!({"tag_name":format!("{tag}-report"),"draft":false,"prerelease":false,"assets":assets}).to_string()
        };
        d.file("current", catalog(json!([])));
        let request=d.file("reference",json!({"targets":targets,"capacity":268435456,"workers":20,"mathlib":rev,"mathlib_version":"v4.35.0"}).to_string());
        let observation = command("observe-report-plan")
            .arg(request)
            .output()
            .unwrap();
        assert!(observation.status.success(), "{observation:?}");
        let expected: Value = serde_json::from_slice(&observation.stdout).unwrap();
        let data = expected["layout"].to_string();
        d.file("expected", &data);
        d.file(
            "stored",
            catalog(json!([asset(2, "publication-layout.json", &data)])),
        );
        let op = "plan-report-checkout";
        if pending {
            check_plan_registration(&d, op, &command);
        }
        let file = d.file("module-plan.json", "old");
        let outputs = d.file("outputs", "");
        let writes = d.file("writes", "");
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
        for _ in 0..2 {
            d.file("outputs", "");
            let out = command(op).output().unwrap();
            assert!(out.status.success(), "{out:?}");
            let n = usize::from(pending);
            assert_eq!(
                serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                json!({"shards":n,"lanes":n})
            );
            assert_eq!(
                fs::read_to_string(&file).unwrap(),
                format!("{}\n", expected["plan"])
            );
            assert_eq!(
                fs::read_to_string(&outputs).unwrap(),
                if pending {
                    "matrix={\"lane\": [0]}\nhas_work=true\n"
                } else {
                    "matrix={\"lane\": []}\nhas_work=false\n"
                }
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

fn pending_compiler_lanes() {
    let dir = fixture("pending-compiler");
    dir.file("Trureturing.lean", "");
    let source = SOURCE;
    let tag = format!("lean-modules-{source}");
    dir.file(
        "release",
        json!({"tag_name":tag,"draft":false,"assets":[]}).to_string(),
    );
    let run = |plan: &Value, resume: bool, success: bool| {
        let mut cmd = command(&dir, "compiler-pending-shards");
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
        let out = command(&dir, "run-compiler-shard-batch")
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
    plan["compiler_dag"]["coherent"] = json!(true);
    let resumed = run(&plan, true, true);
    assert_eq!(resumed["resume_plan"], plan);
    let mut coherent = pending;
    coherent["receipts"] = json!({});
    assert_eq!(resumed["pending"], coherent);
    plan["compiler_dag"]["units"]["A"]["deps"] = json!(["C"]);
    run(&plan, true, false);
    plan["compiler_dag"]["coherent"] = json!(false);
    run(&plan, true, false);
    plan["source"] = json!("b".repeat(40));
    run(&plan, false, false);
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

fn replay_saved_compiler_plan() {
    let source = SOURCE;
    let tag = format!("lean-modules-{source}");
    for (case, code) in [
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
    ] {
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
        let bytes = format!("{plan}\n");
        dir.file("saved", &bytes);
        let mut asset = json!({"name":PLAN,"id":17,"state":"uploaded",
            "size":bytes.len(),"digest":format!("sha256:{:x}",Sha256::digest(bytes.as_bytes()))});
        if matches!(case, "occupied" | "starter") {
            asset["state"] = json!("starter");
        }
        if case == "starter" {
            asset["size"] = json!(0);
        }
        let assets = if case == "no-asset" {
            vec![]
        } else {
            vec![asset]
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
        let result = publication(&dir, "replay-compiler-plan", "compiler")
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
            Some(code),
            "{case}: {}",
            String::from_utf8_lossy(&result.stderr)
        );
        let requests = match case {
            "unprotected" | "bad-capacity" | "dirty" | "moved" => 0,
            "absent" | "failed" => 1,
            "bad-release" | "no-asset" | "starter" | "occupied" => 2,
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
            assert_eq!(result.stdout, bytes.as_bytes());
            assert_eq!(
                fs::read_to_string(output).unwrap(),
                format!("matrix={{\"lane\": []}}\nhas_work={}\n", case != "empty")
            );
        } else {
            assert!(result.stdout.is_empty(), "{case}");
            assert!(fs::read(output).unwrap().is_empty(), "{case}");
        }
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

fn git(args: &[&str]) {
    let replay = fs::read_to_string("replay-case").ok();
    match args {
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
            match options {
                ["--stage"] => print!("100644 {SOURCE} 0\tTrureturing.lean\0"),
                ["--others", "--exclude-standard"] => (),
                _ => panic!("unexpected ls-files {args:?}"),
            }
        }
        ["rev-parse", "HEAD"] | ["rev-parse", "--verify", "HEAD"] => println!("{SOURCE}"),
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
                    SOURCE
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
                        "lean-report-inputs.json",
                        "src/D5Checks/*.py",
                        "src/OmegaChecks/*.py"
                    ]
                );
                if case == "dirty" || (case == "during-download" && Path::new("calls").exists()) {
                    println!("?? Extra.lean");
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
            if Path::new("tracked").exists() {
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
                "Reg/Two.lean" => vec!["Leaf"],
                name if name.starts_with("D5/Batch") => vec![],
                "D5/Other.lean" => vec!["Init"],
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
            if Path::new("receipt-units").exists() {
                fs::copy("receipt-units", path).unwrap();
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
                assert_eq!(fs::read(path).unwrap(), fs::read("expected").unwrap());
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
                        "absent" | "failed" => {
                            eprintln!("(HTTP {})", if case == "absent" { 404 } else { 503 });
                            process::exit(1);
                        }
                        _ => send("release"),
                    }
                } else if path == format!("git/ref/tags/{tag}") {
                    send("reference");
                } else {
                    assert_eq!(path, "releases/assets/17");
                    let mut payload = fs::read("saved").unwrap();
                    if case == "corrupt" {
                        payload[0] ^= 1;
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
                "releases/assets/2" => send(if report() { "expected" } else { PLAN }),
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

fn main() {
    let argv: Vec<_> = env::args().collect();
    let args: Vec<_> = argv[1..].iter().map(String::as_str).collect();
    match Path::new(&argv[0]).file_name().unwrap().to_str().unwrap() {
        "git" => git(&args),
        "lean" => lean(&args),
        "node" => node(&args),
        "gh" => gh(&args),
        "bash" => worker::build(&args),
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
            pending_compiler_lanes();
            worker::exercise();
            compiler_unit_receipts();
            replay_saved_compiler_plan();
            bound_interface_keys();
            compiler_source_keys();
            module_inventory();
            plan_report_checkout();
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
                "Module inventory, source keys, published selection, report checkout, {} compiler history cases, 20 replay cases, shard batches, unit receipts and compiler workers passed",
                cases.len()
            );
        }
        name => panic!("unexpected command {name}"),
    }
}
