//! Drive one installed layer action at a time with a private command directory.
use crate::operation_budget::output_until;
use serde_json::{Value, json};
use std::{
    env, fs,
    os::unix::fs::{DirBuilderExt, symlink},
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

const SETUP: &str = "head\npins\ninstall\nwhich\nlist\n";
const PREFIX: &str = "lean-compile-progress-123-3-";

struct Replay(PathBuf);

impl Drop for Replay {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

impl Replay {
    fn new(commands: &Path) -> Self {
        let root = env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("layer replay {}", uuid::Uuid::new_v4()));
        fs::DirBuilder::new().mode(0o700).create(&root).unwrap();
        let fixture = Self(root);
        let root = &fixture.0;
        for name in ["bin", "runner temp", "products", "saved", ".lake/build"] {
            fs::create_dir_all(root.join(name)).unwrap();
        }
        for name in ["git", "gh", "mise", "bash", "node", "supervisor"] {
            symlink(commands, root.join("bin").join(name)).unwrap();
        }
        fs::write(root.join("artifact sdk.mjs"), "").unwrap();
        fs::write(root.join("pages"), r#"[{"artifacts":[]}]"#).unwrap();
        fs::write(root.join("output"), "existing=yes\n").unwrap();
        fixture
    }

    fn command(&self, binary: &Path, case: &str) -> Command {
        let root = &self.0;
        let mut cmd = Command::new(binary);
        cmd.current_dir(root)
            .env_clear()
            .env("LAYER_COMMANDS", case)
            .env("PATH", root.join("bin"))
            .env("HOME", root)
            .env("TMPDIR", root.join("runner temp"))
            .env("RUNNER_TEMP", root.join("runner temp"))
            .env("GITHUB_WORKSPACE", root)
            .env("GITHUB_OUTPUT", root.join("output"))
            .env("GITHUB_REPOSITORY", "owner/repo")
            .env("GITHUB_REF", "refs/heads/dev")
            .env("GITHUB_SHA", "d".repeat(40))
            .env("GITHUB_RUN_ID", "123")
            .env("GITHUB_RUN_ATTEMPT", "11")
            .env("RUNNER_OS", "Linux")
            .env("RUNNER_ARCH", "ARM64")
            .env("GH_TOKEN", "mock-token")
            .env("STRATALINT_ACCEPT_COLD_BUILD", "1")
            .env(
                "INPUT_SUPERVISOR-PROFILE",
                "build/reg-interface-workflow/Meta/compiler-supervisor",
            )
            .env("INPUT_OPERATION", "build")
            .env("STAGE", "3")
            .arg("layer-action")
            .arg(root.join("bin/node"))
            .arg(root.join("artifact sdk.mjs"));
        cmd
    }

    fn invoke(&self, cmd: &mut Command, success: bool) -> (String, String) {
        let path = self.0.join("events");
        fs::write(&path, "").unwrap();
        let out = output_until(cmd, Instant::now() + Duration::from_secs(30)).unwrap();
        if let Ok(error) = fs::read_to_string(self.0.join("unexpected")) {
            panic!("command assertion failed: {error}\n{out:?}");
        }
        assert_eq!(
            out.status.code(),
            Some(if success { 0 } else { 1 }),
            "{out:?}"
        );
        assert!(success || !out.stderr.is_empty(), "{out:?}");
        let events = fs::read_to_string(path).unwrap();
        for entry in fs::read_dir(self.0.join("runner temp")).unwrap() {
            assert_eq!(entry.unwrap().file_name(), "lean-compile", "{out:?}");
        }
        (String::from_utf8(out.stdout).unwrap(), events)
    }

    fn check(&self, cmd: &mut Command, success: bool, expected: &str) -> String {
        let (stdout, events) = self.invoke(cmd, success);
        assert_eq!(events, expected, "{stdout}");
        stdout
    }

    fn reset_build(&self) {
        let build = self.0.join(".lake/build");
        fs::remove_dir_all(&build).unwrap();
        fs::create_dir(build).unwrap();
    }

    fn pages(&self, pages: Value) {
        fs::write(self.0.join("pages"), pages.to_string()).unwrap();
    }
}

fn artifact(id: u64, suffix: &str) -> Value {
    json!({"id":id, "name":format!("{PREFIX}{suffix}"),"expired":false,
        "digest":format!("sha256:{id:064x}"),"size_in_bytes":123})
}

fn checkpoint(f: &Replay, binary: &Path) {
    // Two saves on either side of the timeout cap. Each fresh mark excludes
    // the previous complete group even while that group remains on disk.
    let rounds = f.check(
        f.command(binary, "rounds").env("GITHUB_RUN_ATTEMPT", "2"),
        true,
        &format!(
            "{SETUP}build 900\nbuild 1800\nnode\n{PREFIX}2-2\n\
            build 900\nbuild 1800\nbuild 3600\nbuild 7200\nbuild 14400\nbuild 21600\n\
            build 21600\nbuild 21600\n{PREFIX}2-10\nbuild 900\neof\n"
        ),
    );
    for id in [82, 30] {
        let bytes =
            f.0.join(format!("saved/{id}/outputs.tar.gz"))
                .metadata()
                .unwrap()
                .len();
        assert!(rounds.contains(&format!(
            "LEAN_LAYER_PROGRESS saved={id} bytes={bytes} stage=3 groups=1"
        )));
    }
    f.reset_build();
    f.check(
        f.command(binary, "later").env("GITHUB_RUN_ATTEMPT", "10"),
        true,
        &format!("{SETUP}build 900\nnode\n{PREFIX}10-1\nbuild 900\neof\n"),
    );
    f.reset_build();

    let first = artifact(82, "2-2");
    for invalid in [
        artifact(3, "02-1"),
        artifact(4, "1-0"),
        artifact(5, "1-1-extra"),
        json!({"name":format!("{PREFIX}2-3"),"id":6,"expired":false,"digest":"sha256:bad"}),
    ] {
        f.pages(json!([{"artifacts":[first]},{"artifacts":[invalid]}]));
        f.check(&mut f.command(binary, "invalid"), false, SETUP);
    }
    f.pages(json!([{"artifacts":[first]}]));
    let download = format!("{SETUP}node\ndownload 82\neof\n");
    f.check(&mut f.command(binary, "mismatch"), false, &download);
    f.check(
        f.command(binary, "identity")
            .env("GITHUB_SHA", "e".repeat(40)),
        false,
        &download,
    );
    assert!(!f.0.join(".lake/build/bin/tool-82").exists());

    // Even a complete, matching archive cannot be restored on another request's receipt.
    f.pages(json!([{"artifacts":[first,artifact(30,"2-10")]}]));
    let (log, events) = f.invoke(&mut f.command(binary, "wrong-seq"), false);
    assert_eq!(
        events.strip_suffix("eof\n").unwrap_or(&events),
        format!("{SETUP}node\ndownload 82\n")
    );
    assert!(!log.contains("LEAN_LAYER_PROGRESS restoring="));
    assert!(!f.0.join(".lake/build/bin/tool-82").exists());

    // Neither artifact ID nor page order agrees with numeric attempt and round.
    // The supervisor checks all three restored files before its next save.
    f.pages(json!([
        {"artifacts":[artifact(54,"10-1"),artifact(30,"2-10"),artifact(77,"11-1"),
            {"name":"lean-compile-progress-123-common-bad","expired":false}]},
        {"artifacts":[artifact(78,"12-1"),{"name":format!("{PREFIX}bad"),"expired":true},first]}
    ]));
    let restored = f.check(
        &mut f.command(binary, "resume"),
        true,
        &format!(
            "{SETUP}node\ndownload 82\ndownload 30\ndownload 54\nbuild 900\n\
                  {PREFIX}11-1\nbuild 900\neof\n"
        ),
    );
    for id in [82, 30, 54] {
        assert!(restored.contains(&format!(
            "LEAN_LAYER_PROGRESS restoring={id} bytes=123 stage=3"
        )));
    }
    assert!(restored.contains("LEAN_LAYER_PROGRESS saved=111 "));
}

fn products(f: &Replay, binary: &Path) {
    let dir = f.0.join("products");
    let upload = |directory: &Path| {
        let mut cmd = f.command(binary, "products");
        cmd.env("INPUT_OPERATION", "upload-current-products")
            .env("CURRENT_PRODUCT_DIR", directory)
            .env_remove("GH_TOKEN")
            .env_remove("STAGE")
            .env_remove("INPUT_SUPERVISOR-PROFILE");
        cmd
    };
    let prefix = "current-omega-product-11";
    let stage = |directory: &Path, batch: &str| {
        let name = format!("{prefix}-{batch}");
        let product = directory.join(&name);
        fs::create_dir(&product).unwrap();
        for file in ["manifest.json", "compiler.tar.gz"] {
            fs::write(product.join(file), &name).unwrap();
        }
    };
    let output = f.0.join("output");
    f.check(&mut upload(&dir), true, "");
    assert_eq!(
        fs::read_to_string(&output).unwrap(),
        format!("existing=yes\nprefix={prefix}\nbatches=[]\n")
    );
    fs::write(&output, "existing=yes\n").unwrap();
    let bad = dir.join("current-omega-product-10-1-2");
    fs::create_dir(&bad).unwrap();
    f.check(&mut upload(&dir), false, "");
    assert_eq!(fs::read_to_string(&output).unwrap(), "existing=yes\n");
    fs::remove_dir(bad).unwrap();
    stage(&dir, "1-9");
    f.check(
        &mut upload(&dir),
        true,
        &format!("node\n{prefix}-1-9\neof\n"),
    );
    assert_eq!(
        fs::read_to_string(&output).unwrap(),
        format!("existing=yes\nprefix={prefix}\nbatches=[]\n")
    );
    fs::write(&output, "existing=yes\n").unwrap();
    for batch in ["3-2", "2-0", "10-1"] {
        stage(&dir, batch);
    }
    f.check(
        &mut upload(&dir),
        true,
        &format!("node\n{prefix}-1-9\n{prefix}-10-1\n{prefix}-2-0\n{prefix}-3-2\neof\n"),
    );
    assert_eq!(
        fs::read_to_string(&output).unwrap(),
        format!("existing=yes\nprefix={prefix}\nbatches=[\"10-1\",\"2-0\"]\n")
    );

    // The first receipt is repeated before the second upload fails. Closing
    // the broken session may race both the second request and the SDK's EOF.
    let duplicate = f.0.join("duplicate");
    fs::create_dir(&duplicate).unwrap();
    stage(&duplicate, "0-1");
    stage(&duplicate, "1-9");
    fs::write(&output, "").unwrap();
    let (_, events) = f.invoke(upload(&duplicate).env("LAYER_COMMANDS", "duplicate"), true);
    let seen = events.strip_suffix("eof\n").unwrap_or(&events);
    let first = format!("node\n{prefix}-0-1\n");
    assert!(
        seen == first || seen == format!("{first}{prefix}-1-9\n"),
        "{events}"
    );
    assert_eq!(
        fs::read_to_string(&output).unwrap(),
        format!("prefix={prefix}\nbatches=[\"0-1\"]\n")
    );

    // The first refusal consumes a slot. The 501st batch stays on the normal build.
    let full = f.0.join("full");
    fs::create_dir(&full).unwrap();
    for n in (1000..=1499).rev() {
        stage(&full, &format!("4-{n}"));
    }
    stage(&full, "1-9");
    fs::write(&output, "").unwrap();
    let mut events = format!("node\n{prefix}-1-9\n");
    let batches: Vec<_> = (1000..=1498).map(|n| format!("4-{n}")).collect();
    for batch in &batches {
        events.push_str(&format!("{prefix}-{batch}\n"));
    }
    events.push_str("eof\n");
    f.check(&mut upload(&full), true, &events);
    assert_eq!(
        fs::read_to_string(output).unwrap(),
        format!("prefix={prefix}\nbatches={}\n", json!(batches))
    );
}

pub(crate) fn run(binary: &Path, commands: &Path) {
    assert!(binary.is_absolute() && commands.is_absolute());
    let f = Replay::new(commands);
    f.check(
        f.command(binary, "invalid")
            .env("INPUT_OPERATION", "interrupt"),
        false,
        "",
    );
    f.check(f.command(binary, "invalid").env("STAGE", "4"), false, "");
    for stage in ["common", "0", "1", "2", "3"] {
        f.check(
            f.command(binary, "success").env("STAGE", stage),
            true,
            &format!("{SETUP}build 900\n"),
        );
    }
    f.check(
        &mut f.command(binary, "failure"),
        false,
        &format!("{SETUP}build 900\n"),
    );
    for case in ["error", "zero"] {
        let log = f.check(
            &mut f.command(binary, case),
            false,
            &format!("{SETUP}build 900\nnode\n{PREFIX}11-1\neof\n"),
        );
        assert!(!log.contains("LEAN_LAYER_PROGRESS saved="));
        f.reset_build();
    }
    checkpoint(&f, binary);
    products(&f, binary);
}
