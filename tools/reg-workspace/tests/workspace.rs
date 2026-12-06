#![cfg(not(verus_keep_ghost))]

use serde_json::{json, Value};
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const WORKSPACES: [&str; 3] = [
    "lean-inspector",
    "lean-inspector-reg",
    "lean-inspector-interface",
];
const MARKER: &str = ".config/mise/conf.d/reg-interface.toml";
const REPOSITORY: &str = "https://github.com/the-omega-institute/trureturing-harness-lean";
const SOURCE: &str = "6d62d51d68b590b4d7aece5cfe095c9bd086d0fc";
const OMEGA: &str = "c64650600c048fead65474535c97ea3586d63c28";

struct Fixture {
    checkout: tempfile::TempDir,
    omega: Value,
    reg: Value,
}

fn inherited(mut package: Value) -> Value {
    package["inherited"] = json!(true);
    package
}

fn write(path: &Path, contents: impl AsRef<[u8]>) {
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(path, contents).unwrap();
}

impl Fixture {
    fn new(omega: bool, reg: bool) -> Self {
        let fixture = Self {
            checkout: tempfile::tempdir().unwrap(),
            omega: json!({
                "type": "git", "name": "omegamath", "scope": "the-omega-institute",
                "url": "https://github.com/the-omega-institute/omegamath",
                "rev": OMEGA, "inputRev": "v0.1.0", "subDir": null,
                "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json",
                "inherited": false
            }),
            reg: json!({
                "type": "git", "name": "leanInspectorInterface", "scope": "", "url": REPOSITORY,
                "rev": SOURCE, "inputRev": SOURCE, "subDir": "reg-interface",
                "configFile": "lakefile.lean", "manifestFile": "lake-manifest.json",
                "inherited": false
            }),
        };
        for workspace in WORKSPACES {
            write(
                &fixture
                    .root()
                    .join("tools")
                    .join(workspace)
                    .join("lake-manifest.json"),
                b"{}",
            );
        }
        let root_rows = if omega {
            vec![fixture.omega.clone()]
        } else {
            vec![]
        };
        fixture.manifest("lake-manifest.json", ".lake/packages", &root_rows);
        let mut reg_rows = vec![json!({
            "type": "path", "name": "trureturing", "dir": "..", "scope": "",
            "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json", "inherited": false
        })];
        let header = "name = \"reg\"\npackagesDir = \"../.lake/packages\"\n\
                      [[require]]\nname = \"trureturing\"\npath = \"..\"\n\
                      [[require]]\nname = \"leanInspectorInterface\"\n";
        let require = if reg {
            write(&fixture.root().join(MARKER), "[tools]\n");
            reg_rows.push(fixture.reg.clone());
            format!("git = \"{REPOSITORY}\"\nrev = \"{SOURCE}\"\nsubDir = \"reg-interface\"\n")
        } else {
            reg_rows.push(json!({
                "type": "path", "name": "leanInspectorInterface",
                "dir": "../tools/lean-inspector-interface", "scope": "",
                "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json",
                "inherited": false
            }));
            "path = \"../tools/lean-inspector-interface\"\n".to_owned()
        };
        reg_rows.extend(root_rows.into_iter().map(inherited));
        fixture.manifest("Reg/lake-manifest.json", "../.lake/packages", &reg_rows);
        write(
            &fixture.root().join("Reg/lakefile.toml"),
            format!("{header}{require}"),
        );
        fixture
    }

    fn root(&self) -> &Path {
        self.checkout.path()
    }

    fn override_path(&self, workspace: &str) -> std::path::PathBuf {
        self.root()
            .join("tools")
            .join(workspace)
            .join(".lake/package-overrides.json")
    }

    fn manifest(&self, path: &str, packages_dir: &str, packages: &[Value]) {
        write(
            &self.root().join(path),
            json!({"version": "1.3.0", "packagesDir": packages_dir, "packages": packages})
                .to_string(),
        );
    }

    fn run(&self, mode: &str) -> Output {
        self.command(mode).output().unwrap()
    }

    fn command(&self, mode: &str) -> Command {
        let mut command = Command::new(env!("CARGO_BIN_EXE_trureturing-reg-workspace"));
        command.arg(mode).arg(self.root()).env("PATH", "");
        command
    }

    fn succeeds(&self, mode: &str, pins: &Value) {
        let output = self.run(mode);
        assert!(
            output.status.success(),
            "{}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert!(output.stderr.is_empty());
        assert_eq!(
            serde_json::from_slice::<Value>(&output.stdout).unwrap(),
            *pins
        );
    }

    fn fails(&self, mode: &str, diagnostic: &str) {
        fails(self.run(mode), diagnostic);
    }
}

fn fails(output: Output, diagnostic: &str) {
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(output.stdout.is_empty());
    assert!(stderr.contains(diagnostic), "{stderr}");
}

#[test]
fn cold_projection_and_validation_match_typed_package_rows() {
    for (omega, reg) in [(true, true), (true, false), (false, true), (false, false)] {
        let fixture = Fixture::new(omega, reg);
        let mut expected_pins = json!({});
        let mut expected_rows = Vec::new();
        if omega {
            expected_pins["omegamath"] = json!(OMEGA);
            expected_rows.push(inherited(fixture.omega.clone()));
        }
        if reg {
            expected_pins["leanInspectorInterface"] = json!(SOURCE);
            expected_rows.push(inherited(fixture.reg.clone()));
        }
        fixture.succeeds("prepare", &expected_pins);
        fixture.succeeds("check", &expected_pins);
        assert!(!fixture.root().join(".lake/packages").exists());
        for (index, workspace) in WORKSPACES.into_iter().enumerate() {
            if index == 2 && reg {
                expected_rows.pop();
            }
            let path = fixture.override_path(workspace);
            if expected_rows.is_empty() {
                assert!(!path.exists());
            } else {
                let observed: Value = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
                assert_eq!(
                    observed,
                    json!({"version": "1.3.0", "packages": expected_rows})
                );
            }
        }
    }
}

#[test]
fn historical_and_sparse_sources_keep_their_install_behavior() {
    let fixture = Fixture::new(true, true);
    fixture.succeeds(
        "prepare",
        &json!({"omegamath": OMEGA, "leanInspectorInterface": SOURCE}),
    );
    fs::remove_file(fixture.root().join(MARKER)).unwrap();
    fixture.fails("check", "expected exactly the inherited Git entries");
    fixture.succeeds("prepare", &json!({"omegamath": OMEGA}));
    fixture.succeeds("check", &json!({"omegamath": OMEGA}));

    let path = fixture.override_path(WORKSPACES[0]);
    let legacy = json!({"schemaVersion": "1.2.0", "packages": [inherited(fixture.omega.clone())]});
    write(&path, legacy.to_string());
    fixture.succeeds("check", &json!({"omegamath": OMEGA}));
    assert_eq!(fs::read_to_string(&path).unwrap(), legacy.to_string());

    let manifest = fixture.root().join("lake-manifest.json");
    fs::remove_file(&manifest).unwrap();
    fixture.succeeds("prepare", &json!({}));
    fixture.fails("check", "missing");
    assert_eq!(fs::read_to_string(&path).unwrap(), legacy.to_string());
    fixture.manifest("lake-manifest.json", ".lake/packages", &[]);
    fixture.fails("check", "unexpected package overrides");
    fixture.succeeds("prepare", &json!({}));
    fixture.succeeds("check", &json!({}));
    assert!(!path.exists());
}

#[test]
fn pinned_workspace_switches_between_git_and_the_archived_interface() {
    for omega in [true, false] {
        let fixture = Fixture::new(omega, true);
        let historical = Fixture::new(omega, false);
        let mut path_pins = json!({});
        if omega {
            path_pins["omegamath"] = json!(OMEGA);
        }
        let mut git_pins = path_pins.clone();
        git_pins["leanInspectorInterface"] = json!(SOURCE);
        fixture.succeeds("prepare", &git_pins);
        let reg_inputs = ["Reg/lakefile.toml", "Reg/lake-manifest.json"];
        let git_inputs = reg_inputs.map(|name| fs::read(fixture.root().join(name)).unwrap());
        for input in reg_inputs {
            fs::copy(historical.root().join(input), fixture.root().join(input)).unwrap();
        }
        let stale = fixture.override_path(WORKSPACES[0]);
        let original = fs::read(&stale).unwrap();
        fixture.fails("check", "package-overrides.json");

        let staged = fixture.root().canonicalize().unwrap().join("staged");
        fs::rename(historical.root().join("tools"), &staged).unwrap();
        let result = fixture.command("prepare").arg(&staged).output().unwrap();
        assert!(result.status.success(), "{:?}", result);
        assert_eq!(
            serde_json::from_slice::<Value>(&result.stdout).unwrap(),
            path_pins
        );
        assert_eq!(fs::read(&stale).unwrap(), original);

        fixture.succeeds("prepare", &path_pins);
        fixture.succeeds("check", &path_pins);
        for workspace in WORKSPACES {
            let active = fixture.override_path(workspace);
            let staged = staged.join(workspace).join(".lake/package-overrides.json");
            if omega {
                let bytes = fs::read(active).unwrap();
                assert_eq!(bytes, fs::read(staged).unwrap());
                let overrides: Value = serde_json::from_slice(&bytes).unwrap();
                assert_eq!(
                    overrides["packages"],
                    json!([inherited(fixture.omega.clone())])
                );
            } else {
                assert!(!active.exists() && !staged.exists());
            }
        }

        let manifest = fixture.root().join(reg_inputs[1]);
        let mut bad: Value = serde_json::from_slice(&fs::read(&manifest).unwrap()).unwrap();
        bad["packages"][1]["copy"] = json!(true);
        write(&manifest, bad.to_string());
        fixture.fails("prepare", "REG-MANIFEST-PATH-AGREEMENT");
        fixture.fails("check", "REG-MANIFEST-PATH-AGREEMENT");
        for (name, bytes) in reg_inputs.into_iter().zip(git_inputs) {
            write(&fixture.root().join(name), bytes);
        }
        fixture.succeeds("prepare", &git_pins);
        fixture.succeeds("check", &git_pins);
    }
}

#[test]
fn invalid_lock_inputs_fail_before_writing_an_override() {
    let fixture = Fixture::new(true, true);
    let root_path = fixture.root().join("lake-manifest.json");
    let reg_path = fixture.root().join("Reg/lake-manifest.json");
    let root = fs::read(&root_path).unwrap();
    let reg = fs::read(&reg_path).unwrap();
    fixture.manifest(
        "lake-manifest.json",
        ".lake/packages",
        &[fixture.omega.clone(), fixture.omega.clone()],
    );
    fixture.fails("prepare", "REG-MANIFEST-GIT-AGREEMENT");
    write(&root_path, &root);
    for (key, value) in [
        ("url", json!("https://example.invalid")),
        ("subDir", json!("other")),
        ("inputRev", json!("main")),
        ("scope", json!("other")),
        ("inherited", json!(true)),
    ] {
        let mut changed: Value = serde_json::from_slice(&reg).unwrap();
        changed["packages"][1][key] = value;
        write(&reg_path, changed.to_string());
        fixture.fails("prepare", "REG-MANIFEST-");
    }
    let bad = std::str::from_utf8(&root)
        .unwrap()
        .replace("\"version\":", "\"version\":\"1.3.0\",\"version\":");
    write(&root_path, bad);
    fixture.fails("prepare", "duplicate JSON field version");
    assert!(WORKSPACES
        .iter()
        .all(|name| !fixture.override_path(name).exists()));
    write(&root_path, root);
    fs::remove_file(reg_path).unwrap();
    fixture.fails("prepare", "missing");
}

#[test]
fn locks_and_overrides_require_json_objects() {
    let fixture = Fixture::new(true, true);
    let pins = json!({"omegamath": OMEGA, "leanInspectorInterface": SOURCE});
    fixture.succeeds("prepare", &pins);
    let override_path = fixture.override_path(WORKSPACES[0]);
    for (mode, path) in [
        ("check", override_path.clone()),
        ("prepare", fixture.root().join("lake-manifest.json")),
        ("prepare", fixture.root().join("Reg/lake-manifest.json")),
    ] {
        let original = fs::read(&path).unwrap();
        let manifest: Value = serde_json::from_slice(&original).unwrap();
        let positional = json!([
            manifest["version"],
            manifest["packagesDir"],
            manifest["packages"]
        ]);
        write(&path, positional.to_string());
        fixture.fails(mode, "expected a JSON object");
        assert_eq!(fs::read_to_string(&path).unwrap(), positional.to_string());
        write(&path, original);
    }
    fixture.succeeds("check", &pins);
}

#[test]
fn direct_host_path_copy_mode_is_in_place() {
    let fixture = Fixture::new(true, true);
    let pins = json!({"omegamath": OMEGA, "leanInspectorInterface": SOURCE});
    let reg_path = fixture.root().join("Reg/lake-manifest.json");
    let mut reg: Value = serde_json::from_slice(&fs::read(&reg_path).unwrap()).unwrap();
    fixture.succeeds("prepare", &pins);
    for copy in [json!(false), Value::Null] {
        reg["packages"][0]["copy"] = copy;
        write(&reg_path, reg.to_string());
        fixture.succeeds("prepare", &pins);
        fixture.succeeds("check", &pins);
    }
    for (copy, diagnostic) in [
        (json!(true), "REG-MANIFEST-PATH-AGREEMENT"),
        (json!("false"), "expected a boolean"),
    ] {
        reg["packages"][0]["copy"] = copy;
        write(&reg_path, reg.to_string());
        fixture.fails("prepare", diagnostic);
        fixture.fails("check", diagnostic);
    }
}

#[test]
fn inherited_path_copy_mode_controls_lake_rebasing() {
    let fixture = Fixture::new(true, true);
    let pins = json!({"omegamath": OMEGA, "leanInspectorInterface": SOURCE});
    let reg_path = fixture.root().join("Reg/lake-manifest.json");
    let mut reg: Value = serde_json::from_slice(&fs::read(&reg_path).unwrap()).unwrap();
    let mut root_rows = vec![fixture.omega.clone()];
    let reg_rows = reg["packages"].as_array_mut().unwrap();
    let first_path = reg_rows.len();
    for (name, root_dir, reg_dir, copy) in [
        ("inPlace", "src/local", "../src/local", false),
        ("copied", "src/./copied", "src/./copied", true),
        ("absolute", "/src/local", "/src/local", false),
    ] {
        let root_row = json!({
            "type": "path", "name": name, "dir": root_dir, "copy": copy,
            "configFile": "lakefile.toml", "manifestFile": "lake-manifest.json", "inherited": false
        });
        let mut reg_row = inherited(root_row.clone());
        reg_row["dir"] = json!(reg_dir);
        root_rows.push(root_row);
        reg_rows.push(reg_row);
    }
    fixture.manifest("lake-manifest.json", ".lake/packages", &root_rows);
    write(&reg_path, reg.to_string());
    fixture.succeeds("prepare", &pins);
    fixture.succeeds("check", &pins);

    for (index, field, wrong_value) in [
        (first_path, "dir", json!("src/local")),
        (first_path + 1, "dir", json!("../src/./copied")),
        (first_path + 1, "copy", json!(false)),
    ] {
        let mut wrong = reg.clone();
        wrong["packages"][index][field] = wrong_value;
        write(&reg_path, wrong.to_string());
        fixture.fails("check", "REG-MANIFEST-PATH-AGREEMENT");
    }
}

#[test]
fn stale_corrupt_or_misplaced_overrides_are_rejected_at_consumption() {
    let fixture = Fixture::new(true, true);
    let pins = json!({"omegamath": OMEGA, "leanInspectorInterface": SOURCE});
    fixture.succeeds("prepare", &pins);
    let path = fixture.override_path(WORKSPACES[1]);
    let original = fs::read(&path).unwrap();
    let valid: Value = serde_json::from_slice(&original).unwrap();
    let mut reversed = valid.clone();
    reversed["packages"].as_array_mut().unwrap().reverse();
    write(&path, reversed.to_string());
    fixture.succeeds("check", &pins);
    for (key, value) in [
        ("rev", json!("f".repeat(40))),
        ("inherited", json!("true")),
        ("inputRev", Value::Null),
    ] {
        let mut changed = valid.clone();
        changed["packages"][1][key] = value;
        write(&path, changed.to_string());
        fixture.fails("check", "package-overrides.json");
    }
    write(&path, b"{corrupt");
    fixture.fails("check", "package-overrides.json");
    fs::remove_file(&path).unwrap();
    fixture.fails("check", "missing");
    fixture.succeeds("prepare", &pins);
    let bundled = fixture.override_path(WORKSPACES[2]);
    write(&bundled, original);
    fixture.fails("check", "expected exactly the inherited Git entries");
    fixture.succeeds("prepare", &pins);
    fixture.succeeds("check", &pins);
}

#[cfg(unix)]
#[test]
fn symlinked_override_is_refused_by_reader_and_replaced_as_a_directory_entry() {
    let fixture = Fixture::new(true, true);
    let pins = json!({"omegamath": OMEGA, "leanInspectorInterface": SOURCE});
    fixture.succeeds("prepare", &pins);
    let path = fixture.override_path(WORKSPACES[0]);
    let target = fixture.root().join("outside-override.json");
    fs::rename(&path, &target).unwrap();
    std::os::unix::fs::symlink(&target, &path).unwrap();
    fixture.fails("check", "regular file");
    fixture.succeeds("prepare", &pins);
    fixture.succeeds("check", &pins);
    assert!(!fs::symlink_metadata(&path).unwrap().is_symlink());
    assert_eq!(fs::read(path).unwrap(), fs::read(target).unwrap());
}

#[test]
fn staged_install_prepares_only_the_candidate_archive() {
    let fixture = Fixture::new(true, true);
    let active = fixture.root().join("tools");
    let staged = fixture.root().join("stage/tools");
    fs::create_dir(staged.parent().unwrap()).unwrap();
    fs::rename(&active, &staged).unwrap();
    let output = fixture
        .command("prepare")
        .current_dir(fixture.root().canonicalize().unwrap())
        .arg("./stage//tools/")
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(!active.exists());
    fs::rename(staged, active).unwrap();
    fixture.succeeds(
        "check",
        &json!({"omegamath": OMEGA, "leanInspectorInterface": SOURCE}),
    );
}

#[cfg(unix)]
#[test]
fn staged_install_refuses_symlinked_directory_ancestors() {
    let fixture = Fixture::new(true, true);
    let outside = Fixture::new(true, false);
    outside.succeeds("prepare", &json!({"omegamath": OMEGA}));
    let outside_override = outside.override_path(WORKSPACES[0]);
    let original = fs::read(&outside_override).unwrap();
    let stage = fixture.root().canonicalize().unwrap().join("stage");
    fs::create_dir(&stage).unwrap();
    std::os::unix::fs::symlink(outside.root(), stage.join("redirected")).unwrap();

    let output = fixture
        .command("prepare")
        .arg(stage.join("redirected/tools"))
        .output()
        .unwrap();
    fails(output, "expected a directory at");
    assert_eq!(fs::read(&outside_override).unwrap(), original);
    assert!(!fixture.override_path(WORKSPACES[0]).exists());
}

#[cfg(unix)]
#[test]
fn staged_install_checks_the_final_directory_component() {
    let fixture = Fixture::new(true, true);
    let root = fixture.root().canonicalize().unwrap();
    fs::create_dir(root.join("empty-stage")).unwrap();
    let link = root.join("stage-link");
    std::os::unix::fs::symlink("empty-stage", &link).unwrap();
    let diagnostic = format!("expected a directory at {}", link.display());

    for path in ["stage-link", "./stage-link/", "stage-link/."] {
        let output = fixture
            .command("prepare")
            .current_dir(&root)
            .arg(path)
            .output()
            .unwrap();
        fails(output, &diagnostic);
    }
}

#[test]
fn prepare_retry_repairs_an_interrupted_active_install() {
    let fixture = Fixture::new(true, true);
    let pins = json!({"omegamath": OMEGA, "leanInspectorInterface": SOURCE});
    let blocked = fixture.override_path(WORKSPACES[1]);
    fs::create_dir_all(&blocked).unwrap();
    fixture.fails("prepare", WORKSPACES[1]);
    let first = fixture.override_path(WORKSPACES[0]);
    let prepared = fs::read(&first).unwrap();
    assert!(!fixture.override_path(WORKSPACES[2]).exists());
    fixture.fails("check", "expected a regular file");

    fs::remove_dir(blocked).unwrap();
    fixture.succeeds("prepare", &pins);
    fixture.succeeds("check", &pins);
    assert_eq!(fs::read(first).unwrap(), prepared);
}

#[test]
fn retirement_runs_only_after_successful_active_omega_preparation() {
    let fixture = Fixture::new(true, false);
    let pins = json!({"omegamath": OMEGA});
    let stale = fixture
        .root()
        .join(".lake/build/lib/lean/OmegaBuild/Commands.olean");
    write(&stale, b"old import");

    // Preparing the private stage must not retire anything on the host.
    let output = fixture
        .command("prepare")
        .arg(fixture.root().join("tools").canonicalize().unwrap())
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output);
    fixture.succeeds("check", &pins);
    assert!(stale.exists());

    let override_path = fixture.override_path(WORKSPACES[2]);
    fs::remove_file(&override_path).unwrap();
    fs::create_dir(&override_path).unwrap();
    let output = fixture.run("prepare");
    assert!(!output.status.success());
    assert!(stale.exists());
    fs::remove_dir(&override_path).unwrap();

    // A partial retirement leaves the import itself available for a retry.
    let companion = stale.with_extension("olean.server");
    let blocked = stale.with_extension("olean.private");
    write(&companion, b"old artifact");
    fs::create_dir(&blocked).unwrap();
    let output = fixture.run("prepare");
    assert!(!output.status.success());
    assert!(!companion.exists());
    assert!(stale.exists());
    fs::remove_dir(&blocked).unwrap();
    fixture.succeeds("prepare", &pins);
    assert!(!stale.exists());
    fixture.succeeds("prepare", &pins);
}

#[test]
fn retirement_never_traverses_symlinked_ancestors_or_namespaces() {
    use std::os::unix::fs::symlink;
    let fixture = Fixture::new(true, false);
    let outside = tempfile::tempdir().unwrap();
    let linked_import = outside.path().join("OmegaInit.olean");
    write(&linked_import, b"outside");
    let linked_backend = fixture.root().join(".lake/build/omega-strict");
    fs::create_dir_all(linked_backend.parent().unwrap()).unwrap();
    symlink(outside.path(), &linked_backend).unwrap();
    write(&outside.path().join("lib/lean/OmegaInit.olean"), b"outside");

    let mut stale = Vec::new();
    for backend in ["", "omega-reference", "omega-common"] {
        for workspace in ["", "reg", "leanInspectorInterface"] {
            let base = fixture
                .root()
                .join(".lake/build")
                .join(backend)
                .join(workspace)
                .join("lib/lean");
            for library in [
                "OmegaBuild",
                "OmegaChecks",
                "OmegaInit",
                "OmegaMath",
                "OmegaMathlib",
            ] {
                for module in [
                    base.join(format!("{library}.olean")),
                    base.join(library).join("Nested/Module.olean"),
                ] {
                    for extension in [
                        "olean.server",
                        "olean.private",
                        "ilean",
                        "ir.sig",
                        "ir",
                        "trace",
                        "olean",
                    ] {
                        for artifact in [
                            module.with_extension(extension),
                            module.with_extension(format!("{extension}.hash")),
                        ] {
                            write(&artifact, b"old");
                            stale.push(artifact);
                        }
                    }
                }
            }
        }
    }
    let base = fixture.root().join(".lake/build/lib/lean");
    symlink(outside.path(), base.join("OmegaBuild/Linked")).unwrap();
    symlink(&linked_import, base.join("OmegaBuild/Linked.olean")).unwrap();
    let keep = [
        base.join("D5/Consumer.olean"),
        base.join("OmegaBuild/notes.txt"),
        fixture
            .root()
            .join(".lake/packages/omegamath/.lake/build/lib/lean/OmegaInit.olean"),
    ];
    for path in &keep {
        write(path, b"keep");
    }
    fixture.succeeds("prepare", &json!({"omegamath": OMEGA}));
    assert!(stale.iter().all(|path| !path.exists()));
    assert!(keep.iter().all(|path| fs::read(path).unwrap() == b"keep"));
    assert_eq!(fs::read(&linked_import).unwrap(), b"outside");
    assert_eq!(
        fs::read(outside.path().join("lib/lean/OmegaInit.olean")).unwrap(),
        b"outside"
    );
    assert!(base.join("OmegaBuild/Linked.olean").is_symlink());
}

#[test]
fn no_omega_or_sparse_prepare_preserves_host_imports() {
    let fixture = Fixture::new(false, false);
    let stale = fixture.root().join(".lake/build/lib/lean/OmegaInit.olean");
    write(&stale, b"keep");
    fixture.succeeds("prepare", &json!({}));
    fs::remove_file(fixture.root().join("lake-manifest.json")).unwrap();
    fixture.succeeds("prepare", &json!({}));
    assert_eq!(fs::read(&stale).unwrap(), b"keep");
}

#[test]
fn restores_only_published_materialized_members_and_preserves_the_previous_tree() {
    let temp = tempfile::tempdir().unwrap();
    let host = temp.path().join("host");
    let runtime = temp.path().join("selected-runtime");
    for workspace in WORKSPACES {
        let config = if workspace == "lean-inspector" {
            "lakefile.lean"
        } else {
            "lakefile.toml"
        };
        for name in ["lake-manifest.json", config] {
            for root in [&host, &runtime] {
                write(
                    &root.join("tools").join(workspace).join(name),
                    format!("{workspace}/{name}"),
                );
            }
        }
    }
    let apply = |mode: &str| {
        Command::new(env!("CARGO_BIN_EXE_trureturing-reg-workspace"))
            .arg(mode)
            .arg(&host)
            .arg(&runtime)
            .output()
            .unwrap()
    };
    assert!(apply("check-materialized").status.success());
    let tools = host.join("tools");
    let broken = tools.join("lean-inspector-reg/lake-manifest.json");
    let missing = tools.join("lean-inspector-interface/lake-manifest.json");
    write(&broken, "contributor bytes");
    fs::remove_file(&missing).unwrap();
    write(&tools.join("retained-file"), "unrelated contributor file");
    assert!(apply("admit-materialized").status.success());
    assert!(!apply("check-materialized").status.success());
    assert!(!host.join("build").exists());
    assert!(apply("restore-materialized").status.success());
    assert!(apply("check-materialized").status.success());
    assert_eq!(
        fs::read(&broken).unwrap(),
        b"lean-inspector-reg/lake-manifest.json"
    );
    assert_eq!(
        fs::read(&missing).unwrap(),
        b"lean-inspector-interface/lake-manifest.json"
    );
    let recovery = host.join("build/retained-inspectors");
    let saved = fs::read_dir(&recovery)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .filter(|entry| entry.is_dir())
        .collect::<Vec<_>>();
    assert_eq!(saved.len(), 1);
    assert_eq!(
        fs::read(saved[0].join("tools/lean-inspector-reg/lake-manifest.json")).unwrap(),
        b"contributor bytes"
    );
    assert_eq!(
        fs::read(saved[0].join("tools/retained-file")).unwrap(),
        b"unrelated contributor file"
    );
    assert_eq!(
        fs::read(tools.join("retained-file")).unwrap(),
        b"unrelated contributor file"
    );
    assert!(!saved[0]
        .join("tools/lean-inspector-interface/lake-manifest.json")
        .exists());
    assert!(apply("restore-materialized").status.success());
    assert_eq!(fs::read_dir(&recovery).unwrap().count(), 2);
}

#[test]
fn contributor_checkout_uses_the_selected_runtime_and_preserves_the_owner() {
    use std::os::unix::fs::PermissionsExt;
    let fixture = Fixture::new(false, true);
    let host = fixture.root();
    let tmp = tempfile::tempdir().unwrap();
    let runtime = tmp.path().join("runtime");
    let mut mathlib = fixture.omega.clone();
    mathlib["name"] = json!("mathlib");
    fixture.manifest("lake-manifest.json", ".lake/packages", &[mathlib.clone()]);
    let mut reg: Value =
        serde_json::from_slice(&fs::read(host.join("Reg/lake-manifest.json")).unwrap()).unwrap();
    reg["packages"]
        .as_array_mut()
        .unwrap()
        .push(inherited(mathlib.clone()));
    write(&host.join("Reg/lake-manifest.json"), reg.to_string());
    let inspector = json!({"version":"1.3.0","packagesDir":"../../.lake/packages","packages":[inherited(mathlib)]});
    for workspace in WORKSPACES {
        let file = if workspace == "lean-inspector" {
            "lakefile.lean"
        } else {
            "lakefile.toml"
        };
        write(&runtime.join("tools").join(workspace).join(file), "project");
        write(
            &runtime
                .join("tools")
                .join(workspace)
                .join("lake-manifest.json"),
            inspector.to_string(),
        );
    }
    let shim = tmp.path().join("mise");
    write(&shim, "#!/bin/sh\ncase \"$3\" in install) exit 0;; where) printf '%s\\n' \"$SELECTED_RUNTIME\";; *) exit 2;; esac\n");
    fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
    let verifier = tmp.path().join("read-manifest");
    write(&verifier, "#!/bin/sh\n/bin/cat > \"$CAPTURE\"\n");
    fs::set_permissions(&verifier, fs::Permissions::from_mode(0o755)).unwrap();
    let invoke = |phase: &str| {
        Command::new(env!("CARGO_BIN_EXE_trureturing-reg-workspace"))
            .args(["prepare-contributor", phase])
            .arg(host)
            .arg(host)
            .args(["HEAD", "refs/heads/dev"])
            .env("PATH", tmp.path())
            .env("SELECTED_RUNTIME", &runtime)
            .env("TRURETURING_REG_MANIFEST", &verifier)
            .env("CAPTURE", tmp.path().join("snapshot"))
            .output()
            .unwrap()
    };
    let check = invoke("check");
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert_eq!(check.stdout, b"{}\n");
    let snapshot: Value =
        serde_json::from_slice(&fs::read(tmp.path().join("snapshot")).unwrap()).unwrap();
    assert_eq!(
        snapshot["reg_manifest"],
        fs::read_to_string(host.join("Reg/lake-manifest.json")).unwrap()
    );
    write(&host.join("tools/retained"), "contributor");
    let prepare = invoke("prepare");
    assert!(
        prepare.status.success(),
        "{}",
        String::from_utf8_lossy(&prepare.stderr)
    );
    assert_eq!(prepare.stdout, b"{}\n");
    assert_eq!(
        fs::read(host.join("tools/retained")).unwrap(),
        b"contributor"
    );
    fs::remove_file(host.join(MARKER)).unwrap();
    assert_eq!(invoke("check").status.code(), Some(78));
}
