//! The checkpoint caller authorizes the event and holds the installation and Lake locks.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((!tag && !producer) || (tag && producer && dispatch && valid))
))]
fn seed_allowed(tag: bool, producer: bool, dispatch: bool, valid: bool) -> bool {
    (!tag && !producer) || (tag && producer && dispatch && valid)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!link && (regular || !required))
))]
fn config_allowed(link: bool, regular: bool, required: bool) -> bool {
    !link && (regular || !required)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{config_allowed, seed_allowed};
    use crate::checkpoint_archive::runtime::Registration;
    use crate::compiler_keys::runtime::file_sha;
    use crate::publication_policy::{commit_id, resolved_mathlib};
    use crate::source_graph::runtime::{INSPECTOR, REG, clean_path, digest};
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Map, Value, json};
    use std::{
        collections::BTreeSet,
        env, fs,
        io::ErrorKind,
        path::{Path, PathBuf},
        process::Command,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    struct Inputs {
        repository: String,
        reference: String,
        run: String,
        scenario: String,
        dispatch: bool,
        tag: String,
        producer: String,
        target: String,
    }

    fn slug(value: &str) -> bool {
        !value.is_empty()
            && value
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
    }

    fn decimal(value: &str) -> bool {
        !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit())
    }

    fn platform() -> (&'static str, &'static str) {
        let system = match env::consts::OS {
            "macos" => "darwin",
            other => other,
        };
        let machine = match env::consts::ARCH {
            "aarch64" => "arm64",
            "x86_64" | "amd64" => "x64",
            other => other,
        };
        (system, machine)
    }

    fn mathlib(manifest: &Value) -> Result<&str> {
        let packages = manifest["packages"]
            .as_array()
            .filter(|rows| rows.iter().all(Value::is_object))
            .ok_or("manifest packages must be an array of objects")?;
        let names: Vec<_> = packages
            .iter()
            .map(|row| row["name"].as_str().unwrap_or_default().as_bytes())
            .collect();
        resolved_mathlib(&names)
            .and_then(|i| packages[i]["rev"].as_str())
            .filter(|rev| commit_id(rev.as_bytes()))
            .ok_or_else(|| {
                "manifest requires exactly one mathlib package with a resolved 40-hex revision"
                    .into()
            })
    }

    fn checked(root: &Path, command: &mut Command) -> Result<Vec<u8>> {
        let output = command.current_dir(root).output()?;
        if !output.status.success() {
            return Err(format!(
                "{} failed: {}",
                command.get_program().to_string_lossy(),
                String::from_utf8_lossy(&output.stderr).trim()
            )
            .into());
        }
        Ok(output.stdout)
    }

    // The checkpoint binding only observes config_dir. The graph reader also
    // checks every source relative to its process cwd, which may differ from root.
    fn interface_dir(root: &Path) -> Result<PathBuf> {
        let config = root.join(".config/mise/conf.d");
        if !config.join("reg-interface.toml").is_file() {
            return Ok("tools/lean-inspector-interface".into());
        }
        let binary = match env::var_os("TRURETURING_INTERFACE_INVENTORY").filter(|s| !s.is_empty())
        {
            Some(path) => path,
            None => {
                let dir = env::var_os("TRURETURING_REG_CONFIG_DIR")
                    .filter(|s| !s.is_empty())
                    .map(PathBuf::from)
                    .unwrap_or(config)
                    .canonicalize()?;
                let bytes = checked(
                    root,
                    Command::new("mise")
                        .arg("-C")
                        .arg(&dir)
                        .args([
                            "which",
                            "trureturing-interface-inventory",
                            "--tool",
                            "http:trureturing-interface-inventory",
                        ])
                        .env("MISE_OVERRIDE_CONFIG_FILENAMES", "reg-interface.toml")
                        .env(
                            "MISE_CEILING_PATHS",
                            dir.parent().ok_or("missing config parent")?,
                        ),
                )?;
                std::str::from_utf8(&bytes)?.trim_end_matches('\n').into()
            }
        };
        let value: Value = serde_json::from_slice(&checked(root, Command::new(binary).arg(root))?)?;
        let dir = PathBuf::from(
            value["config_dir"]
                .as_str()
                .ok_or("missing Reg config_dir")?,
        );
        clean_path(&dir)?;
        Ok(dir)
    }

    fn config_file(root: &Path, relative: &Path, required: bool) -> Result<Option<PathBuf>> {
        let path = root.join(relative);
        let (link, regular) = match fs::symlink_metadata(&path) {
            Ok(meta) => (meta.is_symlink(), meta.is_file()),
            Err(e) if e.kind() == ErrorKind::NotFound => (false, false),
            Err(e) => return Err(e.into()),
        };
        if !config_allowed(link, regular, required) {
            if link {
                return Err(format!("Lake config is a symlink: {}", relative.display()).into());
            }
            return Err(format!(
                "dependency save input is unavailable: {}",
                relative.display()
            )
            .into());
        }
        Ok(regular.then_some(path))
    }

    fn execution(
        root: &Path,
        manifest: &[u8],
        lookup: impl Fn(&str) -> Result<Option<String>>,
    ) -> Result<(String, Map<String, Value>)> {
        let mut files = Map::new();
        files.insert(
            "lake-manifest.json".into(),
            Value::String(digest(manifest)?),
        );
        for name in ["lean-toolchain", "lakefile.toml", "lakefile.lean"] {
            let required = name != "lakefile.lean" || root.join(name).exists();
            if let Some(path) = config_file(root, Path::new(name), required)? {
                files.insert(name.into(), Value::String(file_sha(&path)?));
            }
        }
        let report: Value =
            serde_json::from_slice(&fs::read(root.join("lean-report-inputs.json"))?)?;
        const INVALID: &str = "dependency save environment registration is invalid";
        let names = report["report_execution"]["environment"]
            .as_array()
            .ok_or(INVALID)?;
        let mut environment = Map::new();
        for name in names {
            let name = name.as_str().filter(|s| !s.is_empty()).ok_or(INVALID)?;
            if environment.contains_key(name) {
                return Err(INVALID.into());
            }
            environment.insert(name.into(), json!(lookup(name)?));
        }
        let digest = fingerprint(&json!({"files":files,"environment":environment}))?;
        Ok((digest, files))
    }

    fn configuration(
        root: &Path,
        mut files: Map<String, Value>,
        interface: &Path,
    ) -> Result<String> {
        for dir in [
            Path::new("Reg"),
            Path::new(INSPECTOR),
            Path::new(REG),
            interface,
        ] {
            for name in ["lakefile.lean", "lakefile.toml", "lake-manifest.json"] {
                let relative = dir.join(name);
                if let Some(path) = config_file(root, &relative, false)? {
                    files.insert(
                        relative
                            .to_str()
                            .ok_or("invalid Lake configuration path")?
                            .into(),
                        Value::String(file_sha(&path)?),
                    );
                }
            }
        }
        fingerprint(&Value::Object(files))
    }

    fn registrations(root: &Path) -> Result<()> {
        Registration::load(root)?;
        // The archive installs only project files, but resume_spec requires
        // both layers to be registered, even when no payload is selected.
        let manifest: Value =
            serde_json::from_slice(&fs::read(root.join("Meta/ci-cache-paths.json"))?)?;
        let paths = manifest["layers"]["dependency"]
            .as_array()
            .filter(|v| !v.is_empty())
            .ok_or("missing paths for dependency")?;
        let mut seen = BTreeSet::new();
        for path in paths {
            let path = path.as_str().ok_or("invalid dependency path")?;
            if !path
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"_./*-".contains(&b))
                || path.split('/').any(|p| matches!(p, "" | "." | ".."))
                || !(path == ".lake/packages" || path.starts_with(".lake/packages/"))
                || !seen.insert(path)
            {
                return Err("invalid or duplicate dependency archive path".into());
            }
        }
        Ok(())
    }

    fn observe(
        root: &Path,
        input: &Inputs,
        (system, arch): (&str, &str),
        lookup: impl Fn(&str) -> Result<Option<String>>,
        head: impl FnOnce() -> Result<String>,
    ) -> Result<Value> {
        let path = config_file(root, Path::new("lake-manifest.json"), true)?
            .ok_or("missing lake-manifest.json")?;
        let bytes = fs::read(path)?;
        let manifest: Value = serde_json::from_slice(&bytes)?;
        let revision = mathlib(&manifest)?;
        let (execution, files) = execution(root, &bytes, lookup)?;
        let config = configuration(root, files, &interface_dir(root)?)?;
        if !input
            .repository
            .split_once('/')
            .is_some_and(|(org, repo)| slug(org) && slug(repo))
        {
            return Err("producer repository is unavailable".into());
        }
        let mut producer = json!({
            "repository":input.repository,"ref":input.reference,"inputs":execution,
            "mathlib":revision,"os":system,"arch":arch,
        });
        let nonzero = |sha: &str| commit_id(sha.as_bytes()) && sha.bytes().any(|b| b != b'0');
        if !seed_allowed(
            !input.tag.is_empty(),
            !input.producer.is_empty(),
            input.dispatch,
            slug(&input.tag) && nonzero(&input.producer) && nonzero(&input.target),
        ) {
            return Err(
                "Release continuation requires a protected dispatch and both Release pins".into(),
            );
        }
        if !input.tag.is_empty() {
            producer["release_seed"] = json!({
                "tag":input.tag,"producer":input.producer,"target":input.target,"run":input.run,
            });
        }
        registrations(root)?;
        let mut result = json!({
            "schema":"lean-actions-shards-v1","mathlib":revision,"os":system,"arch":arch,
            "config":config,"execution":execution,"producer_resume":fingerprint(&producer)?,
            "source_commit":head()?,
        });
        if !input.scenario.is_empty() {
            result["verification"] = json!({"scenario":input.scenario,"run":input.run});
        }
        Ok(result)
    }

    fn variable(name: &str) -> Result<Option<String>> {
        // Such keys cannot be present in the process environment.
        if name.contains(['\0', '=']) {
            return Ok(None);
        }
        match env::var(name) {
            Ok(value) => Ok(Some(value)),
            Err(env::VarError::NotPresent) => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    pub(crate) fn binding(root: &Path) -> Result<Value> {
        let root = root.canonicalize()?;
        let get = |key: &str| variable(key).map(Option::unwrap_or_default);
        let run = get("GITHUB_RUN_ID")?;
        if !decimal(&run) || !decimal(&get("GITHUB_RUN_ATTEMPT")?) {
            return Err("snapshot keys require GITHUB_RUN_ID and GITHUB_RUN_ATTEMPT".into());
        }
        let input = Inputs {
            repository: get("GITHUB_REPOSITORY")?,
            reference: get("GITHUB_REF")?,
            run,
            scenario: get("STRATALINT_SHARD_VERIFICATION")?,
            dispatch: get("GITHUB_EVENT_NAME")? == "workflow_dispatch",
            tag: get("STRATALINT_RELEASE_SEED_TAG")?,
            producer: get("STRATALINT_RELEASE_SEED_PRODUCER")?,
            target: get("STRATALINT_CACHE_SOURCE_COMMIT")?,
        };
        observe(&root, &input, platform(), variable, || {
            let bytes = checked(
                &root,
                Command::new("git").args(["rev-parse", "--verify", "HEAD"]),
            )?;
            Ok(std::str::from_utf8(&bytes)?.trim().to_owned())
        })
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::module_promotion::runtime::Scratch;
        use std::os::unix::fs::symlink;

        fn fixture() -> Result<Scratch> {
            let tmp = Scratch::named(
                &env::temp_dir(),
                &format!("binding-{}", uuid::Uuid::new_v4()),
            )?;
            let root = &tmp.0;
            fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n")?;
            fs::write(root.join("lakefile.toml"), "name = \"fixture\"\n")?;
            fs::write(
                root.join("lake-manifest.json"),
                format!(
                    "{{\"packages\": [{{\"name\": \"mathlib\", \"rev\": \"{}\"}}]}}",
                    "a".repeat(40)
                ),
            )?;
            fs::write(
                root.join("lean-report-inputs.json"),
                r#"{"report_execution":{"environment":["LEAN_OPTS"]}}"#,
            )?;
            for (dir, name, build) in [
                ("Reg", "reg", "../.lake/build/reg"),
                (REG, "inspectorReg", "../../.lake/build/regInspector"),
                (
                    "tools/lean-inspector-interface",
                    "interface",
                    "../../.lake/build/interface",
                ),
            ] {
                fs::create_dir_all(root.join(dir))?;
                fs::write(
                    root.join(dir).join("lakefile.toml"),
                    format!("name = \"{name}\"\nbuildDir = \"{build}\"\n"),
                )?;
            }
            fs::create_dir(root.join("Meta"))?;
            fs::write(
                root.join("Meta/FILEMAP.toml"),
                r#"files = [{pattern = "Meta/ci-cache-paths.json"}]"#,
            )?;
            fs::write(
                root.join("Meta/ci-cache-paths.json"),
                r#"{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build/lib"]}}"#,
            )?;
            Ok(tmp)
        }

        fn inputs() -> Inputs {
            Inputs {
                repository: "the-omega-institute/trureturing".into(),
                reference: "refs/heads/integration-ci-checkpoint-tests".into(),
                run: "17".into(),
                scenario: "release-none".into(),
                dispatch: false,
                tag: String::new(),
                producer: String::new(),
                target: String::new(),
            }
        }

        #[test]
        fn historical_resume_and_dispatch_seed() -> Result<()> {
            let tmp = fixture()?;
            let mut input = inputs();
            let read = |i: &Inputs| {
                observe(
                    &tmp.0,
                    i,
                    ("linux", "arm64"),
                    |_| Ok(None),
                    || Ok("c".repeat(40)),
                )
            };
            let plain = read(&input)?;
            assert_eq!(
                plain,
                json!({
                    "schema":"lean-actions-shards-v1", "source_commit":"c".repeat(40),
                    "mathlib":"a".repeat(40), "os":"linux", "arch":"arm64",
                    "verification":{"scenario":"release-none","run":"17"},
                    "config":"02865b8060d91713894a65e491288efd96a4ad70181a5754e23d88ae5e7c83f9",
                    "execution":"5e4a0c3b07257c88b322ebe3a4571326b18fa1463bbf8fd806b89cc6587c54bd",
                    "producer_resume":"e36250dac021fbed0889f2f18feb6d015a2f2a4269186113769e3ecfdc67338c"
                })
            );
            input.tag = "cache.1".into();
            input.dispatch = true;
            input.target = "c".repeat(40);
            assert!(read(&input).is_err());
            input.producer = "b".repeat(40);
            let seeded = read(&input)?;
            assert_eq!(
                seeded["producer_resume"],
                "ae2fe82104fd2e6db60a6827ebdfd737f2acebc7f5b4658436f39acf210b0a24"
            );
            input.run = "18".into();
            assert_ne!(read(&input)?["producer_resume"], seeded["producer_resume"]);
            input.dispatch = false;
            assert!(read(&input).is_err());
            input.tag.clear();
            input.producer.clear();
            let mut next = plain.clone();
            next["verification"]["run"] = json!("18");
            assert_eq!(read(&input)?, next);
            input.scenario.clear();
            assert!(read(&input)?.get("verification").is_none());
            Ok(())
        }

        #[test]
        fn execution_preserves_null_empty_and_unicode() -> Result<()> {
            let tmp = fixture()?;
            let read = |value: Option<&str>| {
                observe(
                    &tmp.0,
                    &inputs(),
                    ("linux", "arm64"),
                    |name| {
                        assert_eq!(name, "LEAN_OPTS");
                        Ok(value.map(str::to_owned))
                    },
                    || Ok("c".repeat(40)),
                )
            };
            let absent = read(None)?;
            let empty = read(Some(""))?;
            assert_ne!(absent["execution"], empty["execution"]);
            assert_eq!(absent["config"], empty["config"]);
            assert_eq!(
                read(Some("\u{3bb}\u{1f600}"))?["execution"],
                "e2a6ea2f479a982beeb80dfc8262509c6be642b4ace0d23e27b96308c2a79a8b"
            );
            fs::write(
                tmp.0.join("lean-report-inputs.json"),
                r#"{"report_execution":{"environment":["LEAN_OPTS","LEAN_OPTS"]}}"#,
            )?;
            assert!(read(None).is_err());
            Ok(())
        }

        #[test]
        fn optional_lakefile_and_symlinks() -> Result<()> {
            let tmp = fixture()?;
            let root = &tmp.0;
            let read = || {
                observe(
                    root,
                    &inputs(),
                    ("darwin", "arm64"),
                    |_| Ok(None),
                    || Ok("d".repeat(40)),
                )
            };
            let base = read()?;
            let optional = root.join("lakefile.lean");
            fs::write(&optional, "import Lake\n")?;
            let changed = read()?;
            for field in ["execution", "config", "producer_resume"] {
                assert_ne!(base[field], changed[field]);
            }
            fs::remove_file(&optional)?;
            symlink("lakefile.toml", &optional)?;
            assert!(read().is_err());
            fs::remove_file(&optional)?;
            symlink("absent", root.join("Reg/lake-manifest.json"))?;
            assert!(read().is_err());
            Ok(())
        }

        #[test]
        fn configuration_tracks_the_selected_interface() -> Result<()> {
            let tmp = fixture()?;
            let root = &tmp.0;
            let custom = Path::new("Reg/Interface");
            let default = interface_dir(root)?;
            fs::create_dir(root.join(custom))?;
            let read = |interface: &Path| configuration(root, Map::new(), interface);
            let base = read(custom)?;
            let bundled = read(&default)?;
            fs::write(root.join(custom).join("lakefile.lean"), "import Lake\n")?;
            assert_ne!(read(custom)?, base);
            assert_eq!(read(&default)?, bundled);
            fs::create_dir_all(root.join(INSPECTOR))?;
            fs::write(root.join(INSPECTOR).join("lake-manifest.json"), "{}")?;
            assert_ne!(read(&default)?, bundled);
            Ok(())
        }

        #[test]
        fn resume_requires_both_registered_layers() -> Result<()> {
            let tmp = fixture()?;
            let root = &tmp.0;
            let path = root.join("Meta/ci-cache-paths.json");
            let mut data: Value = serde_json::from_slice(&fs::read(&path)?)?;
            for paths in [
                json!([]),
                json!([".lake/packages/../build"]),
                json!([".lake/packages", ".lake/packages"]),
                json!([".lake/build"]),
            ] {
                data["layers"]["dependency"] = paths;
                fs::write(&path, serde_json::to_vec(&data)?)?;
                assert!(registrations(root).is_err());
            }
            data["layers"]["dependency"] = json!([".lake/packages/**/build/*"]);
            fs::write(&path, serde_json::to_vec(&data)?)?;
            registrations(root)?;
            data["layers"]["project"] = json!([]);
            fs::write(&path, serde_json::to_vec(&data)?)?;
            assert!(registrations(root).is_err());
            Ok(())
        }

        #[test]
        fn mathlib_requires_one_resolved_revision() {
            let package = json!({"name":"mathlib","rev":"a".repeat(40)});
            assert!(mathlib(&json!({"packages":[package,package]})).is_err());
            assert!(mathlib(&json!({"packages":[package, null]})).is_err());
            assert!(
                mathlib(&json!({"packages":[{"name":"mathlib","rev":"A".repeat(40)}]})).is_err()
            );
            assert!(mathlib(&json!({"packages":[]})).is_err());
        }
    }
}
