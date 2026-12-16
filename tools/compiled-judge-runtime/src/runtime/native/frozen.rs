#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (status == 0 && regular)
))]
fn publishable(status: u8, regular: bool) -> bool {
    status == 0 && regular
}

#[cfg(not(verus_keep_ghost))]
pub(super) use implementation::{lake, read};

#[cfg(not(verus_keep_ghost))]
mod implementation {
    use super::super::*;
    use crate::policy::{config_action, ConfigAction};
    use serde_json::Value;
    use std::collections::BTreeSet;

    const REG: &str = "tools/lean-inspector-reg";

    pub(crate) fn read(root: &Path, request: &OsStr, response: &OsStr) -> Result<u8> {
        let (_, guard) = shared_guard(root)?;
        guard
            .try_lock_shared()
            .map_err(|e| format!("tools installation guard is busy or unavailable: {e}"))?;
        let input = root.join(request);
        let output = root.join(response);
        require_file(&input)?;
        if kind(&output)?.is_some() {
            return Err("frozen measurement destination already exists".into());
        }
        directories(root, Path::new(REG), false)?;
        require_file(&root.join(REG).join("lake-manifest.json"))?;
        let exe = env::current_exe()?.canonicalize()?;
        let (cache_guard, mut reader) = prebuilt::reader(root, &exe)?;
        inherit_guard(&mut reader, &cache_guard);
        let stage = tempfile::Builder::new()
            .prefix(".frozen-measure-")
            .tempdir_in(output.parent().ok_or("missing response directory")?)?;
        let raw = stage.path().join("response.json");
        reader.arg("--frozen-lake").arg(input).arg(&raw);
        let code = run_driver(&mut reader, "prebuilt frozen reader", &guard);
        if code != 0 {
            return Ok(code);
        }
        if !super::publishable(code, kind(&raw)?.is_some_and(|t| t.is_file())) {
            return Err("missing or non-regular frozen measurement".into());
        }
        fs::hard_link(raw, output)?;
        Ok(code)
    }

    fn links(source: &Path, destination: &Path, skip: &str) -> Result<()> {
        for entry in fs::read_dir(source)? {
            let entry = entry?;
            if entry.file_name() != skip {
                symlink(entry.path(), destination.join(entry.file_name()))?;
            }
        }
        Ok(())
    }

    fn manifest(path: &Path) -> Result<Value> {
        let data: Value = serde_json::from_reader(File::open(path)?)?;
        if !data["packages"].is_array() {
            return Err(format!("missing package list in {}", path.display()).into());
        }
        Ok(data)
    }

    fn configs(source: &Path, cache: &Path) -> Result<()> {
        let data = manifest(&source.join("lake-manifest.json"))?;
        let packages = source.join(data["packagesDir"].as_str().unwrap_or(".lake/packages"));
        let mut entries = data["packages"].as_array().unwrap().clone();
        let overrides = source.join(".lake/package-overrides.json");
        if overrides.try_exists()? {
            entries.extend_from_slice(manifest(&overrides)?["packages"].as_array().unwrap());
        }
        let mut names = BTreeSet::new();
        let mut add_name = |file: PathBuf| -> Result<()> {
            if file.extension() == Some(OsStr::new("lean")) {
                for path in [file.clone(), file.canonicalize().unwrap_or(file)] {
                    names.insert(
                        path.with_extension("olean")
                            .file_name()
                            .ok_or("invalid Lean config")?
                            .to_owned(),
                    );
                }
            }
            Ok(())
        };
        add_name(source.join("lakefile.lean"))?;
        for entry in &entries {
            let dir = if entry["type"] == "path" && entry["copy"] != true {
                source.join(entry["dir"].as_str().ok_or("missing package path")?)
            } else {
                packages
                    .join(entry["name"].as_str().ok_or("missing package name")?)
                    .join(entry["subDir"].as_str().unwrap_or(""))
            };
            let mut file = dir.join(entry["configFile"].as_str().unwrap_or("lakefile"));
            if file.extension().is_none() {
                file.set_extension("lean");
            }
            add_name(file)?;
        }

        // Lake opens a trace or a lock for writing before it compiles a stale configuration.
        // Existing oleans and traces are shared, but those write paths must fail in the view.
        for index in 0..=entries.len() {
            let target = cache.join("config").join(index.to_string());
            fs::create_dir_all(&target)?;
            let old = source.join(".lake/config").join(index.to_string());
            for name in &names {
                for suffix in ["", ".trace", ".lock"] {
                    let mut item = name.clone();
                    item.push(suffix);
                    let original = old.join(&item);
                    let dest = target.join(item);
                    match config_action(original.is_file(), suffix == ".trace", suffix == ".lock") {
                        ConfigAction::Link => symlink(original, dest)?,
                        ConfigAction::Block => fs::create_dir(dest)?,
                        ConfigAction::Omit => {}
                    }
                }
            }
        }
        Ok(())
    }

    // Entered by the prebuilt cache reader after it has checked the pinned dependencies.
    pub(crate) fn lake(input: &OsStr, output: &OsStr) -> Result<u8> {
        let root = env::current_dir()?;
        let source = root.join(REG);
        let view = tempfile::Builder::new()
            .prefix(".report-workspace-")
            .tempdir_in(source.parent().unwrap())?;
        links(&source, view.path(), ".lake")?;
        let cache = view.path().join(".lake");
        fs::create_dir(&cache)?;
        if source.join(".lake").is_dir() {
            links(&source.join(".lake"), &cache, "config")?;
        }
        configs(&source, &cache)?;
        let lake = env::var_os("LAKE_BIN")
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "lake".into());
        let status = command(lake)
            .arg("-d")
            .arg(view.path())
            .args(["script", "run", "leanInspector/frozenDependencies"])
            .arg(input)
            .arg(output)
            .status()?;
        if !status.success() {
            eprintln!("For missing or stale Lake configurations, run make lean-report-prepare with the same LEAN_TARGETS or FULL_BUILD=1.");
        }
        Ok(exit_status(status))
    }
}
