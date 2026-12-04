//! Project the active Reg dependency into the consumer compiler's Lake workspace.
use super::{Inventory, Result, inventory};
use crate::reg_manifest::{Snapshot, validate};
use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Serialize)]
pub struct Layout {
    source_files: BTreeMap<String, PathBuf>,
    library: PathBuf,
    lakefile: String,
    configuration_inputs: Vec<PathBuf>,
}

fn module_names(source: &Path, files: Vec<PathBuf>) -> Result<BTreeMap<String, PathBuf>> {
    let mut names = BTreeMap::new();
    for file in files {
        let relative = file.strip_prefix(source)?.with_extension("");
        let name = relative
            .to_str()
            .ok_or("invalid interface path")?
            .replace('/', ".");
        if names.insert(name, file).is_some() {
            return Err("duplicate interface module".into());
        }
    }
    if names.is_empty() {
        return Err("no Reg interface modules".into());
    }
    Ok(names)
}

/// The source-only preflight uses the checked package without translating a compiler layout.
pub(super) fn host_sources(root: &Path) -> Result<BTreeMap<String, PathBuf>> {
    if root
        .join(".config/mise/conf.d/reg-interface.toml")
        .is_file()
    {
        let data = inventory(root)?;
        return module_names(&data.source_dir, data.sources);
    }
    Ok(layout(root)?.source_files)
}

fn archive_sources(dir: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let ty = entry.file_type()?;
        if ty.is_dir() {
            archive_sources(&entry.path(), files)?;
        } else if ty.is_file() && entry.path().extension().is_some_and(|ext| ext == "lean") {
            files.push(entry.path());
        } else if ty.is_symlink() {
            return Err("unexpected symlink in the archived interface sources".into());
        }
    }
    Ok(())
}

fn translated_lakefile(package: &Path) -> Result<String> {
    let temp = tempfile::tempdir()?;
    let destination = temp.path().join("interface.toml");
    let translated = Command::new("lake")
        .current_dir(package)
        .args(["translate-config", "toml"])
        .arg(&destination)
        .output()?;
    if !translated.status.success() {
        return Err(String::from_utf8_lossy(&translated.stderr)
            .trim()
            .to_owned()
            .into());
    }
    Ok(fs::read_to_string(destination)?)
}

pub fn layout(root: &Path) -> Result<Layout> {
    let root = root.canonicalize()?;
    let reg_manifest = fs::read_to_string(root.join("Reg/lake-manifest.json"))?;
    validate(Snapshot {
        root_manifest: fs::read_to_string(root.join("lake-manifest.json"))?,
        reg_lakefile: fs::read_to_string(root.join("Reg/lakefile.toml"))?,
        reg_manifest: reg_manifest.clone(),
    })?;
    let manifest: Value = serde_json::from_str(&reg_manifest)?;
    let entry = manifest["packages"]
        .as_array()
        .ok_or("missing packages")?
        .iter()
        .find(|row| row["name"] == "leanInspectorInterface")
        .ok_or("missing interface")?;
    if entry["type"] == "git" {
        let Inventory {
            source_dir,
            config_dir,
            build,
            sources,
            ..
        } = inventory(&root)?;
        return Ok(Layout {
            source_files: module_names(&source_dir, sources)?,
            library: Path::new(".lake/build").join(build).join("lib/lean"),
            lakefile: translated_lakefile(&root.join(&config_dir))?,
            configuration_inputs: vec![config_dir.join("lakefile.lean")],
        });
    }

    let source = Path::new("tools/lean-inspector-interface");
    let package = root.join(source);
    let config = source.join("lakefile.toml");
    let lakefile = fs::read_to_string(root.join(&config))?;
    let descriptor: toml::Table = toml::from_str(&lakefile)?;
    let build = descriptor
        .get("buildDir")
        .and_then(toml::Value::as_str)
        .ok_or("missing interface buildDir")?;
    let mut files = Vec::new();
    let entry = package.join("LeanInformationAuditInterface.lean");
    if entry.is_file() {
        files.push(entry);
    }
    archive_sources(&package.join("LeanInformationAuditInterface"), &mut files)?;
    let sources = files
        .iter()
        .map(|file| file.strip_prefix(&root).map(Path::to_owned))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    Ok(Layout {
        source_files: module_names(source, sources)?,
        library: source.join(build).join("lib/lean"),
        lakefile,
        configuration_inputs: vec![config, source.join("lake-manifest.json")],
    })
}
