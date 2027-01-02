#![cfg(not(verus_keep_ghost))]
//! The #837 launcher installs a locked snapshot before it starts a Report
//! reader. The installed source paths remain visible to later build steps.
//! The native planner reads those files, including ignored Inspector sources.
use super::super::{catalog_checkout, reuse::Result};
use crate::workspace::native::{
    directories, host_inputs, inherit_guard, install_snapshot, install_tool, interface_tools, kind,
    prepare_reg, reg_config, require_file, shared_guard, which, ISSUER, MAKE_PATH, MAKE_ROOT,
    MARKER, OVERRIDES, REG_CONFIG,
};
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io,
    path::{Path, PathBuf},
    process::{Command, Output},
};

// Both host restore profiles select 6b661e4e. Its manifest includes two
// Inspector tests no longer present in the publisher's compiler checkout.
const INVENTORY: &str = "5e2ffa3678f3522d1b48ccb42c2b5289f41d11f6c60bec8aceb4d6d224195771";
const FROZEN: &str = include_str!("../../../../compiled-judge-runtime/frozen-inputs.txt");
const ARCHIVE: &str = include_str!("../../../../compiled-judge-runtime/archive-inputs.txt");

pub(super) struct Workspace(Option<Snapshot>);
struct Snapshot {
    guard: File,
    config: PathBuf,
    interfaces: Vec<(&'static str, PathBuf)>,
    _stage: tempfile::TempDir,
}

fn check(root: &Path) -> Result<()> {
    if directories(root, Path::new("Meta"), false)? && kind(&root.join(ISSUER))?.is_some() {
        return Err("the host tools archive became active during cache activation; retry".into());
    }
    host_inputs(root)
}

fn stage_package(package: &Path, stage: &Path) -> Result<Vec<PathBuf>> {
    let manifest = package.join("runtime-files.txt");
    require_file(&manifest)?;
    let listed = fs::read_to_string(manifest)?;
    if format!("{:x}", Sha256::digest(listed.as_bytes())) != INVENTORY {
        return Err("package source manifest differs from the pinned Report runtime".into());
    }
    let mut paths = Vec::new();
    for name in listed
        .lines()
        .chain(FROZEN.lines())
        .filter(|n| n.starts_with("tools/"))
        .chain(ARCHIVE.lines())
    {
        let relative = Path::new(name);
        // The released #837 installs from tools/ itself. Its private PR
        // readers are packaged separately and never replace these paths.
        directories(
            package,
            relative.parent().ok_or("missing package directory")?,
            false,
        )?;
        let source = package.join(relative);
        require_file(&source)?;
        directories(
            stage,
            relative.parent().ok_or("missing stage directory")?,
            true,
        )?;
        fs::copy(&source, stage.join(relative))?;
        paths.push(relative.to_owned());
    }
    Ok(paths)
}

impl Workspace {
    pub(super) fn scratch(root: &Path) -> Result<tempfile::TempDir> {
        let mut scratch = tempfile::Builder::new();
        scratch.prefix("report-restore-");
        if kind(&root.join(ISSUER))?.is_some() {
            require_file(&root.join(ISSUER))?;
            return Ok(scratch.tempdir()?);
        }
        check(root)?;
        let cache = Path::new("build/tools-releases");
        directories(root, cache, true)?;
        Ok(scratch.tempdir_in(root.join(cache))?)
    }

    pub(super) fn open(root: &Path) -> Result<Self> {
        if kind(&root.join(ISSUER))?.is_some() {
            require_file(&root.join(ISSUER))?;
            return Ok(Self(None));
        }
        check(root)?;
        let (_, manifest) = catalog_checkout::installed()?;
        let package = manifest.parent().ok_or("missing Report runtime package")?;
        let (cache, guard) = shared_guard(root)?;
        let scratch = std::env::temp_dir();
        if scratch.parent() != Some(cache.as_path()) || scratch.is_symlink() {
            return Err("Report runtime staging area changed before activation".into());
        }
        let config = reg_config(root)?;
        let interfaces = interface_tools(&config)?;
        let pin = "reg-workspace.toml";
        let tool = "http:trureturing-reg-workspace";
        install_tool(&config, pin, tool)?;
        let binary = which(&config, pin, tool, "trureturing-reg-workspace")?;
        let stage = tempfile::Builder::new()
            .prefix(".compiled-judge-runtime-")
            .tempdir_in(scratch)?;
        let mut paths = stage_package(package, stage.path())?;
        prepare_reg(&binary, root, stage.path(), &config, &interfaces)?;
        paths.extend(OVERRIDES.map(PathBuf::from));
        // Retain the package admission checks and the host installation side
        // effects. The reader itself only executes native Rust commands.
        for name in [
            "pr-report-readers/restore_pr_reports.py",
            "pr-report-readers/lean_generation_facets.py",
            "managed/StrataLint.Lean.dll",
        ] {
            require_file(&package.join(name))?;
        }
        install_snapshot(root, stage.path(), &paths, &guard, false, check)?;
        Ok(Self(Some(Snapshot {
            guard,
            config,
            interfaces,
            _stage: stage,
        })))
    }

    fn read(&self, command: &mut Command) -> io::Result<Output> {
        command
            .env_remove("TRURETURING_CACHE_RUNTIME_PACKAGE")
            .env_remove(MARKER)
            .env_remove(MAKE_ROOT)
            .env_remove(MAKE_PATH);
        if let Some(snapshot) = &self.0 {
            command
                .env(REG_CONFIG, &snapshot.config)
                .envs(snapshot.interfaces.iter().cloned());
            inherit_guard(command, &snapshot.guard);
        }
        command.output()
    }

    pub(super) fn restore(&self, root: &Path, names: &[String], pr: bool) -> Result<Value> {
        let (reader, manifest) = catalog_checkout::installed()?;
        catalog_checkout::restore(reader.as_deref(), root, &manifest, names, pr, |cmd| {
            self.read(cmd)
        })
    }
    pub(super) fn compilers(&self, root: &Path) -> Result<Value> {
        catalog_checkout::restore_compilers(root, |cmd| self.read(cmd))
    }

    pub(super) fn supplement(
        &self,
        root: &Path,
        names: &[String],
    ) -> Result<BTreeMap<String, Option<String>>> {
        let (reader, manifest) = catalog_checkout::installed()?;
        catalog_checkout::checkout(reader.as_deref(), root, &manifest, names, |cmd| {
            self.read(cmd)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::fs::symlink;

    #[test]
    fn staging_uses_the_install_filesystem_and_rejects_a_linked_release_pin() -> Result<()> {
        let checkout = tempfile::tempdir()?;
        let root = checkout.path();
        assert!(Workspace::scratch(root).is_err());
        for file in [
            "Makefile",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
        ] {
            fs::write(root.join(file), "")?;
        }
        let directory = Workspace::scratch(root)?;
        let path = directory.path().to_owned();
        assert_eq!(
            path.parent(),
            Some(root.join("build/tools-releases").as_path())
        );
        drop(directory);
        assert!(!path.exists());

        fs::create_dir(root.join("Meta"))?;
        let pin = root.join(ISSUER);
        symlink(root.join("Makefile"), &pin)?;
        assert!(Workspace::scratch(root).is_err());
        fs::remove_file(&pin)?;
        fs::write(pin, "{}")?;
        assert!(Workspace::open(root)?.0.is_none());
        Ok(())
    }

    #[test]
    fn wrong_runtime_inventory_is_rejected_before_any_file_is_staged() -> Result<()> {
        let package = tempfile::tempdir()?;
        let stage = tempfile::tempdir()?;
        fs::create_dir(package.path().join("tools"))?;
        fs::write(package.path().join("tools/other.lean"), "")?;
        fs::write(
            package.path().join("runtime-files.txt"),
            "tools/other.lean\n",
        )?;
        assert!(stage_package(package.path(), stage.path()).is_err());
        assert!(fs::read_dir(stage.path())?.next().is_none());
        Ok(())
    }
}
