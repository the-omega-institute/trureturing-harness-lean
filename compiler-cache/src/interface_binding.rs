//! Resolve the same registered interface for compiler keys and Report installs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (member && lean && !repeated)
))]
fn interface_member(member: bool, lean: bool, repeated: bool) -> bool {
    member && lean && !repeated
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::interface_member;
    use crate::compiler_install::runtime::clean_path;
    use serde::Deserialize;
    use std::{
        collections::BTreeSet,
        env,
        ffi::OsString,
        fs, io,
        path::{Path, PathBuf},
        process::{Command, Output},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    struct Manifest {
        packages: Vec<Package>,
    }

    #[derive(Deserialize)]
    struct Package {
        name: String,
        rev: Option<String>,
    }

    // Reg inventory can materialize a path package. Run the compiler's
    // admission checks before the publisher asks it for a snapshot.
    pub(crate) fn compiler_inputs(root: &Path) -> Result<(String, String, String)> {
        use crate::publication_policy as policy;
        let overrides = ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]
            .map(|name| std::env::var_os(name).unwrap_or_default());
        let [path, src_path, sysroot, opts] =
            overrides.each_ref().map(|value| value.as_encoded_bytes());
        if !policy::unoverridden(path, src_path, sysroot, opts) {
            return Err("overridden compiler environment".into());
        }
        let manifest: Manifest = serde_json::from_reader(io::BufReader::new(fs::File::open(
            root.join("lake-manifest.json"),
        )?))?;
        let names: Vec<_> = manifest
            .packages
            .iter()
            .map(|p| p.name.as_bytes())
            .collect();
        let revision = policy::resolved_mathlib(&names)
            .and_then(|i| manifest.packages[i].rev.as_deref())
            .filter(|rev| policy::commit_id(rev.as_bytes()))
            .ok_or("invalid resolved mathlib revision")?;
        let elan = std::env::var_os("ELAN_TOOLCHAIN").unwrap_or_default();
        Ok((
            fs::read_to_string(root.join("lean-toolchain"))?
                .trim()
                .to_owned(),
            revision.to_owned(),
            elan.into_string().map_err(|_| "invalid ELAN_TOOLCHAIN")?,
        ))
    }

    pub(crate) fn regular_pin(root: &Path, path: &str) -> Result<bool> {
        match fs::symlink_metadata(root.join(path)) {
            Ok(m) if m.is_file() => Ok(true),
            Ok(_) => Err(format!("invalid release pin {path}").into()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    pub(crate) fn workspace(root: &Path) -> Result<bool> {
        if root.join("src/OmegaChecks/strict_lake.py").is_file() {
            return Err("Omega workspaces require the overlay planner".into());
        }
        regular_pin(root, "Meta/tools-release.json")
    }

    pub(crate) const INSPECTOR: &str = "tools/lean-inspector";
    pub(crate) fn lean_file(path: &Path) -> bool {
        path.extension().is_some_and(|v| v == "lean")
            && path.file_name().is_some_and(|v| v != "lakefile.lean")
    }

    pub(crate) fn installed(root: &Path, p: &Path) -> Result<()> {
        clean_path(p)?;
        let file = root.join(p);
        if !file.is_file() || file.canonicalize()? != file {
            return Err(format!("missing or redirected source {}", p.display()).into());
        }
        Ok(())
    }

    #[derive(Deserialize)]
    pub(crate) struct Binding {
        revision: String,
        pub(crate) source_dir: PathBuf,
        pub(crate) config_dir: PathBuf,
        pub(crate) build: PathBuf,
        pub(crate) sources: Vec<PathBuf>,
    }

    pub(crate) fn interface_binding(
        root: &Path,
        mut run: impl FnMut(&mut Command) -> Result<Output>,
    ) -> Result<Option<Binding>> {
        let default = root.join(".config/mise/conf.d");
        let profile = "reg-interface.toml";
        if !default.join(profile).is_file() {
            return Ok(None);
        }
        let binary = match env::var_os("TRURETURING_INTERFACE_INVENTORY").filter(|s| !s.is_empty())
        {
            Some(binary) => binary,
            None => {
                let config = env::var_os("TRURETURING_REG_CONFIG_DIR")
                    .filter(|v| !v.is_empty())
                    .map(PathBuf::from)
                    .unwrap_or(default)
                    .canonicalize()?;
                let mut mise = Command::new("mise");
                mise.arg("-C")
                    .arg(&config)
                    .args([
                        "which",
                        "trureturing-interface-inventory",
                        "--tool",
                        "http:trureturing-interface-inventory",
                    ])
                    .env("MISE_OVERRIDE_CONFIG_FILENAMES", profile)
                    .env(
                        "MISE_CEILING_PATHS",
                        config.parent().ok_or("missing config parent")?,
                    );
                let selection = run(&mut mise)?;
                if !selection.status.success() {
                    return Err("cannot resolve the Reg inventory".into());
                }
                OsString::from(std::str::from_utf8(&selection.stdout)?.trim_end_matches('\n'))
            }
        };
        let result = run(Command::new(binary).arg(root))?;
        if !result.status.success() {
            return Err(format!(
                "Reg inventory failed: {}",
                String::from_utf8_lossy(&result.stderr)
            )
            .into());
        }
        let binding: Binding = serde_json::from_slice(&result.stdout)?;
        for dir in [&binding.source_dir, &binding.config_dir, &binding.build] {
            clean_path(dir)?;
        }
        if !crate::publication_policy::commit_id(binding.revision.as_bytes())
            || binding.sources.is_empty()
            || !binding.build.starts_with("lean-inspector")
            || binding.source_dir.starts_with(INSPECTOR)
        {
            return Err("invalid Reg interface package".into());
        }
        let mut seen = BTreeSet::new();
        for source in &binding.sources {
            if !interface_member(
                source.starts_with(&binding.source_dir),
                lean_file(source),
                !seen.insert(source),
            ) {
                return Err("invalid Reg interface source".into());
            }
            installed(root, source)?;
        }
        let dsl = binding.config_dir.join("lakefile.lean");
        let config = if root.join(&dsl).is_file() {
            dsl
        } else {
            binding.config_dir.join("lakefile.toml")
        };
        installed(root, &config)?;
        Ok(Some(binding))
    }
}
