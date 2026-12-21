//! Retire products of the two libraries that moved to leanInspector.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::policy::retired_report_library;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Ok::<bool, ()>(false)) == (directory == None::<bool>),
    (result == Ok::<bool, ()>(true)) == (directory == Some(true)),
    (result == Err::<bool, ()>(())) == (directory == Some(false))
))]
fn private_component(directory: Option<bool>) -> std::result::Result<bool, ()> {
    match directory {
        None => Ok(false),
        Some(true) => Ok(true),
        Some(false) => Err(()),
    }
}

#[cfg(not(verus_keep_ghost))]
fn private_dir(lake: &Path, suffix: &Path) -> Result<bool> {
    // Suffixes are fixed output names. Check .lake itself and every ancestor.
    let mut path = lake.to_owned();
    for part in std::iter::once(OsStr::new("")).chain(suffix.iter()) {
        if !part.is_empty() {
            path.push(part);
        }
        match private_component(kind(&path)?.map(|k| k.is_dir())) {
            Ok(false) => return Ok(false),
            Ok(true) => (),
            Err(()) => {
                return Err(format!(
                    "cache output is not a private directory: {}",
                    path.display()
                )
                .into());
            }
        }
    }
    Ok(true)
}

#[cfg(not(verus_keep_ghost))]
fn validate(path: &Path) -> Result<()> {
    for item in fs::read_dir(path)? {
        let item = item?;
        let kind = item.file_type()?;
        if kind.is_symlink() {
            return Err(format!(
                "cache output contains a forbidden symlink: {}",
                item.path().display()
            )
            .into());
        }
        if kind.is_dir() {
            validate(&item.path())?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn obsolete(lake: &Path, config: &Path) -> Result<Vec<PathBuf>> {
    let mut outputs = Vec::new();
    if !config.is_file() {
        return Ok(outputs);
    }
    let text = fs::read_to_string(config)?;
    let package = toml::from_str::<toml::Table>(text.trim_start_matches('\u{feff}'))?;
    let root_package = package.get("name").and_then(toml::Value::as_str) == Some("trureturing");
    if !root_package {
        return Ok(outputs);
    }
    let libraries = match package.get("lean_lib") {
        None => &[][..],
        Some(toml::Value::Array(items)) if items.iter().all(toml::Value::is_table) => {
            items.as_slice()
        }
        Some(_) => {
            return Err(format!(
                "Invalid FILEMAP at {}: files must be an array containing only tables.",
                config.display()
            )
            .into())
        }
    };
    for name in ["LeanInformationAudit", "LeanInformationAuditAnalysis"] {
        let declared = libraries
            .iter()
            .any(|lib| lib.get("name").and_then(toml::Value::as_str) == Some(name));
        if retired_report_library(root_package, declared) {
            for facet in ["build/lib/lean", "build/ir"] {
                let relative = Path::new(facet).join(name);
                if private_dir(lake, &relative)? {
                    outputs.push(lake.join(relative));
                }
            }
        }
    }
    Ok(outputs)
}

#[cfg(not(verus_keep_ghost))]
impl Admission {
    pub(in crate::runtime::native) fn retire(&self, state: &mut report_cache::State) -> Result<()> {
        self.retire_project(&mut state.project)
    }

    pub(in crate::runtime::native) fn retire_project(
        &self,
        project: &mut report_cache::Warmth,
    ) -> Result<()> {
        self.retire_with(project, |path| fs::remove_dir_all(path))
    }

    fn retire_with(
        &self,
        project: &mut report_cache::Warmth,
        mut remove: impl FnMut(&Path) -> io::Result<()>,
    ) -> Result<()> {
        let lake = self.owned_lake()?;
        let outputs = obsolete(lake, &lake.with_file_name("lakefile.toml"))?;
        if outputs.is_empty() {
            return Ok(());
        }
        let reg = Path::new("build/reg");
        let has_reg = private_dir(lake, reg)?;
        for output in &outputs {
            validate(output)?;
        }
        // Reg may refer to an old owner. Keep that owner to trigger retry if
        // Reg removal is interrupted. Validate all trees before the first write.
        if has_reg {
            let reg = lake.join(reg);
            validate(&reg)?;
            remove(&reg)?;
        }
        for output in outputs {
            remove(&output)?;
        }
        *project = report_cache::Warmth::probe(&lake.join("build/lib/lean"));
        Ok(())
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use report_cache::{State, Warmth};

    const OLD: &str = "build/lib/lean/LeanInformationAudit";
    const OTHER: &str = "build/ir/LeanInformationAuditAnalysis";
    const REG: &str = "build/reg";

    fn fixture() -> Result<(tempfile::TempDir, Admission)> {
        let tmp = report_pins::tests::fixture()?;
        let root = tmp.path().canonicalize()?;
        let lake = root.join(".lake");
        for name in [OLD, OTHER, REG] {
            fs::create_dir_all(lake.join(name))?;
            fs::write(lake.join(name).join("old.olean"), "old")?;
        }
        fs::write(root.join("lakefile.toml"), "name = 'trureturing'")?;
        let admission = acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        Ok((tmp, admission))
    }

    #[test]
    fn validate_all_outputs_before_removing_reg_or_any_old_owner() -> Result<()> {
        let (_tmp, admission) = fixture()?;
        let lake = &admission.lake;
        let mut state = State::inspect(lake);
        for path in [OTHER, REG] {
            let link = lake.join(path).join("nested/link");
            fs::create_dir_all(link.parent().unwrap())?;
            symlink("dangling", &link)?;
            let error = admission.retire(&mut state).unwrap_err();
            assert_eq!(
                error.to_string(),
                format!(
                    "cache output contains a forbidden symlink: {}",
                    link.display()
                )
            );
            for dir in [REG, OLD, OTHER] {
                assert!(lake.join(dir).join("old.olean").is_file());
            }
            fs::remove_file(link)?;
        }
        let path = lake.join("build/ir");
        fs::rename(&path, lake.join("saved"))?;
        symlink(lake.join("saved"), &path)?;
        assert_eq!(
            admission.retire(&mut state).unwrap_err().to_string(),
            format!(
                "cache output is not a private directory: {}",
                path.display()
            )
        );
        assert!(lake.join(REG).is_dir());
        Ok(())
    }

    #[test]
    fn interrupted_removal_retries_from_remaining_owner_and_reprobes_only_project() -> Result<()> {
        let (_tmp, admission) = fixture()?;
        let lake = &admission.lake;
        let mut state = State::inspect(lake);
        assert_eq!(state.project, Warmth::Warm);
        state.mathlib = Warmth::Failed("previous probe".into());
        let mut seen = Vec::new();
        let result = admission.retire_with(&mut state.project, |path| {
            seen.push(path.strip_prefix(lake).unwrap().to_owned());
            if path.ends_with(OLD) {
                return Err(io::Error::other("interrupted"));
            }
            fs::remove_dir_all(path)
        });
        assert_eq!(result.unwrap_err().to_string(), "interrupted");
        assert_eq!(seen, [Path::new(REG), Path::new(OLD)]);
        assert!(!lake.join(REG).exists());
        assert!(lake.join(OLD).exists());
        assert_eq!(state.project, Warmth::Warm);
        admission.retire(&mut state)?;
        assert_eq!(state.mathlib, Warmth::Failed("previous probe".into()));
        assert_eq!(state.project, Warmth::Cold);
        assert!(!lake.join(OTHER).exists());
        fs::create_dir(lake.join(REG))?;
        admission.retire(&mut state)?;
        assert!(lake.join(REG).exists());
        Ok(())
    }

    #[test]
    fn only_undeclared_root_libraries_lose_ownership() -> Result<()> {
        let (tmp, admission) = fixture()?;
        let lake = &admission.lake;
        let config = tmp.path().join("lakefile.toml");
        let mut state = State::inspect(lake);
        fs::remove_file(&config)?;
        admission.retire(&mut state)?;
        for text in [
            "name='fixture'\nlean_lib=false",
            "name='trureturing'\nlean_lib=[{name='LeanInformationAudit'},{name='LeanInformationAuditAnalysis'}]",
        ] {
            fs::write(&config, text)?;
            admission.retire(&mut state)?;
            assert!(lake.join(REG).is_dir());
        }
        fs::write(&config, "name='trureturing'\nlean_lib=[0]")?;
        assert!(admission
            .retire(&mut state)
            .unwrap_err()
            .to_string()
            .starts_with("Invalid FILEMAP at "));
        assert!(lake.join(REG).is_dir());
        fs::write(
            config,
            "name='trureturing'\n[[lean_lib]]\nname='LeanInformationAudit'",
        )?;
        admission.retire(&mut state)?;
        assert!(lake.join(OLD).is_dir());
        assert!(!lake.join(OTHER).exists());
        assert!(!lake.join(REG).exists());
        assert_eq!(state.project, Warmth::Warm);
        Ok(())
    }
}
