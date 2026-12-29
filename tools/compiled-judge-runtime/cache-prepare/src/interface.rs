//! The installed interface inventory reads the actual checkout. Relocate
//! only its interfacePaths command so Lake writes inside a sibling of Reg.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (script && run && paths && selected && readonly && private),
))]
fn allowed(
    script: bool,
    run: bool,
    paths: bool,
    selected: bool,
    readonly: bool,
    private: bool,
) -> bool {
    script && run && paths && selected && readonly && private
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{
        lake::prebuilt::REG_VIEW,
        view,
        workspace::native::{command, kind, Result},
    };
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs,
        os::unix::{fs::symlink, process::CommandExt},
        path::{Path, PathBuf},
    };

    fn project(reg: &Path, view: &Path) -> Result<()> {
        const MANIFEST: &str = "lake-manifest.json";
        let mut manifest = crate::unique_json::decode(&fs::read(reg.join(MANIFEST))?)?;
        let source = manifest["packagesDir"]
            .as_str()
            .filter(|s| !s.is_empty())
            .ok_or("invalid Reg packagesDir")?;
        let packages = reg.join(source);
        view::project(reg, view, &[".lake", MANIFEST])?;
        let cache = view.join(".lake");
        fs::create_dir(&cache)?;
        let overrides = reg.join(".lake/package-overrides.json");
        if kind(&overrides)?.is_some() {
            symlink(overrides, cache.join("package-overrides.json"))?;
        }
        let target = cache.join("packages");
        fs::create_dir(&target)?;
        view::project(&packages, &target, &[])?;
        manifest["packagesDir"] = ".lake/packages".into();
        fs::write(view.join(MANIFEST), serde_json::to_vec(&manifest)?)?;
        Ok(())
    }

    pub(crate) fn run(args: &[OsString]) -> Result<u8> {
        let reg = env::current_dir()?;
        let root = reg.parent().ok_or("missing Reg host")?;
        let exe = env::current_exe()?.canonicalize()?;
        let view = PathBuf::from(env::var_os(REG_VIEW).ok_or("missing private inventory view")?);
        let selected = reg == root.join("Reg")
            && env::var_os(crate::native::VIEW).as_deref() == Some(exe.as_os_str());
        let readonly =
            env::var_os("STRATALINT_LEAN_INVENTORY_READ_ONLY").as_deref() == Some(OsStr::new("1"));
        if !super::allowed(
            args.first().is_some_and(|a| a == "script"),
            args.get(1).is_some_and(|a| a == "run"),
            args.get(2)
                .is_some_and(|a| a == "leanInspectorInterface/interfacePaths"),
            selected,
            readonly,
            view::private_dir(root, &view, b".reg-inventory-")?,
        ) || fs::read_dir(&view)?.next().is_some()
        {
            return Err(
                "expected the interface inventory Lake script in a private Reg view".into(),
            );
        }
        crate::native::locked(root, &exe, selected, crate::native::full_build())?;
        let lake = crate::sparse::installed_lake(root)?;
        if lake.canonicalize()? == exe {
            return Err("inventory cannot invoke its own Lake adapter".into());
        }
        project(&reg, &view)?;
        // Replace the shim. The inventory's parent retains the writer, process
        // group and both temporary directories through the last child.
        Err(command(lake)
            .arg("-d")
            .arg(&view)
            .args(args)
            .env_remove(REG_VIEW)
            .exec()
            .into())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn projects_only_packages_and_the_override_into_a_private_cache() -> Result<()> {
            let host = tempfile::tempdir()?;
            let host = host.path().canonicalize()?;
            let reg = host.join("Reg");
            let view = host.join(".reg-inventory-test");
            let packages = host.join(".lake/packages");
            fs::create_dir_all(packages.join("interface"))?;
            fs::create_dir_all(reg.join(".lake/config"))?;
            fs::create_dir(&view)?;
            fs::write(reg.join("lakefile.toml"), "reg")?;
            let overrides = reg.join(".lake/package-overrides.json");
            symlink("missing", &overrides)?;
            let source = reg.join("lake-manifest.json");
            let original =
                br#"{"packagesDir":"../.lake/packages","packages":[{"name":"interface"}]}"#;
            fs::write(&source, original)?;
            project(&reg, &view)?;
            assert_eq!(fs::read(source)?, original);
            let entry = |p: &str| fs::read_link(view.join(p));
            assert_eq!(entry("lakefile.toml")?, reg.join("lakefile.toml"));
            assert_eq!(entry(".lake/package-overrides.json")?, overrides);
            assert_eq!(
                view.join(".lake/packages/interface").canonicalize()?,
                packages.join("interface")
            );
            assert!(!view.join(".lake/config").exists());
            let actual = fs::read(view.join("lake-manifest.json"))?;
            let mut expected = crate::unique_json::decode(original)?;
            expected["packagesDir"] = ".lake/packages".into();
            assert_eq!(crate::unique_json::decode(&actual)?, expected);
            Ok(())
        }

        #[test]
        fn invalid_or_repeated_package_roots_fail_before_projection() -> Result<()> {
            let host = tempfile::tempdir()?;
            let reg = host.path().join("Reg");
            let view = host.path().join(".reg-inventory-test");
            fs::create_dir(&reg)?;
            fs::create_dir(&view)?;
            for input in [
                r#"{}"#,
                r#"{"packagesDir":false}"#,
                r#"{"packagesDir":""}"#,
                r#"{"packagesDir":"a","packages\u0044ir":"b"}"#,
            ] {
                fs::write(reg.join("lake-manifest.json"), input)?;
                assert!(project(&reg, &view).is_err());
                assert!(fs::read_dir(&view)?.next().is_none());
            }
            Ok(())
        }
    }
}
