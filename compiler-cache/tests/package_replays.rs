//! Installed-package regressions. Verus records the external inputs while
//! Cargo runs the assertions against the assembled candidate.

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../src/operation_budget.rs"]
mod operation_budget;

#[cfg(verus_keep_ghost)]
#[verifier::external]
fn catalog_sources() -> [&'static [u8]; 2] {
    [
        include_bytes!("catalog/replay.rs"),
        include_bytes!("fixtures/package_commands.rs"),
    ]
}

#[cfg(not(verus_keep_ghost))]
#[path = "catalog/replay.rs"]
mod catalog;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn sparse_drivers() -> [(&'static str, &'static [u8]); 2] {
    [
        ("sparse_package.py", include_bytes!("sparse_package.py")),
        (
            "fixtures/sparse_release_gh.py",
            include_bytes!("fixtures/sparse_release_gh.py"),
        ),
    ]
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn catalog_record() -> &'static [u8] {
    include_bytes!("catalog/original.json")
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn approved_seed_drivers() -> [(&'static str, &'static [u8]); 2] {
    [
        (
            "approved_seed_route.py",
            include_bytes!("approved_seed_route.py"),
        ),
        (
            "tests/approved_seed_inputs.py",
            include_bytes!("approved_seed_inputs.py"),
        ),
    ]
}

#[cfg(not(verus_keep_ghost))]
mod installed {
    use super::*;
    use std::env;
    use std::ffi::OsString;
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;

    struct Drivers(PathBuf);

    impl Drivers {
        fn stage(name: &str, files: &[(&str, &[u8])]) -> Self {
            let root =
                env::temp_dir().join(format!("compiler-package-{name}-{}", std::process::id()));
            fs::create_dir(&root).unwrap();
            let drivers = Self(root);
            for (relative, bytes) in files {
                let path = drivers.0.join(relative);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, bytes).unwrap();
            }
            drivers
        }

        fn run(&self, script: &str, arguments: &[OsString]) {
            let status = Command::new("python3")
                .arg("-B")
                .arg(self.0.join(script))
                .args(arguments)
                .status()
                .unwrap();
            assert!(status.success(), "{script}: {status}");
        }
    }

    impl Drop for Drivers {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn package() -> PathBuf {
        PathBuf::from(env::var_os("COMPILER_CACHE_PACKAGE").expect("set COMPILER_CACHE_PACKAGE"))
            .canonicalize()
            .unwrap()
    }

    fn publication() -> OsString {
        package()
            .join("bin/trureturing-compiler-publication")
            .into()
    }

    #[test]
    #[ignore = "requires the assembled compiler package"]
    fn approved_seed() {
        let drivers = Drivers::stage("approved-seed", &approved_seed_drivers());
        fs::copy(
            package().join("bin/approved_seed_inputs.py"),
            drivers.0.join("approved_seed_inputs.py"),
        )
        .unwrap();
        drivers.run("tests/approved_seed_inputs.py", &[]);
        drivers.run("approved_seed_route.py", &[package().into()]);
    }

    #[test]
    #[ignore = "requires the extracted compiler archive and pinned Lake"]
    fn sparse() {
        let source = env::var_os("COMPILER_CACHE_SOURCE").expect("set COMPILER_CACHE_SOURCE");
        Drivers::stage("sparse", &sparse_drivers())
            .run("sparse_package.py", &[package().into(), source]);
    }

    #[test]
    #[ignore = "requires the installed compiler and authenticated catalog inputs"]
    fn catalog() {
        let driver = Drivers::stage("catalog", &[]);
        super::catalog::replay(&driver.0, &PathBuf::from(publication()));
    }
}
