#![allow(unexpected_cfgs)]

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Only the entry and assembler receive execute permissions in the published package.
pub fn member_mode(executable: bool) -> (mode: u32)
    ensures mode == if executable { 0o755u32 } else { 0o644u32 },
{
    if executable { 0o755 } else { 0o644 }
}

/// A failed staged command cannot publish its archive over a previous release.
pub fn publish_archive<T, F: FnOnce() -> T>(entry_ok: bool, tar_ok: bool, publish: F)
    -> (result: Option<T>)
    requires entry_ok && tar_ok ==> publish.requires(()),
    ensures result.is_some() == (entry_ok && tar_ok),
        result.is_some() ==> publish.ensures((), result.unwrap()),
{
    if entry_ok && tar_ok { Some(publish()) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
mod package {
    use std::fs;
    use std::io;
    use std::os::unix::fs::PermissionsExt;
    use std::path::Path;
    use std::process::{Command, Stdio};

    fn install(source: &Path, destination: &Path, executable: bool) -> io::Result<()> {
        fs::copy(source, destination)?;
        fs::set_permissions(
            destination,
            fs::Permissions::from_mode(super::member_mode(executable)),
        )
    }

    pub fn write(binary: &Path, output: &Path) -> io::Result<()> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let stage = tempfile::tempdir()?;
        let package = stage.path().join("trureturing-lean-report");
        let inspector = package.join("tools/lean-inspector");
        let scripts = package.join("tools/scripts/report");
        fs::create_dir_all(inspector.join("bin"))?;
        fs::create_dir_all(&scripts)?;

        let source = root.join("tools/lean-inspector");
        let entry = inspector.join("trureturing-lean-report");
        install(&root.join("LICENSE"), &package.join("LICENSE"), false)?;
        install(&source.join("scoped.py"), &entry, true)?;
        for module in [
            "build_work.py",
            "materials.py",
            "native.py",
            "publication.py",
            "protected.py",
        ] {
            install(&source.join(module), &inspector.join(module), false)?;
        }
        let selection = "tools/scripts/report/lean-report-selection.py";
        install(&root.join(selection), &package.join(selection), false)?;
        install(
            binary,
            &inspector.join("bin/trureturing-scoped-report"),
            true,
        )?;

        let entry_ok = Command::new(entry)
            .arg("--help")
            .env("PYTHONDONTWRITEBYTECODE", "1")
            .stdout(Stdio::null())
            .status()?
            .success();
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let archive = tempfile::NamedTempFile::new_in(parent)?;
        let tar_ok = entry_ok
            && Command::new("tar")
                .arg("-czf")
                .arg(archive.path())
                .arg("-C")
                .arg(stage.path())
                .arg("trureturing-lean-report")
                .status()?
                .success();
        super::publish_archive(entry_ok, tar_ok, || {
            archive
                .as_file()
                .set_permissions(fs::Permissions::from_mode(0o644))?;
            archive.persist(output).map(|_| ()).map_err(io::Error::from)
        })
        .ok_or_else(|| io::Error::other("staged Inspector or archive creation failed"))?
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let [binary, output] = args.as_slice() else {
        eprintln!("usage: package ASSEMBLER OUTPUT");
        std::process::exit(2);
    };
    if let Err(error) = package::write(binary.as_ref(), output.as_ref()) {
        eprintln!("scoped report package: {error}");
        std::process::exit(1);
    }
}
