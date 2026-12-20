//! Compiler-layer checkpoints. The manifest is the commit marker for the payload.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Restore {
    Refuse,
    Skip,
    CheckArchive,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Refuse) == !identity,
    (result is Skip) == (identity && !seeds),
    (result is CheckArchive) == (identity && seeds),
))]
fn source(identity: bool, seeds: bool) -> Restore {
    if !identity {
        Restore::Refuse
    } else if !seeds {
        Restore::Skip
    } else {
        Restore::CheckArchive
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Restore, source};
    use crate::module_promotion::runtime::Scratch;
    use crate::{progress_archive::runtime as archive, progress_scan::runtime as scan};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        env, ffi::OsString, fs, os::unix::fs::OpenOptionsExt, path::Path, process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const ID: &[&str] = &[
        "GITHUB_REPOSITORY",
        "GITHUB_REF",
        "GITHUB_SHA",
        "GITHUB_RUN_ID",
        "RUNNER_OS",
        "RUNNER_ARCH",
    ];
    const SEEDS: &[&str] = &["PROJECT_SEED", "DEPENDENCY_SEED"];
    const ARCHIVE: &str = "outputs.tar.gz";
    const RECORD: &str = "manifest.json";

    fn coordinates(keys: &[&str]) -> Result<Value> {
        let mut row = json!({});
        for key in keys {
            row[*key] =
                json!(env::var(key).map_err(|_| format!("missing progress coordinate {key}"))?);
        }
        Ok(row)
    }

    pub(crate) fn guard(lake: &Path, shared: bool) -> Result<fs::File> {
        let directory = env::home_dir()
            .ok_or("missing home")?
            .join(".cache/stratalint-lean-cache-guards");
        fs::create_dir_all(&directory)?;
        let key = Sha256::digest(lake.as_os_str().as_encoded_bytes());
        let lock = fs::File::options()
            .create(true)
            .append(true)
            .custom_flags(
                (rustix::fs::OFlags::NOFOLLOW | rustix::fs::OFlags::NONBLOCK).bits() as i32,
            )
            .open(directory.join(format!("{key:x}.lock")))?;
        if !lock.metadata()?.is_file() {
            return Err("expected a regular cache guard".into());
        }
        if shared {
            lock.try_lock_shared()?;
        } else {
            lock.try_lock()?;
        }
        Ok(lock)
    }

    fn save(build: &Path, directory: &Path, groups: u64, paths: &[String]) -> Result<()> {
        if paths.is_empty() {
            println!("LEAN_REPORT_PROGRESS groups=0 bytes=0");
            return Ok(());
        }
        let identity = coordinates(ID)?;
        let seeds = coordinates(SEEDS)?;
        fs::create_dir_all(directory)?;
        let stage = Scratch::named(directory, ".progress")?;
        let payload = stage.0.join(ARCHIVE);
        let digest = archive::pack(build, paths, &payload)?;
        let bytes = payload.metadata()?.len();
        let files = paths.len();
        let record = json!({"identity":identity,"seeds":seeds,"sha256":digest,"groups":groups,"files":files});
        fs::write(stage.0.join(RECORD), serde_json::to_vec(&record)?)?;
        let dest = directory.join(ARCHIVE);
        let manifest = directory.join(RECORD);
        for path in [&dest, &manifest] {
            if path.is_symlink() || (path.try_exists()? && !path.is_file()) {
                return Err("unsafe progress destination".into());
            }
        }
        // Preserve a previous payload until both renames succeed. Readers
        // bind the archive to the manifest digest before installing anything.
        let backup = stage.0.join("previous");
        let replace = dest.try_exists()?;
        if replace {
            fs::hard_link(&dest, &backup)?;
        }
        fs::rename(payload, &dest)?;
        if let Err(error) = fs::rename(stage.0.join(RECORD), manifest) {
            if replace {
                fs::rename(backup, &dest)?;
            } else {
                fs::remove_file(&dest)?;
            }
            return Err(error.into());
        }
        println!("LEAN_REPORT_PROGRESS groups={groups} files={files} bytes={bytes}");
        Ok(())
    }

    fn restore(lake: &Path, directory: &Path) -> Result<()> {
        let record: Value = serde_json::from_reader(fs::File::open(directory.join(RECORD))?)?;
        let identity = coordinates(ID)?;
        let seeds = coordinates(SEEDS)?;
        match source(record["identity"] == identity, record["seeds"] == seeds) {
            Restore::Refuse => {
                return Err(
                    "report preparation checkpoint has a different source, run or platform".into(),
                );
            }
            Restore::Skip => {
                println!("LEAN_REPORT_PROGRESS restored=0 reason=native-seed-changed");
                return Ok(());
            }
            Restore::CheckArchive => {}
        }
        let digest = record["sha256"].as_str().ok_or("missing progress digest")?;
        let files = record["files"]
            .as_u64()
            .ok_or("invalid checkpoint file count")?;
        let archive = directory.join(ARCHIVE);
        let bytes = archive.symlink_metadata()?.len();
        let _guard = guard(lake, false)?;
        let count = archive::restore(&lake.join("build"), &archive, digest, files)?;
        println!("LEAN_REPORT_PROGRESS restored={count} bytes={bytes}");
        Ok(())
    }

    fn execute(action: &str, root: &Path, directory: &Path) -> Result<ExitCode> {
        let lake = root.canonicalize()?.join(".lake");
        let build = lake.join("build");
        if lake.is_symlink() || build.is_symlink() || directory.is_symlink() {
            return Err("unexpected symbolic link in compiler progress path".into());
        }
        let directory = std::path::absolute(directory)?;
        let parent = directory.parent().ok_or("missing progress parent")?;
        let baseline = parent.join("report-preparation-baseline.json");
        match action {
            "mark" => {
                let _guard = guard(&lake, true)?;
                let scratch = Scratch::named(parent, ".progress-baseline")?;
                let file = scratch.0.join("baseline");
                fs::write(&file, serde_json::to_vec(&scan::mark(&build)?)?)?;
                fs::rename(file, baseline)?;
            }
            "changed" | "save" => {
                let before: Value = serde_json::from_reader(fs::File::open(baseline)?)?;
                if !before.is_object() {
                    return Err("invalid compiler progress baseline".into());
                }
                let probe = action == "changed";
                let _guard = if probe {
                    None
                } else {
                    Some(guard(&lake, true)?)
                };
                let (groups, paths) = scan::select(&build, &before, probe)?;
                if probe {
                    return Ok(if groups > 0 {
                        ExitCode::SUCCESS
                    } else {
                        ExitCode::FAILURE
                    });
                }
                save(&build, &directory, groups, &paths)?;
            }
            "restore" => restore(&lake, &directory)?,
            _ => unreachable!(),
        }
        Ok(ExitCode::SUCCESS)
    }
    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        if let [op, root, directory] = args {
            if let Some(action @ ("mark" | "changed" | "save" | "restore")) = op.to_str() {
                return execute(action, Path::new(root), Path::new(directory)).unwrap_or_else(
                    |error| {
                        eprintln!("{error}");
                        ExitCode::FAILURE
                    },
                );
            }
        }
        eprintln!("usage: compiler-progress mark|changed|save|restore ROOT DIRECTORY");
        ExitCode::from(2)
    }
}
