//! Compiler-layer checkpoints. The manifest is the commit marker for the payload.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[derive(Clone, Copy)]
enum Action {
    Mark,
    Save,
    Restore,
    Invalid,
}

#[cfg_attr(verus_keep_ghost, verus_spec(op => ensures
    (op is Mark) == (name@ == "mark".spec_bytes()),
    (op is Save) == (name@ == "save".spec_bytes()),
    (op is Restore) == (name@ == "restore".spec_bytes()),
    (op is Invalid) == (name@ != "mark".spec_bytes() && name@ != "save".spec_bytes()
        && name@ != "restore".spec_bytes()),
))]
fn action(name: &[u8]) -> Action {
    use crate::publication_bytes::equal_bytes;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("mark");
        reveal_strlit("save");
        reveal_strlit("restore");
        vstd::string::is_ascii_spec_bytes("mark");
        vstd::string::is_ascii_spec_bytes("save");
        vstd::string::is_ascii_spec_bytes("restore");
        assert("mark".spec_bytes()[0] != "save".spec_bytes()[0]);
        assert("mark".spec_bytes() != "save".spec_bytes());
    }
    if equal_bytes(name, "mark".as_bytes()) {
        Action::Mark
    } else if equal_bytes(name, "save".as_bytes()) {
        Action::Save
    } else if equal_bytes(name, "restore".as_bytes()) {
        Action::Restore
    } else {
        Action::Invalid
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(shared => ensures
    shared == (op is Mark || op is Save)
))]
fn read_only(op: Action) -> bool {
    matches!(op, Action::Mark | Action::Save)
}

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
    use super::{Action, Restore, action, read_only, source};
    use crate::module_promotion::runtime::Scratch;
    use crate::{progress_archive::runtime as archive, progress_scan::runtime as scan};
    use serde_json::{Value, json};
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

    // Lake holds the checkout directory itself, even before .lake exists.
    fn guard(root: &Path, op: Action) -> Result<fs::File> {
        let lock = fs::File::options()
            .read(true)
            .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
            .open(root)
            .map_err(|e| format!("cannot open checkout {}: {e}", root.display()))?;
        let result = if read_only(op) {
            lock.try_lock_shared()
        } else {
            lock.try_lock()
        };
        match result {
            Ok(()) => Ok(lock),
            Err(fs::TryLockError::WouldBlock) => {
                Err(format!("checkout is busy: {}", root.display()).into())
            }
            Err(fs::TryLockError::Error(e)) => {
                Err(format!("cannot lock checkout {}: {e}", root.display()).into())
            }
        }
    }

    fn save(
        build: &Path,
        directory: &Path,
        groups: u64,
        paths: &[String],
        seeds: impl FnOnce() -> Result<Value>,
    ) -> Result<()> {
        if paths.is_empty() {
            println!("LEAN_REPORT_PROGRESS groups=0 bytes=0");
            return Ok(());
        }
        let identity = coordinates(ID)?;
        let seeds = seeds()?;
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

    fn restore(
        root: &Path,
        build: &Path,
        directory: &Path,
        seeds: impl FnOnce() -> Result<Value>,
    ) -> Result<()> {
        let record: Value = serde_json::from_reader(fs::File::open(directory.join(RECORD))?)?;
        let identity = coordinates(ID)?;
        let seeds = seeds()?;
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
        let _guard = guard(root, Action::Restore)?;
        let count = archive::restore(build, &archive, digest, files)?;
        println!("LEAN_REPORT_PROGRESS restored={count} bytes={bytes}");
        Ok(())
    }

    pub(crate) fn apply(name: &str, root: &Path, directory: &Path, seeds: &Value) -> Result<()> {
        execute(action(name.as_bytes()), root, directory, || {
            Ok(seeds.clone())
        })
    }

    fn execute(
        op: Action,
        root: &Path,
        directory: &Path,
        seeds: impl FnOnce() -> Result<Value>,
    ) -> Result<()> {
        let root = root.canonicalize()?;
        let lake = root.join(".lake");
        let build = lake.join("build");
        if lake.is_symlink() || build.is_symlink() || directory.is_symlink() {
            return Err("unexpected symbolic link in compiler progress path".into());
        }
        let directory = std::path::absolute(directory)?;
        let parent = directory.parent().ok_or("missing progress parent")?;
        let baseline = parent.join("report-preparation-baseline.json");
        match op {
            Action::Mark => {
                let _guard = guard(&root, op)?;
                let scratch = Scratch::named(parent, ".progress-baseline")?;
                let file = scratch.0.join("baseline");
                fs::write(&file, serde_json::to_vec(&scan::mark(&build)?)?)?;
                fs::rename(file, baseline)?;
            }
            Action::Save => {
                let before: Value = serde_json::from_reader(fs::File::open(baseline)?)?;
                let _guard = guard(&root, op)?;
                let (groups, paths) = scan::select(&build, &before)?;
                save(&build, &directory, groups, &paths, seeds)?;
            }
            Action::Restore => restore(&root, &build, &directory, seeds)?,
            Action::Invalid => return Err("invalid compiler progress operation".into()),
        }
        Ok(())
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let usage = || {
            eprintln!("usage: compiler-progress mark|save|restore ROOT DIRECTORY");
            ExitCode::from(2)
        };
        let [op, root, directory] = args else {
            return usage();
        };
        let op = action(op.as_encoded_bytes());
        if matches!(op, Action::Invalid) {
            return usage();
        }
        execute(op, Path::new(root), Path::new(directory), || {
            coordinates(SEEDS)
        })
        .map(|()| ExitCode::SUCCESS)
        .unwrap_or_else(|error| {
            eprintln!("{error}");
            ExitCode::FAILURE
        })
    }
}
