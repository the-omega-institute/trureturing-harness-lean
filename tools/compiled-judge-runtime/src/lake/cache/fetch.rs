//! RunCacheGet has two ownership modes. Only a fresh checkout is disposable.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// None means the directory probe failed and the link probe was skipped.
#[cfg_attr(verus_keep_ghost, verus_spec(error => ensures
    error.is_none() <==> (link == Some(false)),
    link.is_none() ==> error == Some("cache provisioning completed without creating .lake"),
    link == Some(true) ==> error == Some("cache provisioning produced a forbidden .lake symlink"),
))]
fn directory_error(link: Option<bool>) -> Option<&'static str> {
    match link {
        None => Some("cache provisioning completed without creating .lake"),
        Some(true) => Some("cache provisioning produced a forbidden .lake symlink"),
        Some(false) => None,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn private_directory_error(path: &Path) -> Option<&'static str> {
    directory_error(path.is_dir().then(|| path.is_symlink()))
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::lake::policy::{may_build_after_fetch, FetchFailure};
#[cfg(not(verus_keep_ghost))]
use admission::Admission;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use std::process::Output;

#[cfg(not(verus_keep_ghost))]
type Inventory = (Option<usize>, Vec<String>);

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub(in crate::lake) struct Failure {
    pub(in crate::lake) reason: String,
    pub(in crate::lake) safe_to_continue: bool,
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn publish(lake: &Path, revision: &str, overwrite: bool) -> Result<()> {
    fs::create_dir_all(lake)?;
    let mut staged = tempfile::Builder::new()
        .prefix(".stratalint-lean-cache-stamp.")
        .suffix(".tmp")
        .permissions(fs::Permissions::from_mode(0o666))
        .tempfile_in(lake)?;
    #[derive(serde::Serialize)]
    struct StampData<'a> {
        schema: &'a str,
        mathlib_revision: &'a str,
        os: &'a str,
        arch: &'a str,
    }
    serde_json::to_writer(
        &mut staged,
        &StampData {
            schema: SCHEMA,
            mathlib_revision: revision,
            os: OS,
            arch: ARCH,
        },
    )?;
    staged.write_all(b"\n")?;
    if overwrite {
        staged.persist(lake.join(FILE))
    } else {
        staged.persist_noclobber(lake.join(FILE))
    }
    .map_err(|e| e.error)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn cleanup(lake: &Path) -> io::Result<()> {
    if lake.is_symlink() || lake.is_file() {
        fs::remove_file(lake)
    } else if lake.is_dir() {
        fs::remove_dir_all(lake)
    } else {
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn produce(
    lake: &Path,
    revision: &str,
    invoke: impl FnOnce() -> Result<Output>,
) -> std::result::Result<Inventory, (FetchFailure, String)> {
    use FetchFailure::*;
    let error = |message: String| (Command, format!("lake exe cache get failed: {message}"));
    let result = invoke().map_err(|e| error(e.to_string()))?;
    if !result.status.success() {
        let message = std::str::from_utf8(&result.stderr)
            .map_err(|e| (Directory, e.to_string()))?
            .trim();
        return Err(error(
            if message.is_empty() {
                "unknown error"
            } else {
                message
            }
            .to_owned(),
        ));
    }
    if let Some(message) = private_directory_error(lake) {
        return Err((Directory, message.into()));
    }
    let result = inventory(lake);
    publish(lake, revision, true).map_err(|e| {
        (
            Publication,
            format!("cache producer stamp publication failed: {e}"),
        )
    })?;
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
impl Admission {
    pub(in crate::lake) fn reproduce(
        &self,
        program: &str,
    ) -> std::result::Result<Inventory, Failure> {
        self.fetch_with(true, || {
            dependencies::run(
                self.root(),
                program,
                &["exe", "cache", "get"],
                dependencies::fetch_budget(),
            )
        })
    }

    pub(in crate::lake) fn fetch_new(
        &self,
        program: &str,
    ) -> std::result::Result<Inventory, Failure> {
        self.fetch_with(false, || {
            dependencies::run(
                self.root(),
                program,
                &["exe", "cache", "get"],
                dependencies::fetch_budget(),
            )
        })
    }

    fn fetch_with(
        &self,
        existing: bool,
        invoke: impl FnOnce() -> Result<Output>,
    ) -> std::result::Result<Inventory, Failure> {
        let lake = self.owned_lake().map_err(|error| Failure {
            reason: error.to_string(),
            safe_to_continue: false,
        })?;
        if !existing && (lake.is_dir() || lake.is_file()) {
            return Err(Failure {
                reason: format!(
                    "new worktree unexpectedly contains .lake: {}",
                    lake.display()
                ),
                safe_to_continue: false,
            });
        }
        produce(lake, &self.pins.mathlib, invoke).map_err(|(stage, reason)| {
            let clean = existing || cleanup(lake).is_ok();
            Failure {
                reason,
                safe_to_continue: may_build_after_fetch(
                    stage,
                    existing,
                    clean,
                    lake.is_file(),
                    lake.is_symlink(),
                ),
            }
        })
    }
}
