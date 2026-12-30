//! Fetch the selected dependencies without replacing or deleting checkout data.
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
fn publish(lake: &Path, revision: &str, expected: Option<&ci::Partition>) -> Result<()> {
    if let Some(partition) = expected {
        partition.check(lake)?;
    } else {
        fs::create_dir_all(lake)?;
    }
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
    let path = lake.join(FILE);
    if let Some(partition) = expected {
        partition.check(lake)?;
    }
    if expected.is_some_and(|p| p.repair_file()) {
        staged.persist(path).map_err(|e| e.error)?;
    } else {
        staged.persist_noclobber(path).map_err(|e| e.error)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn produce(
    lake: &Path,
    expected: Option<&ci::Partition>,
    revision: &str,
    inspect_products: impl FnOnce(&Path) -> Inventory,
    invoke: impl FnOnce() -> Result<Output>,
) -> std::result::Result<Inventory, (FetchFailure, String)> {
    use FetchFailure::*;
    let error = |message: String| (Command, format!("lake exe cache get failed: {message}"));
    let result = invoke().map_err(|e| error(e.to_string()))?;
    if !result.status.success() {
        // Actions reports a failed command even when its diagnostic is not UTF-8.
        // Preserve the Report reader's strict decoding.
        let diagnostic = if expected.is_some() {
            String::from_utf8_lossy(&result.stderr)
        } else {
            std::borrow::Cow::Borrowed(
                std::str::from_utf8(&result.stderr).map_err(|e| (Directory, e.to_string()))?,
            )
        };
        let message = diagnostic.trim();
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
    if let Some(partition) = expected {
        partition
            .after_fetch(lake)
            .map_err(|e| (Directory, e.to_string()))?;
    }
    let result = inspect_products(lake);
    publish(lake, revision, expected).map_err(|e| {
        (
            Publication,
            format!("cache producer stamp publication failed: {e}"),
        )
    })?;
    Ok(result)
}

#[cfg(not(verus_keep_ghost))]
impl Admission {
    pub(super) fn fetch_dependencies(
        &self,
        existing: bool,
    ) -> std::result::Result<Inventory, Failure> {
        self.fetch_with(existing, || {
            self.run_dependency()(
                self.root(),
                "lake",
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
        produce(lake, None, &self.pins.mathlib, inventory, invoke).map_err(|(stage, reason)| {
            // A producer can create a directory even on failure. A competing
            // stamp or failed publication is never permission to use or erase it.
            let own_directory = match lake.symlink_metadata() {
                Ok(meta) => meta.is_dir(),
                Err(error) => error.kind() == io::ErrorKind::NotFound,
            };
            let stamp_absent = own_directory
                && matches!(lake.join(FILE).symlink_metadata(),
                Err(error) if error.kind() == io::ErrorKind::NotFound);
            Failure {
                reason,
                safe_to_continue: may_build_after_fetch(stage, own_directory, stamp_absent),
            }
        })
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn publication_never_overwrites_a_stamp_created_during_fetch() -> Result<()> {
    let dir = tempfile::tempdir()?;
    let path = dir.path().join(FILE);
    fs::write(&path, b"external")?;
    assert!(publish(dir.path(), &"a".repeat(40), None).is_err());
    assert_eq!(fs::read(path)?, b"external");
    Ok(())
}
