//! Build the reader used by approved and exact non-indexed compiler fetches.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (in_tools && normal_components)
))]
fn reader_path(in_tools: bool, normal_components: bool) -> bool {
    in_tools && normal_components
}

#[cfg(not(verus_keep_ghost))]
pub use writer::package;

#[cfg(not(verus_keep_ghost))]
mod writer {
    use super::reader_path;
    use crate::publication_policy::equal_bytes;
    use sha2::{Digest, Sha256};
    use std::env;
    use std::ffi::OsString;
    use std::fs;
    use std::path::{Component, Path};
    use std::process::Command;

    const CURRENT: &str = "3965a19507e1736dfd1a6239cd9b0d0b4c12df32";

    pub fn package(args: &[OsString]) -> Result<(), Box<dyn std::error::Error>> {
        let [source, output] = args else {
            return Err("expected current source and package directory".into());
        };
        let directory = Path::new(env!("CARGO_MANIFEST_DIR"));
        let output = Path::new(output);
        let target = output.join(CURRENT);
        let manifest = fs::read_to_string(directory.join("lake-seed-inputs.sha256"))?;
        for row in manifest.lines() {
            let (digest, name) = row.split_once("  ").ok_or("invalid reader manifest row")?;
            let relative = Path::new(name);
            if !reader_path(
                relative.starts_with("tools"),
                relative
                    .components()
                    .all(|part| matches!(part, Component::Normal(_))),
            ) {
                return Err(format!("invalid reader input path: {name}").into());
            }
            let original = Path::new(source).join(relative);
            if !fs::symlink_metadata(&original)?.is_file() {
                return Err(format!(
                    "reader input must be a regular file: {}",
                    original.display()
                )
                .into());
            }
            let bytes = fs::read(&original)?;
            let actual = format!("{:x}", Sha256::digest(&bytes));
            if !equal_bytes(actual.as_bytes(), digest.as_bytes()) {
                return Err(
                    format!("issuer {CURRENT} reader input differs from its pin: {name}").into(),
                );
            }
            let file = target.join(relative);
            fs::create_dir_all(file.parent().ok_or("missing package directory")?)?;
            fs::write(file, bytes)?;
        }
        fs::write(target.join("INPUTS.sha256"), manifest)?;
        let status = Command::new("patch")
            .current_dir(&target)
            .args(["-p1", "-F", "0", "-i"])
            .arg(directory.join("lake-seed-inputs.patch"))
            .status()?;
        if !status.success() {
            return Err(format!("adaptation failed for issuer {CURRENT}: {status}").into());
        }
        fs::write(output.join("current-issuer"), CURRENT)?;
        Ok(())
    }
}
