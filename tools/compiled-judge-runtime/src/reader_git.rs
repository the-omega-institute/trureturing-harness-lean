//! Git isolation for the package probe.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count.len() > 0 && (forall|j:int| 0 <= j < count.len() ==> 48 <= #[trigger] count@[j] <= 57)),
))]
fn decimal(count: &[u8]) -> bool {
    if count.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 < count.len(), i <= count.len(),
            forall|j:int| 0 <= j < i ==> 48 <= #[trigger] count@[j] <= 57,
        decreases count.len() - i,
    ))]
    while i < count.len() {
        if count[i] < 48 || count[i] > 57 {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    index < i32::MAX ==> next == Some((index+1) as u32),
    index >= i32::MAX ==> next == None::<u32>,
))]
fn extend(index: u32) -> Option<u32> {
    if index < i32::MAX as u32 {
        Some(index + 1)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
#[allow(unused_imports)]
pub(crate) use native::{configure, reader_git};
#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::workspace::native::{require_file, Result, GIT_ADAPTER};
    use std::{
        env, fs,
        os::unix::{ffi::OsStrExt, fs::PermissionsExt},
        path::{Path, PathBuf},
        process::Command,
    };
    fn config_index(count: &[u8]) -> Result<(u32, u32)> {
        if !super::decimal(count) {
            return Err("invalid GIT_CONFIG_COUNT".into());
        }
        // Rust parses the validated decimal bytes, including leading zeros.
        std::str::from_utf8(count)?
            .parse::<u32>()
            .ok()
            .and_then(|n| super::extend(n).map(|next| (n, next)))
            .ok_or_else(|| "invalid GIT_CONFIG_COUNT".into())
    }

    // Resolve Git before adding the reader's private-index adapter.
    #[allow(dead_code)]
    pub(crate) fn reader_git(reader: &mut Command, root: &Path, directory: &Path) -> Result<()> {
        let adapter = directory.join(GIT_ADAPTER);
        require_file(&adapter)?;
        if fs::metadata(&adapter)?.permissions().mode() & 0o111 == 0 {
            return Err(format!(
                "reader Git adapter is not executable: {}",
                adapter.display()
            )
            .into());
        }
        configure(reader, root, adapter.parent().unwrap())
    }

    pub(crate) fn configure(reader: &mut Command, root: &Path, directory: &Path) -> Result<()> {
        const READER_GIT: &str = "STRATALINT_LEAN_READER_GIT";
        let path = env::var_os("PATH").unwrap_or_else(|| "/usr/bin:/bin".into());
        let native_git = match env::var_os(READER_GIT).filter(|path| !path.is_empty()) {
            Some(path) => PathBuf::from(path),
            None => env::split_paths(&path)
                .map(|path| root.join(path).join("git"))
                .find(|git| {
                    fs::metadata(git)
                        .is_ok_and(|info| info.is_file() && info.permissions().mode() & 0o111 != 0)
                })
                .ok_or("git is required")?,
        };
        let reader_path =
            env::join_paths(std::iter::once(directory.to_owned()).chain(env::split_paths(&path)))?;
        let count = env::var_os("GIT_CONFIG_COUNT").unwrap_or_else(|| "0".into());
        let (index, next) = config_index(count.as_bytes())?;
        reader
            .env("PATH", reader_path)
            .env(READER_GIT, native_git)
            .env(format!("GIT_CONFIG_KEY_{index}"), "diff.autoRefreshIndex")
            .env(format!("GIT_CONFIG_VALUE_{index}"), "false")
            .env("GIT_CONFIG_COUNT", next.to_string());
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn reader_appends_to_a_decimal_git_config_count_without_overflow() {
        assert!(config_index(b"").is_err());
        assert_eq!(
            config_index(b"0000000000002147483646").unwrap(),
            (2147483646, 2147483647)
        );
        for raw in ["-1", "1 ", "+2", "0x10", "2147483647", "900000000000000"] {
            assert!(config_index(raw.as_bytes()).is_err());
        }
    }
}
