//! Lake may refresh stat data during git diff. Keep those writes private to this job.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(limited => ensures
    limited == (report && inventory),
))]
fn restrict_inventory(report: bool, inventory: bool) -> bool {
    report && inventory
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{configure_report, proxy, Reader, STAGE};
#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::workspace::native::Result;
    use std::{
        env,
        ffi::OsString,
        os::unix::{ffi::OsStrExt, fs::symlink},
        path::{Path, PathBuf},
        process::Command,
    };

    pub(crate) const STAGE: &str = "TRURETURING_CI_GIT_STAGE";

    // Called only at entry to the dedicated, single-threaded shard process,
    // before signal handlers or child threads start. Pins, Reg, Lake and
    // their children must see the same Git settings and the original producer.
    pub(crate) fn configure_report(stage: &Path) -> Result<()> {
        let count = env::var_os("GIT_CONFIG_COUNT").unwrap_or_default();
        // Only the issued shard launcher treats an explicitly empty count as zero.
        let (index, next) = crate::reader_git::parse(
            if count.is_empty() {
                b"0"
            } else {
                count.as_bytes()
            },
            "GIT_CONFIG_COUNT cannot be extended",
        )?;
        env::set_var(STAGE, stage);
        env::set_var(format!("GIT_CONFIG_KEY_{index}"), "diff.autoRefreshIndex");
        env::set_var(format!("GIT_CONFIG_VALUE_{index}"), "false");
        env::set_var("GIT_CONFIG_COUNT", next.to_string());
        Ok(())
    }

    #[derive(Debug)]
    pub(crate) struct Reader {
        stage: tempfile::TempDir,
        settings: Vec<(OsString, OsString)>,
    }

    impl Reader {
        pub(crate) fn new(
            root: &Path,
            tmp: &Path,
            interfaces: Vec<(&'static str, PathBuf)>,
        ) -> Result<Self> {
            let stage = tempfile::Builder::new()
                .prefix("lean-reader-")
                .tempdir_in(tmp)?;
            symlink(env::current_exe()?, stage.path().join("git"))?;
            let mut cmd = Command::new("git");
            let path = env::var_os("PATH").unwrap_or_else(|| "/usr/bin:/bin".into());
            crate::reader_git::configure(&mut cmd, root, stage.path(), &path)?;
            cmd.envs(interfaces);
            let settings = cmd
                .get_envs()
                .filter_map(|(k, v)| Some((k.to_owned(), v?.to_owned())))
                .collect();
            Ok(Self { stage, settings })
        }

        pub(crate) fn inventory(&self) -> Option<String> {
            self.settings
                .iter()
                .find(|(k, _)| k == "TRURETURING_INTERFACE_INVENTORY")
                .map(|(_, v)| v.to_string_lossy().into_owned())
        }

        pub(crate) fn apply(&self, cmd: &mut Command) {
            cmd.env(STAGE, self.stage.path())
                .envs(self.settings.iter().cloned())
                .env_remove("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY")
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                .env_remove("STRATALINT_NATIVE_DOTNET_CLI");
        }
    }

    fn run(stage: &Path, exe: &Path, args: &[OsString]) -> Result<u8> {
        let report = env::var_os(crate::native::WORKER_STAGE).as_deref() == Some(stage.as_os_str());
        // Keep explicit Git overrides. The automatically selected Git belongs
        // to this worker alone, so never export it as a caller override.
        let configured = env::var_os("STRATALINT_LEAN_READER_GIT").filter(|p| !p.is_empty());
        let git = PathBuf::from(
            configured
                .or_else(|| {
                    if report {
                        env::var_os(crate::native::READER_GIT)
                    } else {
                        None
                    }
                })
                .ok_or("missing reader Git")?,
        );
        let inventory = env::var_os("STRATALINT_LEAN_INVENTORY_READ_ONLY").as_deref()
            == Some(std::ffi::OsStr::new("1"));
        let access = crate::reader_git::Access {
            inventory_only: super::restrict_inventory(report, inventory),
            require_private_index: false,
        };
        crate::reader_git::invoke(stage, exe, args, git, access)
    }

    pub(crate) fn proxy(exe: &Path, args: &[OsString]) -> Option<u8> {
        let stage = env::var_os(STAGE)?;
        Some(run(Path::new(&stage), exe, args).unwrap_or_else(|e| {
            eprintln!("lean-git: {e}");
            2
        }))
    }
}
