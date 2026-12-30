//! Lake may refresh stat data during git diff. Keep those writes private to this job.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(private => ensures
    private <==> (diff && !no_index && resolved),
))]
fn private_index(diff: bool, no_index: bool, resolved: bool) -> bool {
    diff && !no_index && resolved
}

#[cfg_attr(verus_keep_ghost, verus_spec(width => ensures
    (width == 0) <==> (!option || terminal),
    (width == 2) <==> (option && !terminal && takes_argument),
    width <= 2,
))]
fn option_width(option: bool, terminal: bool, takes_argument: bool) -> usize {
    if !option || terminal {
        0
    } else if takes_argument {
        2
    } else {
        1
    }
}

#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

// Preserve the projected inventory's narrow Git command set after global options.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (args.len() > 0 && (
        args@[0]@ == "rev-parse".spec_bytes() || args@[0]@ == "ls-tree".spec_bytes()
        || args@[0]@ == "ls-files".spec_bytes() || args@[0]@ == "cat-file".spec_bytes()
        || (args.len() >= 2 && args@[0]@ == "remote".spec_bytes() && args@[1]@ == "get-url".spec_bytes())
        || (args.len() == 3 && args@[0]@ == "diff".spec_bytes() && args@[1]@ == "--exit-code".spec_bytes()
            && args@[2]@ == "HEAD".spec_bytes()))),
))]
fn inventory_command(args: &[&[u8]]) -> bool {
    use crate::byte_match::same_bytes;
    !args.is_empty()
        && (same_bytes(args[0], "rev-parse".as_bytes())
            || same_bytes(args[0], "ls-tree".as_bytes())
            || same_bytes(args[0], "ls-files".as_bytes())
            || same_bytes(args[0], "cat-file".as_bytes())
            || (args.len() >= 2
                && same_bytes(args[0], "remote".as_bytes())
                && same_bytes(args[1], "get-url".as_bytes()))
            || (args.len() == 3
                && same_bytes(args[0], "diff".as_bytes())
                && same_bytes(args[1], "--exit-code".as_bytes())
                && same_bytes(args[2], "HEAD".as_bytes())))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{configure_report, proxy, Reader, STAGE};
#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::workspace::native::{command, exit_status, Result};
    use std::{
        env,
        ffi::OsString,
        fs, io,
        os::unix::{
            ffi::{OsStrExt, OsStringExt},
            fs::symlink,
            process::CommandExt,
        },
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };

    pub(crate) const STAGE: &str = "TRURETURING_CI_GIT_STAGE";

    // Called only at entry to the dedicated, single-threaded shard process,
    // before signal handlers or child threads start. Pins, Reg, Lake and
    // their children must see the same Git settings and the original producer.
    pub(crate) fn configure_report(stage: &Path) -> Result<()> {
        let count = env::var_os("GIT_CONFIG_COUNT").unwrap_or_default();
        let (index, next) = crate::reader_git::report_index(count.as_bytes())?;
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
            crate::reader_git::configure(&mut cmd, root, stage.path())?;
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

    fn split(args: &[OsString]) -> (&[OsString], &[OsString]) {
        let mut rest = args;
        while let Some(word) = rest.first() {
            let s = word.as_bytes();
            let terminal = matches!(
                s,
                b"-h"
                    | b"--help"
                    | b"-v"
                    | b"--version"
                    | b"--exec-path"
                    | b"--html-path"
                    | b"--man-path"
                    | b"--info-path"
            );
            let value = matches!(
                s,
                b"-C" | b"-c" | b"--git-dir" | b"--work-tree" | b"--namespace" | b"--config-env"
            );
            let width = super::option_width(s.starts_with(b"-"), terminal, value);
            if width == 0 {
                break;
            }
            rest = rest.get(width..).unwrap_or_default();
        }
        args.split_at(args.len() - rest.len())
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
        if !git.is_absolute()
            || git.canonicalize()? == exe
            || fs::read_link(stage.join("git"))? != exe
        {
            return Err("invalid reader Git".into());
        }
        let (prefix, tail) = split(args);
        if report
            && env::var_os("STRATALINT_LEAN_INVENTORY_READ_ONLY").as_deref()
                == Some(std::ffi::OsStr::new("1"))
            && !super::inventory_command(&tail.iter().map(|s| s.as_bytes()).collect::<Vec<_>>())
        {
            return Err("prebuilt interface inventory requires read-only Git".into());
        }
        let diff = tail.first().is_some_and(|s| s == "diff");
        let no_index = tail.iter().any(|s| s == "--no-index");
        let forward = || command(&git).args(args).exec();
        if !diff || no_index {
            return Err(forward().into());
        }
        let probe = command(&git)
            .args(prefix)
            .args(["rev-parse", "--path-format=absolute", "--git-path", "index"])
            .stderr(Stdio::null())
            .output()?;
        if !super::private_index(diff, no_index, probe.status.success()) {
            return Err(forward().into());
        }
        let name = probe.stdout.strip_suffix(b"\n").unwrap_or(&probe.stdout);
        let index = OsString::from_vec(name.to_owned());
        let private = tempfile::Builder::new()
            .prefix("index-")
            .tempdir_in(stage)?;
        let copy = private.path().join("index");
        match fs::copy(index, &copy) {
            Ok(_) => (),
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
        }
        let status = command(git)
            .args(prefix)
            .args([
                "-c",
                "diff.autoRefreshIndex=true",
                "-c",
                "core.splitIndex=false",
            ])
            .args(tail)
            .env("GIT_INDEX_FILE", copy)
            .status()?;
        Ok(exit_status(status))
    }

    pub(crate) fn proxy(exe: &Path, args: &[OsString]) -> Option<u8> {
        let stage = env::var_os(STAGE)?;
        Some(run(Path::new(&stage), exe, args).unwrap_or_else(|e| {
            eprintln!("lean-git: {e}");
            2
        }))
    }

    #[test]
    fn preserves_options_and_non_commands() {
        for (args, index) in [
            (
                &["-C", "a", "-c", "diff", "diff", "--exit-code", "HEAD"][..],
                4,
            ),
            (&["--git-dir", "diff", "fetch", "origin"][..], 2),
            (&["--help", "diff"][..], 0),
            (&["--config-env"][..], 1),
        ] {
            let words: Vec<_> = args.iter().map(OsString::from).collect();
            assert_eq!(split(&words), words.split_at(index));
        }
        assert!(!super::private_index(true, false, false));
        assert!(!super::private_index(true, true, true));
    }
}
