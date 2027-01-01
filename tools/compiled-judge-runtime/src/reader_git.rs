//! Git isolation for the Lake reader.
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
pub(crate) use native::{configure, invoke, parse, Access};
#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::workspace::native::{command, exit_status, Result};
    use std::{
        env,
        ffi::OsString,
        fs, io,
        os::unix::{
            ffi::{OsStrExt, OsStringExt},
            fs::PermissionsExt,
            process::CommandExt,
        },
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };

    fn config_index(count: &[u8]) -> Result<(u32, u32)> {
        super::parse(count, "invalid GIT_CONFIG_COUNT")
    }

    pub(crate) fn parse(count: &[u8], overflow: &'static str) -> Result<(u32, u32)> {
        if !super::decimal(count) {
            return Err("invalid GIT_CONFIG_COUNT".into());
        }
        // Rust parses the validated decimal bytes, including leading zeros.
        std::str::from_utf8(count)?
            .parse::<u32>()
            .ok()
            .and_then(|n| super::extend(n).map(|next| (n, next)))
            .ok_or_else(|| overflow.into())
    }

    // Resolve Git before adding the reader's private-index adapter.
    pub(crate) fn configure(
        reader: &mut Command,
        root: &Path,
        directory: &Path,
        path: &std::ffi::OsStr,
    ) -> Result<()> {
        const READER_GIT: &str = "STRATALINT_LEAN_READER_GIT";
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

    pub(crate) struct Access {
        pub inventory_only: bool,
        pub require_private_index: bool,
    }

    pub(crate) fn invoke(
        stage: &Path,
        exe: &Path,
        args: &[OsString],
        git: PathBuf,
        access: Access,
    ) -> Result<u8> {
        if !git.is_absolute()
            || git.canonicalize()? == exe
            || fs::read_link(stage.join("git"))? != exe
        {
            return Err("invalid reader Git".into());
        }
        let (prefix, tail) = split(args);
        if access.inventory_only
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
            if access.require_private_index {
                return Err("cannot resolve the interface Git index".into());
            }
            return Err(forward().into());
        }
        let name = probe.stdout.strip_suffix(b"\n").unwrap_or(&probe.stdout);
        let index = OsString::from_vec(name.to_owned());
        if access.require_private_index && !Path::new(&index).is_absolute() {
            return Err("expected an absolute interface Git index".into());
        }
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
