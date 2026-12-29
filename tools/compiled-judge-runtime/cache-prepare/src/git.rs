//! Git for the two cache preparation profiles. The parent keeps the private
//! PATH entry alive until its reader group has exited.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (digit >= 48 && digit <= 57 || digit >= 65 && digit <= 70 || digit >= 97 && digit <= 102),
))]
#[allow(
    clippy::manual_range_contains,
    reason = "Verus mirrors the ASCII intervals"
)]
fn hex(digit: u8) -> bool {
    (digit >= 48 && digit <= 57) || (digit >= 65 && digit <= 70) || (digit >= 97 && digit <= 102)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (id.len() == 40 && forall|i:int| 0 <= i < id.len() ==> {
        let d = #[trigger] id@[i];
        48 <= d <= 57 || 65 <= d <= 70 || 97 <= d <= 102
    }),
))]
fn revision(id: &[u8]) -> bool {
    if id.len() != 40 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 40, id.len() == 40,
            forall|j:int| 0 <= j < i ==> {
                let d = #[trigger] id@[j];
                48 <= d <= 57 || 65 <= d <= 70 || 97 <= d <= 102
            },
        decreases 40-i,
    ))]
    while i < 40 {
        if !hex(id[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
enum Route {
    Reject,
    Native,
    Index,
    Fetch,
    Prune,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == Route::Reject) <==> (restricted && !read),
    (route == Route::Index) <==> ((!restricted || read) && diff && !no_index),
    (route == Route::Fetch) <==> (!restricted && !(diff && !no_index) && fetch && file),
    (route == Route::Prune) <==> (!restricted && !(diff && !no_index) && !(fetch && file) && prune),
    (route == Route::Native) <==> ((!restricted || read) && !(diff && !no_index)
        && (restricted || !(fetch && file) && !prune)),
))]
fn route(
    restricted: bool,
    read: bool,
    diff: bool,
    no_index: bool,
    fetch: bool,
    file: bool,
    prune: bool,
) -> Route {
    if restricted && !read {
        Route::Reject
    } else if diff && !no_index {
        Route::Index
    } else if !restricted && fetch && file {
        Route::Fetch
    } else if !restricted && prune {
        Route::Prune
    } else {
        Route::Native
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip == (mapping && listed && empty),
))]
fn skip_prune(mapping: bool, listed: bool, empty: bool) -> bool {
    mapping && listed && empty
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.is_none() <==> (!option || stop || remaining == 0),
    option && !stop && remaining > 0 ==> next == Some(if pair && remaining > 1 { 2usize } else { 1usize }),
))]
fn step(remaining: usize, option: bool, stop: bool, pair: bool) -> Option<usize> {
    if !option || stop || remaining == 0 {
        None
    } else if pair && remaining > 1 {
        Some(2)
    } else {
        Some(1)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
pub(crate) const INDEX_ROOT: &str = "TRURETURING_LEAN_GIT_TMP";

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{revision, route, skip_prune, step, Route};
    use crate::dispatch::{foreground, supervise};
    use crate::workspace::native::{exit_status, Result};
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs, io,
        os::unix::{
            ffi::OsStrExt,
            fs::{MetadataExt, OpenOptionsExt, PermissionsExt},
            process::CommandExt,
        },
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };

    fn offset(args: &[OsString]) -> usize {
        let mut i = 0;
        while let Some(arg) = args.get(i) {
            let s = arg.as_bytes();
            let stop = matches!(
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
            let pair = matches!(
                s,
                b"-C" | b"-c" | b"--git-dir" | b"--work-tree" | b"--namespace" | b"--config-env"
            );
            let Some(size) = step(args.len() - i, s.starts_with(b"-"), stop, pair) else {
                return if stop { args.len() } else { i };
            };
            i += size;
        }
        i
    }

    pub(super) fn select(
        args: &[OsString],
        restricted: bool,
        protocols: Option<&OsStr>,
    ) -> (Route, usize) {
        let index = offset(args);
        let command = &args[index..];
        let read = match command {
            [verb, ..]
                if matches!(
                    verb.as_bytes(),
                    b"rev-parse" | b"ls-tree" | b"ls-files" | b"cat-file"
                ) =>
            {
                true
            }
            [verb, action, ..] if verb == "remote" && action == "get-url" => true,
            _ => command == ["diff", "--exit-code", "HEAD"],
        };
        let diff = command.first().is_some_and(|v| v == "diff");
        let no_index = command.iter().any(|v| v == "--no-index");
        let fetch = args.split_last().is_some_and(|(id, flags)| {
            flags == ["fetch", "--tags", "--force", "--filter=tree:0", "origin"]
                && revision(id.as_bytes())
        });
        let file =
            protocols.is_none_or(|p| p.as_bytes().split(|b| *b == b':').any(|s| s == b"file"));
        (
            route(
                restricted,
                read,
                diff,
                no_index,
                fetch,
                file,
                args == ["remote", "prune", "origin"],
            ),
            index,
        )
    }

    fn source(git: &Path, package: &Path) -> io::Result<Option<PathBuf>> {
        let Some(dir) = package.parent().filter(|p| p.ends_with(".lake/packages")) else {
            return Ok(None);
        };
        let Some(root) = dir.ancestors().nth(2) else {
            return Ok(None);
        };
        let out = Command::new(git)
            .arg("-C")
            .arg(root)
            .args(["worktree", "list", "--porcelain", "-z"])
            .stderr(Stdio::null())
            .output()?;
        let mut paths = out
            .stdout
            .split(|b| *b == 0)
            .filter_map(|s| s.strip_prefix(b"worktree "))
            .map(|s| Path::new(OsStr::from_bytes(s)));
        let Some(main) = paths.next() else {
            return Ok(None);
        };
        if !out.status.success() || !paths.any(|path| path == root) {
            return Ok(None);
        }
        let candidate = main
            .join(".lake/packages")
            .join(package.file_name().unwrap());
        let metadata = candidate.join(".git");
        Ok((candidate.canonicalize().is_ok_and(|p| p == candidate)
            && metadata.is_dir()
            && !metadata.is_symlink())
        .then_some(candidate))
    }

    fn local(git: &Path, args: &[OsString], fetch: bool) -> io::Result<bool> {
        let Some(origin) = source(git, &env::current_dir()?)? else {
            return Ok(false);
        };
        if fetch {
            return Ok(Command::new(git)
                .args(["fetch", "--no-tags", "--depth=1", "--"])
                .arg(origin)
                .arg(args.last().unwrap())
                .env("GIT_NO_LAZY_FETCH", "1")
                .env("GIT_ALLOW_PROTOCOL", "file")
                .status()?
                .success());
        }
        let mapping = Command::new(git)
            .args(["config", "--get-all", "remote.origin.fetch"])
            .stderr(Stdio::inherit())
            .output()?;
        let standard = mapping
            .stdout
            .strip_suffix(b"\n")
            .unwrap_or(&mapping.stdout);
        let standard = standard.strip_suffix(b"\r").unwrap_or(standard)
            == b"+refs/heads/*:refs/remotes/origin/*";
        if !standard {
            return Ok(false);
        }
        let refs = Command::new(git)
            .args(["for-each-ref", "--count=1", "refs/remotes/origin/"])
            .stderr(Stdio::inherit())
            .output()?;
        Ok(skip_prune(
            standard,
            refs.status.success(),
            refs.stdout.is_empty(),
        ))
    }

    fn copy_index(original: &OsStr, index: &Path) -> io::Result<()> {
        // An index can be supplied via GIT_INDEX_FILE. Opening a FIFO for
        // blocking reads would hang before we could inspect its type.
        let mut input = match fs::File::options()
            .read(true)
            .custom_flags(libc::O_NONBLOCK)
            .open(original)
        {
            Ok(file) => file,
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(e),
        };
        if !input.metadata()?.is_file() {
            return Err(io::Error::other("expected a regular Git index"));
        }
        let mut output = fs::File::create_new(index)?;
        io::copy(&mut input, &mut output)?;
        Ok(())
    }

    #[cfg(test)]
    #[test]
    fn private_index_requires_an_existing_regular_source_or_remains_absent() -> io::Result<()> {
        let root = tempfile::tempdir()?;
        let original = root.path().join("original");
        let private = root.path().join("private");
        copy_index(original.as_os_str(), &private)?;
        assert!(!private.exists());
        assert!(copy_index(root.path().as_os_str(), &private).is_err());
        assert!(!private.exists());
        let pipe = root.path().join("pipe");
        let name = std::ffi::CString::new(pipe.as_os_str().as_bytes()).unwrap();
        // SAFETY: name is a live, nul-terminated path in this private directory.
        if unsafe { libc::mkfifo(name.as_ptr(), 0o600) } != 0 {
            return Err(io::Error::last_os_error());
        }
        assert!(copy_index(pipe.as_os_str(), &private).is_err());
        assert!(!private.exists());
        fs::write(&original, b"before")?;
        copy_index(original.as_os_str(), &private)?;
        assert_eq!(fs::read(&private)?, b"before");
        fs::write(&private, b"after")?;
        assert_eq!(fs::read(&original)?, b"before");
        Ok(())
    }

    fn private_diff(git: &Path, prefix: &[OsString], tail: &[OsString]) -> Result<Option<u8>> {
        let probe = Command::new(git)
            .args(prefix)
            .args(["rev-parse", "--path-format=absolute", "--git-path", "index"])
            .stderr(Stdio::null())
            .output()?;
        if !probe.status.success() {
            return Ok(None);
        }
        let original = OsStr::from_bytes(probe.stdout.strip_suffix(b"\n").unwrap_or(&probe.stdout));
        foreground(|| {
            let parent = env::var_os(super::INDEX_ROOT).map_or_else(env::temp_dir, PathBuf::from);
            let dir = tempfile::Builder::new()
                .prefix("lean-git-index-")
                .permissions(fs::Permissions::from_mode(0o700))
                .tempdir_in(parent)?;
            let index = dir.path().canonicalize()?.join("index");
            copy_index(original, &index)?;
            if let Some(code) = crate::interrupt::signal_exit() {
                return Ok(code);
            }
            let child = Command::new(git)
                .args(prefix)
                .args([
                    "-c",
                    "diff.autoRefreshIndex=true",
                    "-c",
                    "core.splitIndex=false",
                ])
                .args(tail)
                .env("GIT_INDEX_FILE", index)
                .spawn()?;
            let status = supervise(child, None)?;
            dir.close()?;
            Ok(exit_status(status))
        })
        .map(Some)
    }

    pub(crate) fn run(args: &[OsString]) -> Result<u8> {
        let git =
            PathBuf::from(env::var_os("STRATALINT_LEAN_READER_GIT").ok_or("missing reader Git")?);
        let bad = "reader Git executable must be an absolute native executable";
        if !git.is_absolute() {
            return Err(bad.into());
        }
        let current = fs::metadata(env::current_exe()?)?;
        // A missing Git is diagnosed only if the inventory permits the
        // command. A link to this adapter must never be executed recursively.
        let native = fs::metadata(&git);
        if native
            .as_ref()
            .is_ok_and(|native| (native.dev(), native.ino()) == (current.dev(), current.ino()))
        {
            return Err(bad.into());
        }
        let read =
            env::var_os("STRATALINT_LEAN_INVENTORY_READ_ONLY").as_deref() == Some(OsStr::new("1"));
        let (which, i) = select(args, read, env::var_os("GIT_ALLOW_PROTOCOL").as_deref());
        if matches!(which, Route::Reject) {
            return Err("prebuilt interface inventory requires read-only Git".into());
        }
        native?;
        match which {
            Route::Fetch | Route::Prune => {
                if local(&git, args, matches!(which, Route::Fetch))? {
                    return Ok(0);
                }
            }
            Route::Index => {
                if let Some(code) = private_diff(&git, &args[..i], &args[i..])? {
                    return Ok(code);
                }
            }
            Route::Native | Route::Reject => {}
        }
        Err(Command::new(git).args(args).exec().into())
    }
}

#[cfg(test)]
mod tests {
    use super::{native::select, Route};
    use std::ffi::{OsStr, OsString};

    fn choose(args: &[&str], read: bool, protocols: Option<&str>) -> (Route, usize) {
        select(
            &args.iter().map(OsString::from).collect::<Vec<_>>(),
            read,
            protocols.map(OsStr::new),
        )
    }

    #[test]
    fn projected_config_observes_the_git_command_boundary() {
        for verb in ["rev-parse", "ls-tree", "ls-files", "cat-file"] {
            assert_eq!(
                choose(
                    &[
                        "-C",
                        "diff",
                        "--no-optional-locks",
                        "-c",
                        "a=b",
                        verb,
                        "HEAD"
                    ],
                    true,
                    None
                ),
                (Route::Native, 5)
            );
        }
        for pair in [
            "-C",
            "-c",
            "--config-env",
            "--git-dir",
            "--work-tree",
            "--namespace",
        ] {
            assert_eq!(
                choose(
                    &[pair, "ls-files", "remote", "get-url", "origin"],
                    true,
                    None
                ),
                (Route::Native, 2)
            );
            assert_eq!(
                choose(&[pair, "ls-files", "fetch"], true, None),
                (Route::Reject, 2)
            );
        }
        assert_eq!(
            choose(&["--git-dir=x", "diff", "--exit-code", "HEAD"], true, None),
            (Route::Index, 1)
        );
        for args in [
            &[][..],
            &["-c"],
            &["--help", "rev-parse"],
            &["diff"],
            &["diff", "--exit-code", "HEAD", "--"],
            &["diff", "--no-index"],
            &["remote", "prune", "origin"],
            &["status"],
        ] {
            assert_eq!(choose(args, true, None).0, Route::Reject);
        }
        assert_eq!(
            choose(&["diff", "--no-index", "a", "b"], false, None).0,
            Route::Native
        );
        assert_eq!(choose(&["diff", "--stat"], false, None).0, Route::Index);
    }

    #[test]
    fn only_an_exact_package_request_can_use_the_main_checkout() {
        let mut args = vec![
            "fetch",
            "--tags",
            "--force",
            "--filter=tree:0",
            "origin",
            "0123456789abcdefABCDEF0123456789abcdefAB",
        ];
        for protocols in [None, Some("file"), Some("https:file:ssh")] {
            assert_eq!(choose(&args, false, protocols).0, Route::Fetch);
            assert_eq!(choose(&args, true, protocols).0, Route::Reject);
        }
        for protocols in ["", "https", "filex", "notfile:ssh"] {
            assert_eq!(choose(&args, false, Some(protocols)).0, Route::Native);
        }
        for id in [
            "HEAD",
            "0123456789abcdefABCDEF0123456789abcdefAG",
            "0123456789abcdefABCDEF0123456789abcdefA",
        ] {
            args[5] = id;
            assert_eq!(choose(&args, false, None).0, Route::Native);
        }
        assert_eq!(
            choose(&["remote", "prune", "origin"], false, None).0,
            Route::Prune
        );
        assert_eq!(
            choose(&["-C", "pkg", "remote", "prune", "origin"], false, None).0,
            Route::Native
        );
    }
}
