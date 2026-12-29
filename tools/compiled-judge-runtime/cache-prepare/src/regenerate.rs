//! Explicit Inspector rebuilds inside the caller's existing writer guard.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use crate::byte_match::same_bytes;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (name@ == "producer".spec_bytes() || name@ == "interface".spec_bytes()
        || name@ == "reg".spec_bytes() || name@ == "reg-interface".spec_bytes()
        || name@ == "judge-inputs".spec_bytes()),
))]
fn retain(name: &[u8]) -> bool {
    same_bytes(name, "producer".as_bytes())
        || same_bytes(name, "interface".as_bytes())
        || same_bytes(name, "reg".as_bytes())
        || same_bytes(name, "reg-interface".as_bytes())
        || same_bytes(name, "judge-inputs".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(err => ensures
    (err == Some("report regeneration requires a build command")) <==> empty,
    (err == Some("report state must not be a symlink")) <==> (!empty && link),
    err.is_none() <==> (!empty && !link),
))]
fn refusal(empty: bool, link: bool) -> Option<&'static str> {
    if empty {
        Some("report regeneration requires a build command")
    } else if link {
        Some("report state must not be a symlink")
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(rc => ensures
    rc == if success { 0u8 } else { 1u8 },
))]
pub(crate) fn result_code(success: bool) -> u8 {
    if success {
        0
    } else {
        1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(remove => ensures
    remove == (directory && !link),
))]
fn remove_tree(directory: bool, link: bool) -> bool {
    directory && !link
}

#[cfg_attr(verus_keep_ghost, verus_spec(done => ensures
    done == (ok && !interrupted),
))]
fn finished(ok: bool, interrupted: bool) -> bool {
    ok && !interrupted
}

#[cfg(test)]
#[test]
fn a_clean_child_exit_does_not_override_interruption() {
    assert!(!finished(true, true));
    assert!(!finished(false, false));
    assert!(finished(true, false));
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{direct, io_message, launch, observed, phase, phase_to, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{remove_tree, retain};
    use crate::dispatch::Relay;
    use std::ffi::{CString, OsStr, OsString};
    use std::fs::{self, OpenOptions};
    use std::io::{self, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::path::Path;
    use std::process::{Command, ExitStatus};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const STATE: &str = ".lake/build/lean-inspector";
    const REGENERATE: &str = "STRATALINT_INSPECTOR_REGENERATE_REPORTS";

    // subprocess.CalledProcessError renders the original argv tuple, including
    // a trailing comma for a singleton and surrogate escapes for Unix bytes.
    fn quote(value: &OsStr) -> String {
        let bytes = value.as_bytes();
        let q = if bytes.contains(&b'\'') && !bytes.contains(&b'"') {
            '"'
        } else {
            '\''
        };
        let mut text = q.to_string();
        for chunk in bytes.utf8_chunks() {
            for c in chunk.valid().chars() {
                match c {
                    '\\' => text.push_str("\\\\"),
                    '\n' => text.push_str("\\n"),
                    '\r' => text.push_str("\\r"),
                    '\t' => text.push_str("\\t"),
                    c if c == q => {
                        text.push('\\');
                        text.push(c);
                    }
                    c if c.is_control() || (c != ' ' && c.is_whitespace()) => {
                        if c as u32 <= 255 {
                            text.push_str(&format!("\\x{:02x}", c as u32));
                        } else {
                            text.push_str(&format!("\\u{:04x}", c as u32));
                        }
                    }
                    _ => text.push(c),
                }
            }
            for b in chunk.invalid() {
                text.push_str(&format!("\\udc{b:02x}"));
            }
        }
        text.push(q);
        text
    }

    pub(crate) fn io_message(error: &io::Error, path: &OsStr) -> String {
        let text = error.to_string();
        match error.raw_os_error() {
            Some(n) => {
                let reason = text.split(" (os error ").next().unwrap_or(&text);
                format!("[Errno {n}] {reason}: {}", quote(path))
            }
            None => text,
        }
    }

    pub(crate) fn phase(name: &str, path: Option<&OsStr>, success: Option<bool>) {
        phase_to(name, path, success, io::stderr());
    }

    pub(crate) fn phase_to(
        name: &str,
        path: Option<&OsStr>,
        success: Option<bool>,
        mut diagnostic: impl Write,
    ) {
        // A child may handle TERM and return zero. The enclosing invocation
        // still reports cancellation and must not certify a successful phase.
        let success =
            success.map(|ok| super::finished(ok, crate::interrupt::signal_exit().is_some()));
        let Some(path) = path.filter(|p| !p.is_empty()) else {
            return;
        };
        let emit = || -> io::Result<()> {
            let mut log = OpenOptions::new().create(true).append(true).open(path)?;
            #[cfg(target_os = "macos")]
            let clock = libc::CLOCK_UPTIME_RAW;
            #[cfg(not(target_os = "macos"))]
            let clock = libc::CLOCK_MONOTONIC;
            let mut time = libc::timespec {
                tv_sec: 0,
                tv_nsec: 0,
            };
            // SAFETY: clock_gettime receives a valid writable timespec.
            if unsafe { libc::clock_gettime(clock, &mut time) } != 0 {
                return Err(io::Error::last_os_error());
            }
            let ms = time.tv_sec * 1000 + time.tv_nsec / 1_000_000;
            let (boundary, result) = match success {
                None => ("start", String::new()),
                Some(ok) => ("finish", format!(", \"success\": {ok}")),
            };
            let event = format!(
                "{{\"phase\": \"{name}\", \"boundary\": \"{boundary}\", \"monotonic_ms\": {ms}{result}}}\n"
            );
            log.write_all(event.as_bytes())
        };
        if let Err(error) = emit() {
            let _ = writeln!(
                diagnostic,
                "LEAN_INSPECTOR_DIAGNOSTIC_UNAVAILABLE native phases: {}",
                io_message(&error, path)
            );
        }
    }

    // Keep the issued Python 3.12 pathlib absence rules for both stat
    // and lstat. Access and I/O errors identify the queried path.
    pub(crate) fn observed(
        path: &Path,
        lookup: io::Result<fs::Metadata>,
    ) -> Result<Option<fs::FileType>> {
        match lookup {
            Ok(meta) => Ok(Some(meta.file_type())),
            Err(e)
                if matches!(
                    e.raw_os_error(),
                    Some(libc::ENOENT | libc::ENOTDIR | libc::EBADF | libc::ELOOP)
                ) =>
            {
                Ok(None)
            }
            Err(e) => Err(io_message(&e, path.as_os_str()).into()),
        }
    }

    fn clean(state: &Path) -> Result<()> {
        let entries = fs::read_dir(state).map_err(|e| io_message(&e, state.as_os_str()))?;
        for child in entries {
            let child = child.map_err(|e| io_message(&e, state.as_os_str()))?;
            let name = child.file_name();
            if retain(name.as_bytes()) {
                continue;
            }
            let path = child.path();
            // The top-level is_dir check follows a link before deciding
            // whether to unlink it. A denied target must leave the link in
            // place. Only a real directory can enter recursive removal.
            let directory = observed(&path, fs::metadata(&path))?.is_some_and(|k| k.is_dir());
            let link = directory
                && observed(&path, fs::symlink_metadata(&path))?.is_some_and(|k| k.is_symlink());
            if remove_tree(directory, link) {
                fs::remove_dir_all(&path)
            } else {
                fs::remove_file(&path)
            }
            .map_err(|e| io_message(&e, path.as_os_str()))?;
        }
        Ok(())
    }

    fn signal_name(signal: i32) -> Option<&'static str> {
        macro_rules! signals {
            ($($name:ident),+) => {
                match signal {
                    $(libc::$name => Some(stringify!($name)),)+
                    _ => None,
                }
            }
        }
        signals!(
            SIGHUP, SIGINT, SIGQUIT, SIGILL, SIGTRAP, SIGABRT, SIGBUS, SIGFPE, SIGKILL, SIGUSR1,
            SIGSEGV, SIGUSR2, SIGPIPE, SIGALRM, SIGTERM, SIGCHLD, SIGCONT, SIGSTOP, SIGTSTP,
            SIGTTIN, SIGTTOU, SIGURG, SIGXCPU, SIGXFSZ, SIGVTALRM, SIGPROF, SIGWINCH, SIGIO,
            SIGSYS
        )
    }

    fn checked(command: &[OsString], status: ExitStatus) -> Result<()> {
        if status.success() {
            return Ok(());
        }
        let mut args = command
            .iter()
            .map(|s| quote(s))
            .collect::<Vec<_>>()
            .join(", ");
        if command.len() == 1 {
            args.push(',');
        }
        let reason = if let Some(sig) = status.signal() {
            match signal_name(sig) {
                Some(name) => format!("died with <Signals.{name}: {sig}>"),
                None => format!("died with unknown signal {sig}"),
            }
        } else {
            format!(
                "returned non-zero exit status {}",
                status.code().unwrap_or(1)
            )
        };
        Err(format!("Command '({args})' {reason}.").into())
    }

    // Own both the strings and their null-terminated execve vector before
    // fork. The backing allocations stay in place when the closure moves.
    struct Strings {
        _storage: Vec<CString>,
        addresses: Vec<usize>,
    }

    impl Strings {
        fn new(values: impl Iterator<Item = OsString>) -> Result<Self> {
            let storage = values
                .map(|s| CString::new(s.as_bytes()))
                .collect::<std::result::Result<Vec<_>, _>>()?;
            let mut addresses = storage
                .iter()
                .map(|s| s.as_ptr() as usize)
                .collect::<Vec<_>>();
            addresses.push(0);
            Ok(Self {
                _storage: storage,
                addresses,
            })
        }

        fn pointers(&self) -> *const *const libc::c_char {
            self.addresses.as_ptr().cast()
        }
    }

    // Last setup step for our inherited-environment commands. execve needs
    // the effective environment, including removals and the selected PATH.
    pub(crate) fn direct(child: &mut Command, install: Option<&std::fs::File>) -> Result<()> {
        let mut env: std::collections::BTreeMap<_, _> = std::env::vars_os().collect();
        for (key, value) in child.get_envs() {
            if let Some(value) = value {
                env.insert(key.to_owned(), value.to_owned());
            } else {
                env.remove(key);
            }
        }
        let program = child.get_program();
        let candidates = if program.as_bytes().contains(&b'/') {
            vec![CString::new(program.as_bytes())?]
        } else {
            let path = env
                .get(OsStr::new("PATH"))
                .map_or(OsStr::new("/bin:/usr/bin"), OsString::as_os_str);
            std::env::split_paths(path)
                .map(|dir| CString::new(dir.join(program).as_os_str().as_bytes()))
                .collect::<std::result::Result<Vec<_>, _>>()?
        };
        let arguments = Strings::new(
            std::iter::once(program)
                .chain(child.get_args())
                .map(OsStr::to_owned),
        )?;
        let environment = Strings::new(env.into_iter().map(|(mut key, value)| {
            key.push("=");
            key.push(value);
            key
        }))?;
        // Like subprocess.run, use execve directly: execvp may run a shell
        // after ENOEXEC. The parent retains all its descriptors and locks.
        // SAFETY: only async-signal-safe syscalls and preallocated vectors
        // are used after fork. Both vectors own their data through execve.
        unsafe {
            let max = libc::sysconf(libc::_SC_OPEN_MAX) as i32;
            child.pre_exec(move || {
                #[cfg(target_os = "linux")]
                let marked = libc::syscall(
                    libc::SYS_close_range,
                    3u32,
                    u32::MAX,
                    libc::CLOSE_RANGE_CLOEXEC,
                ) == 0;
                #[cfg(not(target_os = "linux"))]
                let marked = false;
                if !marked {
                    for fd in 3..max {
                        libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC);
                    }
                }
                Ok(())
            });
        }
        // Mark unrelated descriptors first. Only the producer query must
        // retain the installation lock if its launcher dies during MSBuild.
        if let Some(guard) = install {
            crate::workspace::native::inherit_guard(child, guard);
        }
        // SAFETY: after fork, only signal, execve and errno operations run.
        // The closure owns all the C strings and their pointer arrays.
        unsafe {
            child.pre_exec(move || {
                libc::signal(libc::SIGXFSZ, libc::SIG_DFL);
                let mut first_error = None;
                let mut last = io::Error::from_raw_os_error(libc::ENOENT);
                for path in &candidates {
                    libc::execve(path.as_ptr(), arguments.pointers(), environment.pointers());
                    last = io::Error::last_os_error();
                    if first_error.is_none()
                        && !matches!(last.raw_os_error(), Some(libc::ENOENT | libc::ENOTDIR))
                    {
                        first_error = last.raw_os_error();
                    }
                }
                Err(first_error
                    .map(io::Error::from_raw_os_error)
                    .unwrap_or(last))
            });
        }
        Ok(())
    }

    pub(crate) fn launch(
        root: &Path,
        argv: &[OsString],
        regenerate: bool,
        mut relay: Option<&mut Relay>,
    ) -> Result<ExitStatus> {
        let mut child = Command::new(&argv[0]);
        child
            .current_dir(root)
            .args(&argv[1..])
            .env_remove(crate::lake::prebuilt::CANCEL);
        if regenerate {
            child.env(REGENERATE, "1");
        }
        direct(&mut child, None)?;
        if let Some(channel) = &mut relay {
            channel.poll()?;
        }
        if crate::interrupt::signal_exit().is_some() {
            return Err("interrupted before report build".into());
        }
        let child = child.spawn().map_err(|e| {
            let subject = if root.is_dir() {
                argv[0].as_os_str()
            } else {
                root.as_os_str()
            };
            io_message(&e, subject)
        })?;
        Ok(crate::dispatch::supervise(child, relay)?)
    }

    fn regenerate(
        args: &[OsString],
        invoke: impl FnOnce(&Path, &[OsString]) -> Result<()>,
    ) -> Result<()> {
        let (root, argv) = args
            .split_first()
            .ok_or("regenerate() missing 1 required positional argument: 'root'")?;
        let root = Path::new(root);
        let state = root.join(STATE);
        let kind = if argv.is_empty() {
            None
        } else {
            observed(&state, fs::symlink_metadata(&state))?
        };
        if let Some(error) = super::refusal(argv.is_empty(), kind.is_some_and(|k| k.is_symlink())) {
            return Err(error.into());
        }
        if kind.is_some() {
            clean(&state)?;
        }
        invoke(root, argv)
    }

    pub(crate) fn run(args: &[OsString], relay: Option<&mut Relay>) -> u8 {
        let log = std::env::var_os("STRATALINT_INSPECTOR_PHASES");
        phase("native-regenerate", log.as_deref(), None);
        let result = regenerate(args, |root, argv| {
            checked(argv, launch(root, argv, true, relay)?)
        });
        phase("native-regenerate", log.as_deref(), Some(result.is_ok()));
        if let Err(error) = &result {
            let _ = writeln!(io::stderr(), "lean-inspector-native: {error}");
        }
        super::result_code(result.is_ok())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::ffi::OsStringExt;
        use std::os::unix::fs::symlink;

        #[test]
        fn keeps_only_cache_inputs_even_on_build_failure() -> Result<()> {
            let root = tempfile::tempdir()?;
            let state = root.path().join(STATE);
            let sibling = root.path().join(".lake/build/lib");
            fs::create_dir_all(&sibling)?;
            fs::write(sibling.join("other"), b"retain")?;
            for entry in [
                "producer",
                "reg",
                "interface",
                "judge-inputs",
                "reg-interface",
                "modules",
                "producer2",
                "reg-interface.tmp",
            ] {
                fs::create_dir_all(state.join(entry))?;
                fs::write(state.join(entry).join("content"), b"saved")?;
            }
            fs::write(state.join(".trace"), b"trace")?;
            let raw = b"reg-interface\xff";
            assert!(!retain(raw));
            #[cfg(target_os = "linux")]
            fs::write(state.join(OsString::from_vec(raw.to_vec())), b"bytes")?;
            fs::write(state.join("reg-interface✱"), b"bytes")?;
            symlink(&sibling, state.join("modules/link"))?;
            symlink(&sibling, state.join("alias"))?;
            symlink("absent", state.join("dangling"))?;
            let args = [
                root.path().as_os_str().to_owned(),
                "reader".into(),
                "--".into(),
                "a b".into(),
            ];
            let mut called = false;
            let result = regenerate(&args, |cwd, argv| {
                called = true;
                assert_eq!(cwd, root.path());
                assert_eq!(argv, &args[1..]);
                let expected = [
                    "interface",
                    "judge-inputs",
                    "producer",
                    "reg",
                    "reg-interface",
                ];
                let mut kept = fs::read_dir(&state)?
                    .map(|e| e.map(|p| p.file_name()))
                    .collect::<io::Result<Vec<_>>>()?;
                kept.sort();
                assert_eq!(kept, expected);
                for name in kept {
                    assert_eq!(fs::read(state.join(name).join("content"))?, b"saved");
                }
                Err("build failed".into())
            });
            assert!(called);
            assert_eq!(result.unwrap_err().to_string(), "build failed");
            assert!(!state.join("modules").exists());
            assert_eq!(fs::read(sibling.join("other"))?, b"retain");
            Ok(())
        }

        #[test]
        fn no_command_or_linked_state_stops_before_cleanup() -> Result<()> {
            let root = tempfile::tempdir()?;
            let state = root.path().join(STATE);
            let real = root.path().join("real");
            fs::create_dir_all(state.parent().unwrap())?;
            fs::create_dir(&real)?;
            fs::write(real.join("report.zip"), b"prior")?;
            let args = [root.path().as_os_str().to_owned(), "reader".into()];
            for target in [&real, &root.path().join("missing")] {
                symlink(target, &state)?;
                let err = regenerate(&args[..1], |_, _| panic!()).unwrap_err();
                assert_eq!(
                    err.to_string(),
                    "report regeneration requires a build command"
                );
                let err = regenerate(&args, |_, _| panic!()).unwrap_err();
                assert_eq!(err.to_string(), "report state must not be a symlink");
                assert!(state.is_symlink());
                fs::remove_file(&state)?;
            }
            assert_eq!(fs::read(real.join("report.zip"))?, b"prior");
            Ok(())
        }

        #[test]
        fn missing_state_is_not_created_and_a_regular_file_is_not_deleted() -> Result<()> {
            let root = tempfile::tempdir()?;
            let args = [root.path().as_os_str().to_owned(), "reader".into()];
            let state = root.path().join(STATE);
            regenerate(&args, |_, _| {
                assert!(!state.exists());
                Ok(())
            })?;
            fs::create_dir_all(state.parent().unwrap())?;
            fs::write(&state, b"file")?;
            assert!(regenerate(&args, |_, _| panic!()).is_err());
            assert_eq!(fs::read(state)?, b"file");
            Ok(())
        }

        #[test]
        fn metadata_failure_is_not_an_empty_cache() -> Result<()> {
            use std::os::unix::fs::PermissionsExt;
            let root = tempfile::tempdir()?;
            let state = root.path().join(STATE);
            fs::create_dir_all(&state)?;
            let report = state.join("report.zip");
            fs::write(&report, b"prior")?;
            let parent = state.parent().unwrap();
            let original = fs::metadata(parent)?.permissions();
            fs::set_permissions(parent, fs::Permissions::from_mode(0o600))?;
            let inaccessible = fs::symlink_metadata(&state)
                .is_err_and(|e| e.kind() == io::ErrorKind::PermissionDenied);
            let args = [root.path().as_os_str().to_owned(), "reader".into()];
            let mut called = false;
            if inaccessible {
                let result = regenerate(&args, |_, _| {
                    called = true;
                    Ok(())
                });
                fs::set_permissions(parent, original)?;
                assert!(!called);
                assert!(result.unwrap_err().to_string().contains("[Errno 13]"));
                assert_eq!(fs::read(report)?, b"prior");
            } else {
                fs::set_permissions(parent, original)?;
            }
            // ENAMETOOLONG also exercises the error branch as root.
            let long = root.path().join("x".repeat(512));
            let args = [long.into_os_string(), "reader".into()];
            assert!(regenerate(&args, |_, _| panic!()).is_err());
            Ok(())
        }

        #[test]
        fn denied_link_target_stops_before_unlinking_and_recovers() -> Result<()> {
            use std::os::unix::fs::PermissionsExt;
            let root = tempfile::tempdir()?;
            let state = root.path().join(STATE);
            fs::create_dir_all(&state)?;
            let private = root.path().join("no search");
            fs::create_dir(&private)?;
            let file = private.join("target");
            fs::write(&file, b"private")?;
            let alias = state.join("alias");
            symlink(&file, &alias)?;
            let original = fs::metadata(&private)?.permissions();
            fs::set_permissions(&private, fs::Permissions::from_mode(0o600))?;
            let inaccessible =
                fs::metadata(&alias).is_err_and(|e| e.kind() == io::ErrorKind::PermissionDenied);
            let args = [root.path().as_os_str().to_owned(), "lake".into()];
            let mut called = false;
            let result = inaccessible.then(|| {
                regenerate(&args, |_, _| {
                    called = true;
                    Ok(())
                })
            });
            fs::set_permissions(&private, original)?;
            if let Some(attempt) = result {
                assert!(!called);
                assert!(alias.is_symlink());
                assert!(attempt
                    .unwrap_err()
                    .to_string()
                    .ends_with(&quote(alias.as_os_str())));
            }
            regenerate(&args, |_, _| {
                assert!(!alias.is_symlink());
                Ok(())
            })?;
            assert_eq!(fs::read(file)?, b"private");
            Ok(())
        }

        #[test]
        fn absent_states_match_the_issued_pathlib_contract() -> Result<()> {
            let other = tempfile::tempdir()?;
            let build = other.path().join(".lake/build");
            fs::create_dir_all(build.parent().unwrap())?;
            let args = [other.path().as_os_str().to_owned(), "reader".into()];
            for i in 0..3 {
                match i {
                    1 => fs::write(&build, b"preserved")?,
                    2 => {
                        fs::remove_file(&build)?;
                        symlink("build", &build)?;
                    }
                    _ => {}
                }
                let mut called = false;
                regenerate(&args, |_, _| {
                    called = true;
                    Ok(())
                })?;
                assert!(called);
            }
            assert_eq!(fs::read_link(build)?, Path::new("build"));
            Ok(())
        }

        #[test]
        fn status_errors_keep_the_original_argument_tuple() {
            let cmd = [OsString::from("reader")];
            assert_eq!(
                super::super::result_code(checked(&cmd, ExitStatus::from_raw(0)).is_ok()),
                0
            );
            assert_eq!(
                super::super::result_code(checked(&cmd, ExitStatus::from_raw(17 << 8)).is_ok()),
                1
            );
            assert_eq!(
                checked(&cmd, ExitStatus::from_raw(17 << 8))
                    .unwrap_err()
                    .to_string(),
                "Command '('reader',)' returned non-zero exit status 17."
            );
            let cmd = [OsString::from("reader"), "a'b".into(), "x\n".into()];
            assert_eq!(
                checked(&cmd, ExitStatus::from_raw(libc::SIGTERM))
                    .unwrap_err()
                    .to_string(),
                "Command '('reader', \"a'b\", 'x\\n')' died with <Signals.SIGTERM: 15>."
            );
            assert_eq!(quote(&OsString::from_vec(vec![0xff])), "'\\udcff'");
        }
    }
}
