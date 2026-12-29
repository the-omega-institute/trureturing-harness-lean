//! Dispatch only named preparation targets. The input grammar in ordinary.rs
//! already excludes '+', '@', ':' and empty or unnamed full builds.
use crate::byte_match::same_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(test, derive(Debug, PartialEq))]
enum Group {
    Root,
    Inspector,
    Reg,
    Downstream,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn starts(s: Seq<u8>, prefix: &str) -> bool {
        s.len() >= prefix.spec_bytes().len() &&
            s.take(prefix.spec_bytes().len() as int) == prefix.spec_bytes()
    }

    spec fn destination(name: &str) -> Group {
        let s = name.spec_bytes();
        if starts(s,"LeanInformationAuditRegTests") || starts(s,"LeanInformationAuditRegAnalysis")
            || starts(s,"regInspector/") { Group::Downstream }
        else if s == "Reg".spec_bytes() || starts(s,"Reg.") || starts(s,"reg/") { Group::Reg }
        else if starts(s,"LeanInformationAudit") || starts(s,"leanInspector/")
            || starts(s,"leanInspectorInterface/") { Group::Inspector }
        else { Group::Root }
    }

    spec fn matching(names: Seq<&str>, g: Group) -> Seq<&str> {
        names.filter(|s:&str| destination(s) == g)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == starts(name@,prefix)))]
fn begins(name: &[u8], prefix: &str) -> bool {
    let bytes = prefix.as_bytes();
    name.len() >= bytes.len() && same_bytes(&name[0..bytes.len()], bytes)
}

#[cfg_attr(verus_keep_ghost, verus_spec(g => ensures g == destination(name)))]
fn group(name: &str) -> Group {
    let bytes = name.as_bytes();
    if begins(bytes, "LeanInformationAuditRegTests")
        || begins(bytes, "LeanInformationAuditRegAnalysis")
        || begins(bytes, "regInspector/")
    {
        Group::Downstream
    } else if same_bytes(bytes, "Reg".as_bytes()) || begins(bytes, "Reg.") || begins(bytes, "reg/")
    {
        Group::Reg
    } else if begins(bytes, "LeanInformationAudit")
        || begins(bytes, "leanInspector/")
        || begins(bytes, "leanInspectorInterface/")
    {
        Group::Inspector
    } else {
        Group::Root
    }
}

struct Groups<'a> {
    root: Vec<&'a str>,
    inspector: Vec<&'a str>,
    reg: Vec<&'a str>,
    downstream: Vec<&'a str>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan =>
    ensures plan.root@ == matching(names@,Group::Root),
        plan.reg@ == matching(names@,Group::Reg),
        ({
            let d = matching(names@,Group::Downstream);
            let i = matching(names@,Group::Inspector);
            if d.len() == 0 { plan.inspector@ == i && plan.downstream@.len() == 0 }
            else { plan.inspector@.len() == 0 && plan.downstream@ == d + i }
        }),
))]
fn partition<'a>(names: &[&'a str]) -> Groups<'a> {
    let mut root = Vec::new();
    let mut inspector = Vec::new();
    let mut reg = Vec::new();
    let mut downstream = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(),
            root@ == matching(names@.take(i as int),Group::Root),
            inspector@ == matching(names@.take(i as int),Group::Inspector),
            reg@ == matching(names@.take(i as int),Group::Reg),
            downstream@ == matching(names@.take(i as int),Group::Downstream),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        let name = names[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let seq = names@.take(i+1);
            assert(seq.drop_last() =~= names@.take(i as int));
            assert(seq.last() == name);
            reveal(Seq::filter);
        }
        match group(name) {
            Group::Root => root.push(name),
            Group::Inspector => inspector.push(name),
            Group::Reg => reg.push(name),
            Group::Downstream => downstream.push(name),
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(names@.take(i as int) =~= names@);}
    if !downstream.is_empty() {
        downstream.append(&mut inspector);
    }
    Groups {
        root,
        inspector,
        reg,
        downstream,
    }
}

#[derive(Clone, Copy)]
enum Phase {
    Programs(bool),
    Modules,
    Inputs,
    Scope,
    Prebuilt,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r.0 == (!skip && (phase is Programs || phase is Modules || phase is Scope)),
    r.1 == (phase == Phase::Programs(true) || phase is Modules || phase is Prebuilt),
    r.2 == (phase == Phase::Programs(true) || phase is Modules),
))]
fn policy(phase: Phase, skip: bool) -> (bool, bool, bool) {
    match phase {
        Phase::Programs(full) => (!skip, full, full),
        Phase::Modules => (!skip, true, true),
        Phase::Scope => (!skip, false, false),
        Phase::Inputs => (false, false, false),
        Phase::Prebuilt => (false, true, false),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    foreground, forward, forward_group, logged, selected, supervise, Reader, Relay, Task,
};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::interrupt::{record, signal_exit, start};
    use crate::ordinary::{build_pair, child};
    use crate::workspace::native::{exit_status, inherit_guard, Result};
    use std::{
        env,
        ffi::{OsStr, OsString},
        fs::{self, File, OpenOptions, TryLockError},
        io::{self, Read, Seek, Write},
        os::unix::{ffi::OsStringExt, fs::OpenOptionsExt},
        path::{Path, PathBuf},
        process::{Child, Command, ExitStatus},
        sync::atomic::{AtomicU8, Ordering},
        thread,
        time::Duration,
    };

    pub(crate) enum Task<'a> {
        Programs(&'a [String], Option<&'a Path>),
        Modules(&'a Path),
        Inputs(&'a Path, &'a Path),
        Scope(&'a str),
        Prebuilt,
    }

    pub(crate) struct Reader<'a> {
        pub root: &'a Path,
        pub driver: &'a Command,
        pub install: &'a File,
        pub producer: &'a Path,
    }

    // Build pair and sparse preparation share one log protocol. Keep the two
    // streams separate across commands and report stdout before stderr.
    pub(crate) fn logged(
        logs: &Path,
        name: &str,
        announce: bool,
        run: impl FnOnce(&File, &File) -> Result<u8>,
    ) -> Result<u8> {
        let stdout = logs.join(format!("{name}.stdout.log"));
        let stderr = logs.join(format!("{name}.stderr.log"));
        if announce {
            eprintln!("LEAN_INSPECTOR_PHASE phase={name} status=started");
        }
        let code = run(&File::create(&stdout)?, &File::create(&stderr)?)?;
        fs::write(logs.join(format!("{name}.exit.log")), format!("{code}\n"))?;
        if code != 0 {
            let mut diagnostic = io::stderr().lock();
            for path in [stdout, stderr] {
                io::copy(&mut File::open(path)?, &mut diagnostic)?;
            }
        } else if announce {
            eprintln!("LEAN_INSPECTOR_PHASE phase={name} status=completed exit=0");
        }
        Ok(code)
    }

    fn lock_in(common: &Path, mut log: &File) -> Result<Option<File>> {
        if !common.is_absolute() {
            return Err("expected an absolute common Git directory".into());
        }
        let file = OpenOptions::new()
            .create(true)
            .append(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(common.join("stratalint-lean-build.lock"))?;
        if !file.metadata()?.is_file() {
            return Err("expected a regular build lock".into());
        }
        let mut announced = false;
        while signal_exit().is_none() {
            match file.try_lock() {
                Ok(()) => return Ok(Some(file)),
                Err(TryLockError::WouldBlock) => {
                    if !announced {
                        writeln!(
                            log,
                            "lean-cache-run: waiting for another Lean build to finish"
                        )?;
                        announced = true;
                    }
                    thread::sleep(Duration::from_millis(25));
                }
                Err(TryLockError::Error(e)) => return Err(e.into()),
            }
        }
        Ok(None)
    }

    // Preserve the first interruption for the CLI, but continue to forward
    // pending signals until the child is reaped. An ignored INT must never
    // swallow a subsequent TERM. Only the waiter can safely use the PID.
    static PENDING: AtomicU8 = AtomicU8::new(0);
    const INT: u8 = 1;
    const TERM: u8 = 2;

    extern "C" fn notify(signal: libc::c_int) {
        record(signal);
        PENDING.fetch_or(
            if signal == libc::SIGINT { INT } else { TERM },
            Ordering::Relaxed,
        );
    }

    // Never replace the caller's fd 9 or the Command exec-error pipe. There
    // is no numbered-fd consumer. The last close releases the shared inode.
    fn wait(cmd: &mut Command, mut err: &File) -> Result<u8> {
        if let Some(code) = signal_exit() {
            return Ok(code);
        }
        let child = match cmd.spawn() {
            Ok(c) => c,
            Err(e) => {
                writeln!(
                    err,
                    "lean-cache-run: {}: {e}",
                    cmd.get_program().to_string_lossy()
                )?;
                return Ok(if e.kind() == io::ErrorKind::NotFound {
                    127
                } else {
                    126
                });
            }
        };
        Ok(exit_status(supervise(child, None)?))
    }

    pub(crate) fn forward_group(group: i32) -> io::Result<()> {
        if group <= 1 {
            return Err(io::Error::other("missing scoped command process group"));
        }
        let pending = PENDING.swap(0, Ordering::Relaxed);
        for (flag, signal) in [(INT, libc::SIGINT), (TERM, libc::SIGTERM)] {
            if pending & flag != 0 {
                // SAFETY: the reader selected its own command group, never the host group.
                if unsafe { libc::killpg(group, signal) } < 0 {
                    let e = io::Error::last_os_error();
                    if e.raw_os_error() != Some(libc::ESRCH) {
                        return Err(e);
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn forward(pid: u32, relay: Option<&File>) -> io::Result<()> {
        let pending = PENDING.swap(0, Ordering::Relaxed);
        for (flag, signal) in [(INT, libc::SIGINT), (TERM, libc::SIGTERM)] {
            if pending & flag != 0 {
                if let Some(mut file) = relay {
                    file.write_all(&[flag])?;
                } else {
                    // SAFETY: this is our own, still unreaped direct child.
                    unsafe {
                        libc::kill(pid as libc::pid_t, signal);
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) struct Relay(File);

    impl Relay {
        pub(crate) fn open(path: &OsStr) -> io::Result<Self> {
            let file = OpenOptions::new()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(path)?;
            if !file.metadata()?.is_file() {
                return Err(io::Error::other("expected a regular cancellation file"));
            }
            Ok(Self(file))
        }

        // Read only new requests. Keep polling after INT, including while
        // waiting for a Lake process which chose to ignore it.
        fn next(&mut self) -> io::Result<Option<i32>> {
            let mut request = [0];
            match self.0.read(&mut request)? {
                0 => Ok(None),
                _ => match request[0] {
                    INT => Ok(Some(libc::SIGINT)),
                    TERM => Ok(Some(libc::SIGTERM)),
                    _ => Err(io::Error::other("invalid cancellation request")),
                },
            }
        }

        pub(crate) fn poll(&mut self) -> io::Result<()> {
            if let Some(signal) = self.next()? {
                notify(signal);
            }
            Ok(())
        }
    }

    pub(crate) fn supervise(
        mut child: Child,
        mut relay: Option<&mut Relay>,
    ) -> io::Result<ExitStatus> {
        loop {
            if let Some(channel) = &mut relay {
                if let Err(error) = channel.poll() {
                    // Do not release either lock with an uncollected child.
                    let _ = child.kill();
                    child.wait()?;
                    return Err(error);
                }
            }
            forward(child.id(), None)?;
            if let Some(status) = child.try_wait()? {
                return Ok(status);
            }
            thread::sleep(Duration::from_millis(10));
        }
    }

    pub(crate) fn foreground(run: impl FnOnce() -> Result<u8>) -> Result<u8> {
        PENDING.store(0, Ordering::Relaxed);
        let interrupts = start(notify)?;
        let result = run();
        interrupts.finish().map_or(result, Ok)
    }

    pub(crate) fn selected(root: &Path, argv: &[OsString], names: &[String]) -> bool {
        let references = names.iter().map(String::as_str).collect::<Vec<_>>();
        let groups = partition(&references);
        [
            (None, groups.root),
            (Some("tools/lean-inspector"), groups.inspector),
            (Some("Reg"), groups.reg),
            (Some("tools/lean-inspector-reg"), groups.downstream),
        ]
        .into_iter()
        .any(|(directory, group)| {
            if group.is_empty() {
                return false;
            }
            let mut expected = vec![OsString::from("lake"), "--log-level=error".into()];
            if let Some(dir) = directory {
                expected.push("-d".into());
                expected.push(root.join(dir).into());
            }
            expected.push("build".into());
            expected.extend(group.into_iter().map(OsString::from));
            argv == expected
        })
    }

    // Some installed helpers use PATH even when the caller selects LAKE_BIN.
    // Expose only this executable, keeping the Git adapter and all other PATH
    // lookups unchanged. The launcher owns the directory until the reader exits.
    fn selected_lake(cmd: &mut Command, root: &Path) -> Result<Option<tempfile::TempDir>> {
        let Some(lake) = env::var_os("LAKE_BIN").map(PathBuf::from) else {
            return Ok(None);
        };
        if !lake.is_absolute() || crate::sparse::which(root, "lake").as_ref() == Some(&lake) {
            return Ok(None);
        }
        let dir = tempfile::Builder::new()
            .prefix("lean-selected-")
            .tempdir()?;
        let bin = dir.path().canonicalize()?;
        std::os::unix::fs::symlink(lake, bin.join("lake"))?;
        let path = cmd
            .get_envs()
            .find(|(key, _)| *key == "PATH")
            .and_then(|(_, value)| value)
            .ok_or("missing reader PATH")?;
        let updated = env::join_paths(std::iter::once(bin).chain(env::split_paths(path)))?;
        cmd.env("PATH", updated);
        Ok(Some(dir))
    }

    impl Reader<'_> {
        pub(crate) fn run(&self, task: Task<'_>, out: &File, mut err: &File) -> Result<u8> {
            match foreground(|| self.dispatch(task, out, err)) {
                Ok(code) => Ok(code),
                Err(error) => {
                    writeln!(err, "lean-cache-run: {error}")?;
                    Ok(2)
                }
            }
        }

        fn dispatch(&self, task: Task<'_>, out: &File, err: &File) -> Result<u8> {
            let root = self.root;
            let phase = match task {
                Task::Programs(_, lake) => Phase::Programs(lake.is_none()),
                Task::Modules(_) => Phase::Modules,
                Task::Inputs(..) => Phase::Inputs,
                Task::Scope(_) => Phase::Scope,
                Task::Prebuilt => Phase::Prebuilt,
            };
            let skip = env::var_os("LEAN_SKIP_LOCK").as_deref() == Some(OsStr::new("1"));
            let (locked, full, managed) = policy(phase, skip);
            let guard = if locked {
                // Forward cancellation during Git lookup too. A private file
                // avoids blocking on a full pipe while waiting for the child.
                let mut output = tempfile::tempfile()?;
                let mut git = child(self.driver, root, self.install, "git");
                git.args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
                    .stdout(output.try_clone()?)
                    .stderr(err.try_clone()?);
                let code = wait(&mut git, err)?;
                if code != 0 {
                    return Ok(code);
                }
                let mut path = Vec::new();
                output.rewind()?;
                output.read_to_end(&mut path)?;
                if path.last() == Some(&b'\n') {
                    path.pop();
                }
                let common = PathBuf::from(OsString::from_vec(path));
                let locked = lock_in(&common, err)?;
                if let Some(code) = signal_exit() {
                    return Ok(code);
                }
                locked
            } else {
                None
            };

            let mut cmd = child(
                self.driver,
                root,
                self.install,
                if managed {
                    OsStr::new("dotnet")
                } else {
                    self.driver.get_program()
                },
            );
            crate::reader_git::reader_git(&mut cmd, root, root, true)?;
            let _lake = if managed {
                None
            } else {
                selected_lake(&mut cmd, root)?
            };
            if !crate::ordinary::reader(self.producer.is_absolute(), self.producer.is_file()) {
                return Err("candidate producer DLL is absent".into());
            }
            cmd.env("FULL_BUILD", if full { "1" } else { "0" });
            if !managed && full {
                // Run admission with the exact Git adapter and installed Reg tools
                // selected above. The callback can only build fixed Report targets.
                cmd.env("GIT_NO_LAZY_FETCH", "1")
                    .env("GIT_OPTIONAL_LOCKS", "0")
                    .args(self.driver.get_args())
                    .stdout(out.try_clone()?)
                    .stderr(err.try_clone()?);
                return wait(&mut cmd, err);
            }
            if managed {
                cmd.arg(self.producer).arg("with-cache-reader");
                if let Some(path) =
                    env::var_os("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY").filter(|p| !p.is_empty())
                {
                    cmd.arg("--donor-repository").arg(path);
                }
                cmd.arg("--");
            } else {
                cmd.arg("scoped-reader").arg(root);
            }
            match task {
                Task::Programs(names, lake) => {
                    if let Some(bin) = lake {
                        cmd.env("LAKE_BIN", bin);
                    }
                    let names: Vec<_> = names.iter().map(String::as_str).collect();
                    let groups = partition(&names);
                    let launch = |dir: Option<&str>, names: Vec<&str>| -> Result<(u8, ())> {
                        if names.is_empty() {
                            return Ok((0, ()));
                        }
                        let mut call = child(&cmd, root, self.install, cmd.get_program());
                        if let Some(build) = &guard {
                            inherit_guard(&mut call, build);
                        }
                        call.stdout(out.try_clone()?)
                            .stderr(err.try_clone()?)
                            .args(cmd.get_args())
                            .args(["lake", "--log-level=error"]);
                        if let Some(directory) = dir {
                            call.arg("-d").arg(root.join(directory));
                        }
                        call.arg("build").args(names);
                        Ok((wait(&mut call, err)?, ()))
                    };
                    let (code, ()) = build_pair(
                        || {
                            build_pair(
                                || launch(None, groups.root),
                                |_| launch(Some("tools/lean-inspector"), groups.inspector),
                            )
                        },
                        |_| {
                            build_pair(
                                || launch(Some("Reg"), groups.reg),
                                |_| launch(Some("tools/lean-inspector-reg"), groups.downstream),
                            )
                        },
                    )?;
                    return Ok(code);
                }
                Task::Modules(path) => {
                    if !path.is_file() {
                        return Err(
                            "--build-report-modules requires FULL_BUILD=1 and a report module list"
                                .into(),
                        );
                    }
                    cmd.args(["lake", "--log-level=error", "-d"])
                        .arg(root.join("tools/lean-inspector-reg"))
                        .args(["script", "run", "leanInspector/compileReportModules"])
                        .arg(path);
                }
                Task::Inputs(python, lake) => {
                    cmd.env("LAKE_BIN", lake)
                        .arg(python)
                        .args(["-B", "tools/lean-inspector/native.py", "prepare"])
                        .arg(root);
                }
                Task::Scope(roots) => {
                    if roots.is_empty() {
                        return Err("scoped preparation requires report roots".into());
                    }
                    cmd.args(["python3", "-B"])
                        .arg(root.join("tools/lean-inspector/build_inputs.py"))
                        .args(["compile-scope-with-writer", "--targets", roots]);
                }
                Task::Prebuilt => unreachable!("dispatched before writers"),
            }
            if let Some(build) = &guard {
                inherit_guard(&mut cmd, build);
            }
            cmd.stdout(out.try_clone()?).stderr(err.try_clone()?);
            wait(&mut cmd, err)
        }
    }

    #[test]
    fn selected_programs_must_match_the_nonempty_group_and_directory() {
        let root = Path::new("/project");
        let check = |args: &[&str], names: &[&str]| {
            let argv = args.iter().map(OsString::from).collect::<Vec<_>>();
            let selected_names = names.iter().map(|s| s.to_string()).collect::<Vec<_>>();
            selected(root, &argv, &selected_names)
        };
        let wrong = ["lake", "--log-level=error", "build", "reg/Reg"];
        let right = [
            "lake",
            "--log-level=error",
            "-d",
            "/project/Reg",
            "build",
            "reg/Reg",
        ];
        assert!(!check(&wrong, &["reg/Reg"]));
        assert!(!check(&right, &[]));
        assert!(!check(&right, &["reg/Other"]));
        assert!(check(&right, &["reg/Reg"]));
        assert!(!check(&right, &["reg/Other", "reg/Reg"]));
    }

    #[test]
    fn budget_relay_handles_late_term_and_rejects_links() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut file = tempfile::NamedTempFile::new_in(dir.path())?;
        let link = dir.path().join("link");
        std::os::unix::fs::symlink(file.path(), &link)?;
        assert!(Relay::open(link.as_os_str()).is_err());
        assert!(Relay::open(dir.path().as_os_str()).is_err());
        let mut relay = Relay::open(file.path().as_os_str())?;
        assert_eq!(relay.next()?, None);
        file.write_all(&[INT])?;
        assert_eq!(relay.next()?, Some(libc::SIGINT));
        assert_eq!(relay.next()?, None);
        file.write_all(&[TERM, 0])?;
        assert_eq!(relay.next()?, Some(libc::SIGTERM));
        assert!(relay.next().is_err());
        Ok(())
    }

    #[test]
    fn common_lock_lives_until_last_close_and_never_follows_a_symlink() -> Result<()> {
        use std::os::unix::fs::{symlink, MetadataExt};
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("stratalint-lean-build.lock");
        let log = tempfile::tempfile()?;
        assert!(lock_in(Path::new("relative"), &log).is_err());
        let first = lock_in(dir.path(), &log)?.unwrap();
        let duplicate = first.try_clone()?;
        let other = File::open(&path)?;
        let inode = other.metadata()?.ino();
        drop(first);
        assert!(matches!(other.try_lock(), Err(TryLockError::WouldBlock)));
        drop(duplicate);
        other.try_lock()?;
        drop(other);
        let next = lock_in(dir.path(), &log)?.unwrap();
        assert_eq!(next.metadata()?.ino(), inode);
        let linked = tempfile::tempdir()?;
        symlink(&path, linked.path().join("stratalint-lean-build.lock"))?;
        assert!(lock_in(linked.path(), &log).is_err());
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn only_downstream_absorbs_the_shared_inspector_programs() {
        let names = [
            "LeanInformationAudit",
            "regInspector/R",
            "Region",
            "Reg",
            "LeanInformationAuditRegAnalysisA",
            "leanInspectorInterface/X",
            "reg/X",
            "leanInspector/X",
            "Reg.Extra",
            "LeanInformationAuditRegTests",
        ];
        let g = partition(&names);
        assert_eq!(g.root, ["Region"]);
        assert!(g.inspector.is_empty());
        assert_eq!(g.reg, ["Reg", "reg/X", "Reg.Extra"]);
        assert_eq!(
            g.downstream,
            [names[1], names[4], names[9], names[0], names[5], names[7]]
        );
        let single = partition(&names[5..8]);
        assert_eq!(single.inspector, [names[5], names[7]]);
        assert!(single.downstream.is_empty());
    }

    #[test]
    fn skip_changes_only_the_shared_build_lock() {
        for (phase, lock, full, managed) in [
            (Phase::Programs(true), true, true, true),
            (Phase::Programs(false), true, false, false),
            (Phase::Modules, true, true, true),
            (Phase::Scope, true, false, false),
            (Phase::Inputs, false, false, false),
            (Phase::Prebuilt, false, true, false),
        ] {
            assert_eq!(policy(phase, false), (lock, full, managed));
            assert_eq!(policy(phase, true), (false, full, managed));
        }
    }
}
