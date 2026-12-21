//! Select and hold a quiescent donor for the Report cache writer.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    !required ==> ok,
    required ==> (ok == warm),
))]
fn project_eligible(required: bool, warm: bool) -> bool {
    !required || warm
}

#[cfg(not(verus_keep_ghost))]
use super::report_cache::{stamp, Stamp, Warmth};
#[cfg(not(verus_keep_ghost))]
use super::report_pins::Snapshot;
#[cfg(not(verus_keep_ghost))]
use super::report_worktrees::Location;
#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::collections::HashSet;
#[cfg(not(verus_keep_ghost))]
use std::time::Duration;

#[derive(Debug)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Guard(File);

#[cfg(not(verus_keep_ghost))]
impl Drop for Guard {
    fn drop(&mut self) {
        // The lock must end here even if a concurrent fork inherited the file.
        let _ = self.0.unlock();
    }
}

#[derive(Debug, Default)]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Selection {
    pub(super) donor: Option<PathBuf>,
    pub(super) notice: Option<String>,
    #[cfg(test)]
    pub(super) project: Option<Warmth>,
    pub(super) guard: Option<Guard>,
}

#[cfg(not(verus_keep_ghost))]
impl Selection {
    fn unavailable(reason: impl Into<String>) -> Self {
        Self {
            notice: Some(reason.into()),
            ..Self::default()
        }
    }

    fn selected(root: PathBuf, _project: Warmth, guard: Guard) -> Self {
        Self {
            donor: Some(root),
            notice: None,
            #[cfg(test)]
            project: Some(_project),
            guard: Some(guard),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn physical(path: &Path) -> PathBuf {
    if let Ok(path) = path.canonicalize() {
        return path;
    }
    let path = std::path::absolute(path).unwrap_or_else(|_| path.to_owned());
    match (
        path.parent().and_then(|p| p.canonicalize().ok()),
        path.file_name(),
    ) {
        (Some(parent), Some(name)) => parent.join(name),
        _ => path,
    }
}

#[cfg(not(verus_keep_ghost))]
fn shared_in(lake: &Path, directory: &Path) -> Result<Option<Guard>> {
    let path = recovery::lake_guard_path(&physical(lake), directory)?;
    let file = match OpenOptions::new()
        .read(true)
        .write(true)
        .create(true)
        .truncate(false)
        .open(path)
    {
        Ok(file) => file,
        Err(e)
            if matches!(
                e.kind(),
                io::ErrorKind::PermissionDenied | io::ErrorKind::IsADirectory
            ) =>
        {
            return Err(e.into())
        }
        Err(_) => return Ok(None),
    };
    Ok(file.try_lock_shared().ok().map(|()| Guard(file)))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn shared(lake: &Path) -> Result<Option<Guard>> {
    let home = env::home_dir().unwrap_or_default();
    shared_in(lake, &home.join(".cache/stratalint-lean-cache-guards"))
}

#[cfg(not(verus_keep_ghost))]
fn writer_cwd(root: &Path, stdout: &[u8]) -> bool {
    let mut writer = false;
    for line in String::from_utf8_lossy(stdout).split('\n') {
        if let Some(command) = line.strip_prefix('c') {
            let lower = command.to_ascii_lowercase();
            writer = lower.contains("lake") || lower.contains("lean");
        } else if writer {
            if let Some(cwd) = line.strip_prefix('n') {
                if physical(Path::new(cwd)).starts_with(root) {
                    return true;
                }
            }
        }
    }
    false
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn busy(root: &Path) -> Result<bool> {
    busy_with(root, report_dependencies::run)
}

#[cfg(not(verus_keep_ghost))]
fn busy_with(
    root: &Path,
    run: impl FnOnce(&Path, &str, &[&str], Duration) -> Result<std::process::Output>,
) -> Result<bool> {
    // Path.GetTempPath on Unix does not consult Darwin's per-user directory.
    let tmp = env::var_os("TMPDIR")
        .filter(|d| !d.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("/tmp"))
        .join("");
    match run(
        &tmp,
        "lsof",
        &["-Fpcn", "-a", "-d", "cwd"],
        Duration::from_secs(300),
    ) {
        Ok(output) => Ok(output.status.success() && writer_cwd(root, &output.stdout)),
        // The cwd probe is best effort, but cancellation belongs to admission.
        Err(error)
            if error
                .downcast_ref::<io::Error>()
                .is_some_and(|e| e.kind() == io::ErrorKind::Interrupted) =>
        {
            Err(error)
        }
        Err(error) => {
            // The managed runner raises Win32Exception on launch failure.
            // It is outside the busy probe's IOException/timeout filter.
            if let Some(e) = error.downcast_ref::<io::Error>() {
                if matches!(
                    e.raw_os_error(),
                    Some(libc::ENOENT | libc::EACCES | libc::ENOEXEC)
                ) {
                    let mut probe = command("lsof");
                    probe.current_dir(&tmp);
                    return Err(report_observation::launch_message(&probe, e).into());
                }
            }
            Ok(false)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn stamp_reason(stamp: &Stamp) -> Option<&str> {
    match stamp {
        Stamp::Missing => Some("cache producer stamp is absent"),
        Stamp::Corrupt(reason) => Some(reason),
        Stamp::Mismatch => {
            Some("cache producer stamp mathlib partition or platform does not match")
        }
        Stamp::Match => None,
    }
}

#[derive(Default)]
#[cfg(not(verus_keep_ghost))]
struct Rejections {
    mismatch: bool,
    invalid_stamp: bool,
    probe_failure: bool,
    cold: bool,
    busy: bool,
    symlink: bool,
    unreadable: Vec<String>,
    cache: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Rejections {
    fn finish(self) -> Selection {
        let details = || self.unreadable.join("; ");
        let notice = if self.mismatch {
            "existing .lake donor mathlib partition does not match the requested base".into()
        } else if self.invalid_stamp {
            format!(
                "existing .lake donor producer stamp is unusable ({})",
                details()
            )
        } else if self.probe_failure {
            format!(
                "existing .lake donor project warmth could not be enumerated ({})",
                details()
            )
        } else if self.cold {
            "existing .lake donor has no project olean".into()
        } else if self.busy {
            "existing .lake donor is busy; refusing a non-quiescent copy".into()
        } else if self.symlink {
            "existing .lake donor is a symlink; shared Lean caches are forbidden".into()
        } else if !self.unreadable.is_empty() {
            format!("existing .lake donor is unusable ({})", details())
        } else if self.cache {
            "existing .lake donor has no readable pin files".into()
        } else {
            "no existing worktree contains .lake".into()
        };
        Selection::unavailable(notice)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn select(
    root: &Path,
    pins: &Snapshot,
    require_project_warm: bool,
    donor_repository: Option<&Path>,
) -> Result<Selection> {
    let target = physical(root);
    let roots = match report_worktrees::roots(donor_repository.unwrap_or(root)) {
        Ok(roots) => roots,
        Err(e) if donor_repository.is_some() => {
            return Ok(Selection::unavailable(format!(
                "optional donor repository unavailable: {e}"
            )));
        }
        Err(e) => return Err(e),
    };
    candidates(
        &target,
        &pins.mathlib,
        require_project_warm,
        roots,
        shared,
        busy,
    )
}

#[cfg(not(verus_keep_ghost))]
fn candidates(
    target: &Path,
    revision: &str,
    require_project_warm: bool,
    roots: Vec<PathBuf>,
    mut acquire: impl FnMut(&Path) -> Result<Option<Guard>>,
    mut is_busy: impl FnMut(&Path) -> Result<bool>,
) -> Result<Selection> {
    let mut seen = HashSet::new();
    let mut rejected = Rejections::default();
    for root in roots {
        let root = physical(&root);
        if root == target || !seen.insert(root.clone()) {
            continue;
        }
        let lake = root.join(".lake");
        if !lake.is_dir() {
            continue;
        }
        rejected.cache = true;
        match lake.symlink_metadata() {
            Ok(meta) if meta.is_symlink() => {
                rejected.symlink = true;
                continue;
            }
            Err(error) => {
                rejected
                    .unreadable
                    .push(format!("{}: {error}", root.display()));
                continue;
            }
            Ok(_) => (),
        }
        match report_pins::read(&root) {
            Err(error) => {
                rejected
                    .unreadable
                    .push(format!("{}: {error}", root.display()));
                continue;
            }
            Ok(pins) if pins.mathlib != revision => {
                rejected.mismatch = true;
                continue;
            }
            Ok(_) => (),
        }
        if let Some(reason) = stamp_reason(&stamp(&lake, revision)) {
            rejected.invalid_stamp = true;
            rejected
                .unreadable
                .push(format!("{}: {reason}", root.display()));
            continue;
        }
        let Some(guard) = acquire(&lake)? else {
            rejected.busy = true;
            continue;
        };
        if !report_pins::read(&root).is_ok_and(|pins| pins.mathlib == revision)
            || stamp(&lake, revision) != Stamp::Match
            || is_busy(&root)?
        {
            rejected.busy = true;
            continue;
        }
        let project = Warmth::probe(&lake.join("build/lib/lean"));
        if !project_eligible(require_project_warm, project == Warmth::Warm) {
            if let Warmth::Failed(reason) = project {
                rejected.probe_failure = true;
                rejected
                    .unreadable
                    .push(format!("{}: {reason}", root.display()));
            } else {
                rejected.cold = true;
            }
            continue;
        }
        return Ok(Selection::selected(root, project, guard));
    }
    Ok(rejected.finish())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn select_main(location: &Location, pins: &Snapshot) -> Result<Selection> {
    main_donor(location, &pins.mathlib, shared, busy)
}

#[cfg(not(verus_keep_ghost))]
fn main_donor(
    location: &Location,
    revision: &str,
    acquire: impl FnOnce(&Path) -> Result<Option<Guard>>,
    is_busy: impl FnOnce(&Path) -> Result<bool>,
) -> Result<Selection> {
    if !location.linked {
        return Err("main-checkout donor selection requires a linked worktree".into());
    }
    let main = physical(&location.main);
    let lake = main.join(".lake");
    let unavailable = |state: &str, detail: Option<&str>| {
        let detail = detail
            .filter(|s| !s.trim().is_empty())
            .map_or_else(String::new, |s| format!(" ({s})"));
        let quoted = main.to_string_lossy().replace('\'', "'\"'\"'");
        Selection::unavailable(format!(
            "main checkout {state}{detail}; sync dev and warm the dev cache: make -C '{quoted}' warm-donor FULL_BUILD=1"
        ))
    };
    if !lake.is_dir() || lake.symlink_metadata()?.is_symlink() {
        return Ok(unavailable("stamp absent", None));
    }
    let rejection = |stamp: &Stamp, project: Option<&Warmth>| {
        let reason = stamp_reason(stamp);
        match stamp {
            Stamp::Missing | Stamp::Corrupt(_) => Some(unavailable("stamp absent", reason)),
            Stamp::Mismatch => Some(unavailable("stamp mismatch", reason)),
            Stamp::Match => match project {
                Some(Warmth::Failed(error)) => Some(unavailable("project layer cold", Some(error))),
                Some(Warmth::Cold) => Some(unavailable("project layer cold", None)),
                _ => None,
            },
        }
    };
    let before = stamp(&lake, revision);
    if let Some(result) = rejection(&before, None) {
        return Ok(result);
    }
    let outputs = lake.join("build/lib/lean");
    if let Some(result) = rejection(&before, Some(&Warmth::probe(&outputs))) {
        return Ok(result);
    }
    let Some(guard) = acquire(&lake)? else {
        return Ok(unavailable("cache is busy", None));
    };
    // A linked lane uses the main cache's stamped partition, not its live manifest.
    let verified = stamp(&lake, revision);
    let project = Warmth::probe(&outputs);
    if let Some(result) = rejection(&verified, Some(&project)) {
        return Ok(result);
    }
    if is_busy(&main)? {
        return Ok(unavailable("cache is busy", None));
    }
    Ok(Selection::selected(main, project, guard))
}

#[cfg(test)]
mod tests {
    use super::*;
    use report_pins::tests::fixture;
    use tempfile::tempdir;

    const STAMP: &str = ".stratalint-lean-cache-stamp.json";
    const BUSY: &str = "existing .lake donor is busy; refusing a non-quiescent copy";

    fn publish(lake: &Path, rev: &str) -> Result<()> {
        fs::create_dir_all(lake)?;
        let value = serde_json::json!({
            "schema":"stratalint-lean-cache-v2",
            "mathlib_revision":rev,
            "os":if cfg!(target_os = "macos") {"darwin"} else {"linux"},
            "arch":if cfg!(target_arch = "aarch64") {"arm64"} else {"x64"}
        });
        fs::write(lake.join(STAMP), serde_json::to_vec(&value)?)?;
        Ok(())
    }

    fn warm(lake: &Path) -> Result<()> {
        let dir = lake.join("build/lib/lean");
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("A.olean"), "")?;
        Ok(())
    }

    fn writer(lake: &Path, guards: &Path) -> Result<File> {
        let path = recovery::lake_guard_path(&lake.canonicalize()?, guards)?;
        Ok(OpenOptions::new()
            .create(true)
            .truncate(false)
            .read(true)
            .write(true)
            .open(path)?)
    }

    #[test]
    fn registered_order_skips_self_aliases_and_busy_donors_and_transfers_the_lock() -> Result<()> {
        let guards = tempdir()?;
        let target = fixture()?;
        let first = fixture()?;
        let next = fixture()?;
        let last = fixture()?;
        let target = target.path().canonicalize()?;
        let first = first.path().canonicalize()?;
        let next = next.path().canonicalize()?;
        let last = last.path().canonicalize()?;
        let pins = report_pins::read(&target)?;
        for root in [&target, &first, &next, &last] {
            publish(&root.join(".lake"), &pins.mathlib)?;
            warm(&root.join(".lake"))?;
        }
        fs::write(next.join("lean-toolchain"), "different toolchain")?;
        let alias = target.join("alias");
        symlink(&first, &alias)?;
        let mut probes = Vec::new();
        let mut selected = candidates(
            &target,
            &pins.mathlib,
            true,
            vec![target.clone(), alias, first.clone(), next.clone(), last],
            |lake| shared_in(lake, guards.path()),
            |root| {
                probes.push(root.to_owned());
                Ok(root == first)
            },
        )?;
        assert_eq!(probes, [first.clone(), next.clone()]);
        assert_eq!(selected.donor.as_ref(), Some(&next));
        assert_eq!(selected.project, Some(Warmth::Warm));
        assert_eq!(selected.notice, None);
        writer(&first.join(".lake"), guards.path())?.try_lock()?;
        let lake = next.join(".lake");
        let exclusive = writer(&lake, guards.path())?;
        assert!(shared_in(&lake, guards.path())?.is_some());
        let guard = selected.guard.take().unwrap();
        drop(selected);
        assert!(matches!(
            exclusive.try_lock(),
            Err(std::fs::TryLockError::WouldBlock)
        ));
        drop(guard);
        exclusive.try_lock()?;
        assert!(shared_in(&lake, guards.path())?.is_none());
        Ok(())
    }

    #[test]
    fn changed_pins_or_stamp_under_lock_are_busy_and_skip_lsof() -> Result<()> {
        let guards = tempdir()?;
        for change in ["pins", "stamp", "locked"] {
            let tmp = fixture()?;
            let root = tmp.path();
            let lake = root.join(".lake");
            let revision = report_pins::read(root)?.mathlib;
            publish(&lake, &revision)?;
            let exclusive = writer(&lake, guards.path())?;
            if change == "locked" {
                exclusive.try_lock()?;
            }
            let result = candidates(
                guards.path(),
                &revision,
                false,
                vec![root.to_owned()],
                |lake| {
                    let guard = shared_in(lake, guards.path())?;
                    match change {
                        "pins" => fs::remove_file(root.join("lean-toolchain"))?,
                        "stamp" => publish(lake, &"b".repeat(40))?,
                        _ => assert!(guard.is_none()),
                    }
                    Ok(guard)
                },
                |_| panic!("probe after rejected lock or stale snapshot"),
            )?;
            assert_eq!(result.notice.as_deref(), Some(BUSY));
            assert!(result.guard.is_none());
            if change != "locked" {
                exclusive.try_lock()?;
            }
        }
        Ok(())
    }

    #[test]
    fn optional_inventory_failure_is_a_notice_only_for_an_explicit_repository() -> Result<()> {
        let tmp = fixture()?;
        let pins = report_pins::read(tmp.path())?;
        let missing = tmp.path().join("missing");
        assert!(select(&missing, &pins, false, None).is_err());
        let result = select(tmp.path(), &pins, true, Some(&missing))?;
        assert!(result.donor.is_none());
        assert!(result
            .notice
            .unwrap()
            .starts_with("optional donor repository unavailable: "));
        Ok(())
    }

    #[test]
    fn rejection_priority_and_diagnostics_keep_inventory_order() -> Result<()> {
        let guards = tempdir()?;
        let invalid = tempdir()?;
        let symlinked = fixture()?;
        let valid = fixture()?;
        let first = invalid.path().canonicalize()?;
        let second = valid.path().canonicalize()?;
        let lake = second.join(".lake");
        let choose = |revision: &str| {
            candidates(
                guards.path(),
                revision,
                true,
                vec![first.clone(), symlinked.path().to_owned(), second.clone()],
                |_| panic!("lock before pin and stamp validation"),
                |_| panic!(),
            )
        };
        let revision = report_pins::read(&second)?.mathlib;
        assert_eq!(
            choose(&revision)?.notice.as_deref(),
            Some("no existing worktree contains .lake")
        );
        fs::create_dir(first.join(".lake"))?;
        symlink(first.join(".lake"), symlinked.path().join(".lake"))?;
        assert_eq!(
            choose(&revision)?.notice.as_deref(),
            Some("existing .lake donor is a symlink; shared Lean caches are forbidden")
        );
        fs::create_dir(&lake)?;
        let message = |reason: &str| {
            Some(format!(
            "existing .lake donor producer stamp is unusable ({}: pin files are absent; {}: {reason})",
            first.display(), second.display()
        ))
        };
        assert_eq!(
            choose(&revision)?.notice,
            message("cache producer stamp is absent")
        );
        fs::write(lake.join(STAMP), "{}")?;
        assert_eq!(
            choose(&revision)?.notice,
            message("cache producer stamp has an unknown or invalid schema")
        );
        let other = "b".repeat(40);
        publish(&lake, &other)?;
        assert_eq!(
            choose(&revision)?.notice,
            message("cache producer stamp mathlib partition or platform does not match")
        );
        assert_eq!(
            choose(&other)?.notice.as_deref(),
            Some("existing .lake donor mathlib partition does not match the requested base")
        );
        Ok(())
    }

    #[test]
    fn linked_main_requires_a_warm_stamped_cache_but_no_live_manifest() -> Result<()> {
        let tmp = fixture()?;
        let pins = report_pins::read(tmp.path())?;
        let base = tmp.path().canonicalize()?;
        let main = base.join("dev's tree");
        let lake = main.join(".lake");
        let mut location = Location {
            linked: false,
            main: main.clone(),
        };
        assert_eq!(
            select_main(&location, &pins).unwrap_err().to_string(),
            "main-checkout donor selection requires a linked worktree"
        );
        location.linked = true;
        let notice = |state: &str| {
            Some(format!(
            "main checkout {state}; sync dev and warm the dev cache: make -C '{}/dev'\"'\"'s tree' warm-donor FULL_BUILD=1",
            base.display()
        ))
        };
        let before_lock = || main_donor(&location, &pins.mathlib, |_| panic!(), |_| panic!());
        assert_eq!(before_lock()?.notice, notice("stamp absent"));
        fs::create_dir_all(&lake)?;
        assert_eq!(
            before_lock()?.notice,
            notice("stamp absent (cache producer stamp is absent)")
        );
        fs::write(lake.join(STAMP), "{}")?;
        assert_eq!(
            before_lock()?.notice,
            notice("stamp absent (cache producer stamp has an unknown or invalid schema)")
        );
        publish(&lake, &"b".repeat(40))?;
        assert_eq!(before_lock()?.notice, notice("stamp mismatch (cache producer stamp mathlib partition or platform does not match)"));
        publish(&lake, &pins.mathlib)?;
        assert_eq!(before_lock()?.notice, notice("project layer cold"));
        warm(&lake)?;
        let locked = main_donor(&location, &pins.mathlib, |_| Ok(None), |_| panic!())?;
        assert_eq!(locked.notice, notice("cache is busy"));
        let guards = base.join("locks");
        let result = main_donor(
            &location,
            &pins.mathlib,
            |lake| shared_in(lake, &guards),
            |_| Ok(false),
        )?;
        assert_eq!(result.donor, Some(main));
        assert_eq!(result.project, Some(Warmth::Warm));
        let exclusive = writer(&lake, &guards)?;
        assert!(matches!(
            exclusive.try_lock(),
            Err(std::fs::TryLockError::WouldBlock)
        ));
        drop(result);
        exclusive.try_lock()?;
        Ok(())
    }

    #[test]
    fn linked_recheck_prioritizes_stamp_then_warmth_then_writers_and_releases_guard() -> Result<()>
    {
        let tmp = tempdir()?;
        let location = Location {
            linked: true,
            main: tmp.path().canonicalize()?,
        };
        let lake = location.main.join(".lake");
        let revision = "a".repeat(40);
        let guards = tmp.path().join("guards");
        for state in [
            "stamp absent",
            "stamp mismatch",
            "project layer cold",
            "cache is busy",
        ] {
            publish(&lake, &revision)?;
            warm(&lake)?;
            let result = main_donor(
                &location,
                &revision,
                |lake| {
                    let guard = shared_in(lake, &guards)?;
                    if state == "stamp absent" {
                        fs::remove_file(lake.join(STAMP))?;
                    } else if state == "stamp mismatch" {
                        publish(lake, &"b".repeat(40))?;
                    }
                    if state != "cache is busy" {
                        fs::remove_file(lake.join("build/lib/lean/A.olean"))?;
                    }
                    Ok(guard)
                },
                |path| {
                    assert_eq!(state, "cache is busy");
                    assert_eq!(path, location.main);
                    Ok(true)
                },
            )?;
            assert!(result
                .notice
                .unwrap()
                .starts_with(&format!("main checkout {state}")));
            assert!(result.donor.is_none() && result.guard.is_none() && result.project.is_none());
            writer(&lake, &guards)?.try_lock()?;
        }
        Ok(())
    }

    #[test]
    fn busy_probe_uses_only_successful_lean_or_lake_cwd_records() -> Result<()> {
        let tmp = tempdir()?;
        let base = tmp.path().canonicalize()?;
        let root = base.join("project");
        let alias = base.join("alias");
        fs::create_dir_all(root.join("sub"))?;
        symlink(&root, &alias)?;
        let probe = |stdout: String, code| {
            busy_with(&root, |dir, program, args, budget| {
                assert_eq!(dir, env::temp_dir());
                assert_eq!(program, "lsof");
                assert_eq!(args, ["-Fpcn", "-a", "-d", "cwd"]);
                assert_eq!(budget, Duration::from_secs(300));
                Ok(std::process::Output {
                    status: ExitStatus::from_raw(code << 8),
                    stdout: stdout.into_bytes(),
                    stderr: vec![],
                })
            })
        };
        assert!(probe(format!("p1\ncLaKe\nn{}\n", root.display()), 0)?);
        assert!(probe(
            format!("p1\ncmyleanworker\nn{}/sub\n", alias.display()),
            0
        )?);
        assert!(!probe(
            format!(
                "cLean\nn{}-other\np2\ncgit\nn{}\n",
                root.display(),
                root.display()
            ),
            0
        )?);
        assert!(!probe(format!("cLean\nn{}\n", root.display()), 1)?);
        for errno in [libc::ENOENT, libc::EACCES, libc::ENOEXEC] {
            let error = busy_with(&root, |_, _, _, _| {
                Err(io::Error::from_raw_os_error(errno).into())
            })
            .unwrap_err();
            assert!(error.to_string().contains("trying to start process 'lsof'"));
        }
        for kind in [
            io::ErrorKind::TimedOut,
            io::ErrorKind::PermissionDenied,
            io::ErrorKind::NotFound,
            io::ErrorKind::Other,
        ] {
            assert!(!busy_with(&root, |_, _, _, _| Err(
                io::Error::from(kind).into()
            ))?);
        }
        Ok(())
    }

    #[test]
    fn interrupted_lsof_stops_both_selections_and_releases_the_guard() -> Result<()> {
        let guards = tempdir()?;
        let tmp = fixture()?;
        let root = tmp.path().canonicalize()?;
        let lake = root.join(".lake");
        let revision = report_pins::read(&root)?.mathlib;
        publish(&lake, &revision)?;
        warm(&lake)?;
        let acquire = |lake: &Path| shared_in(lake, guards.path());
        let interrupt = |path: &Path| {
            busy_with(path, |_, _, _, _| {
                Err(io::Error::new(io::ErrorKind::Interrupted, "cancelled").into())
            })
        };
        let selection = candidates(
            guards.path(),
            &revision,
            true,
            vec![root.clone()],
            acquire,
            interrupt,
        );
        let error = selection.unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::Interrupted
        );
        writer(&lake, guards.path())?.try_lock()?;

        let location = Location {
            linked: true,
            main: root,
        };
        let error = main_donor(&location, &revision, acquire, interrupt).unwrap_err();
        assert_eq!(error.to_string(), "cancelled");
        writer(&lake, guards.path())?.try_lock()?;
        Ok(())
    }

    #[test]
    fn project_probe_is_recorded_even_when_warmth_is_optional() -> Result<()> {
        let guards = tempdir()?;
        let tmp = fixture()?;
        let root = tmp.path().canonicalize()?;
        let lake = root.join(".lake");
        let revision = report_pins::read(&root)?.mathlib;
        publish(&lake, &revision)?;
        let choose = |required| {
            candidates(
                guards.path(),
                &revision,
                required,
                vec![root.clone()],
                |lake| shared_in(lake, guards.path()),
                |_| Ok(false),
            )
        };
        assert_eq!(choose(false)?.project, Some(Warmth::Cold));
        assert_eq!(
            choose(true)?.notice.as_deref(),
            Some("existing .lake donor has no project olean")
        );
        fs::create_dir_all(lake.join("build/lib"))?;
        fs::write(lake.join("build/lib/lean"), "")?;
        let Some(Warmth::Failed(reason)) = choose(false)?.project else {
            panic!("missing probe failure");
        };
        assert_eq!(
            choose(true)?.notice,
            Some(format!(
                "existing .lake donor project warmth could not be enumerated ({}: {reason})",
                root.display()
            ))
        );
        writer(&lake, guards.path())?.try_lock()?;
        Ok(())
    }
}
