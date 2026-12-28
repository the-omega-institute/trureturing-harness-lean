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
use super::cache::{stamp, Stamp, Warmth};
#[cfg(not(verus_keep_ghost))]
use super::pins::Snapshot;
#[cfg(not(verus_keep_ghost))]
use super::worktrees::Location;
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

    fn selected(root: PathBuf, guard: Guard) -> Self {
        Self {
            donor: Some(root),
            notice: None,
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
    let path = lake_guard_path(&physical(lake), directory)?;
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
    busy_with(root, dependencies::run)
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
                    return Err(launch_message(&probe, e).into());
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
    let roots = match worktrees::roots(donor_repository.unwrap_or(root)) {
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
        match pins::read(&root) {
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
        if !pins::read(&root).is_ok_and(|pins| pins.mathlib == revision)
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
        return Ok(Selection::selected(root, guard));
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
    Ok(Selection::selected(main, guard))
}
