//! Actions checks dependency completeness without launching a Report shard.
use super::Stamp;
use crate::lake::policy::FetchFailure;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(PartialEq))]
enum Plan {
    Present,
    InPlace,
    Fresh,
    Replace,
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
    (plan == Plan::Present) <==> (exists && *stamp == Stamp::Match),
    (plan == Plan::InPlace) <==> (exists && (*stamp == Stamp::Missing || stamp is Corrupt)),
    (plan == Plan::Fresh) <==> !exists,
    (plan == Plan::Replace) <==> (exists && *stamp == Stamp::Mismatch),
))]
fn plan(exists: bool, stamp: &Stamp) -> Plan {
    if !exists {
        return Plan::Fresh;
    }
    match stamp {
        Stamp::Match => Plan::Present,
        Stamp::Missing | Stamp::Corrupt(_) => Plan::InPlace,
        Stamp::Mismatch => Plan::Replace,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (private && unchanged && !interrupted &&
        (failure == FetchFailure::Command || (existing && failure == FetchFailure::Publication)))
))]
fn degraded(
    failure: FetchFailure,
    existing: bool,
    private: bool,
    unchanged: bool,
    interrupted: bool,
) -> bool {
    private
        && unchanged
        && !interrupted
        && match failure {
            FetchFailure::Command => true,
            FetchFailure::Publication => existing,
            FetchFailure::Directory => false,
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (absolute && file && mode & 0o111u32 != 0)
))]
fn executable(absolute: bool, file: bool, mode: u32) -> bool {
    absolute && file && mode & 0o111 != 0
}

enum ArchiveCheck {
    Skip,
    Age,
    Cold,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == ArchiveCheck::Age) <==> (*project == super::Warmth::Warm),
    (route == ArchiveCheck::Cold) <==> (*project == super::Warmth::Cold && success &&
        *action != Plan::InPlace && (*action != Plan::Present || clear)),
))]
fn archive_check(
    project: &super::Warmth,
    action: &Plan,
    success: bool,
    clear: bool,
) -> ArchiveCheck {
    match project {
        super::Warmth::Warm => ArchiveCheck::Age,
        super::Warmth::Cold
            if success
                && !matches!(action, Plan::InPlace)
                && (!matches!(action, Plan::Present) || clear) =>
        {
            ArchiveCheck::Cold
        }
        _ => ArchiveCheck::Skip,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(remove => ensures
    remove <==> (created && same_directory && stamp_absent)
))]
fn cleanup(created: bool, same_directory: bool, stamp_absent: bool) -> bool {
    created && same_directory && stamp_absent
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    signal.is_some() ==> code == signal.unwrap(),
    signal.is_none() ==> code == result,
))]
fn exit_code(result: u8, signal: Option<u8>) -> u8 {
    match signal {
        Some(code) => code,
        None => result,
    }
}

// A matching trace may suppress extraction even when the product is absent.
// An empty source tree keeps the Lake status only when no source disappeared.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (lost == 0 && (remaining.is_none() || remaining == Some(0usize))),
))]
fn fetch_complete(lost: usize, remaining: Option<usize>) -> bool {
    lost == 0 && remaining.unwrap_or(0) == 0
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::ensure;
#[cfg(not(verus_keep_ghost))]
pub(super) use native::Partition;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::*;
    use super::{
        archive_check, cleanup, degraded, executable, exit_code, plan, ArchiveCheck, Plan,
    };
    use admission::{Admission, Failure};
    use archive::Attempt;
    use observation::Journal;
    use receipt::Receipt;
    use std::collections::BTreeSet;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    use std::time::SystemTime;

    // Keep the original inode open until the producer and cleanup settle.
    // The checkout guard serializes cooperative writers. No path check is
    // an atomic compare-and-swap against unrelated native filesystem writers.
    pub(in crate::lake::cache) struct Partition {
        directory: File,
        stamp: StampFile,
        created: bool,
    }

    impl Partition {
        fn open(lake: &Path, created: bool) -> Result<Self> {
            let directory = OpenOptions::new()
                .read(true)
                .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
                .open(lake)?;
            let stamp = StampFile::read(lake)?;
            let initial = Self {
                directory,
                stamp,
                created,
            };
            if !initial.same_directory(lake) {
                return Err("Lake partition changed while opening".into());
            }
            Ok(initial)
        }

        fn same_directory(&self, lake: &Path) -> bool {
            let Ok(original) = self.directory.metadata() else {
                return false;
            };
            lake.symlink_metadata().is_ok_and(|now| {
                now.is_dir() && (original.dev(), original.ino()) == (now.dev(), now.ino())
            })
        }

        pub(in crate::lake::cache) fn check(&self, lake: &Path) -> Result<()> {
            if !self.same_directory(lake) || StampFile::read(lake)? != self.stamp {
                return Err("Lake partition or cache producer stamp changed".into());
            }
            Ok(())
        }

        pub(in crate::lake::cache) fn after_fetch(&self, lake: &Path) -> Result<()> {
            self.check(lake)?;
            // The empty directory reserved for cleanup is not producer output.
            if self.created && fs::read_dir(lake)?.next().transpose()?.is_none() {
                return Err("cache provisioning completed without creating .lake".into());
            }
            Ok(())
        }

        pub(in crate::lake::cache) fn repair_file(&self) -> bool {
            matches!(
                self.stamp,
                StampFile::Regular(..) | StampFile::Unreadable(..)
            )
        }

        fn remove(self, lake: &Path) -> Result<()> {
            let holding = tempfile::Builder::new()
                .prefix(".replaced-lake-")
                .tempdir_in(lake.parent().unwrap())?;
            self.check(lake)?;
            let moved = holding.path().join("previous");
            fs::rename(lake, &moved)?;
            // Never let TempDir silently delete a different directory.
            let holding = holding.keep();
            if let Err(e) = self.check(&moved) {
                return Err(format!("{e}; retained {}", moved.display()).into());
            }
            fs::remove_dir_all(&moved)?;
            fs::remove_dir(holding)?;
            Ok(())
        }
    }

    // Only the three inspector manifests and Lake files come from the package.
    // Root and Reg inputs always come from the actual checkout.
    struct Private {
        pins: pins::Snapshot,
        owner: Vec<u8>,
        interfaces: Vec<(&'static str, PathBuf)>,
    }

    fn private_pins(root: &Path) -> Result<Private> {
        let exe = env::current_exe()?;
        let package = exe.parent().ok_or("missing runtime directory")?;
        let stage = tempfile::Builder::new()
            .prefix(".lean-build-")
            .tempdir_in(root)?;
        for name in crate::lake_inputs::manifest(true)
            .lines()
            .filter(|name| *name != "LICENSE")
        {
            let path = Path::new(name);
            let relative = path.strip_prefix("tools")?;
            directories(package, path.parent().unwrap(), false)?;
            require_file(&package.join(path))?;
            directories(stage.path(), relative.parent().unwrap(), true)?;
            fs::copy(package.join(path), stage.path().join(relative))?;
        }
        let config = reg_config(root)?;
        let interfaces = interface_tools(&config)?;
        let pin = "reg-workspace.toml";
        let tool = "http:trureturing-reg-workspace";
        install_tool(&config, pin, tool)?;
        let owner = which(&config, pin, tool, "trureturing-reg-workspace")?;
        let mut prepare = reg_command(&owner, root, stage.path(), &config, &interfaces);
        let owner = reg::output(root, "trureturing-reg-workspace", &mut prepare, true)?;
        let pins = crate::lake::read_private(root, stage.path(), &interfaces)?;
        Ok(Private {
            pins,
            owner,
            interfaces,
        })
    }

    fn resolve(root: &Path) -> std::result::Result<PathBuf, String> {
        let mut attempts = Vec::new();
        let usable = |path: &Path| {
            path.metadata()
                .is_ok_and(|m| executable(path.is_absolute(), m.is_file(), m.mode()))
        };
        match env::var_os("LAKE_BIN").filter(|s| !s.to_string_lossy().trim().is_empty()) {
            None => attempts.push("LAKE_BIN is unset".into()),
            Some(p) if usable(Path::new(&p)) => return Ok(p.into()),
            Some(p) => attempts.push(format!(
                "LAKE_BIN={} (not an absolute executable file)",
                p.to_string_lossy()
            )),
        }
        if let Some(path) = env::var_os("PATH").filter(|v| !v.is_empty()) {
            for dir in env::split_paths(&path).filter(|d| !d.as_os_str().is_empty()) {
                let p = root.join(dir).join("lake");
                if usable(&p) {
                    return Ok(p);
                }
                attempts.push(p.display().to_string());
            }
        } else {
            attempts.push("PATH is unset or empty".into());
        }
        if let Some(home) = env::var_os("HOME").filter(|s| !s.to_string_lossy().trim().is_empty()) {
            let p = root.join(home).join(".elan/bin/lake");
            if usable(&p) {
                return Ok(p);
            }
            attempts.push(p.display().to_string());
        } else {
            attempts.push("HOME is unset; cannot try $HOME/.elan/bin/lake".into());
        }
        Err(format!(
            "lake executable could not be resolved; tried {}",
            attempts.join("; ")
        ))
    }

    // The issued archive fetcher explicitly skips Release seeds in Actions.
    // Keep the same receipt without invoking the shared archive installer.
    fn archive(root: &Path, project: &Warmth, action: &Plan, success: bool) -> Attempt {
        let build = if matches!((action, project), (Plan::Present, Warmth::Cold)) {
            match inspect(&root.join(".lake/build")) {
                Ok(entry) => entry.is_none(),
                Err(e) => return Attempt::skipped(format!("content root inspection failed: {e}")),
            }
        } else {
            false
        };
        let check = match archive_check(project, action, success, build) {
            ArchiveCheck::Cold => true,
            ArchiveCheck::Age => match archive::expired(root, SystemTime::now()) {
                Err(e) => return Attempt::skipped(format!("cache age unavailable: {e}")),
                Ok(expired) => expired,
            },
            ArchiveCheck::Skip => false,
        };
        if check {
            return archive::disabled();
        }
        if *action == Plan::InPlace || !success {
            return Attempt::NotAttempted;
        }
        Attempt::skipped(match project {
            Warmth::Cold => "content root already exists",
            Warmth::Warm => "project olean state is warm",
            Warmth::Failed(_) => "project olean state is probe_failed",
        })
    }

    enum Outcome {
        Failed(Vec<u8>),
        Refused(Vec<u8>, String),
        Ready(Vec<u8>),
    }

    fn prepare(
        admission: &Admission,
        program: &Path,
        journal: Option<&Journal>,
        sources: &mut BTreeSet<PathBuf>,
    ) -> Result<Outcome> {
        let mut inventory = |lake: &Path| {
            scan(lake, |path| {
                sources.insert(path);
            })
            .unwrap_or_default()
        };
        let root = admission.root();
        let lake = admission.owned_lake()?;
        let mut receipt = Receipt::new("failed", root, Some(&admission.pins.identity));
        let mut reason = None;
        let result = (|| -> Result<_> {
            let exists = match inspect(lake)? {
                None => false,
                Some(kind) if kind.is_dir() => true,
                Some(_) => {
                    receipt.stamp_miss = Some("corrupt");
                    return Err(".lake exists but is not a directory".into());
                }
            };
            let revision = &admission.pins.mathlib;
            let mut original = exists.then(|| Partition::open(lake, false)).transpose()?;
            let current = original
                .as_ref()
                .map_or(Stamp::Missing, |p| p.stamp.classify(revision));
            let action = plan(exists, &current);
            receipt.stamp_miss = match &current {
                Stamp::Match => None,
                Stamp::Corrupt(_) => Some("corrupt"),
                Stamp::Mismatch => Some("mismatch"),
                Stamp::Missing => exists.then_some("missing"),
            };
            let mut project = Warmth::probe(&lake.join("build/lib/lean"));
            let inventory = if action == Plan::Present {
                receipt.status = "present";
                inventory(lake)
            } else {
                let cause = match &current {
                    Stamp::Missing if exists => Some("cache producer stamp is absent"),
                    Stamp::Corrupt(why) => Some(why.as_str()),
                    Stamp::Mismatch => {
                        Some("cache producer stamp mathlib partition or platform does not match")
                    }
                    _ => None,
                };
                let explain = |message: &str| match cause {
                    Some(prefix) => format!("{prefix}; {message}"),
                    None => message.to_owned(),
                };
                if let Some(partition) = &original {
                    if let Err(e) = admission.before_provision() {
                        receipt.stamp_miss = None;
                        return Err(e);
                    }
                    partition.check(lake)?;
                }
                if process::signal_exit().is_some() {
                    return Err("Lake preparation interrupted".into());
                }
                if action == Plan::Replace {
                    original.take().expect("stale directory").remove(lake)?;
                    project = Warmth::Cold;
                }
                let existing = action == Plan::InPlace;
                let partition = if let Some(directory) = original {
                    receipt.method = "cache-get";
                    directory
                } else {
                    fs::create_dir(lake)?;
                    let created = Partition::open(lake, true)?;
                    if created.stamp != StampFile::Absent {
                        return Err("new Lake partition already contains a stamp".into());
                    }
                    created
                };
                let produced =
                    fetch::produce(lake, Some(&partition), revision, &mut inventory, || {
                        let mut cmd = command(program);
                        admission.protect(&mut cmd);
                        if let Some(journal) = journal {
                            journal.child(&mut cmd, root);
                            cmd.env("FULL_BUILD", "1");
                        }
                        cmd.current_dir(root)
                            .args(["exe", "cache", "get"])
                            .env_remove("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY");
                        Ok(process::run_for(
                            &mut cmd,
                            process::Check::Producer,
                            dependencies::fetch_budget(),
                        )?)
                    });
                match produced {
                    Ok(items) => {
                        receipt.status = "fetched";
                        receipt.method = "cache-get";
                        reason = Some(explain(if existing {
                            "ran the current-pin producer in place; the pin-identity stamp was published after the producer completed"
                        } else {
                            "used lake exe cache get"
                        }));
                        items
                    }
                    Err((stage, message)) => {
                        if lake.is_symlink() {
                            return Ok(Err(Failure::Symlink(admission.pins.identity.clone())));
                        }
                        let same = partition.same_directory(lake);
                        let unchanged = same && partition.check(lake).is_ok();
                        let failure = if existing {
                            message
                        } else {
                            format!("cache fallback failed ({message})")
                        };
                        let message = explain(&failure);
                        // Failure eligibility and cleanup are independent. Even
                        // cancellation must clear this invocation's partial tree.
                        if cleanup(
                            partition.created,
                            same,
                            unchanged && partition.stamp == StampFile::Absent,
                        ) {
                            partition
                                .remove(lake)
                                .map_err(|e| format!("{message}; cleanup failed: {e}"))?;
                        }
                        if !degraded(
                            stage,
                            existing,
                            same,
                            unchanged,
                            process::signal_exit().is_some(),
                        ) {
                            return Err(message.into());
                        }
                        receipt.status = "degraded";
                        receipt.method = "cache-get";
                        reason = Some(message);
                        inventory(lake)
                    }
                }
            };
            let archive = archive(root, &project, &action, receipt.status != "degraded");
            admission.retire_project(&mut project)?;
            let state = State {
                mathlib: Warmth::probe(&lake.join("packages/mathlib/.lake/build/lib/lean")),
                project,
            };
            Ok(Ok((inventory, archive, state)))
        })();
        match result {
            Ok(Ok(((count, samples), attempt, state))) => {
                receipt.reason = reason.as_deref();
                receipt.mathlib_missing_olean_files = count;
                receipt.mathlib_missing_olean_samples = &samples;
                receipt.state = Some(&state);
                attempt.record(&mut receipt);
                if journal.is_none() {
                    match state.consent(root, || {
                        env::var_os("STRATALINT_ACCEPT_COLD_BUILD").as_deref()
                            == Some(OsStr::new("1"))
                    }) {
                        Ok(consent) => receipt.cold_build_consent = consent,
                        Err(e) => return Ok(Outcome::Refused(receipt.render()?, e.to_string())),
                    }
                }
                Ok(Outcome::Ready(receipt.render()?))
            }
            Ok(Err(failure)) => Ok(Outcome::Failed(failure.render(root)?)),
            Err(error) => {
                receipt.status = "failed";
                let reason = error.to_string();
                receipt.reason = Some(&reason);
                Ok(Outcome::Failed(receipt.render()?))
            }
        }
    }

    fn scoped(admission: &Admission) -> Result<Outcome> {
        let mut state = State::inspect(admission.owned_lake()?);
        admission.retire(&mut state)?;
        let mut receipt = Receipt::new("ready", admission.root(), Some(&admission.pins.identity));
        receipt.method = "lake-local";
        let archive = Attempt::skipped("scoped build");
        archive.record(&mut receipt);
        receipt.state = Some(&state);
        let bytes = receipt.render()?;
        // A failed probe is unsafe even for a scoped command. Only a full
        // writer needs consent when the project itself is cold.
        if matches!(state.route(), CacheProbe::Refuse) {
            let reason = state.consent(admission.root(), || false).unwrap_err();
            return Ok(Outcome::Refused(bytes, reason.to_string()));
        }
        Ok(Outcome::Ready(bytes))
    }

    fn fetch(mut ready: Prepared, tmp: &Path) -> Result<u8> {
        if let Some(code) = process::signal_exit() {
            return Ok(code);
        }
        let guard = &mut ready.guard;
        // The owner's private prepare response selects exactly the revisions
        // that check would read from a mutable shared tools installation.
        guard.workspace = Some(reg::parse(&ready.owner)?);
        guard.reader = Some(git::Reader::new(guard.root(), tmp, ready.interfaces)?);
        let full = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"));
        let outcome = if full {
            prepare(guard, Path::new("lake"), None, &mut ready.sources)?
        } else {
            scoped(guard)?
        };
        let bytes = match outcome {
            Outcome::Failed(line) => {
                command::emit(io::stderr(), &line)?;
                return Ok(2);
            }
            Outcome::Refused(line, why) => {
                command::emit(io::stdout(), &line)?;
                command::emit(io::stderr(), why.as_bytes())?;
                return Ok(2);
            }
            Outcome::Ready(line) => line,
        };
        let inputs = guard.materialize();
        command::emit(io::stdout(), &bytes)?;
        if let Err(error) = inputs {
            command::diagnostic(format_args!("{error}"));
            return Ok(2);
        }
        let mut cmd = command("lake");
        cmd.current_dir(guard.root()).args(["exe", "cache", "get"]);
        guard.protect(&mut cmd);
        if !full {
            cmd.env_remove("LAKE_ARTIFACT_CACHE")
                .env("LAKE_NO_CACHE", "true")
                .env("MATHLIB_NO_CACHE_ON_UPDATE", "1")
                .env("CURL", "false");
        }
        match command::fetch(&mut cmd, dependencies::fetch_budget()) {
            Ok(0) => {
                let (remaining, samples) = scan(guard.owned_lake()?, |path| {
                    ready.sources.remove(&path);
                })
                .map_err(|e| {
                    format!("Mathlib inventory unavailable after lake exe cache get: {e}")
                })?;
                if super::fetch_complete(ready.sources.len(), remaining) {
                    return Ok(0);
                }
                if let Some(lost) = ready.sources.first() {
                    return Err(format!(
                        "Mathlib inventory unavailable after lake exe cache get: lost {lost:?}"
                    )
                    .into());
                }
                Err(format!(
                    "lake exe cache get left {} missing Mathlib products: {samples:?}",
                    remaining.unwrap_or(0)
                )
                .into())
            }
            Ok(code) => Ok(code),
            Err(e) if e.kind() == io::ErrorKind::Interrupted => Ok(2),
            Err(e) => {
                command::diagnostic(format_args!("{e}"));
                Ok(2)
            }
        }
    }

    struct Prepared {
        guard: Admission,
        sources: BTreeSet<PathBuf>,
        line: Vec<u8>,
        owner: Vec<u8>,
        interfaces: Vec<(&'static str, PathBuf)>,
    }

    fn first(root: &Path, journal: &mut Journal) -> Result<Option<Prepared>> {
        let Private {
            pins,
            owner,
            interfaces,
        } = match private_pins(root) {
            Ok(inputs) => inputs,
            Err(error) => {
                let line = Failure::Pin(error.to_string()).render(root)?;
                journal.receipt(&line, false);
                command::emit(io::stderr(), &line)?;
                return Ok(None);
            }
        };
        let program = match resolve(root) {
            Ok(path) => path,
            Err(reason) => {
                let mut line = Receipt::new("failed", root, Some(&pins.identity));
                line.reason = Some(&reason);
                let line = line.render()?;
                journal.receipt(&line, false);
                command::emit(io::stderr(), &line)?;
                return Ok(None);
            }
        };
        let guard = match admission::actions(root, pins) {
            Ok(guard) => guard,
            Err(failure) => {
                let line = failure.render(root)?;
                journal.receipt(&line, false);
                command::emit(io::stderr(), &line)?;
                return Ok(None);
            }
        };
        let mut sources = BTreeSet::new();
        match prepare(&guard, &program, Some(journal), &mut sources)? {
            Outcome::Ready(line) => {
                journal.receipt(&line, true);
                command::emit(io::stdout(), &line)?;
                Ok(Some(Prepared {
                    guard,
                    sources,
                    line,
                    owner,
                    interfaces,
                }))
            }
            Outcome::Failed(line) => {
                drop(guard);
                journal.receipt(&line, false);
                command::emit(io::stderr(), &line)?;
                Ok(None)
            }
            Outcome::Refused(..) => unreachable!("only the full writer asks for consent"),
        }
    }

    fn run(root: &Path) -> Result<u8> {
        let mut log = fallback::Log::open(root)?;
        let mut journal = Journal::start(root);
        let first = first(root, &mut journal);
        let signal = process::signal_exit();
        let code = exit_code(if matches!(first, Ok(Some(_))) { 0 } else { 2 }, signal);
        // The maintenance event and runner log belong to preparation alone.
        journal.finish(code, signal.is_some());
        let mut first = first?;
        let line = first
            .as_mut()
            .map_or_else(Vec::new, |ready| std::mem::take(&mut ready.line));
        fallback::finish(&mut log, code, &line, |tmp| {
            let ready = first.ok_or("missing prepared checkout")?;
            fetch(ready, tmp)
        })
    }

    pub(crate) fn ensure(host: &Path) -> u8 {
        let result = (|| -> Result<u8> {
            if env::var_os("GITHUB_ACTIONS").as_deref() != Some(OsStr::new("true")) {
                return Err("ensure-cache is an Actions command".into());
            }
            let root = host.canonicalize()?;
            let scope = crate::interrupt::start(crate::interrupt::record)?;
            let result = run(&root);
            let signal = scope.finish();
            let code = exit_code(result.as_ref().copied().unwrap_or(2), signal);
            if signal.is_some() {
                command::diagnostic(format_args!("LEAN_CACHE_INTERRUPTED exit={code}"));
                return Ok(code);
            }
            result.map(|_| code)
        })();
        result.unwrap_or_else(|e| {
            command::diagnostic(format_args!("LEAN_PRODUCER_FAILED {e}"));
            2
        })
    }
}
