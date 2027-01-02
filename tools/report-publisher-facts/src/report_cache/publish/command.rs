#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) enum Parent {
    Handoff,
    Continue(Option<String>),
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (run > 0 && attempt > 0 && same),
))]
fn assigned_parent(run: u64, attempt: u64, same: bool) -> bool {
    run > 0 && attempt > 0 && same
}

// Only the second observation supplies the terminal status to verify.
// Returning None is a handoff. No checkout, inventory or publication
// callback may substitute for either observation.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        first.requires(()), checkout.requires(()), second.requires(()), inventory.requires(()),
        forall|s:String| #[trigger] verify.requires((s,)),
        forall|c:C,i:I| #[trigger] publish.requires((c,i)),
    ensures
        result == Ok::<Option<bool>,E>(None) ==>
            first.ensures((),Ok(Parent::Handoff)) ||
            ((exists|s:Option<String>| #[trigger] first.ensures((),Ok(Parent::Continue(s)))) &&
             (exists|c:C| #[trigger] checkout.ensures((),Ok(c))) &&
             second.ensures((),Ok(Parent::Handoff))),
        result is Ok && (result->Ok_0) is Some ==> {
            &&& exists|s:Option<String>| #[trigger] first.ensures((),Ok(Parent::Continue(s)))
            &&& second.ensures((),Ok(Parent::Continue(None))) ||
                exists|s:String| #[trigger] second.ensures((),Ok(Parent::Continue(Some(s)))) &&
                    verify.ensures((s,),Ok(()))
            &&& exists|c:C,i:I| #[trigger] checkout.ensures((),Ok(c)) &&
                    #[trigger] inventory.ensures((),Ok(i)) &&
                    publish.ensures((c,i),Ok((result->Ok_0).unwrap()))
        },
        result is Err ==> {
            let e = result->Err_0;
            ||| first.ensures((),Err(e))
            ||| checkout.ensures((),Err(e))
            ||| second.ensures((),Err(e))
            ||| inventory.ensures((),Err(e))
            ||| exists|s:String| #[trigger] verify.ensures((s,),Err(e))
            ||| exists|c:C,i:I| #[trigger] publish.ensures((c,i),Err(e))
        },
))]
pub(super) fn drive<C, I, E>(
    first: impl FnOnce() -> Result<Parent, E>,
    checkout: impl FnOnce() -> Result<C, E>,
    second: impl FnOnce() -> Result<Parent, E>,
    inventory: impl FnOnce() -> Result<I, E>,
    verify: impl FnOnce(String) -> Result<(), E>,
    publish: impl FnOnce(C, I) -> Result<bool, E>,
) -> Result<Option<bool>, E> {
    let Parent::Continue(_initial) = first()? else {
        return Ok(None);
    };
    #[cfg(verus_keep_ghost)]
    proof! { assert(first.ensures((),Ok(Parent::Continue(_initial)))); }
    let inputs = checkout()?;
    let Parent::Continue(recheck) = second()? else {
        return Ok(None);
    };
    let observed = inventory()?;
    if let Some(status) = recheck {
        verify(status)?;
    }
    Ok(Some(publish(inputs, observed)?))
}

#[cfg_attr(test, derive(Clone, Copy, Debug, PartialEq, Eq))]
pub(super) enum Phase {
    Handoff,
    Complete,
    Incomplete,
    Failed,
}

#[cfg(not(verus_keep_ghost))]
impl Phase {
    fn label(self) -> &'static str {
        match self {
            Phase::Handoff => "handoff to final publication",
            Phase::Complete => "complete",
            Phase::Incomplete => "incomplete wave",
            Phase::Failed => "failed",
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        forall|s:Phase| #[trigger] finish.requires((s,)),
        incomplete.requires(()),
    ensures
        result is Ok ==> (
            (outcome == Ok::<Option<bool>,E>(None) && finish.ensures((Phase::Handoff,),result)) ||
            (outcome == Ok::<Option<bool>,E>(Some(true)) && finish.ensures((Phase::Complete,),result))
        ),
        outcome == Ok::<Option<bool>,E>(Some(false)) ==> result is Err &&
            (finish.ensures((Phase::Incomplete,),result) ||
             (finish.ensures((Phase::Incomplete,),Ok(())) && incomplete.ensures((),result->Err_0))),
        outcome is Err ==> result is Err && (finish.ensures((Phase::Failed,),result) ||
            (finish.ensures((Phase::Failed,),Ok(())) && outcome->Err_0 == result->Err_0)),
))]
pub(super) fn conclude<E>(
    outcome: Result<Option<bool>, E>,
    finish: impl FnOnce(Phase) -> Result<(), E>,
    incomplete: impl FnOnce() -> E,
) -> Result<(), E> {
    match outcome {
        Ok(None) => return finish(Phase::Handoff),
        Ok(Some(true)) => return finish(Phase::Complete),
        Ok(Some(false)) => {
            finish(Phase::Incomplete)?;
            Err(incomplete())
        }
        Err(e) => {
            finish(Phase::Failed)?;
            Err(e)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
use super::lane;
#[cfg(not(verus_keep_ghost))]
use crate::{
    checkout, checkout_request, layout_check, operation_budget, poll,
    publish_operand::{self, Protocol},
    report_cache::{
        base::Reader,
        catalog_checkout, final_group, publish_inventory,
        publish_progress::{line, Progress},
        release::CompilerTransport,
        request,
        reuse::{self, Names, Result as IoResult},
        reuse_restore::Sources,
        worker_parent,
    },
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{json, value::RawValue, Value};
#[cfg(not(verus_keep_ghost))]
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
pub(in crate::report_cache) enum Inspector {
    Worker(PathBuf),
    Script(PathBuf, PathBuf),
}

#[cfg(not(verus_keep_ghost))]
impl Inspector {
    pub(in crate::report_cache) fn stage(root: &Path) -> IoResult<(PathBuf, PathBuf)> {
        let worker = PathBuf::from(env::var("TRURETURING_REPORT_WORKER_RUNTIME")?);
        let runtime = worker.canonicalize()?;
        let stage = env::split_paths(&env::var_os("PATH").ok_or("missing Report path")?)
            .next()
            .ok_or("missing Report stage")?;
        let reader = runtime
            .with_file_name("managed")
            .join("StrataLint.Lean.dll");
        if stage.parent() != Some(root.join("build/tools-releases").as_path())
            || stage.canonicalize()? != stage
            || !stage
                .file_name()
                .is_some_and(|name| name.as_encoded_bytes().starts_with(b".report-worker-"))
            || fs::read_link(stage.join("git"))? != runtime
            || fs::read_link(stage.join("dotnet"))? != runtime
            || env::var_os("TRURETURING_SHARD_READER_HOST").as_deref() != Some(root.as_os_str())
            || env::var_os("TRURETURING_SHARD_READER_DLL").as_deref() != Some(reader.as_os_str())
            || env::var_os("STRATALINT_LEAN_PRODUCER_DLL").as_deref() != Some(reader.as_os_str())
            || !reader.is_file()
        {
            return Err("unbound Report worker package".into());
        }
        Ok((worker, stage))
    }

    fn installed(root: &Path) -> IoResult<Self> {
        let (worker, _) = Self::stage(root)?;
        let script = env::var_os("TRURETURING_REPORT_PUBLISH_SCRIPT").map(PathBuf::from);
        match (publish_operand::protocol(&worker)?, script) {
            (Protocol::Native, None) | (Protocol::ScriptWithExtract, Some(_)) => {
                Ok(Self::Worker(worker))
            }
            (Protocol::Script, Some(path))
                if path.is_absolute()
                    && path.file_name().is_some_and(|s| s == "report_progress.py") =>
            {
                let python = PathBuf::from(env::var("TRURETURING_REPORT_LEGACY_PYTHON")?);
                if !python.is_absolute() {
                    return Err("missing legacy Report interpreter".into());
                }
                Ok(Self::Script(python, path))
            }
            _ => Err("changed ordinary Report launch protocol".into()),
        }
    }

    pub(super) fn command(&self, root: &Path) -> Command {
        match self {
            Self::Worker(worker) => {
                let mut cmd = Command::new(worker);
                cmd.arg("--host-root")
                    .arg(root)
                    .args(["report-worker", "extract"]);
                cmd
            }
            Self::Script(python, path) => {
                let mut cmd = Command::new(python);
                cmd.args(["-u", "-B"]).arg(path).arg("extract");
                cmd
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Job<'a> {
    pub root: &'a Path,
    pub temp: &'a Path,
    pub source: &'a str,
    pub index: usize,
    pub parent: (u64, u64),
    pub inspector: Inspector,
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn assignment(
    execution: &Value,
    index: usize,
    (run, attempt): (u64, u64),
) -> IoResult<Names> {
    if !assigned_parent(
        run,
        attempt,
        execution["parent"] == json!({"run":run,"attempt":attempt}),
    ) {
        return Err("report worker assignment belongs to another compiler attempt".into());
    }
    let lanes = execution["lanes"]
        .as_array()
        .ok_or("invalid report wave layout")?;
    let scope = lanes
        .get(index)
        .ok_or("worker lane is outside the report progress plan")?;
    let layout = &execution["layout"];
    let mut known = Vec::<&str>::new();
    for group in layout["groups"]
        .as_object()
        .ok_or("missing Report groups")?
        .values()
    {
        known.extend(
            group["members"]
                .as_object()
                .ok_or("invalid Report members")?
                .keys()
                .map(String::as_str),
        );
    }
    let assignments = lanes
        .iter()
        .map(|s| (&s["modules"], &s["owners"]))
        .collect::<Vec<_>>();
    let reply = crate::archives::wave(json!([
        layout["layout_kind"] == "compiler-owners",
        known,
        assignments
    ]))?;
    if reply == "layout" {
        return Err("invalid report wave layout".into());
    }
    if reply != "admit" {
        return Err("invalid or overlapping report wave assignment".into());
    }
    Ok(Names::deserialize(&scope["modules"])?)
}

#[cfg(not(verus_keep_ghost))]
impl Job<'_> {
    // Each observation gets its own transport. In particular a missing
    // publication marker may appear between checkout and inventory.
    fn parent(
        &self,
        compiler: &Value,
        deadline: Instant,
        recheck: Option<&str>,
    ) -> IoResult<Parent> {
        let version = compiler["version"]
            .as_str()
            .ok_or("missing compiler version")?;
        let (run, attempt) = self.parent;
        if !worker_parent::bound(
            worker_parent::parent()?,
            self.parent,
            b"publish",
            self.source.as_bytes(),
            version.as_bytes(),
            recheck.map(str::as_bytes),
        ) {
            return Err("changed Report worker parent".into());
        }
        let mut slot = None;
        let reader = Reader::for_worker(&mut slot, deadline)?;
        let reply =
            worker_parent::decide(&reader.worker_parent(run)?, run, attempt, recheck, || {
                reader.worker_published(version)
            })?;
        if recheck.is_some() {
            if reply != json!({"action":"verified"}) {
                return Err("invalid report-worker-parent response".into());
            }
            return Ok(Parent::Continue(None));
        }
        match reuse::parent_answer(&reply) {
            Some(true) => {
                let status = reply["status"].as_str().unwrap_or_default();
                line(&format!("Compiler {version} ({run}/{attempt}) {status}. Handing off to final publication."))?;
                Ok(Parent::Handoff)
            }
            Some(false) => Ok(Parent::Continue(
                reply["recheck"].as_str().map(str::to_owned),
            )),
            None => Err("invalid report-worker-parent response".into()),
        }
    }

    fn process(
        &self,
        execution: &Value,
        compiler: &Value,
        original: Option<&RawValue>,
    ) -> IoResult<()> {
        let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds =
            operation_budget::operation_timeout(timeout.as_ref().map(|s| s.as_encoded_bytes()))
                .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let budget = Duration::from_secs(seconds.into());
        let compiler_deadline = Instant::now() + budget;
        let prepared = publish_inventory::prepare(execution, compiler_deadline)?;
        let report_deadline = Instant::now() + budget;
        let owned = assignment(execution, self.index, self.parent)?;
        // During protected unit reads the former driver finalized progress
        // on SIGTERM. Defer that signal through the failed summary, never
        // through a subsequent write.
        let mut pending = None;
        let counts = CompilerTransport::default();
        let progress = Progress::new(self.index, owned.clone())?;
        let scope = &execution["lanes"][self.index];
        let label = scope["owners"][0].as_str().map_or_else(
            || "independently ready modules".into(),
            |name| format!("physical owner {name}"),
        );
        progress.assign(&label, &owned);
        progress.activity("validate pinned checkout and report plan", "")?;
        let result = drive(
            || self.parent(compiler, compiler_deadline, None),
            || {
                let layout = &execution["layout"];
                if layout["source"] != self.source {
                    return Err("report checkout differs from its pinned source".into());
                }
                checkout_request::verify_plan(
                    self.root.to_str().ok_or("invalid Report root")?,
                    self.source,
                    compiler,
                )?;
                let checkout = catalog_checkout::ordinary(self.root)?;
                let targets = &checkout["targets"];
                if !checkout::matches(&compiler["targets"], targets) {
                    return Err(checkout_request::INPUTS.into());
                }
                layout_check::validate(
                    layout,
                    &compiler["source"],
                    &compiler["mathlib"],
                    targets,
                    None,
                )?;
                let tag = format!("lean-modules-{}-report", self.source);
                let mut reports = Reader::physical(report_deadline, true, counts.sibling())?;
                reports.reuse_catalogs();
                reuse::matches_layout(&mut reports, &tag, layout, original)?;
                Ok((checkout, tag, reports))
            },
            || self.parent(compiler, compiler_deadline, None),
            || {
                progress.activity(
                    "read compiler inventory",
                    "checking warm, physical and unit receipts",
                )?;
                let mut reader = Reader::physical(compiler_deadline, true, counts.sibling())?;
                let snapshot = prepared.snapshot();
                let inventory = prepared.inventory(compiler, &mut reader)?;
                Ok((snapshot, inventory, reader))
            },
            |status| {
                self.parent(compiler, compiler_deadline, Some(&status))
                    .map(|_| ())
            },
            |(checkout, tag, mut reports), (snapshot, inventory, mut reader)| {
                let mut sources = Sources {
                    reports: &mut reports,
                    compiler: &mut reader,
                    compiler_deadline,
                    report_deadline,
                };
                let wave = lane::Wave {
                    job: self,
                    pending: &mut pending,
                    progress: &progress,
                    owned: &owned,
                    checkout: &checkout,
                    snapshot,
                };
                wave.publish(execution, compiler, &tag, inventory, &mut sources)
            },
        );
        conclude(
            result,
            |phase| progress.finish(phase.label()),
            || "report wave still has unconfirmed assignments".into(),
        )
    }
}

#[cfg(not(verus_keep_ghost))]
fn protected() -> IoResult<(String, PathBuf, fs::File)> {
    let get = |k: &str| env::var(k).unwrap_or_default();
    let source = env::var("SOURCE")?;
    if !super::authorized(
        poll::authorized(
            request::publisher(&get, &get("GITHUB_EVENT_NAME")),
            source.as_bytes(),
        ),
        get("INPUT_OPERATION").as_bytes(),
    ) {
        return Err("expected a protected Report publication worker".into());
    }
    env::var("GITHUB_RUN_ID")?;
    env::var("GITHUB_RUN_ATTEMPT")?;
    let exe = env::current_exe()?;
    for key in [
        "TRURETURING_REPORT_PUBLICATION",
        "TRURETURING_REPORT_CACHE",
        "TRURETURING_REPORT_WORKER_OWNER",
    ] {
        let path = PathBuf::from(env::var(key)?);
        if !path.is_absolute() || path.canonicalize()? != exe {
            return Err("unbound ordinary Report publisher".into());
        }
    }
    let root = fs::canonicalize(env::var("GITHUB_WORKSPACE")?)?;
    if root != env::current_dir()? {
        return Err("invalid Report worker directory".into());
    }
    let lock = final_group::Worker::inherited(&root)?;
    Ok((source, root, lock))
}

#[cfg(not(verus_keep_ghost))]
fn worker() -> IoResult<()> {
    let (source, root, _lock) = protected()?;
    let temp = PathBuf::from(env::var("RUNNER_TEMP")?);
    let dir = temp.join("report-progress");
    let args: Vec<_> = env::args_os().skip(2).collect();
    if !crate::report_publish::work(
        &args
            .iter()
            .map(|a| a.as_encoded_bytes())
            .collect::<Vec<_>>(),
    ) || args[2] != dir.join("report-plan.json")
        || args[4] != dir.join("module-plan.json")
        || args[6] != env::var("LANE")?.as_str()
        || args[8] != env::var("PARENT_RUN")?.as_str()
        || args[10] != env::var("PARENT_ATTEMPT")?.as_str()
    {
        return Err("changed ordinary Report assignment".into());
    }
    let job = Job {
        root: &root,
        temp: &temp,
        source: &source,
        index: env::var("LANE")?.parse()?,
        parent: worker_parent::parent()?,
        inspector: Inspector::installed(&root)?,
    };
    let compiler = crate::unique_json::decode(&fs::read(&args[4])?)?;
    let (execution, original) =
        crate::handoff::decode_execution(serde_json::from_slice(&fs::read(&args[2])?)?)?;
    job.process(&execution, &compiler, original.as_deref())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run() -> IoResult<()> {
    reuse::supervised(
        "TRURETURING_REPORT_PUBLISH_PARENT",
        "report-publish",
        worker,
        cancelled,
    )
}

// Older launchers wait for Python in their own process group. The runner
// terminates that group on cancellation, so the launcher cannot drop its
// TempDir. Pin that one directory before starting the supervised child.
#[cfg(not(verus_keep_ghost))]
pub(in crate::report_cache) struct LegacyStage {
    path: PathBuf,
    directory: fs::File,
    runtime: PathBuf,
    names: Vec<&'static str>,
}

#[cfg(not(verus_keep_ghost))]
impl LegacyStage {
    pub(in crate::report_cache) fn open(path: PathBuf, runtime: PathBuf) -> IoResult<Self> {
        use std::os::unix::fs::OpenOptionsExt;
        let directory = fs::File::options()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_DIRECTORY)
            .open(&path)?;
        let mut names = vec!["dotnet", "git"];
        if path.join("python3").is_symlink() {
            names.push("python3");
        }
        let stage = Self {
            path,
            directory,
            runtime,
            names,
        };
        stage.validate()?;
        Ok(stage)
    }

    fn validate(&self) -> IoResult<()> {
        use std::os::unix::{ffi::OsStrExt, fs::MetadataExt};
        let expected = self.directory.metadata()?;
        let current = fs::symlink_metadata(&self.path)?;
        if !current.is_dir()
            || (current.dev(), current.ino()) != (expected.dev(), expected.ino())
            || fs::read_dir(&self.path)?.count() != self.names.len()
        {
            return Err("changed historical Report worker stage".into());
        }
        for &name in &self.names {
            let link = rustix::fs::readlinkat(&self.directory, name, Vec::new())?;
            if link.as_bytes() != self.runtime.as_os_str().as_bytes() {
                return Err("changed historical Report worker link".into());
            }
        }
        Ok(())
    }

    pub(in crate::report_cache) fn cleanup(self) -> IoResult<()> {
        self.validate()?;
        for name in self.names {
            rustix::fs::unlinkat(&self.directory, name, rustix::fs::AtFlags::empty())?;
        }
        fs::remove_dir(self.path)?;
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn cancelled() -> IoResult<impl FnOnce() -> IoResult<()>> {
    let legacy = if env::var_os("TRURETURING_REPORT_PUBLISH_SCRIPT").is_some() {
        let (_, root, guard) = protected()?;
        let (worker, path) = Inspector::stage(&root)?;
        if publish_operand::protocol(&worker)? == Protocol::Script
            && !path.join("bash").is_symlink()
        {
            Some((guard, LegacyStage::open(path, worker.canonicalize()?)?))
        } else {
            None
        }
    } else {
        None
    };
    Ok(move || {
        if let Some((_guard, stage)) = legacy {
            stage.cleanup()?;
        }
        Ok(())
    })
}
