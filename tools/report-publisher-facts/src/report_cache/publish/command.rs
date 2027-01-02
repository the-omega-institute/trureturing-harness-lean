#![cfg(not(verus_keep_ghost))]
use super::lane;
use crate::{
    checkout, checkout_request, layout_check, operation_budget, poll,
    publish_operand::{self, Protocol},
    report_cache::{
        base::Reader,
        catalog_checkout, final_group, publish_inventory,
        publish_progress::{line, Progress},
        release::CompilerTransport,
        request,
        reuse::{self, Names, Result},
        reuse_restore::Sources,
        worker_parent,
    },
};
use serde::Deserialize;
use serde_json::{json, value::RawValue, Value};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

pub(super) enum Inspector {
    Worker(PathBuf),
    Script(PathBuf, PathBuf),
}

impl Inspector {
    fn stage(root: &Path) -> Result<(PathBuf, PathBuf)> {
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

    fn installed(root: &Path) -> Result<Self> {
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

pub(super) struct Job<'a> {
    pub root: &'a Path,
    pub temp: &'a Path,
    pub source: &'a str,
    pub index: usize,
    pub parent: (u64, u64),
    pub inspector: Inspector,
}

pub(super) fn assignment(
    execution: &Value,
    index: usize,
    (run, attempt): (u64, u64),
) -> Result<Names> {
    if run == 0 || attempt == 0 || execution["parent"] != json!({"run":run,"attempt":attempt}) {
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

enum Parent {
    Handoff,
    Continue(Option<String>),
}

impl Job<'_> {
    // Each observation gets its own transport. In particular a missing
    // publication marker may appear between checkout and inventory.
    fn parent(&self, compiler: &Value, deadline: Instant, recheck: Option<&str>) -> Result<Parent> {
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
    ) -> Result<()> {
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
        let result = (|| -> Result<&'static str> {
            if let Parent::Handoff = self.parent(compiler, compiler_deadline, None)? {
                return Ok("handoff to final publication");
            }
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
            let reports = &mut Reader::physical(report_deadline, true, counts.sibling())?;
            reports.reuse_catalogs();
            reuse::matches_layout(reports, &tag, layout, original)?;
            let Parent::Continue(status) = self.parent(compiler, compiler_deadline, None)? else {
                return Ok("handoff to final publication");
            };
            progress.activity(
                "read compiler inventory",
                "checking warm, physical and unit receipts",
            )?;
            let mut reader = Reader::physical(compiler_deadline, true, counts.sibling())?;
            let snapshot = prepared.snapshot();
            let inventory = prepared.inventory(compiler, &mut reader)?;
            if status.is_some() {
                self.parent(compiler, compiler_deadline, status.as_deref())?;
            }
            let mut sources = Sources {
                reports,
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
            Ok(
                if wave.publish(execution, compiler, &tag, inventory, &mut sources)? {
                    "complete"
                } else {
                    "incomplete wave"
                },
            )
        })();
        progress.finish(result.as_ref().copied().unwrap_or("failed"))?;
        if result? == "incomplete wave" {
            return Err("report wave still has unconfirmed assignments".into());
        }
        Ok(())
    }
}

fn protected() -> Result<(String, PathBuf, fs::File)> {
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

fn worker() -> Result<()> {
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

pub(crate) fn run() -> Result<()> {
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
pub(super) struct LegacyStage {
    path: PathBuf,
    directory: fs::File,
    runtime: PathBuf,
    names: Vec<&'static str>,
}

impl LegacyStage {
    pub(super) fn open(path: PathBuf, runtime: PathBuf) -> Result<Self> {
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

    fn validate(&self) -> Result<()> {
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

    pub(super) fn cleanup(self) -> Result<()> {
        self.validate()?;
        for name in self.names {
            rustix::fs::unlinkat(&self.directory, name, rustix::fs::AtFlags::empty())?;
        }
        fs::remove_dir(self.path)?;
        Ok(())
    }
}

fn cancelled() -> Result<impl FnOnce() -> Result<()>> {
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
