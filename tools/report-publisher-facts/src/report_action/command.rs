#![cfg(not(verus_keep_ghost))]
use super::{authorize, native_operand, Decision, Operation, Route};
use crate::{bindings, child_group::InterruptMask, coordinator_io, report_cache::request};
use std::{
    collections::BTreeMap,
    env,
    ffi::{OsStr, OsString},
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const RUNTIME: &str = "trureturing-compiled-judge-runtime";
const COMPILER: &str = "trureturing-compiler-publication";
const WORKER: &str = "TRURETURING_REPORT_WORKER_RUNTIME";
const CACHE: &str = "TRURETURING_REPORT_CACHE";
const HISTORY: &str = "TRURETURING_REPORT_COMPILER";
const BRIDGE: &str = ".github/actions/lean-report-cache/bootstrap.mjs";

pub(super) struct Action<'a> {
    pub(super) root: &'a Path,
    pub(super) program: &'a Path,
    pub(super) mask: &'a InterruptMask,
    pub(super) env: BTreeMap<OsString, Option<OsString>>,
}

pub(crate) fn run() -> Result<()> {
    let script = PathBuf::from(env::var_os("LEAN_REPORT_CACHE_BRIDGE").unwrap_or_default());
    let root = script
        .ancestors()
        .nth(4)
        .filter(|root| root.is_absolute() && root.join(BRIDGE) == script)
        .ok_or("missing Report action controller")?;
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    };

    // The action reports a cancelled operation as exit 1. Hold both signals
    // through group cleanup, then consume them instead of terminating a
    // second time when the caller's signal mask is restored.
    let mask = InterruptMask::block()?;
    let cancelled = Arc::new(AtomicBool::new(false));
    for signal in [libc::SIGINT, libc::SIGTERM] {
        signal_hook::flag::register(signal, cancelled.clone())?;
    }
    let result = Action {
        root,
        program: &env::current_exe()?,
        mask: &mask,
        env: env::vars_os().map(|(k, v)| (k, Some(v))).collect(),
    }
    .dispatch();
    let pending = mask.pending()?.is_some();
    drop(mask);
    if pending || cancelled.load(Ordering::SeqCst) {
        let label = match env::var("INPUT_OPERATION").as_deref() {
            Ok("coordinate") => "coordinator",
            Ok("publish") => "publish",
            Ok("backfill") => "backfill",
            Ok("reuse") => "reuse",
            Ok("finalize-lane") => "finalize-lane",
            _ => "restore",
        };
        return Err(format!("Report {label} cancelled").into());
    }
    result
}

impl Action<'_> {
    fn value(&self, key: &str) -> &str {
        self.env
            .get(OsStr::new(key))
            .and_then(Option::as_ref)
            .and_then(|s| s.to_str())
            .unwrap_or_default()
    }

    fn require(&self, key: &str) -> Result<&str> {
        match self.value(key) {
            "" => Err(format!("Report action requires {key}").into()),
            value => Ok(value),
        }
    }

    fn set(&mut self, key: &str, value: impl Into<OsString>) {
        self.env.insert(key.into(), Some(value.into()));
    }

    fn clear(&mut self, key: &str) {
        self.env.insert(key.into(), None);
    }

    fn command(&self, program: impl AsRef<OsStr>) -> Command {
        let mut cmd = Command::new(program);
        for (k, v) in &self.env {
            if let Some(value) = v {
                cmd.env(k, value);
            } else {
                cmd.env_remove(k);
            }
        }
        cmd
    }

    fn start(&self, cmd: &mut Command, label: &str) -> Result<()> {
        coordinator_io::action(self.mask, cmd, label, false)?;
        Ok(())
    }

    fn query(&self, cmd: &mut Command, label: &str) -> Result<Vec<u8>> {
        coordinator_io::action(self.mask, cmd.stdin(Stdio::null()), label, true)
    }

    // Historical workers use the owner's checkout even when the current
    // directory contains a different source tree and its own mise profiles.
    fn tool(&self, name: &str, runtime: &str, package: &str) -> Result<PathBuf> {
        let profiles = self.root.join("Meta");
        let profile = profiles.join(name);
        let tool = format!("http:{package}");
        let mise = || {
            let mut cmd = self.command("mise");
            cmd.arg("-C")
                .arg(&profile)
                .env("MISE_OVERRIDE_CONFIG_FILENAMES", "mise.toml")
                .env("MISE_CEILING_PATHS", &profiles)
                .env("MISE_TRUSTED_CONFIG_PATHS", &profile);
            cmd
        };
        self.start(mise().args(["install", &tool]).stdin(Stdio::null()), name)?;
        let output = self.query(mise().args(["which", runtime, "--tool", &tool]), name)?;
        let path = std::str::from_utf8(&output)?.trim();
        if !Path::new(path).is_absolute() || path.contains(['\r', '\n']) {
            return Err(format!("missing Report tool for {name}").into());
        }
        Ok(PathBuf::from(path))
    }

    fn targets(&mut self) -> Result<()> {
        let plan = self.tool("module-report-plan", COMPILER, "trureturing-compiler-cache")?;
        self.set("TRURETURING_REPORT_TARGETS", plan);
        Ok(())
    }

    pub(super) fn dispatch(mut self) -> Result<()> {
        let (route, input) = match self.value("INPUT_OPERATION") {
            "restore-compilers" => (Route::Compilers, "INPUT_TARGETS-FILE"),
            "restore" => (Route::Push, "INPUT_TARGETS-FILE"),
            "restore-pr-reports" => (Route::Pull, "INPUT_REPORT-SELECTION"),
            name => (Route::Writer(bindings::operation(name)?), ""),
        };
        let event = self.value("GITHUB_EVENT_NAME");
        let protected = request::publisher(&|k| self.value(k).to_owned(), event);
        match authorize(
            route,
            event == "pull_request",
            protected,
            !self.value(input).is_empty(),
            !self.value(WORKER).is_empty(),
            !self.value("OWNER_RUN").is_empty(),
        ) {
            Decision::Allow => (),
            Decision::WrongEvent => return Err("incorrect Report restore event".into()),
            Decision::MissingInput => return Err(format!("Report action requires {input}").into()),
            Decision::Denied => {
                return Err("Report cache writes require the protected report publisher".into())
            }
            Decision::MissingWorker => {
                return Err("Report action requires TRURETURING_REPORT_WORKER_RUNTIME".into())
            }
            Decision::MissingOwner => return Err("Report worker requires an owner run".into()),
        }
        self.clear(CACHE);
        self.clear(HISTORY);
        for key in [
            "TRURETURING_REPORT_SCRIBE",
            "TRURETURING_REPORT_PUBLISH_SCRIPT",
            "TRURETURING_REPORT_LEGACY_PYTHON",
            "TRURETURING_REPORT_FINAL_PARENT",
            "TRURETURING_REPORT_CHECKOUT_FD",
            "TRURETURING_REPORT_WORKER_STAGE",
        ] {
            self.clear(key);
        }
        match route {
            Route::Compilers | Route::Push | Route::Pull => self.restore(route, input),
            Route::Writer(op) => self.publish(op),
        }
    }

    fn restore(&mut self, route: Route, input: &str) -> Result<()> {
        self.set("STRATALINT_CACHE_WRITES", "false");
        self.set("LEAN_MODULE_ACTIONS_CACHE", "0");
        let verb = match route {
            Route::Compilers => {
                self.set("LEAN_MODULE_ACTIONS_CACHE", "1");
                "report-restore-compilers"
            }
            Route::Pull => {
                self.set(CACHE, self.program);
                "report-restore-pr"
            }
            Route::Push => {
                // The independent push entry can still read local and promoted
                // reports if the optional cache or history profile is unavailable.
                match self.tool("report-publisher-facts", RUNTIME, RUNTIME) {
                    Ok(cache) => self.set(CACHE, cache),
                    Err(err) => eprintln!("Report cache unavailable: {err}"),
                }
                match self.tool("compiler-pin", COMPILER, COMPILER) {
                    Ok(path) => self.set(HISTORY, path),
                    Err(err) => eprintln!("Published Report history unavailable: {err}"),
                }
                "report-restore"
            }
            Route::Writer(_) => return Err("invalid Report restore".into()),
        };
        self.targets()?;
        // Only the ignored Inspector inventory comes from the old package.
        let runtime = self.tool("pr-report-restore", RUNTIME, RUNTIME)?;
        self.set(WORKER, runtime);
        self.set("MISE_ACTIVATE_AGGRESSIVE", "1");
        self.start(
            self.command(self.program)
                .current_dir(self.root)
                .args([verb, self.require(input)?]),
            "Report worker",
        )
    }

    fn publish(&mut self, op: Operation) -> Result<()> {
        self.set("LEAN_MODULE_ACTIONS_CACHE", "1");
        let help = self.query(
            self.command(self.program).arg("--help"),
            "Report publisher help",
        )?;
        let words: Vec<_> = help
            .split(u8::is_ascii_whitespace)
            .filter(|s| !s.is_empty())
            .collect();
        let bindings = bindings::select(
            op,
            &words,
            self.value("REPORT_PUBLISHED_BACKFILL") == "true",
        )
        .map_err(|name| format!("Report publisher requires {name}"))?;
        self.set(CACHE, self.program);
        for key in bindings.set {
            self.set(&format!("TRURETURING_REPORT_{key}"), self.program);
        }
        for key in bindings.clear {
            self.clear(&format!("TRURETURING_REPORT_{key}"));
        }
        self.targets()?;
        if bindings.compiler {
            self.set(HISTORY, self.tool("compiler-pin", COMPILER, COMPILER)?);
        }
        if bindings.scribe {
            self.set(
                "TRURETURING_REPORT_SCRIBE",
                self.tool(
                    "ci-unit-definition",
                    "trureturing-scribe",
                    "trureturing-scribe-lean-inputs",
                )?,
            );
        }
        if matches!(op, Operation::Publish | Operation::Reuse) {
            self.start(
                self.command(self.program).arg("report-verify-worker"),
                "Report worker",
            )?;
        }
        let publisher = || self.command(self.program);
        match op {
            Operation::Coordinate => {
                self.start(publisher().arg("report-coordinate"), "Report coordinator")
            }
            Operation::Backfill => self.start(
                publisher().args(["report-backfill", "--source", self.require("SOURCE")?]),
                "Report backfill",
            ),
            Operation::Reuse => self.start(publisher().arg("report-reuse"), "Report reuse"),
            Operation::Publish => self.worker(true),
            Operation::Finalize => self.worker(false),
        }
    }

    fn worker(&mut self, publish: bool) -> Result<()> {
        let probe = if publish {
            "report-publish-operand"
        } else {
            "report-final-operand"
        };
        let reply = self.query(self.command(self.program).arg(probe), probe)?;
        let native = native_operand(&reply).ok_or("invalid Report worker operand")?;
        if !publish && !native {
            // Only the original single-program release lacks a paired packer.
            // The finalizer rechecks the installation before using this binding.
            let path = Path::new(self.require(WORKER)?);
            if !path.with_file_name(COMPILER).try_exists()? {
                self.set(HISTORY, self.tool("compiler-pin", COMPILER, COMPILER)?);
            }
        }
        let mut worker = self.command(self.require(WORKER)?);
        worker.args([
            "--host-root",
            self.require("GITHUB_WORKSPACE")?,
            "report-worker",
        ]);
        match (publish, native) {
            (true, true) => {
                worker.arg("publish");
            }
            (false, true) => {
                worker.arg("run").arg(self.program);
            }
            (_, false) => {
                worker
                    .arg("run")
                    .arg(self.root.join(".github/scripts/report_progress.py"));
            }
        }
        let temp = Path::new(self.require("RUNNER_TEMP")?);
        if publish {
            let dir = temp.join("report-progress");
            worker
                .args(["work", "--plan"])
                .arg(dir.join("report-plan.json"))
                .arg("--compiler-plan")
                .arg(dir.join("module-plan.json"))
                .args([
                    "--lane",
                    self.require("LANE")?,
                    "--parent-run",
                    self.require("PARENT_RUN")?,
                    "--parent-attempt",
                    self.require("PARENT_ATTEMPT")?,
                ]);
        } else {
            worker
                .args(["cache-final-lane", "--plan"])
                .arg(temp.join("module-plan.json"))
                .args(["--lane", self.require("MODULE_LANE")?]);
        }
        self.start(
            &mut worker,
            if publish {
                "Report publish"
            } else {
                "Report finalize-lane"
            },
        )
    }
}
