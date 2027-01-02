//! Generate only the missing Report facets and seal one complete final group.
//! The base reader never owns a producer or a Release writer.
use crate::worker_install::Installation;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Only the original single-program release can use the owner's packer.
// A damaged pair is rejected during installation verification.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(true)) == (installation == Installation::LegacySingle && bound),
    (result == Some(false)) == (installation == Installation::LegacyPair && bound),
))]
fn legacy_packer(installation: Installation, bound: bool) -> Option<bool> {
    if !bound {
        return None;
    }
    match installation {
        Installation::LegacySingle => Some(true),
        Installation::LegacyPair => Some(false),
        Installation::Dedicated => None,
    }
}

// The callbacks own the private request and archive. A failed step cannot
// provide its successor with a value. A full hit still goes through packing.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        forall|f:F| #[trigger] members.requires((f,)),
        forall|d:D| #[trigger] lake.requires((d,)),
        pack.requires(()),
        forall|p:P| #[trigger] save.requires((p,)),
    ensures
        result is Ok ==> {
            &&& match missing {
                None => true,
                Some(f) => exists|d:D| #[trigger] members.ensures((f,), Ok(d))
                    && lake.ensures((d,), Ok(())),
            }
            &&& exists|p:P| #[trigger] pack.ensures((), Ok(p)) && save.ensures((p,), result)
        },
        result is Err ==> {
            ||| match missing {
                None => false,
                Some(f) => members.ensures((f,), Err(result->Err_0))
                    || exists|d:D| #[trigger] members.ensures((f,), Ok(d))
                        && lake.ensures((d,), Err(result->Err_0)),
            }
            ||| pack.ensures((), Err(result->Err_0))
            ||| exists|p:P| #[trigger] pack.ensures((), Ok(p)) && save.ensures((p,), result)
        },
))]
fn produce<F, D, P, R, E>(
    missing: Option<F>,
    members: impl FnOnce(F) -> Result<D, E>,
    lake: impl FnOnce(D) -> Result<(), E>,
    pack: impl FnOnce() -> Result<P, E>,
    save: impl FnOnce(P) -> Result<R, E>,
) -> Result<R, E> {
    if let Some(f) = missing {
        lake(members(f)?)?;
    }
    save(pack()?)
}

// Overflow index zero is the first lane-owned part. Part one belongs to
// the planner. The exclusive upper limit is the compiler scratch range.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (lane < width && width <= 256 && index < 9998),
    result is Some ==> result.unwrap() as int == 2 + lane + index * width
        && 2 <= result.unwrap() < 10000000,
))]
fn overflow(lane: usize, width: usize, index: usize) -> Option<usize> {
    if lane >= width || width > 256 || index >= 9998 {
        return None;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(index as int * width as int <= 9997 * 256) by(nonlinear_arith)
            requires 0 <= index, index <= 9997, 0 <= width, width <= 256;

    }
    Some(2 + lane + index * width)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (same && uploaded && size == expected && expected > 0 && digest),
))]
pub(super) fn confirmed(
    same: bool,
    uploaded: bool,
    size: u64,
    expected: u64,
    digest: bool,
) -> bool {
    same && uploaded && size == expected && expected > 0 && digest
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::run;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{supervised, Archive, Destination, Group, Releases, Worker};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        catalog_checkout::Sources,
        final_outputs,
        lane_restore::Facets,
        publish::{Inspector, LegacyStage},
        reuse,
        transport::Failure,
        unit_packing,
    };
    use crate::{
        child,
        compiler_install::runtime::{check_header, field, verified_reader},
        inputs,
        report_shard::InstallMask,
    };
    use serde_json::{json, Value};
    use std::{
        collections::BTreeMap,
        env,
        fs::{self, File},
        io::{self, Read, Seek},
        os::unix::fs::OpenOptionsExt,
        path::{Path, PathBuf},
        process::{Command, ExitStatus},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // The launcher owns the shared installation guard. The bound Lake
    // writer inherits the checkout lock without a release/reopen window.
    pub(crate) struct Worker {
        companion: PathBuf,
        bash: PathBuf,
        output: PathBuf,
        legacy: Option<LegacyStage>,
        _guard: File,
    }

    pub(crate) struct Group<'a> {
        pub(crate) name: &'a str,
        pub(crate) planned: &'a Value,
        pub(crate) sources: &'a Sources,
        pub(crate) modules: &'a BTreeMap<String, (String, String, Value)>,
    }

    // The file is opened once. The uploader uses the verified descriptor,
    // not a second resolution of the temporary pathname.
    pub(crate) struct Archive {
        pub(crate) file: File,
        pub(crate) bytes: u64,
        pub(crate) sha: String,
    }

    impl Archive {
        pub(crate) fn open(
            scratch: tempfile::TempDir,
            output: &Path,
            planned: &Value,
            response: Value,
        ) -> Result<Self> {
            let archive = Self::verified(output, planned, &response, None)?;
            // The upload owns only the open descriptor. Even a fatal signal
            // during network I/O cannot leave the packed file on disk.
            scratch.close()?;
            Ok(archive)
        }

        pub(in crate::report_cache) fn verified(
            output: &Path,
            planned: &Value,
            response: &Value,
            deadline: Option<std::time::Instant>,
        ) -> Result<Self> {
            let sha = field(response, "sha256")?.to_owned();
            let bytes = response["bytes"]
                .as_u64()
                .ok_or("missing packed Report size")?;
            if response["artifact_kind"] != "report" || response["members"] != planned["members"] {
                return Err("packed Report members differ from plan".into());
            }
            let mut file = File::options()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(output)?;
            if !file.metadata()?.is_file() || file.metadata()?.len() != bytes {
                return Err("local shard differs from its advertised payload".into());
            }
            check_header(&mut file, field(planned, "fingerprint")?)?;
            file.rewind()?;
            struct Input<'a>(&'a File, Option<std::time::Instant>);
            impl Read for Input<'_> {
                fn read(&mut self, bytes: &mut [u8]) -> io::Result<usize> {
                    if self
                        .1
                        .is_some_and(|until| std::time::Instant::now() >= until)
                    {
                        return Err(io::Error::new(
                            io::ErrorKind::TimedOut,
                            "Release operation deadline exhausted",
                        ));
                    }
                    self.0.read(bytes)
                }
            }
            if !verified_reader(Input(&file, deadline), bytes, &sha)? {
                return Err("local shard differs from its advertised payload".into());
            }
            file.rewind()?;
            Ok(Self { file, bytes, sha })
        }
    }

    use super::super::base::Catalog;
    use crate::publication_policy::{addressed_tag, occupied_part};

    pub(crate) struct Destination {
        pub(crate) version: String,
        pub(crate) source: String,
        pub(crate) lane: usize,
        pub(crate) width: usize,
    }
    pub(crate) trait Releases {
        fn volume(&mut self, tag: &str, refresh: bool) -> Result<Option<(u64, Catalog)>>;
        fn create(&mut self, tag: &str, page: Value) -> Result<(u64, Catalog)>;
        fn upload(&mut self, release: u64, name: &str, archive: &mut Archive) -> Result<Value>;
        fn cache(&self, key: &str, archive: &mut Archive);
    }

    // A rate-limit delay outside the remaining budget is a terminal
    // refusal. Only uncertain writes may be reconciled with a fresh GET.
    fn exhausted(error: &(dyn std::error::Error + 'static)) -> bool {
        error
            .downcast_ref::<Failure>()
            .is_some_and(|f| f.inventory_wait.is_some())
    }

    impl Destination {
        fn page(&self, tag: &str, part: usize) -> Value {
            let repo = "https://github.com/the-omega-institute/trureturing/releases";
            let name = format!("Lean module report · Part {part} · {}", &self.source[..8]);
            let body=format!("Find modules and shard downloads in the [root release]({repo}/tag/{}). [Download the latest Truth snapshot and DAG]({repo}/latest)",self.version);
            json!({"tag_name":tag,"name":name,"body":body,"prerelease":false,"target_commitish":self.source,"make_latest":"false"})
        }

        fn stage(
            &self,
            remote: &mut impl Releases,
            name: &str,
            archive: &mut Archive,
        ) -> Result<String> {
            if !addressed_tag(self.version.as_bytes(), self.source.as_bytes(), true)
                || !crate::final_report::report_lane(self.lane, self.width)
                || !crate::asset_policy::segment(name)
                || !name.ends_with("-report")
            {
                return Err("invalid Report shard destination".into());
            }
            let parts = (0..).map_while(|i| super::overflow(self.lane, self.width, i));
            let digest = format!("sha256:{}", archive.sha);
            for part in std::iter::once(1).chain(parts) {
                let tag = if part == 1 {
                    self.version.clone()
                } else {
                    format!("{}-part-{part}", self.version)
                };
                let (id, assets) = match remote.volume(&tag, false)? {
                    Some(v) => v,
                    None if part == 1 => {
                        return Err(format!("planner did not prepare module Release: {tag}").into())
                    }
                    None => match remote.create(&tag, self.page(&tag, part)) {
                        Ok(v) => v,
                        Err(create) if exhausted(create.as_ref()) => return Err(create),
                        Err(create) => remote.volume(&tag, true)?.ok_or(create)?,
                    },
                };
                let skip = |rows: &Catalog| {
                    occupied_part(
                        rows.contains_key(name),
                        rows.get(name).is_some_and(|row| row["state"] == "starter"),
                        rows.len(),
                    )
                };
                if skip(&assets) {
                    continue;
                }
                let response;
                let refreshed;
                let row = if let Some(row) = assets.get(name) {
                    row
                } else {
                    drop(assets);
                    match remote.upload(id, name, archive) {
                        Ok(upload) => {
                            if upload["state"] == "starter" {
                                continue;
                            }
                            response = upload;
                            &response
                        }
                        Err(error) if exhausted(error.as_ref()) => return Err(error),
                        Err(error) => {
                            // A lost response can follow a successful write. Refresh
                            // exactly this volume before considering a later one.
                            let Some((current, rows)) = remote.volume(&tag, true)? else {
                                return Err(error);
                            };
                            if current != id {
                                return Err("Report Release changed during upload".into());
                            }
                            if skip(&rows) {
                                continue;
                            }
                            refreshed = rows;
                            refreshed.get(name).ok_or(error)?
                        }
                    }
                };
                if !super::confirmed(
                    row["name"] == name,
                    row["state"] == "uploaded",
                    row["size"].as_u64().unwrap_or_default(),
                    archive.bytes,
                    row["digest"] == digest,
                ) {
                    return Err(format!("immutable Release asset conflicts: {name}").into());
                }
                return Ok(tag);
            }
            Err("module Release asset capacity exhausted".into())
        }

        pub(crate) fn save(
            &self,
            remote: &mut impl Releases,
            planned: &Value,
            archive: &mut Archive,
        ) -> Result<String> {
            let key = field(planned, "key")?;
            if planned["asset"] != key
                || planned["artifact_kind"] != "report"
                || planned.get("assembly").is_some()
            {
                return Err("shard does not belong to its plan".into());
            }
            let tag = self.stage(remote, key, archive)?;
            // Only a confirmed Release permits the optional SDK write.
            remote.cache(key, archive);
            Ok(tag)
        }
    }

    type Launch<'a> = dyn Fn(&mut Command, Option<File>, Option<&File>, Option<&File>) -> io::Result<ExitStatus>
        + 'a;

    pub(in crate::report_cache) fn run(
        mask: &InstallMask,
        cmd: &mut Command,
        input: Option<File>,
        out: Option<&File>,
        err: Option<&File>,
    ) -> io::Result<ExitStatus> {
        if let Some(fd) = input {
            cmd.stdin(fd);
        }
        if let Some(fd) = out {
            cmd.stdout(fd.try_clone()?);
        }
        if let Some(fd) = err {
            cmd.stderr(fd.try_clone()?);
        }
        mask.check()?;
        mask.restore_in_child(cmd);
        child::group_status(cmd, || mask.check()).map_err(|e| match e.downcast::<io::Error>() {
            Ok(io) => *io,
            Err(other) => io::Error::other(other.to_string()),
        })
    }

    // Older workers wait in the runner's group. Retain their verified stage
    // across cancellation so even a terminated launcher cannot orphan it.
    pub(crate) fn supervised(publish: fn() -> Result<()>) -> Result<()> {
        if env::var_os("TRURETURING_REPORT_PUBLISH_SCRIPT").is_none() {
            return publish();
        }
        reuse::supervised(
            "TRURETURING_REPORT_FINAL_PARENT",
            "report-final-lane",
            publish,
            || {
                let worker = Worker::installed(&env::current_dir()?)?;
                let stage = worker.legacy.ok_or("missing historical Report stage")?;
                Ok(move || {
                    let _guard = worker._guard;
                    stage.cleanup()
                })
            },
        )
    }

    impl Worker {
        pub(in crate::report_cache) fn inherited(root: &Path) -> Result<File> {
            use std::os::{fd::FromRawFd, unix::fs::MetadataExt};
            let raw = env::var("TRURETURING_REPORT_INSTALL_FD")?.parse::<i32>()?;
            if raw < 3 {
                return Err("invalid installation guard".into());
            }
            // SAFETY: fcntl checks the inherited descriptor and returns a new
            // owned descriptor on success. Do not consume the launcher's fd.
            let fd = unsafe { libc::fcntl(raw, libc::F_DUPFD_CLOEXEC, 3) };
            if fd < 0 {
                return Err(io::Error::last_os_error().into());
            }
            // SAFETY: fd is the newly allocated descriptor above.
            let guard = unsafe { File::from_raw_fd(fd) };
            let actual = guard.metadata()?;
            let expected = fs::symlink_metadata(root.join("build/tools-releases/install.lock"))?;
            if !expected.is_file()
                || actual.dev() != expected.dev()
                || actual.ino() != expected.ino()
            {
                return Err("unbound Report installation guard".into());
            }
            guard.try_lock_shared()?;
            Ok(guard)
        }

        pub(crate) fn installed(root: &Path) -> Result<Self> {
            let env = |name: &str| env::var(name).unwrap_or_default();
            if !super::super::request::publisher(&env, &env("GITHUB_EVENT_NAME"))
                || env("INPUT_OPERATION") != "finalize-lane"
                || env::var_os("GITHUB_RUN_ID").is_none()
                || env::var_os("GITHUB_RUN_ATTEMPT").is_none()
                || env::var_os("STRATALINT_CACHE_REPO")
                    .is_some_and(|repo| repo != "the-omega-institute/trureturing")
            {
                return Err(
                    "only the protected generation publisher can stage a checkpoint".into(),
                );
            }
            let guard = Self::inherited(root)?;

            let runtime = PathBuf::from(
                env::var_os("TRURETURING_REPORT_WORKER_RUNTIME").ok_or("missing Report worker")?,
            );
            let script = env::var_os("TRURETURING_REPORT_PUBLISH_SCRIPT");
            let stage = if script.is_some() {
                let (_, path) = Inspector::stage(root)?;
                if env::var_os("TRURETURING_REPORT_WORKER_STAGE").is_some_and(|s| s != path) {
                    return Err("changed historical Report stage".into());
                }
                path
            } else {
                PathBuf::from(
                    env::var_os("TRURETURING_REPORT_WORKER_STAGE")
                        .ok_or("missing Report worker stage")?,
                )
            };
            let tmp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing runner directory")?);
            if !runtime.is_absolute()
                || !tmp.is_absolute()
                || stage.parent() != Some(root.join("build/tools-releases").as_path())
                || stage.canonicalize()? != stage
                || !stage
                    .file_name()
                    .is_some_and(|n| n.as_encoded_bytes().starts_with(b".report-worker-"))
            {
                return Err("invalid Report worker stage".into());
            }
            let runtime = runtime.canonicalize()?;
            let mut companion = runtime.with_file_name("trureturing-compiler-publication");
            let legacy = if let Some(script) = script {
                let exe = env::current_exe()?.canonicalize()?;
                let bound = |name: &str| -> Result<bool> {
                    let path = PathBuf::from(env::var_os(name).unwrap_or_default());
                    Ok(path.is_absolute() && path.canonicalize()? == exe)
                };
                let script = PathBuf::from(script);
                let expected = script.is_absolute()
                    && script.ends_with(".github/scripts/report_progress.py")
                    && bound("TRURETURING_REPORT_PUBLICATION")?
                    && bound("TRURETURING_REPORT_CACHE")?
                    && Path::new(
                        &env::var_os("GITHUB_WORKSPACE").ok_or("missing Report workspace")?,
                    )
                    .canonicalize()?
                        == root;
                if super::legacy_packer(crate::worker_install::observe(&runtime)?, expected)
                    .ok_or("unbound historical Report finalizer")?
                {
                    companion = env::var_os("TRURETURING_REPORT_COMPILER")
                        .map(PathBuf::from)
                        .filter(|p| p.is_absolute())
                        .ok_or("missing historical Report packer")?;
                }
                Some(LegacyStage::open(stage.clone(), runtime.clone())?)
            } else {
                if fs::read_link(stage.join("bash"))? != runtime {
                    return Err("unbound Report worker shell".into());
                }
                None
            };
            let dll = runtime
                .with_file_name("managed")
                .join("StrataLint.Lean.dll");
            if env::var_os("TRURETURING_SHARD_READER_HOST").as_deref() != Some(root.as_os_str())
                || env::var_os("TRURETURING_SHARD_READER_DLL").as_deref() != Some(dll.as_os_str())
                || env::var_os("STRATALINT_LEAN_PRODUCER_DLL").as_deref() != Some(dll.as_os_str())
                || env::var("FULL_BUILD").as_deref() != Ok("1")
                || !fs::symlink_metadata(&companion)?.is_file()
                || !dll.is_file()
                || root.join("Meta/tools-release.json").is_symlink()
                || root.join("Meta/tools-release.json").try_exists()?
            {
                return Err("unbound Report worker package".into());
            }
            Ok(Self {
                _guard: guard,
                companion,
                bash: if legacy.is_some() {
                    PathBuf::from("bash")
                } else {
                    stage.join("bash")
                },
                legacy,
                output: tmp.join("module-worker"),
            })
        }

        fn members(
            &self,
            root: &Path,
            facets: Facets,
            launch: &Launch<'_>,
        ) -> Result<tempfile::TempDir> {
            let mut input = io::BufWriter::new(tempfile::tempfile()?);
            serde_json::to_writer(&mut input, &facets)?;
            let mut input = input.into_inner()?;
            input.rewind()?;
            let mut output = tempfile::tempfile()?;
            if self.legacy.is_some() {
                // Some historical pairs predate report-facet-members. Use the
                // same Rust encoder linked into the publisher for all of them.
                crate::observer_io::lake_members(input, &output)?;
            } else {
                let status = launch(
                    Command::new(&self.companion)
                        .current_dir(root)
                        .arg("report-facet-members"),
                    Some(input),
                    Some(&output),
                    None,
                )?;
                if !status.success() {
                    return Err(format!("report-facet-members failed: {status}").into());
                }
            }
            output.rewind()?;
            let mut bytes = Vec::new();
            output.read_to_end(&mut bytes)?;
            if !bytes.is_ascii() {
                return Err("non-ASCII Report member document".into());
            }
            let dir = tempfile::Builder::new()
                .prefix("module-reports-")
                .tempdir()?;
            // Both routes use identical escaping, ordering, separators and prebuilt.
            fs::write(dir.path().join("members.json"), bytes)?;
            Ok(dir)
        }

        fn generate(
            &self,
            root: &Path,
            dir: tempfile::TempDir,
            guard: &File,
            launch: &Launch<'_>,
        ) -> Result<()> {
            use std::os::{fd::AsRawFd, unix::process::CommandExt};
            let fd = guard.as_raw_fd();
            let mut bash = Command::new(&self.bash);
            // The historical shell has no checkout-descriptor protocol. The
            // finalizer retains the lock through the entire process group.
            let pass = self.legacy.is_none();
            if pass {
                bash.env("TRURETURING_REPORT_CHECKOUT_FD", fd.to_string());
            } else {
                bash.env_remove("TRURETURING_REPORT_CHECKOUT_FD");
            }
            // SAFETY: only async-signal-safe descriptor operations run between
            // fork and exec. The caller holds the file until this child exits.
            unsafe {
                bash.pre_exec(move || {
                    if (pass && libc::fcntl(fd, libc::F_SETFD, 0) < 0)
                        || libc::dup2(libc::STDERR_FILENO, libc::STDOUT_FILENO) < 0
                    {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
            let status = launch(
                bash.current_dir(root)
                    .args([
                        "tools/scripts/worktree/lean-cache-run.sh",
                        "lake",
                        "-d",
                        "tools/lean-inspector-reg",
                        "script",
                        "run",
                        "leanInspector/shardModuleReports",
                    ])
                    .arg(dir.path().join("members.json")),
                None,
                None,
                None,
            )?;
            if !status.success() {
                return Err(format!("Report facet generation failed: {status}").into());
            }
            dir.close()?;
            Ok(())
        }

        fn pack(&self, root: &Path, group: Group<'_>, launch: &Launch<'_>) -> Result<Archive> {
            let Group {
                name,
                planned,
                sources,
                modules,
            } = group;
            let mut rows = BTreeMap::new();
            for (member, (_, source, utility)) in modules {
                let layout = &sources.get(member).ok_or("missing worker module")?.layout;
                let build = layout
                    .get("build")
                    .and_then(Value::as_str)
                    .ok_or("missing Report build path")?;
                rows.insert(
                    member,
                    json!({"source":source,"build":build,"report":true,"report_utility":utility}),
                );
            }
            if !inputs::report_name(name)
                || json!(rows.keys().collect::<Vec<_>>()) != planned["members"]
            {
                return Err("Report group differs from plan".into());
            }
            fs::create_dir_all(&self.output)?;
            let scratch = tempfile::tempdir_in(&self.output)?;
            let output = scratch.path().join(format!("{name}.tar.gz"));
            let request = json!({"root":root,"members":planned["members"],"modules":rows,"output":output,
                 "fingerprint":planned["fingerprint"],"report_facts":[]});
            let response =
                unit_packing::pack_with(&self.companion, &request, |cmd, input, out, err| {
                    launch(cmd.current_dir(root), Some(input), Some(out), Some(err))
                })?;
            Archive::open(scratch, &output, planned, response)
        }

        pub(crate) fn publish<R>(
            &self,
            root: &Path,
            guard: File,
            group: Group<'_>,
            facets: Option<Facets>,
            outputs: &mut final_outputs::Outputs,
            save: impl FnOnce(&mut Archive) -> Result<R>,
        ) -> Result<R> {
            let mask = std::cell::RefCell::new(Some(InstallMask::block()?));
            self.publish_with(
                root,
                guard,
                group,
                facets,
                outputs,
                |mut archive| {
                    let mask = mask.take().ok_or("missing Report signal guard")?;
                    mask.check()?;
                    drop(mask);
                    save(&mut archive)
                },
                &|cmd, input, out, err| {
                    let current = mask.borrow();
                    let mask = current
                        .as_ref()
                        .ok_or_else(|| io::Error::other("expired Report signal guard"))?;
                    run(mask, cmd, input, out, err)
                },
            )
        }

        fn publish_with<R>(
            &self,
            root: &Path,
            guard: File,
            group: Group<'_>,
            facets: Option<Facets>,
            outputs: &mut final_outputs::Outputs,
            save: impl FnOnce(Archive) -> Result<R>,
            launch: &Launch<'_>,
        ) -> Result<R> {
            let inherited = facets.as_ref().map(|_| guard.try_clone()).transpose()?;
            super::produce(
                facets,
                |req| self.members(root, req, launch),
                move |dir| {
                    self.generate(
                        root,
                        dir,
                        &inherited.ok_or("missing Report checkout guard")?,
                        launch,
                    )
                },
                move || {
                    let names = group.modules.keys();
                    let archive = self.pack(root, group, launch)?;
                    outputs.reports(&guard, names)?;
                    Ok(archive)
                },
                save,
            )
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::catalog_checkout::Projection;
        use sha2::{Digest, Sha256};
        use std::{
            cell::{Cell, RefCell},
            io::Write,
            os::unix::process::ExitStatusExt,
        };

        const KEY: &str = "v4.35.0-D5.tar.gz-report";

        fn packed(path: &Path, fp: &str) -> io::Result<Value> {
            let mut gz = flate2::GzBuilder::new()
                .filename(fp)
                .write(Vec::new(), flate2::Compression::fast());
            gz.write_all(b"checked Report members")?;
            let bytes = gz.finish()?;
            fs::write(path, &bytes)?;
            Ok(
                json!({"artifact_kind":"report","members":["A","B"],"sha256":format!("{:x}",Sha256::digest(&bytes)),"bytes":bytes.len()}),
            )
        }

        #[test]
        fn final_group_generates_only_missing_reports_and_always_packs_the_whole_group(
        ) -> Result<()> {
            // A concurrent fork can retain a copy of the directory lock until
            // exec. Check immediate reacquisition in a process with no other tests.
            const ISOLATED: &str = "REPORT_FINAL_GROUP_LOCK_TEST";
            const CHECKED: &str = "checked final group checkout handoff";
            if env::var_os(ISOLATED).is_none() {
                let thread = std::thread::current();
                let test = thread.name().ok_or("missing test name")?;
                let result = std::process::Command::new(env::current_exe()?)
                    .args(["--exact", test, "--nocapture"])
                    .env(ISOLATED, "1")
                    .output()?;
                assert!(result.status.success(), "{result:?}");
                assert!(
                    std::str::from_utf8(&result.stdout)?
                        .lines()
                        .any(|line| line.ends_with(CHECKED)),
                    "{result:?}"
                );
                return Ok(());
            }
            let names = vec!["A".to_owned(), "B".to_owned()];
            let fp = "b".repeat(64);
            let planned = json!({"key":KEY,"asset":KEY,"artifact_kind":"report","members":names,"fingerprint":fp});
            let sources: Sources = serde_json::from_value(
                json!({"A":{"source":"A.lean","build":"."},"B":{"source":"B.lean","build":"sub"}}),
            )?;
            let modules = BTreeMap::from([
                (
                    "A".to_owned(),
                    ("a".to_owned(), "A.lean".to_owned(), Value::Null),
                ),
                (
                    "B".to_owned(),
                    ("b".to_owned(), "B.lean".to_owned(), json!("utility")),
                ),
            ]);
            for case in [
                "partial",
                "legacy",
                "complete",
                "empty",
                "members",
                "ascii",
                "lake",
                "cancel",
                "pack",
                "short",
                "digest",
                "header",
                "members-differ",
                "save",
            ] {
                let tmp = tempfile::tempdir()?;
                let root = tmp.path();
                let legacy = if case == "legacy" {
                    let stage = root.join("stage");
                    let runtime = root.join("runtime");
                    fs::create_dir(&stage)?;
                    for name in ["git", "dotnet", "python3"] {
                        std::os::unix::fs::symlink(&runtime, stage.join(name))?;
                    }
                    Some(LegacyStage::open(stage, runtime)?)
                } else {
                    None
                };
                let worker = Worker {
                    companion: root.join("compiler"),
                    bash: if legacy.is_some() {
                        "bash".into()
                    } else {
                        root.join("stage/bash")
                    },
                    legacy,
                    output: root.join("out"),
                    _guard: File::open(root)?,
                };
                let direct = if case == "empty" {
                    json!([])
                } else {
                    json!(["C"])
                };
                let projection: Projection = serde_json::from_value(
                    json!({"targets":{"B":{"report_inputs":direct},"C":{"imports":["D"]}},"reported":{},"utilities":{}}),
                )?;
                let restored = names
                    .iter()
                    .take(if case == "complete" { 2 } else { 1 })
                    .cloned()
                    .collect();
                let facets = Facets::pending(&names, &restored, &projection)?;
                let document = if case == "empty" {
                    r#"{"reports": ["B"], "inputs": ["B"], "prebuilt": true}"#
                } else {
                    r#"{"reports": ["B"], "inputs": ["B", "C"], "prebuilt": true}"#
                };
                let calls = RefCell::new(Vec::new());
                let members_path = RefCell::new(None::<PathBuf>);
                let launch = |cmd: &mut Command,
                              stdin: Option<File>,
                              out: Option<&File>,
                              err: Option<&File>| {
                    assert_eq!(cmd.get_current_dir(), Some(root));
                    let args: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
                    let success = ExitStatus::from_raw(0);
                    let failed = ExitStatus::from_raw(1 << 8);
                    if cmd.get_program() == worker.bash {
                        calls.borrow_mut().push("lake");
                        assert!(stdin.is_none() && out.is_none() && err.is_none());
                        assert_eq!(args.len(), 8);
                        assert_eq!(
                            args[..7],
                            [
                                "tools/scripts/worktree/lean-cache-run.sh",
                                "lake",
                                "-d",
                                "tools/lean-inspector-reg",
                                "script",
                                "run",
                                "leanInspector/shardModuleReports"
                            ]
                        );
                        let request = PathBuf::from(args[7]);
                        assert_eq!(request.file_name().unwrap(), "members.json");
                        assert_eq!(fs::read_to_string(&request)?, document);
                        members_path.replace(Some(request));
                        assert!(final_outputs::lock(root).is_err());
                        assert!(cmd
                            .get_envs()
                            .any(|(k, v)| k == "TRURETURING_REPORT_CHECKOUT_FD"
                                && v.is_some() == (case != "legacy")));
                        return Ok(match case {
                            "lake" => failed,
                            "cancel" => ExitStatus::from_raw(libc::SIGTERM),
                            _ => success,
                        });
                    }
                    assert_eq!(cmd.get_program(), worker.companion);
                    let request: Value = serde_json::from_reader(stdin.unwrap())?;
                    let mut out = out.unwrap();
                    if args == ["report-facet-members"] {
                        calls.borrow_mut().push("members");
                        assert_eq!(request, json!([["B"], direct]));
                        if case == "members" {
                            return Ok(failed);
                        }
                        out.write_all(if case == "ascii" {
                            &[255]
                        } else {
                            document.as_bytes()
                        })?;
                        return Ok(success);
                    }
                    calls.borrow_mut().push("pack");
                    assert_eq!(args, ["pack-report-shard"]);
                    assert!(final_outputs::lock(root).is_err());
                    assert_eq!(request["members"], planned["members"]);
                    assert_eq!(request["root"], json!(root));
                    assert_eq!(request["report_facts"], json!([]));
                    assert_eq!(request["fingerprint"], fp);
                    assert_eq!(
                        request["modules"]["B"],
                        json!({"source":"B.lean","build":"sub","report":true,"report_utility":"utility"})
                    );
                    for flag in [
                        "worker_os_errors",
                        "worker_trace_errors",
                        "worker_zip_errors",
                    ] {
                        assert_eq!(request[flag], true);
                    }
                    if case == "pack" {
                        err.unwrap().write_all(b"failed worker trace")?;
                        serde_json::to_writer(out, &json!({"error":"bad trace"}))?;
                        return Ok(failed);
                    }
                    let output = Path::new(request["output"].as_str().unwrap());
                    assert_eq!(output.file_name().unwrap(), "D5.tar.gz");
                    let other = "a".repeat(64);
                    let mut row = packed(output, if case == "header" { &other } else { &fp })?;
                    match case {
                        "short" => row["bytes"] = json!(1),
                        "digest" => row["sha256"] = json!(other),
                        "members-differ" => row["members"] = json!(["A"]),
                        _ => (),
                    }
                    let dir = root.join(".lake/build");
                    fs::create_dir_all(dir.join("lean-inspector/modules"))?;
                    for name in &names {
                        for path in crate::report_shard::report_outputs(name) {
                            fs::write(dir.join(path), name)?;
                        }
                    }
                    serde_json::to_writer(out, &row)?;
                    Ok(success)
                };
                let group = Group {
                    name: "D5",
                    planned: &planned,
                    sources: &sources,
                    modules: &modules,
                };
                let result = worker.publish_with(
                    root,
                    final_outputs::lock(root)?,
                    group,
                    facets,
                    &mut final_outputs::Outputs::default(),
                    |mut archive| {
                        calls.borrow_mut().push("save");
                        assert_eq!(archive.file.stream_position()?, 0);
                        // No writer lock can outlive packing, even on a full hit.
                        let _available = final_outputs::lock(root)?;
                        if case == "save" {
                            return Err("save refused".into());
                        }
                        assert_eq!(fs::read_dir(&worker.output)?.count(), 0);
                        Ok(())
                    },
                    &launch,
                );
                let mut expected = vec!["members", "lake", "pack", "save"];
                match case {
                    "complete" => {
                        expected.drain(..2);
                    }
                    "legacy" => {
                        expected.remove(0);
                    }
                    "members" | "ascii" => expected.truncate(1),
                    "lake" | "cancel" => expected.truncate(2),
                    "pack" | "short" | "digest" | "header" | "members-differ" => {
                        expected.truncate(3)
                    }
                    _ => (),
                }
                assert_eq!(calls.into_inner(), expected, "{case} {result:?}");
                assert_eq!(
                    result.is_ok(),
                    matches!(case, "partial" | "legacy" | "complete" | "empty"),
                    "{case} {result:?}"
                );
                if case == "pack" {
                    assert!(result
                        .unwrap_err()
                        .to_string()
                        .contains("failed worker trace"));
                }
                assert!(members_path.into_inner().is_none_or(|path| !path.exists()));
                assert!(!worker.output.exists() || fs::read_dir(&worker.output)?.count() == 0);
            }
            println!("{CHECKED}");
            Ok(())
        }

        struct Service {
            scenario: &'static str,
            receipt: Value,
            calls: Vec<String>,
            cached: Cell<bool>,
        }
        fn quota() -> Box<dyn std::error::Error> {
            let mut failure = Failure::http(429);
            failure.inventory_wait = Some(std::time::Duration::from_secs(60));
            Box::new(failure)
        }

        impl Releases for Service {
            fn volume(&mut self, tag: &str, refresh: bool) -> Result<Option<(u64, Catalog)>> {
                self.calls.push(format!("read {tag} {refresh}"));
                if self.scenario == "missing" || tag.ends_with("-part-4") {
                    return Ok(None);
                }
                let mut rows = std::collections::HashMap::new();
                match self.scenario {
                    "full" | "create-quota" => {
                        for i in 0..900 {
                            rows.insert(i.to_string(), Value::Null);
                        }
                    }
                    "starter" => {
                        rows.insert(KEY.into(), json!({"state":"starter"}));
                    }
                    "conflict" => {
                        rows.insert(
                            KEY.into(),
                            json!({"state":"uploaded","name":KEY,"size":1,"digest":"wrong"}),
                        );
                    }
                    "existing" => {
                        rows.insert(KEY.into(), self.receipt.clone());
                    }
                    _ if refresh && self.scenario != "rejected" => {
                        rows.insert(KEY.into(), self.receipt.clone());
                    }
                    _ => (),
                }
                Ok(Some((
                    if refresh && self.scenario == "changed" {
                        8
                    } else {
                        1
                    },
                    rows.into(),
                )))
            }
            fn create(&mut self, tag: &str, page: Value) -> Result<(u64, Catalog)> {
                self.calls.push(format!("create {tag}"));
                assert!(tag.ends_with("-part-4"));
                assert_eq!(page["tag_name"], tag);
                assert_eq!(page["target_commitish"], "a".repeat(40));
                assert_eq!(page["make_latest"], "false");
                if self.scenario == "create-quota" {
                    return Err(quota());
                }
                Ok((4, Catalog::default()))
            }
            fn upload(&mut self, id: u64, name: &str, _: &mut Archive) -> Result<Value> {
                self.calls.push(format!("upload {id} {name}"));
                if self.scenario == "upload-quota" {
                    return Err(quota());
                }
                if matches!(self.scenario, "lost" | "changed" | "rejected") {
                    return Err("upload failed".into());
                }
                Ok(self.receipt.clone())
            }
            fn cache(&self, key: &str, _: &mut Archive) {
                assert_eq!(key, KEY);
                assert!(!self.cached.replace(true));
            }
        }

        #[test]
        fn release_confirmation_precedes_the_optional_cache_and_preserves_physical_tags(
        ) -> Result<()> {
            let source = "a".repeat(40);
            let version = format!("lean-modules-{source}-report");
            let dest = Destination {
                source,
                version: version.clone(),
                lane: 2,
                width: 5,
            };
            assert_eq!(super::super::overflow(2, 5, 1), Some(9));
            assert_eq!(super::super::overflow(255, 256, 9997), Some(2559489));
            assert_eq!(super::super::overflow(0, 257, 0), None);
            assert_eq!(super::super::overflow(0, 1, 9998), None);
            let planned = json!({"key":KEY,"asset":KEY,"artifact_kind":"report","members":["A","B"],"fingerprint":"a".repeat(64)});
            for case in [
                "normal",
                "existing",
                "starter",
                "full",
                "lost",
                "rejected",
                "changed",
                "missing",
                "upload-quota",
                "create-quota",
                "conflict",
            ] {
                let dir = tempfile::tempdir()?;
                let path = dir.path().join("archive");
                let row = packed(&path, &"a".repeat(64))?;
                let mut archive = Archive::open(dir, &path, &planned, row)?;
                let receipt = json!({"name":KEY,"state":"uploaded","id":1,"size":archive.bytes,"digest":format!("sha256:{}",archive.sha)});
                let mut remote = Service {
                    scenario: case,
                    calls: vec![],
                    receipt,
                    cached: Cell::new(false),
                };
                let mut wrong = planned.clone();
                wrong["assembly"] = json!("a");
                assert!(dest.save(&mut remote, &wrong, &mut archive).is_err());
                assert!(remote.calls.is_empty());
                let result = dest.save(&mut remote, &planned, &mut archive);
                let success = matches!(case, "normal" | "existing" | "starter" | "full" | "lost");
                assert_eq!(remote.cached.get(), success, "{case} {result:?}");
                let overflow = matches!(case, "full" | "starter" | "create-quota");
                let mut expected = vec![format!("read {version} false")];
                if overflow {
                    expected.push(format!("read {version}-part-4 false"));
                    expected.push(format!("create {version}-part-4"));
                }
                if !matches!(case, "existing" | "conflict" | "missing" | "create-quota") {
                    expected.push(format!("upload {} {KEY}", if overflow { 4 } else { 1 }));
                }
                if matches!(case, "lost" | "changed" | "rejected") {
                    expected.push(format!("read {version} true"));
                }
                assert_eq!(remote.calls, expected, "{case}");
                if success {
                    assert_eq!(
                        result?,
                        if overflow {
                            format!("{version}-part-4")
                        } else {
                            version.clone()
                        }
                    );
                } else {
                    assert!(result.is_err());
                }
            }
            Ok(())
        }
    }
}
