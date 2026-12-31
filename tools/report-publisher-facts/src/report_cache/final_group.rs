//! Generate only the missing Report facets and seal one complete final group.
//! The base reader never owns a producer or a Release writer.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
fn confirmed(same: bool, uploaded: bool, size: u64, expected: u64, digest: bool) -> bool {
    same && uploaded && size == expected && expected > 0 && digest
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{Archive, Destination, Group, Releases, Worker};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        catalog_checkout::Sources, final_outputs, lane_restore::Facets, unit_packing,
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

    // The launcher owns the shared installation guard. The bash shim alone
    // enters the checkout writer lock, including for a prebuilt request.
    pub(crate) struct Worker {
        companion: PathBuf,
        bash: PathBuf,
        output: PathBuf,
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
        scratch: tempfile::TempDir,
    }

    impl Archive {
        fn open(
            scratch: tempfile::TempDir,
            output: &Path,
            planned: &Value,
            response: Value,
        ) -> Result<Self> {
            let sha = field(&response, "sha256")?.to_owned();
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
            if !verified_reader(&file, bytes, &sha)? {
                return Err("local shard differs from its advertised payload".into());
            }
            file.rewind()?;
            Ok(Self {
                file,
                bytes,
                sha,
                scratch,
            })
        }
        fn close(self) -> io::Result<()> {
            drop(self.file);
            self.scratch.close()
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
            if planned["asset"] != key || planned["artifact_kind"] != "report" {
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

    fn run(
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

    impl Worker {
        fn inherited(root: &Path) -> Result<File> {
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
            let stage = PathBuf::from(
                env::var_os("TRURETURING_REPORT_WORKER_STAGE")
                    .ok_or("missing Report worker stage")?,
            );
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
            let companion = runtime.with_file_name("trureturing-compiler-publication");
            let dll = runtime
                .with_file_name("managed")
                .join("StrataLint.Lean.dll");
            if env::var_os("TRURETURING_SHARD_READER_HOST").as_deref() != Some(root.as_os_str())
                || env::var_os("TRURETURING_SHARD_READER_DLL").as_deref() != Some(dll.as_os_str())
                || env::var_os("STRATALINT_LEAN_PRODUCER_DLL").as_deref() != Some(dll.as_os_str())
                || env::var("FULL_BUILD").as_deref() != Ok("1")
                || fs::read_link(stage.join("bash"))? != runtime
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
                bash: stage.join("bash"),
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
            output.rewind()?;
            let mut bytes = Vec::new();
            output.read_to_end(&mut bytes)?;
            if !bytes.is_ascii() {
                return Err("non-ASCII Report member document".into());
            }
            let dir = tempfile::Builder::new()
                .prefix("module-reports-")
                .tempdir()?;
            // The companion owns escaping, ordering, separators and prebuilt.
            fs::write(dir.path().join("members.json"), bytes)?;
            Ok(dir)
        }

        fn generate(&self, root: &Path, dir: tempfile::TempDir, launch: &Launch<'_>) -> Result<()> {
            let status = launch(
                Command::new(&self.bash)
                    .current_dir(root)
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
            group: Group<'_>,
            facets: Option<Facets>,
            outputs: &mut final_outputs::Outputs,
            save: impl FnOnce(&mut Archive) -> Result<R>,
        ) -> Result<R> {
            let mask = InstallMask::block()?;
            let archive = self.publish_with(
                root,
                group,
                facets,
                outputs,
                |archive| {
                    mask.check()?;
                    Ok(archive)
                },
                &|cmd, input, out, err| run(&mask, cmd, input, out, err),
            )?;
            mask.check()?;
            drop(mask);
            let mut archive = archive;
            let receipt = save(&mut archive)?;
            archive.close()?;
            Ok(receipt)
        }

        fn publish_with<R>(
            &self,
            root: &Path,
            group: Group<'_>,
            facets: Option<Facets>,
            outputs: &mut final_outputs::Outputs,
            save: impl FnOnce(Archive) -> Result<R>,
            launch: &Launch<'_>,
        ) -> Result<R> {
            super::produce(
                facets,
                |req| self.members(root, req, launch),
                |dir| self.generate(root, dir, launch),
                || {
                    let guard = final_outputs::lock(root)?;
                    let names = group.modules.keys();
                    let archive = self.pack(root, group, launch)?;
                    outputs.reports(&guard, names)?;
                    Ok(archive)
                },
                save,
            )
        }
    }
}
