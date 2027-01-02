//! Install selected members of an authenticated Report cache unit.
#![cfg(not(verus_keep_ghost))]
use crate::{report_shard, report_source, report_trace};
use serde_json::{from_value, to_value, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    os::unix::fs::PermissionsExt,
    path::Path,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
type Modules = BTreeMap<String, (String, Value)>;
type Names = BTreeSet<String>;

#[derive(Debug)]
pub(super) struct Cancelled;

impl std::fmt::Display for Cancelled {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("Report installation cancelled")
    }
}
impl std::error::Error for Cancelled {}

// A bind mount may have the same device number but still reject hard links.
#[cfg(target_os = "linux")]
fn mount_id(path: &Path) -> Option<u64> {
    use rustix::fs::{statx, AtFlags, StatxFlags, CWD};
    let fields = StatxFlags::MNT_ID;
    let info = statx(CWD, path, AtFlags::SYMLINK_NOFOLLOW, fields).ok()?;
    (info.stx_mask & fields.bits() != 0).then_some(info.stx_mnt_id)
}

// A controller-owned directory outlives a terminated reader. Standalone
// callers still stage directly beside the build for same-device hard links.
fn staging_parent<'a>(lake: &'a Path, scratch: &'a Path) -> &'a Path {
    staging_parent_with(
        lake,
        scratch,
        #[cfg(target_os = "linux")]
        mount_id,
    )
}

fn staging_parent_with<'a>(
    lake: &'a Path,
    scratch: &'a Path,
    #[cfg(target_os = "linux")] mount_id: impl Fn(&Path) -> Option<u64>,
) -> &'a Path {
    use std::os::unix::fs::MetadataExt;
    let Some(name) = scratch.file_name() else {
        return lake;
    };
    let direct = lake.is_absolute()
        && lake.join(name).as_os_str() == scratch.as_os_str()
        && lake
            .canonicalize()
            .is_ok_and(|path| path.as_os_str() == lake.as_os_str());
    let named = scratch.to_str().is_some()
        && name
            .as_encoded_bytes()
            .strip_prefix(b"report-unit-session-")
            .is_some_and(|suffix| !suffix.is_empty());
    if !direct || !named {
        return lake;
    }
    let (Ok(session), Ok(parent)) = (fs::symlink_metadata(scratch), fs::symlink_metadata(lake))
    else {
        return lake;
    };
    let private = parent.is_dir()
        && session.is_dir()
        && session.mode() & 0o7777 == 0o700
        && session.uid() == rustix::process::geteuid().as_raw();
    let linkable = session.dev() == parent.dev();
    #[cfg(target_os = "linux")]
    let linkable = linkable && mount_id(lake).is_some_and(|id| mount_id(scratch) == Some(id));
    if super::unit_owners::use_session(direct, named, private, linkable) {
        scratch
    } else {
        lake
    }
}

pub(super) struct Installer<'a> {
    root: &'a Path,
    modules: &'a Modules,
    trusted: bool,
    projections: bool,
    reader: Option<report_trace::Reader>,
    guarded: bool,
    // On cancellation the installer outlives the private downloads. Keep
    // the signal pending until those files and the reader have been reaped.
    cancelled: Option<report_shard::InstallMask>,

    scratch: std::path::PathBuf,
    destination: Option<&'a Path>,
    candidates: Names,
}

impl<'a> Installer<'a> {
    pub(super) fn new(
        root: &'a Path,
        modules: &'a Modules,
        trusted: bool,
        projections: bool,
    ) -> Self {
        Self {
            root,
            modules,
            trusted,
            projections,
            reader: None,
            scratch: std::env::temp_dir(),
            destination: None,
            candidates: Names::new(),
            guarded: false,
            cancelled: None,
        }
    }

    pub(super) fn protected(root: &'a Path, modules: &'a Modules, trusted: bool) -> Self {
        Self {
            guarded: true,
            ..Self::new(root, modules, trusted, false)
        }
    }

    // A historical owner is verified in an isolated destination. A published
    // Report can also contribute proof material without replacing a local ZIP.
    pub(super) fn at(
        root: &'a Path,
        destination: &'a Path,
        modules: &'a Modules,
        trusted: bool,
        projections: bool,
        candidates: Names,
    ) -> Result<Self> {
        if !candidates.is_empty() && (trusted || !projections) {
            return Err("projection candidates require authenticated report shards".into());
        }
        Ok(Self {
            destination: Some(destination),
            candidates,
            guarded: true,
            ..Self::new(root, modules, trusted, projections)
        })
    }

    pub(super) fn stop_reader(&mut self) {
        if let Some(mut reader) = self.reader.take() {
            reader.stop();
        }
    }

    pub(super) fn install(
        &mut self,
        path: &Path,
        unit: &Value,
        receipt: &Value,
        wanted: &Names,
    ) -> Result<Names> {
        self.install_with(path, unit, receipt, wanted, report_trace::read_with_mask)
    }

    fn install_with(
        &mut self,
        path: &Path,
        unit: &Value,
        receipt: &Value,
        wanted: &Names,
        read: impl FnOnce(
            &mut Option<report_trace::Reader>,
            Value,
            Option<&report_shard::InstallMask>,
        ) -> Result<Value>,
    ) -> Result<Names> {
        // Protected workers own a single mask through Lake waits, hard links,
        // rollback and destruction of the stage. Do not mask the download.
        let mask = self
            .guarded
            .then(report_shard::InstallMask::block)
            .transpose()?;
        let result = self.staged(
            path,
            unit,
            receipt,
            wanted,
            mask.as_ref(),
            |reader, request| read(reader, request, mask.as_ref()),
        );
        if mask.as_ref().is_some_and(|m| m.check().is_err()) {
            self.stop_reader();
            self.cancelled = mask;
            return Err(Cancelled.into());
        }
        result
    }

    fn staged(
        &mut self,
        path: &Path,
        unit: &Value,
        receipt: &Value,
        wanted: &Names,
        mask: Option<&report_shard::InstallMask>,
        read: impl FnOnce(&mut Option<report_trace::Reader>, Value) -> Result<Value>,
    ) -> Result<Names> {
        if !wanted.iter().all(|name| self.modules.contains_key(name)) {
            return Err("requested report is outside the checkout".into());
        }
        let live = self.root.join(".lake/build");
        let destination = self.destination.unwrap_or(&live);
        let lake = destination
            .parent()
            .ok_or("missing Report destination parent")?;
        if !self.root.is_absolute()
            || !destination.is_absolute()
            || lake.is_symlink()
            || destination.is_symlink()
        {
            return Err("unsafe report destination".into());
        }
        fs::create_dir_all(lake)?;
        let temporary = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(staging_parent(lake, &self.scratch))?;
        let stage = temporary.path().join("verified");

        // Verify the entire indexed unit, extracting only the requested reports.
        let request = to_value((
            std::path::absolute(path)?,
            &receipt["bytes"],
            &receipt["sha256"],
            &unit["fingerprint"],
            &unit["members"],
            wanted,
            &stage,
        ))?;
        let shard = if self.candidates.is_empty() {
            report_shard::verify(request, false)
        } else {
            report_shard::verify(to_value((request, &self.candidates))?, true)
        }
        .map_err(|_| "invalid report shard")?;
        let selected: Names;
        let wanted = if self.candidates.is_empty() {
            wanted
        } else {
            selected = wanted.difference(&self.candidates).cloned().collect();
            &selected
        };
        let inventory = shard["members"]
            .as_object()
            .filter(|groups| groups.keys().eq(wanted.iter()))
            .ok_or("invalid report shard")?;

        let restored = if wanted.is_empty() {
            Names::new()
        } else {
            let request = to_value((&stage, destination, wanted, self.trusted))?;
            let plan =
                report_trace::inspect(request).map_err(|_| "invalid Lake report trace or hash")?;
            let [hashes, local, invalid]: [Value; 3] = from_value(plan)?;
            let expected = hashes
                .as_object()
                .ok_or("invalid Lake report trace or hash")?;
            if !self.trusted && !expected.keys().eq(wanted.iter()) {
                return Err("incomplete Lake report trace plan".into());
            }
            for name in expected.keys() {
                let (source, utility) = self
                    .modules
                    .get(name)
                    .ok_or("requested report is outside the checkout")?;
                let archive = stage
                    .join("lean-inspector/modules")
                    .join(format!("{name}.zip"));
                let binding = to_value((self.root, archive, name, source, utility))?;
                if !report_source::verify(binding).unwrap_or(false) {
                    return Err(
                        "report differs from its current source, obligation or production origin"
                            .into(),
                    );
                }
            }

            // Trusted units can still require readings for conflicting local traces.
            let request = to_value((self.root, &stage, &destination, hashes, local, invalid))?;
            let bad = read(&mut self.reader, request)
                .ok()
                .filter(Value::is_array)
                .ok_or("artifact differs from its Lake trace")?;
            let mode = match mask {
                Some(mask) => report_shard::Install::Final(mask),
                None => report_shard::Install::Apply,
            };
            let groups: BTreeMap<String, Names> = from_value(Value::Object(inventory.clone()))?;
            report_shard::install_groups(destination, &stage, groups, &from_value(bad)?, mode)
                .ok()
                .and_then(|names| from_value(names).ok())
                .filter(|names: &Names| names.is_subset(wanted))
                .ok_or("invalid report installation")?
        };

        // Proofs cover the selection even when a local conflict excluded a member.
        if self.projections {
            let proofs = shard["proofs"].as_object().ok_or("invalid report shard")?;
            if !self.candidates.is_empty() || !proofs.is_empty() {
                let evidence = to_value((&stage, destination, &self.candidates, proofs))?;
                if report_shard::project(evidence).ok() != Some(Value::Bool(true)) {
                    return Err("cannot stage report projection evidence".into());
                }
            }
        }
        temporary.close()?;
        Ok(restored)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use flate2::{Compression, GzBuilder};
    use serde_json::json;
    use sha2::{Digest, Sha256};
    use std::{
        io::{Cursor, Write},
        os::unix::fs::symlink,
        path::PathBuf,
    };
    use zip::{write::SimpleFileOptions, ZipWriter};

    const HASH: &str = "0123456789abcdef";
    const MODULES: &str = ".lake/build/lean-inspector/modules";
    const PROOFS: &str = ".lake/build/lean-inspector/report-candidates";

    fn source_zip() -> Result<Vec<u8>> {
        let raw = crate::inspector_rows::canonical_bytes(
            &mut json!({
                "schema":"stratalint-raw-lean-report-v4",
                "modules":[{"module":"A","imports":[],"declarations":[],"source_path":"A.lean",
                    "source_sha256":format!("sha256:{:x}", Sha256::digest(b"source"))}]
            }),
            &[],
        )?;
        let origin = json!({
            "module":"A","report_sha256": format!("{:x}", Sha256::digest(&raw)),
            "producer_sources_sha256":"a".repeat(64),"inspector_executable_sha256":"b".repeat(64),
            "input_projection":{"module":"A","schema":"stratalint-judge-input-projection-v1","inputs":[]}
        });
        let materials = ZipWriter::new(Cursor::new(Vec::new()))
            .finish()?
            .into_inner();
        let mut zip = ZipWriter::new(Cursor::new(Vec::new()));
        for (suffix, body) in [
            ("", raw),
            (".materials.zip", materials),
            (".provenance.json", serde_json::to_vec(&origin)?),
        ] {
            zip.start_file(
                format!("raw-lean-report.json{suffix}"),
                SimpleFileOptions::default().compression_method(zip::CompressionMethod::Stored),
            )?;
            zip.write_all(&body)?;
        }
        Ok(zip.finish()?.into_inner())
    }

    fn shard(root: &Path, archive: &[u8], omit_last: bool) -> Result<(PathBuf, Value, Value)> {
        let fingerprint = "f".repeat(64);
        let gzip = GzBuilder::new()
            .filename(fingerprint.as_bytes())
            .write(Vec::new(), Compression::fast());
        let mut tar = tar::Builder::new(gzip);
        let mut append = |path: &str, bytes: &[u8]| -> Result<()> {
            let mut header = tar::Header::new_ustar();
            header.set_mode(0o644);
            header.set_size(bytes.len() as u64);
            tar.append_data(&mut header, path, bytes)?;
            Ok(())
        };
        let paths = |name: &str| {
            ["", ".hash", ".trace"].map(|s| format!("lean-inspector/modules/{name}.zip{s}"))
        };
        let manifest = json!({
            "A":{"build":".","report":true,"paths":paths("A"),"classification":{"kind":"first"}},
            "B":{"build":".","report":true,"paths":paths("B"),"classification":{"kind":"second"}}
        });
        append("shard-members.json", &serde_json::to_vec(&manifest)?)?;
        let trace = serde_json::to_vec(&json!({"depHash":HASH,"outputs":format!("{HASH}.zip")}))?;
        for name in ["A", "B"] {
            let [zip, hash, file] = paths(name);
            append(&zip, archive)?;
            append(&hash, HASH.as_bytes())?;
            if name != "B" || !omit_last {
                append(&file, &trace)?;
            }
        }
        let bytes = tar.into_inner()?.finish()?;
        let unit = json!({"id":"1".repeat(64),"members":["A","B"],"fingerprint":fingerprint});
        let receipt = json!({"bytes":bytes.len(),"sha256":format!("{:x}", Sha256::digest(&bytes))});
        let path = root.join("unit.tar.gz");
        fs::write(&path, bytes)?;
        Ok((path, unit, receipt))
    }

    fn unexpected_read(
        _: &mut Option<report_trace::Reader>,
        _: Value,
        _: Option<&report_shard::InstallMask>,
    ) -> Result<Value> {
        panic!("unexpected Lake hash request")
    }

    fn check_cleanup(root: &Path, installed: bool) -> Result<()> {
        let entries = fs::read_dir(root.join(".lake"))?
            .map(|entry| entry.map(|e| e.path()))
            .collect::<std::io::Result<Vec<_>>>()?;
        let build = installed.then(|| root.join(".lake/build"));
        assert_eq!(entries, build.into_iter().collect::<Vec<_>>());
        Ok(())
    }

    #[test]
    fn untrusted_source_precedes_hashes_and_failed_reads_leave_no_files() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let zip = source_zip()?;
        let (path, unit, receipt) = shard(root, &zip, false)?;
        let wanted = Names::from(["A".into()]);
        let modules = Modules::from([("A".into(), ("A.lean".into(), Value::Null))]);
        let mut installer = Installer::new(root, &modules, false, false);
        fs::write(root.join("A.lean"), "changed")?;
        let error = installer
            .install_with(&path, &unit, &receipt, &wanted, unexpected_read)
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "report differs from its current source, obligation or production origin"
        );
        check_cleanup(root, false)?;

        fs::write(root.join("A.lean"), "source")?;
        let claim = json!({"resultModule":"A","modulePath":"A.lean"});
        let bound = Modules::from([("A".into(), ("A.lean".into(), claim))]);
        let mismatch = Installer::new(root, &bound, false, false)
            .install_with(&path, &unit, &receipt, &wanted, unexpected_read)
            .unwrap_err();
        assert_eq!(mismatch.to_string(), error.to_string());
        check_cleanup(root, false)?;

        for fail in [true, false] {
            let result =
                installer.install_with(&path, &unit, &receipt, &wanted, |_, request, _| {
                    let stage = PathBuf::from(request[1].as_str().unwrap());
                    let private = stage.parent().unwrap();
                    assert_eq!(private.parent(), Some(root.join(".lake").as_path()));
                    assert_eq!(fs::metadata(private)?.permissions().mode() & 0o077, 0);
                    assert_eq!(
                        request,
                        json!([root,stage,root.join(".lake/build"),{"A":HASH},[],[]])
                    );
                    assert_eq!(fs::read(stage.join("lean-inspector/modules/A.zip"))?, zip);
                    assert!(!stage.join("lean-inspector/modules/B.zip").exists());
                    if fail {
                        return Err("failed hash exchange".into());
                    }
                    Ok(json!([]))
                });
            if fail {
                assert_eq!(
                    result.unwrap_err().to_string(),
                    "artifact differs from its Lake trace"
                );
            } else {
                assert_eq!(result?, wanted);
            }
            check_cleanup(root, !fail)?;
        }
        assert_eq!(fs::read(root.join(MODULES).join("A.zip"))?, zip);
        assert!(!root.join(PROOFS).exists());
        Ok(())
    }

    #[test]
    fn trusted_restore_keeps_conflicts_and_projects_all_selected_proofs() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let (path, unit, receipt) = shard(root, b"cached", false)?;
        let wanted = Names::from(["A".into(), "B".into()]);
        let modules = Modules::from([
            ("A".into(), ("A.lean".into(), Value::Null)),
            ("B".into(), ("B.lean".into(), Value::Null)),
        ]);
        let mut installer = Installer::new(root, &modules, true, true);
        let live = root.join(MODULES);
        fs::create_dir_all(&live)?;
        fs::write(live.join("B.zip.trace"), "{}")?;
        let read = |_: &mut Option<report_trace::Reader>,
                    request: Value,
                    _: Option<&report_shard::InstallMask>|
         -> Result<Value> {
            assert_eq!(request[3], json!({}));
            assert_eq!(request[4], json!(["B"]));
            assert_eq!(request[5], json!(["B"]));
            Ok(json!(["B"]))
        };
        // Evidence follows the file commit. A refused projection must not undo it.
        symlink(root, root.join(PROOFS))?;
        let error = installer
            .install_with(&path, &unit, &receipt, &wanted, read)
            .unwrap_err();
        assert_eq!(error.to_string(), "cannot stage report projection evidence");
        assert_eq!(fs::read(live.join("A.zip"))?, b"cached");
        assert!(!root.join("A.classification.json").exists());
        check_cleanup(root, true)?;

        fs::remove_file(root.join(PROOFS))?;
        let restored = installer.install_with(&path, &unit, &receipt, &wanted, read)?;
        assert_eq!(restored, Names::from(["A".into()]));
        assert_eq!(fs::read(live.join("B.zip.trace"))?, b"{}");
        assert!(!live.join("B.zip").exists());
        assert!(!live.join("B.zip.hash").exists());
        for (name, kind) in [("A", "first"), ("B", "second")] {
            let proof = root
                .join(PROOFS)
                .join(format!("{name}.classification.json"));
            assert_eq!(
                serde_json::from_slice::<Value>(&fs::read(proof)?)?,
                json!({"kind":kind})
            );
            assert!(!root.join(PROOFS).join(format!("{name}.zip")).exists());
        }
        check_cleanup(root, true)
    }

    #[test]
    fn reject_missing_modules_unsafe_destinations_and_incomplete_units() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let (path, unit, receipt) = shard(root, b"cached", false)?;
        let wanted = Names::from(["A".into()]);
        let modules = Modules::from([("A".into(), ("A.lean".into(), Value::Null))]);
        let mut installer = Installer::new(root, &modules, true, false);
        let mut reject = |unit: &Value, names: &Names| {
            installer
                .install_with(&path, unit, &receipt, names, unexpected_read)
                .unwrap_err()
                .to_string()
        };
        assert_eq!(
            reject(&unit, &Names::from(["B".into()])),
            "requested report is outside the checkout"
        );
        let lake = root.join(".lake");
        assert!(!lake.exists());
        for link in [&lake, &lake.join("build")] {
            symlink(root, link)?;
            assert_eq!(reject(&unit, &wanted), "unsafe report destination");
            fs::remove_file(link)?;
            fs::create_dir_all(&lake)?;
        }
        assert_eq!(reject(&unit, &Names::new()), "invalid report shard");
        let mut wrong = unit.clone();
        wrong["fingerprint"] = json!("e".repeat(64));
        assert_eq!(reject(&wrong, &wanted), "invalid report shard");
        let mut bad = receipt.clone();
        bad["sha256"] = json!("0".repeat(64));
        let error = installer
            .install_with(&path, &unit, &bad, &wanted, unexpected_read)
            .unwrap_err();
        assert_eq!(error.to_string(), "invalid report shard");
        // A is complete, but the indexed companion lacks its final file.
        let (path, unit, receipt) = shard(root, b"cached", true)?;
        let error = installer
            .install_with(&path, &unit, &receipt, &wanted, unexpected_read)
            .unwrap_err();
        assert_eq!(error.to_string(), "invalid report shard");
        check_cleanup(root, false)
    }
    #[test]
    fn final_cache_interrupt_cleans_the_staging_tree_before_delivery() -> Result<()> {
        use std::os::unix::process::ExitStatusExt;
        use std::process::Command;
        const CASE: &str = "REPORT_FINAL_CACHE_ABORT_AT";
        if let Ok(at) = std::env::var(CASE) {
            let root = std::env::current_dir()?;
            let signal = if at.starts_with("int") {
                libc::SIGINT
            } else {
                libc::SIGTERM
            };
            fs::write(root.join("A.lean"), "source")?;
            let modules = Modules::from([("A".into(), ("A.lean".into(), Value::Null))]);
            let wanted = Names::from(["A".into()]);
            let mut installer = Installer::protected(&root, &modules, false);
            let downloads = tempfile::Builder::new()
                .prefix("downloads-")
                .tempdir_in(&root)?;
            let (path, unit, receipt) = shard(downloads.path(), &source_zip()?, false)?;
            let cancel = move || {
                fs::write("interrupted", []).unwrap();
                // SAFETY: deliver to this test thread in the isolated child.
                assert_eq!(unsafe { libc::raise(signal) }, 0);
            };
            if at.ends_with("link") {
                assert!(report_shard::AFTER_LINK.set(Box::new(cancel)).is_ok());
            }
            let result = installer.install_with(&path, &unit, &receipt, &wanted, |_, _, mask| {
                assert!(mask.is_some());
                if at.ends_with("lake") {
                    cancel()
                }
                Ok(json!([]))
            });
            assert!(result.unwrap_err().is::<Cancelled>());
            drop(downloads);
            drop(installer);
            panic!("lost termination");
        }
        for at in ["term-lake", "term-link", "int-lake", "int-link"] {
            let dir = tempfile::tempdir()?;
            let root = dir.path();
            let test = "report_cache::unit_install::tests::final_cache_interrupt_cleans_the_staging_tree_before_delivery";
            let status = Command::new(std::env::current_exe()?)
                .args(["--exact", test])
                .env(CASE, at)
                .current_dir(root)
                .status()?;
            let signal = if at.starts_with("int") {
                libc::SIGINT
            } else {
                libc::SIGTERM
            };
            assert_eq!(status.signal(), Some(signal), "{at}");
            assert!(!fs::read_dir(root)?.any(|entry| entry
                .unwrap()
                .file_name()
                .to_string_lossy()
                .starts_with("downloads-")));
            assert!(root.join("interrupted").exists());
            assert!(!root.join(MODULES).join("A.zip").exists());
            for entry in fs::read_dir(root.join(".lake"))? {
                assert_eq!(entry?.file_name(), "build", "{at} left its stage");
            }
        }
        Ok(())
    }

    fn create_private_staging_dir(path: PathBuf) -> Result<PathBuf> {
        fs::create_dir(&path)?;
        fs::set_permissions(&path, fs::Permissions::from_mode(0o700))?;
        Ok(path)
    }

    #[test]
    fn install_stages_in_the_controller_session_and_cleans_failed_reads() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().canonicalize()?;
        let lake = create_private_staging_dir(root.join(".lake"))?;
        let scratch = create_private_staging_dir(lake.join("report-unit-session-valid"))?;
        let (path, unit, receipt) = shard(&root, &source_zip()?, false)?;
        fs::write(root.join("A.lean"), "source")?;
        let modules = Modules::from([("A".into(), ("A.lean".into(), Value::Null))]);
        let mut installer = Installer::new(&root, &modules, false, false);
        assert_eq!(installer.scratch, std::env::temp_dir());
        installer.scratch = scratch.clone();
        let mut seen = false;
        let result = installer.install_with(
            &path,
            &unit,
            &receipt,
            &Names::from(["A".into()]),
            |_, request, mask| {
                assert!(mask.is_none());
                let stage = Path::new(request[1].as_str().unwrap());
                assert_eq!(stage.parent().unwrap().parent(), Some(scratch.as_path()));
                assert!(stage.join("lean-inspector/modules/A.zip").is_file());
                seen = true;
                Err("failed hash exchange".into())
            },
        );
        assert!(seen);
        assert!(fs::read_dir(scratch)?.next().is_none());
        assert_eq!(
            result.unwrap_err().to_string(),
            "artifact differs from its Lake trace"
        );
        assert!(!root.join(".lake/build").exists());
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn same_device_requires_the_same_known_mount() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let lake = create_private_staging_dir(dir.path().canonicalize()?.join(".lake"))?;
        let scratch = create_private_staging_dir(lake.join("report-unit-session-valid"))?;
        for (parent, child) in [
            (Some(8), Some(9)),
            (Some(8), None),
            (None, Some(9)),
            (None, None),
        ] {
            let selected = staging_parent_with(&lake, &scratch, |path| {
                if path == lake {
                    parent
                } else {
                    assert_eq!(path, scratch);
                    child
                }
            });
            assert_eq!(selected, lake);
        }
        assert_eq!(staging_parent_with(&lake, &scratch, |_| Some(8)), scratch);
        Ok(())
    }

    #[cfg(target_os = "linux")]
    #[test]
    fn reject_non_utf8_session_paths_before_batch_encoding() -> Result<()> {
        use std::os::unix::ffi::OsStrExt;
        let dir = tempfile::tempdir()?;
        let lake = create_private_staging_dir(dir.path().canonicalize()?.join(".lake"))?;
        let name = std::ffi::OsStr::from_bytes(b"report-unit-session-\xff");
        let scratch = create_private_staging_dir(lake.join(name))?;
        assert_eq!(staging_parent(&lake, &scratch), lake);
        Ok(())
    }

    #[test]
    fn staging_parent_requires_an_exact_direct_session_child_path() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().canonicalize()?;
        let lake = create_private_staging_dir(root.join(".lake"))?;
        let name = "report-unit-session-valid";
        create_private_staging_dir(lake.join(name))?;
        create_private_staging_dir(lake.join("nested"))?;
        let nested = create_private_staging_dir(lake.join("nested").join(name))?;
        let other_lake = create_private_staging_dir(root.join(".lake-other"))?;
        let outside = create_private_staging_dir(other_lake.join(name))?;
        let bare_prefix = create_private_staging_dir(lake.join("report-unit-session-"))?;
        let wrong_prefix = create_private_staging_dir(lake.join("other-report-unit-session-a"))?;
        let mut duplicate_separator = lake.as_os_str().to_os_string();
        duplicate_separator.push(format!("//{name}"));

        for scratch in [
            PathBuf::new(),
            PathBuf::from(name),
            lake.clone(),
            nested,
            outside,
            bare_prefix,
            wrong_prefix,
            lake.join("report-unit-session-missing"),
            lake.join(format!("./{name}")),
            lake.join(format!("nested/../{name}")),
            lake.join(format!("{name}/.")),
            lake.join(format!("{name}/")),
            PathBuf::from(duplicate_separator),
        ] {
            assert_eq!(
                staging_parent(&lake, &scratch),
                lake.as_path(),
                "{scratch:?}"
            );
        }

        for alias in [lake.join("."), lake.join("../.lake")] {
            let scratch = alias.join(name);
            assert_eq!(
                staging_parent(&alias, &scratch).as_os_str(),
                alias.as_os_str(),
                "{scratch:?}"
            );
        }
        Ok(())
    }

    #[test]
    fn staging_parent_rejects_links_files_and_wrong_modes() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().canonicalize()?;
        let lake = create_private_staging_dir(root.join(".lake"))?;
        let name = "report-unit-session-real";
        let scratch = create_private_staging_dir(lake.join(name))?;

        let link = lake.join("report-unit-session-link");
        symlink(&scratch, &link)?;
        assert_eq!(staging_parent(&lake, &link), lake.as_path());

        let linked_lake = root.join("linked-lake");
        symlink(&lake, &linked_lake)?;
        assert_eq!(
            staging_parent(&linked_lake, &linked_lake.join(name)),
            linked_lake.as_path()
        );

        let file = lake.join("report-unit-session-file");
        fs::write(&file, b"")?;
        fs::set_permissions(&file, fs::Permissions::from_mode(0o700))?;
        assert_eq!(staging_parent(&lake, &file), lake.as_path());

        for mode in [0o500, 0o710, 0o701, 0o1700] {
            fs::set_permissions(&scratch, fs::Permissions::from_mode(mode))?;
            assert_eq!(
                staging_parent(&lake, &scratch),
                lake.as_path(),
                "mode {mode:o}"
            );
        }
        Ok(())
    }

    #[test]
    fn staging_parent_keeps_concurrent_session_cleanup_isolated() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let lake = create_private_staging_dir(dir.path().canonicalize()?.join(".lake"))?;
        let first = create_private_staging_dir(lake.join("report-unit-session-first"))?;
        let second = create_private_staging_dir(lake.join("report-unit-session-second"))?;
        let (first_stage, second_stage) = std::thread::scope(|scope| {
            let first_stage = scope.spawn(|| tempfile::tempdir_in(staging_parent(&lake, &first)));
            let second_stage = scope.spawn(|| tempfile::tempdir_in(staging_parent(&lake, &second)));
            (first_stage.join().unwrap(), second_stage.join().unwrap())
        });
        let first_stage = first_stage?;
        let second_stage = second_stage?;
        assert_eq!(first_stage.path().parent(), Some(first.as_path()));
        assert_eq!(second_stage.path().parent(), Some(second.as_path()));

        // Simulate host cleanup when the first worker's TempDir destructor cannot run.
        let first_stage = first_stage.keep();
        fs::remove_dir_all(&first)?;
        assert!(!first_stage.exists());
        assert!(second_stage.path().is_dir());
        assert_eq!(staging_parent(&lake, &first), lake.as_path());
        assert_eq!(staging_parent(&lake, &second), second.as_path());
        Ok(())
    }
}
