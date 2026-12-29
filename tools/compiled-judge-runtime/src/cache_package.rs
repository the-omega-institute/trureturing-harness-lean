//! Issue only the two cache preparation distributions. The general profiles
//! retain their original launchers and the reader installed by their issuer.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (selected && inputs == 0o644 && driver == 0o755 && runtime == 0o755),
))]
fn layout(selected: bool, inputs: u32, driver: u32, runtime: u32) -> bool {
    selected && inputs == 0o644 && driver == 0o755 && runtime == 0o755
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use release::assemble;

#[cfg(not(verus_keep_ghost))]
mod release {
    use crate::cache_profile::{identify, manifest, Profile, SHELL};
    use crate::issued_inputs::original;
    use crate::native::{package_runtime, write_blob, Result, RUNTIME};
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{fs, os::unix::fs::PermissionsExt, path::Path};

    const WORK: &str = "tools/lean-inspector/cache_build_work_inputs.py";
    const PREPARE: &str = "tools/lean-inspector/cache_prepare_inputs.py";
    const OLD_DRIVER: &str = "tools/lean-inspector/cache_prepare_native.py";

    pub(crate) fn assemble(
        issued: &Path,
        binary: &Path,
        output: &Path,
        platform: &str,
    ) -> Result<()> {
        let (work, prepare) = match platform {
            "linux-x86_64" => (
                "82dc5c5c4fbe3522c3d8c91fac674a23384b466a6799d5dd0304ab87ab82cfaf",
                "3283439a882bbe09001fbb0e32431046670020d92db5a6c885819ed72de8f592",
            ),
            "linux-aarch64" => (
                "277ac38ac1670477fb7a46fa28f44c84a0f09bd36a942ed29613589fcbf674d1",
                "0b35eb5535373f7296f7c7b22ba5b0441c6271188297437dfef3052509f1b105",
            ),
            "macos-aarch64" => (
                "60655423b6f357209059d6dd028ddbe4f5dafde87c1a8969ec100ecf2b60efd0",
                "6c238fb7625f486625097b7ade8c6f3555593bc9409b015df920cd79123549b4",
            ),
            _ => return Err("unsupported preparation platform".into()),
        };
        if output.try_exists()? {
            return Err("preparation output already exists".into());
        }
        let meta = fs::symlink_metadata(binary)?;
        if !crate::executable(meta.is_file(), meta.permissions().mode()) {
            return Err("expected an executable preparation launcher".into());
        }
        let launcher = fs::read(binary)?;
        let temp = tempfile::tempdir_in(output.parent().ok_or("missing output parent")?)?;
        let ready = temp.path().join("ready");
        fs::create_dir(&ready)?;
        for (version, profile, digest, input) in [
            ("273", Profile::Work, work, WORK),
            ("157", Profile::Prepare, prepare, PREPARE),
        ] {
            let name = format!("from.{version}.tar.gz");
            let mut files = original(&issued.join(&name), digest)?;
            let selection = identify(files.contains_key(WORK), files.contains_key(PREPARE));
            let (caller, mode) = files.remove(input).ok_or("missing preparation inputs")?;
            let (_, old_mode) = files
                .remove(OLD_DRIVER)
                .ok_or("missing regeneration source")?;
            // Neither shell driver is used by either preparation profile.
            files.remove(SHELL).ok_or("missing cache launcher")?;
            files
                .remove(crate::native::BUILD_LAUNCHER)
                .ok_or("missing build launcher")?;
            let (paths, _) = files
                .get_mut("runtime-files.txt")
                .ok_or("missing source manifest")?;
            if paths != include_bytes!("../runtime-files.txt") {
                return Err("unexpected cache preparation manifest".into());
            }
            *paths = manifest().into_bytes();
            let (_, runtime_mode) = files.remove(RUNTIME).ok_or("missing original launcher")?;
            if !super::layout(selection == Some(profile), mode, old_mode, runtime_mode) {
                return Err("unexpected cache preparation layout".into());
            }
            // Bind callbacks to the selected, immutable input set without
            // installing or rewriting either retired Python driver.
            let data = format!(
                "{{\"profile\":\"from.{version}\",\"inputs_sha256\":\"{:x}\"}}\n",
                Sha256::digest(caller)
            );
            let (metadata, _) = files
                .get_mut("provenance.json")
                .ok_or("missing provenance")?;
            let mut info: Value = serde_json::from_slice(metadata)?;
            info.as_object_mut()
                .ok_or("missing provenance object")?
                .remove("build_launcher");
            let revision = info["cache_regeneration"]["revision"]
                .as_str()
                .ok_or("missing driver revision")?;
            info["cache_regeneration"] = json!({
                "base_revision": revision, "archive_sha256": digest,
                "profile": format!("0.1.0-alpha.66.pr.839.from.{version}"),
                "inputs": profile.inputs(), "inputs_sha256": format!("{:x}", Sha256::digest(data.as_bytes())),
                "launcher": RUNTIME, "launcher_sha256": format!("{:x}", Sha256::digest(&launcher)),
                "command": "regenerate"
            });
            *metadata = serde_json::to_vec_pretty(&info)?;
            metadata.push(b'\n');
            let payload = tempfile::tempdir_in(temp.path())?;
            for (path, (bytes, permissions)) in files {
                write_blob(&payload.path().join(path), &bytes, permissions)?;
            }
            write_blob(
                &payload.path().join(profile.inputs()),
                data.as_bytes(),
                mode,
            )?;
            write_blob(&payload.path().join(RUNTIME), &launcher, runtime_mode)?;
            package_runtime(payload.path(), &ready.join(name), &launcher)?;
        }
        fs::rename(ready, output)?;
        Ok(())
    }

    #[test]
    fn issuer_checks_the_selection_and_each_original_mode() {
        assert!(super::layout(true, 0o644, 0o755, 0o755));
        assert!(!super::layout(false, 0o644, 0o755, 0o755));
        assert!(!super::layout(true, 0o755, 0o755, 0o755));
        assert!(!super::layout(true, 0o644, 0o644, 0o755));
        assert!(!super::layout(true, 0o644, 0o755, 0o644));
    }
}
