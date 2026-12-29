//! Issue only the two cache preparation distributions. The general profiles
//! retain their original launchers and the reader installed by their issuer.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (matches && executable && imports == 1
        && regeneration.0 == 1 && regeneration.1 == 0
        && recording.0 == 1 && recording.1 == 0),
))]
fn layout(
    matches: bool,
    executable: bool,
    imports: usize,
    regeneration: (usize, usize),
    recording: (usize, usize),
) -> bool {
    matches
        && executable
        && imports == 1
        && matches!(regeneration, (1, 0))
        && matches!(recording, (1, 0))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use release::assemble;

#[cfg(not(verus_keep_ghost))]
mod release {
    use crate::cache_profile::{identify, Profile};
    use crate::issued_inputs::original;
    use crate::native::{package_runtime, write_blob, Result, RUNTIME};
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{fs, os::unix::fs::PermissionsExt, path::Path};

    const WORK: &str = "tools/lean-inspector/cache_build_work_inputs.py";
    const PREPARE: &str = "tools/lean-inspector/cache_prepare_inputs.py";
    const OLD_DRIVER: &str = "tools/lean-inspector/cache_prepare_native.py";
    const CALL: &str = "        # A released preparer can coexist with an earlier registered native.py in the host.\n        regeneration_driver = os.environ.get('STRATALINT_LEAN_REGENERATION_DRIVER') or 'tools/lean-inspector/native.py'\n        command.extend([sys.executable, '-B', regeneration_driver, 'regenerate', str(ROOT)])\n";
    const DIRECT: &str = "        command.extend([os.environ['STRATALINT_LEAN_REGENERATION_DRIVER'], 'regenerate', str(ROOT)])\n";

    const IMPORT: &str = "import build_work\n";
    const PYTHON: &str = "    build_work.record(ROOT, logs, work_file, 'programs', 'report')\n";
    const OPTIONAL: &str = "    recorder = os.environ.get('TRURETURING_BUILD_WORK_RECORDER')
    phases = ('programs', 'report')
    if recorder:
        build_work.observations(logs, phases)
        subprocess.run([recorder, 'record-build-work', ROOT, logs, work_file, *phases], check=True)
    else:
        build_work.record(ROOT, logs, work_file, *phases)
";
    const RECORD: &str = "    subprocess.run([os.environ['TRURETURING_BUILD_WORK_RECORDER'], 'record-build-work', ROOT, logs, work_file], check=True)\n";

    fn bind(source: &str, profile: Profile, matches: bool, executable: bool) -> Result<String> {
        let previous = match profile {
            Profile::Work => OPTIONAL,
            Profile::Prepare => PYTHON,
        };
        // The two authenticated inputs differ in how they recorded the same
        // phases. Leave the shared snapshot used by other commands intact.
        let calls =
            |old: &str, new: &str| (source.matches(old).count(), source.matches(new).count());
        if !super::layout(
            matches,
            executable,
            source.matches(IMPORT).count(),
            calls(CALL, DIRECT),
            calls(previous, RECORD),
        ) {
            return Err("unexpected cache preparation layout".into());
        }
        let caller = source
            .replacen(CALL, DIRECT, 1)
            .replacen(IMPORT, "", 1)
            .replacen(previous, RECORD, 1);
        if caller.contains("build_work.") {
            return Err("unexpected remaining work recorder".into());
        }
        Ok(caller)
    }

    // Keep the authenticated sparse and prebuilt paths. The launcher now
    // owns the log directory, clear-before-selection and ordinary compilation.
    // The shared build_inputs.py remains untouched for other commands.
    fn phases(caller: &str) -> Result<String> {
        let mut text = caller.to_owned();
        for (start,end,replacement) in [
            ("def prepare(roots,", "    out = directory / 'programs.stdout.log'",
                "def prepare(roots, directory):\n    commands = [['bash', 'tools/scripts/worktree/lean-cache-run.sh', '--build-report-scope', roots]]\n"),
            ("    work_file.unlink(", "    targets = [':moduleReports']", ""),
            ("    else:\n        prepare('', logs)", "    activity = logs /", ""),
            ("def compile_scope(", "    parser.add_argument('--regenerate'",
                "def main():\n    parser = argparse.ArgumentParser(description=__doc__)\n    parser.add_argument('action', choices=['prepare-cache'])\n"),
            ("    if args.action == 'compile-scope-with-writer':", "if __name__ == '__main__':",
                "    prepare_cache(Path(os.environ['TRURETURING_PREPARE_LOGS']), args.regenerate)\n\n\n"),
        ] {
            let (prefix, rest) = text.split_once(start).ok_or("missing preparation section")?;
            let suffix = rest.find(end).ok_or("incomplete preparation section")?;
            text = format!("{prefix}{replacement}{}", &rest[suffix..]);
        }
        Ok(text.replace("import tempfile\n", ""))
    }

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
            let (_, runtime_mode) = files.remove(RUNTIME).ok_or("missing original launcher")?;
            let data = phases(&bind(
                std::str::from_utf8(&caller)?,
                profile,
                selection == Some(profile),
                old_mode == 0o755 && runtime_mode == 0o755,
            )?)?;
            let (metadata, _) = files
                .get_mut("provenance.json")
                .ok_or("missing provenance")?;
            let mut info: Value = serde_json::from_slice(metadata)?;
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
    fn both_profiles_require_one_regeneration_and_one_recording_call() -> Result<()> {
        let sparse = "sys.executable, '-B', 'tools/lean-inspector/native.py', 'prepare'";
        for (profile, previous, wrong) in [
            (Profile::Work, OPTIONAL, PYTHON),
            (Profile::Prepare, PYTHON, OPTIONAL),
        ] {
            let source = format!("{IMPORT}{sparse}\n{CALL}{previous}");
            assert_eq!(
                bind(&source, profile, true, true)?,
                format!("{sparse}\n{DIRECT}{RECORD}")
            );
            for text in [
                source.replace(CALL, ""),
                source.replace(previous, ""),
                source.replace(previous, wrong),
                source.replace(IMPORT, ""),
                format!("{source}{IMPORT}"),
                format!("{source}{CALL}"),
                format!("{source}{previous}"),
                format!("{source}{wrong}"),
                format!("{source}{DIRECT}"),
                format!("{source}{RECORD}"),
            ] {
                assert!(bind(&text, profile, true, true).is_err());
            }
            assert!(bind(&source, profile, false, true).is_err());
            assert!(bind(&source, profile, true, false).is_err());
        }
        Ok(())
    }
}
