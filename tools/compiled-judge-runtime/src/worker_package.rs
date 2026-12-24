//! Assemble a Report worker candidate from local, pinned inputs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Source {
    Runtime,
    Reader,
    Shard,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Source::Runtime) <==> (inspector || (!reader && !shard)),
    (r == Source::Reader) <==> (!inspector && reader),
    (r == Source::Shard) <==> (!inspector && !reader && shard),
))]
pub fn source(inspector: bool, reader: bool, shard: bool) -> Source {
    if inspector {
        Source::Runtime
    } else if reader {
        Source::Reader
    } else if shard {
        Source::Shard
    } else {
        Source::Runtime
    }
}

// Use the same compiler input for the packager and the verification root.
#[cfg_attr(verus_keep_ghost, verus_spec(s => ensures s == include_str!("../report-shard-adapter.py")))]
fn shard_adapter() -> &'static str {
    include_str!("../report-shard-adapter.py")
}

#[cfg(any(test, verus_keep_ghost))]
fn adapter_test() -> &'static str {
    include_str!("../tests/test_report_shard_adapter.py")
}

// The two insertion boundaries refer to the exact reader at REVISION.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> matches_input && functions < dispatch && dispatch < length,
))]
fn reader_layout(matches_input: bool, functions: usize, dispatch: usize, length: usize) -> bool {
    matches_input && functions < dispatch && dispatch < length
}

#[cfg(not(verus_keep_ghost))]
mod worker_package_archive;
#[cfg(not(verus_keep_ghost))]
mod worker_package_policy;
#[cfg(not(verus_keep_ghost))]
mod worker_package_source;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    native::run()
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{reader_layout, source, Source};
    use crate::worker_package_source::{extract, pins::*};
    use crate::{worker_package_archive, worker_package_policy};
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::collections::HashSet;
    use std::env;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitCode, ExitStatus};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    const TOOLS: &str = "https://github.com/the-omega-institute/trureturing-tools.git";
    const BUILD: &str = "beac0d256a8e748a1ec0ea8e37c4840190463162";
    const PREPARE: &str = "50ebb299a24d9f9b46ba2c280def6783ae619cb4";
    const READER: &str = "e47d7b50eb43b4f01b37c3882c1a86aee9cdecf4";
    const REPORT_FILES: [&str; 2] = [
        "tools/scripts/worktree/lean_generation_facets.py",
        "tools/scripts/worktree/lean_module_remote.py",
    ];
    const LAUNCHER: &str = "tools/scripts/worktree/lean-cache-run.sh";
    const BUILD_LAUNCHER: &str = "tools/scripts/worktree/lean-cache-public-build.sh";
    const PREPARE_ROOT: &str = "tools/lean-inspector";
    const DRIVERS: [(&str, &str); 2] = [
        ("build_inputs.py", "cache_prepare_inputs.py"),
        ("native.py", "cache_prepare_native.py"),
    ];
    const RUNTIME: &str = "trureturing-compiled-judge-runtime";
    const PUBLICATION: &str = "trureturing-compiler-publication";
    const PROJECT: &str = "tools/StrataLint.Lean/StrataLint.Lean.csproj";
    const MANAGED: &[&str] = &[
        ".editorconfig",
        "Directory.Build.props",
        "Directory.Packages.props",
        "global.json",
        "tools/Architecture/BannedSymbols.txt",
        "tools/Architecture/BannedSymbols.Determinism.txt",
        "tools/Architecture/BannedSymbols.Guid.txt",
        "tools/StrataLint.Engine",
        "tools/StrataLint.Engineering",
        "tools/StrataLint.Lean",
        "tools/StrataLint.Runtime",
        "tools/Trureturing.Truth",
    ];
    const FILES: &str = include_str!("../runtime-files.txt");
    const FROZEN: &str = include_str!("../frozen-inputs.txt");
    const ARCHIVE: &str = include_str!("../archive-inputs.txt");
    const RECOVERY: &str = include_str!("../recovery-sources.txt");

    fn manifest<'a>(
        files: &'a str,
        frozen: &'a str,
        archive: &'a str,
        recovery: &'a str,
    ) -> Result<Vec<&'a str>> {
        let mut paths: Vec<_> = files.lines().collect();
        let mut used: HashSet<_> = paths.iter().copied().collect();
        if paths.len() != 181
            || used.len() != 181
            || !used.contains("LICENSE")
            || !paths
                .iter()
                .all(|p| *p == "LICENSE" || p.starts_with("tools/"))
        {
            return Err("invalid runtime source manifest".into());
        }
        for (content, prefix, suffix, name) in [
            (frozen, "tools/", "", "frozen report"),
            (archive, "tools/scripts/", "", "archive reader"),
            (
                recovery,
                "tools/lean-inspector/",
                ".lean",
                "compiler recovery",
            ),
        ] {
            let group: Vec<_> = content.lines().collect();
            if group.is_empty()
                || !group.windows(2).all(|p| p[0] < p[1])
                || !group
                    .iter()
                    .all(|p| p.starts_with(prefix) && p.ends_with(suffix) && used.insert(*p))
            {
                return Err(format!("invalid {name} source manifest").into());
            }
            paths.extend(group);
        }
        Ok(paths)
    }

    fn sources<'a>(paths: &[&'a str]) -> [Vec<&'a str>; 3] {
        let mut runtime = Vec::new();
        let mut reader = Vec::new();
        let mut shard = Vec::new();
        for &path in paths {
            match source(
                INSPECTOR_FILES.contains(&path),
                REPORT_FILES.contains(&path),
                path == SHARD_FILE,
            ) {
                Source::Runtime => runtime.push(path),
                Source::Reader => reader.push(path),
                Source::Shard => shard.push(path),
            }
        }
        [runtime, reader, shard]
    }

    // Keep the historical implementation and both original call boundaries.
    // Only the paired Report path delegates to the native publisher.
    fn adapt_reader(base: &[u8], input: &str, output: &str) -> Result<Vec<u8>> {
        const FUNCTIONS: usize = 14_420; // after checked_shard_files
        const DISPATCH: usize = 15_414; // after pack_shard validates facts
        const CALL: &[u8] = b"    if kind == 'report' and assembly is None and (program := _worker_publication(root)) is not None:\n        return _pack_report(program, root, selected, output, fingerprint, facts)\n";
        let digest = |bytes: &[u8]| format!("{:x}", Sha256::digest(bytes));
        if !reader_layout(digest(base) == input, FUNCTIONS, DISPATCH, base.len()) {
            return Err("unexpected original Report shard reader".into());
        }
        let reader = [
            &base[..FUNCTIONS],
            b"\n",
            super::shard_adapter().as_bytes(),
            &base[FUNCTIONS..DISPATCH],
            CALL,
            &base[DISPATCH..],
        ]
        .concat();
        if digest(&reader) != output {
            return Err("unexpected assembled Report shard reader".into());
        }
        Ok(reader)
    }

    fn inputs(repo: &Path, stage: &Path, payload: &Path, paths: &[&str]) -> Result<()> {
        let [runtime, readers, shard] = sources(paths);
        extract(repo, payload, &runtime, REVISION)?;
        extract(repo, payload, &readers, READER)?;
        let original = stage.join("shard");
        extract(repo, &original, &shard, REVISION)?;
        let reader = adapt_reader(
            &fs::read(original.join(SHARD_FILE))?,
            SHARD_INPUT,
            SHARD_OUTPUT,
        )?;
        crate::worker_package_source::runtime::write_blob(
            &payload.join(SHARD_FILE),
            &reader,
            0o644,
        )?;
        extract(repo, &stage.join("source"), MANAGED, REVISION)?;
        let launcher = stage.join("launcher");
        extract(repo, &launcher, &[LAUNCHER], BUILD)?;
        fs::rename(launcher.join(LAUNCHER), payload.join(BUILD_LAUNCHER))?;
        let prepare = stage.join("prepare");
        let names = DRIVERS.map(|(name, _)| format!("{PREPARE_ROOT}/{name}"));
        extract(
            repo,
            &prepare,
            &names.each_ref().map(String::as_str),
            PREPARE,
        )?;
        for (old, new) in DRIVERS {
            fs::rename(
                prepare.join(PREPARE_ROOT).join(old),
                payload.join(PREPARE_ROOT).join(new),
            )?;
        }
        Ok(())
    }

    fn dotnet_ok(status: ExitStatus) -> Result<()> {
        if status.success() {
            return Ok(());
        }
        let code = status
            .code()
            .unwrap_or_else(|| -status.signal().unwrap_or(1));
        Err(format!("dotnet exited {code}").into())
    }

    fn managed_files(directory: &Path, files: &mut Vec<PathBuf>) -> Result<()> {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            if entry.file_type()?.is_dir() {
                managed_files(&entry.path(), files)?;
            } else if entry.file_name().as_encoded_bytes().ends_with(b".pdb") {
                fs::remove_file(entry.path())?;
            } else if entry.path().is_file() {
                files.push(entry.path());
            }
        }
        Ok(())
    }

    fn check_publish(directory: &Path) -> Result<()> {
        let mut files = Vec::new();
        // pathlib.rglob yields no entries when publish created no directory.
        // In that case the first missing member supplies the diagnostic.
        if directory.is_dir() {
            managed_files(directory, &mut files)?;
        }
        for name in [
            "StrataLint.Lean.dll",
            "StrataLint.Lean.deps.json",
            "StrataLint.Lean.runtimeconfig.json",
        ] {
            if !directory.join(name).is_file() {
                return Err(format!("dotnet publish is missing {name}").into());
            }
        }
        if files.len() != 39 {
            return Err(
                format!("expected 39 published managed files, found {}", files.len()).into(),
            );
        }
        Ok(())
    }

    fn publish(root: &Path, payload: &Path) -> Result<String> {
        let global = root.join("global.json");
        let mut config: Value = serde_json::from_slice(&fs::read(&global)?)?;
        let version = config["sdk"]["version"]
            .as_str()
            .ok_or("missing SDK version")?
            .to_owned();
        config["sdk"]["rollForward"] = json!("disable");
        fs::write(global, format!("{config}\n"))?;
        let selected = Command::new("dotnet")
            .current_dir(root)
            .arg("--version")
            .stderr(std::process::Stdio::inherit())
            .output()?;
        dotnet_ok(selected.status)?;
        let sdk = std::str::from_utf8(&selected.stdout)?.trim();
        if sdk != version {
            return Err(format!("expected .NET SDK {version}, selected {sdk}").into());
        }
        let managed = payload.join("managed");
        let status = Command::new("dotnet")
            .current_dir(root)
            .env("MSBUILDDISABLENODEREUSE", "1")
            .args([
                "publish",
                PROJECT,
                "--configuration",
                "Release",
                "--self-contained",
                "false",
                "-p:UseAppHost=false",
                "-p:RestoreLockedMode=true",
                "-p:ContinuousIntegrationBuild=true",
            ])
            .arg(format!("-p:PathMap={}=/trureturing-tools", root.display()))
            .arg("--output")
            .arg(&managed)
            .status()?;
        dotnet_ok(status)?;
        check_publish(&managed)?;
        Ok(version)
    }

    fn executable(path: &Path) -> Result<PathBuf> {
        let path = path.canonicalize()?;
        let meta = path.metadata()?;
        if !worker_package_policy::executable(meta.is_file(), meta.permissions().mode()) {
            return Err(format!("expected a native executable at {}", path.display()).into());
        }
        Ok(path)
    }

    fn install(payload: &Path, binary: &Path, name: &str) -> Result<String> {
        let installed = payload.join(name);
        fs::copy(binary, &installed)?;
        fs::set_permissions(&installed, fs::Permissions::from_mode(0o755))?;
        let mut digest = Sha256::new();
        std::io::copy(&mut fs::File::open(installed)?, &mut digest)?;
        Ok(format!("{:x}", digest.finalize()))
    }

    fn assemble(repo: &Path, runtime: &Path, publication: &Path, output: &Path) -> Result<()> {
        let paths = manifest(FILES, FROZEN, ARCHIVE, RECOVERY)?;
        let runtime = executable(runtime)?;
        let publication = executable(publication)?;
        let output = std::path::absolute(output)?;
        if output.symlink_metadata().is_ok() {
            return Err(format!("output already exists: {}", output.display()).into());
        }
        let temp = tempfile::Builder::new()
            .prefix(".compiled-judge-")
            .tempdir_in(output.parent().ok_or("missing output parent")?)?;
        let stage = temp.path().canonicalize()?;
        let payload = stage.join("payload");
        inputs(&repo.canonicalize()?, &stage, &payload, &paths)?;
        let sdk = publish(&stage.join("source"), &payload)?;
        fs::write(payload.join("runtime-files.txt"), FILES)?;
        fs::write(payload.join("recovery-sources.txt"), RECOVERY)?;
        let runtime_hash = install(&payload, &runtime, RUNTIME)?;
        let publication_hash = install(&payload, &publication, PUBLICATION)?;
        let provenance = provenance(&sdk, &runtime_hash, &publication_hash);
        fs::write(payload.join("provenance.json"), format!("{provenance:#}\n"))?;
        let archive = stage.join("runtime.tar.gz");
        worker_package_archive::package(&payload, &archive)?;
        fs::hard_link(archive, output)?;
        Ok(())
    }

    fn provenance(sdk: &str, runtime_hash: &str, publication_hash: &str) -> Value {
        let drivers: std::collections::BTreeMap<_, _> = DRIVERS.into_iter().collect();
        json!({
            "source": TOOLS, "revision": REVISION, "managed_project": PROJECT, "dotnet_sdk": sdk,
            "report_reader": {"revision": READER, "files": REPORT_FILES},
            "build_launcher": {"revision": BUILD, "source_path": LAUNCHER, "installed_path": BUILD_LAUNCHER},
            "cache_regeneration": {"revision": PREPARE, "directory": PREPARE_ROOT, "drivers": drivers},
            "inspector": {"revision": REVISION, "files": INSPECTOR_FILES},
            "shard_reader": {"revision": REVISION, "files": [SHARD_FILE],
                "original_sha256": SHARD_INPUT, "installed_sha256": SHARD_OUTPUT},
            "native_sha256": { (RUNTIME): runtime_hash, (PUBLICATION): publication_hash },
        })
    }

    pub(super) fn run() -> ExitCode {
        let args: Vec<_> = env::args_os().skip(1).map(PathBuf::from).collect();
        let [repo, runtime, publication, output] = args.as_slice() else {
            eprintln!(
                "usage: package-report-worker TOOLS_GIT RUNTIME_BINARY PUBLICATION_BINARY OUTPUT"
            );
            return ExitCode::from(2);
        };
        match assemble(repo, runtime, publication, output) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("compiled judge runtime: {error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::fs::symlink;

        #[test]
        fn successful_publish_without_a_directory_reports_the_missing_dll() {
            let root = tempfile::tempdir().unwrap();
            let managed = root.path().join("managed");
            let expected = "dotnet publish is missing StrataLint.Lean.dll";
            assert_eq!(check_publish(&managed).unwrap_err().to_string(), expected);
            fs::write(&managed, []).unwrap();
            assert_eq!(check_publish(&managed).unwrap_err().to_string(), expected);
        }

        #[test]
        fn overrides_are_exact_and_recovery_is_separate() {
            let paths = manifest(FILES, FROZEN, ARCHIVE, RECOVERY).unwrap();
            let [runtime, readers, shards] = sources(&paths);
            assert_eq!(REVISION, "46ede580147cee8cf0cf0f717e274ee7b7e017a7");
            assert!(runtime.contains(&"tools/lean-inspector/lakefile.lean"));
            assert!(runtime.contains(&"tools/lean-inspector/Inspector.lean"));
            assert!(runtime.contains(&"tools/lean-inspector/materials.py"));
            assert!(runtime.contains(&"tools/lean-inspector/native.py"));
            assert_eq!(readers, REPORT_FILES);
            assert_eq!(shards, [SHARD_FILE]);
            assert_eq!(RECOVERY.lines().count(), 3);
            assert!(RECOVERY.lines().all(|p| !FILES.lines().any(|f| p == f)));
        }

        #[test]
        fn direct_reader_uses_the_worker_publisher() -> Result<()> {
            let tmp = tempfile::tempdir()?;
            let script = tmp.path().join("tests/test_report_shard_adapter.py");
            fs::create_dir(tmp.path().join("tests"))?;
            fs::write(&script, super::super::adapter_test())?;
            fs::write(
                tmp.path().join("report-shard-adapter.py"),
                super::super::shard_adapter(),
            )?;
            assert!(Command::new("python3")
                .args(["-I", "-B"])
                .arg(script)
                .status()?
                .success());
            Ok(())
        }

        #[test]
        fn reader_checks_both_digests_and_preserves_all_original_bytes() -> Result<()> {
            let base = [vec![b'a'; 14_420], vec![b'b'; 994], vec![b'c'; 7]].concat();
            let sha = |b: &[u8]| format!("{:x}", Sha256::digest(b));
            let input = sha(&base);
            // Independent reconstruction with the issued adapter and the two
            // ZIP protocol changes. Distinct segments detect shifted insertions.
            let output = "a294747c456987d331b0e6cbaecf99fd4ac2bba7d22f3bbdf41f971c6729fff4";
            let result = adapt_reader(&base, &input, output)?;
            assert_eq!(sha(&result), output);
            assert!(result.starts_with(&base[..14_420]));
            assert!(result.ends_with(&base[15_414..]));
            for len in [0, 14_419, 14_420, 15_413, 15_414] {
                let short = &base[..len];
                assert!(adapt_reader(short, &sha(short), output)
                    .unwrap_err()
                    .to_string()
                    .contains("original"));
            }
            assert!(adapt_reader(&base, SHARD_INPUT, output)
                .unwrap_err()
                .to_string()
                .contains("original"));
            assert!(adapt_reader(&base, &input, SHARD_OUTPUT)
                .unwrap_err()
                .to_string()
                .contains("assembled"));
            Ok(())
        }

        #[test]
        fn provenance_keeps_the_shared_inspector_files_on_the_base_revision() {
            let record = provenance("10.0.103", "runtime", "publication");
            assert_eq!(
                record["revision"],
                "46ede580147cee8cf0cf0f717e274ee7b7e017a7"
            );
            assert_eq!(
                record["inspector"],
                json!({
                    "revision": record["revision"],
                    "files": [
                        "tools/lean-inspector/Inspector.lean",
                        "tools/lean-inspector/lakefile.lean",
                        "tools/lean-inspector/materials.py",
                        "tools/lean-inspector/native.py"
                    ]
                })
            );
        }

        #[test]
        fn rejects_missing_duplicate_overlapping_or_misplaced_inputs() {
            for (files, frozen, archive, recovery) in [
                ("LICENSE", FROZEN, ARCHIVE, RECOVERY),
                (FILES, "tools/b\ntools/a", ARCHIVE, RECOVERY),
                (FILES, "tools/a\ntools/a", ARCHIVE, RECOVERY),
                (FILES, FROZEN, "tools/other", RECOVERY),
                (FILES, FROZEN, ARCHIVE, INSPECTOR_FILES[0]),
                (FILES, FROZEN, ARCHIVE, "tools/lean-inspector/a.py"),
            ] {
                assert!(manifest(files, frozen, archive, recovery).is_err());
            }
        }

        #[test]
        fn debug_symbols_are_removed_before_counting() {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path();
            let nested = root.join("sub");
            fs::create_dir(&nested).unwrap();
            for i in 0..36 {
                fs::write(nested.join(i.to_string()), []).unwrap();
            }
            fs::write(nested.join("debug.pdb"), []).unwrap();
            for name in [
                "StrataLint.Lean.dll",
                "StrataLint.Lean.deps.json",
                "StrataLint.Lean.runtimeconfig.json",
            ] {
                assert!(check_publish(root).unwrap_err().to_string().ends_with(name));
                fs::write(root.join(name), []).unwrap();
            }
            check_publish(root).unwrap();
            assert!(!nested.join("debug.pdb").exists());
            fs::write(root.join("extra"), []).unwrap();
            assert!(check_publish(root)
                .unwrap_err()
                .to_string()
                .ends_with("found 40"));
        }

        #[test]
        fn missing_or_non_executable_input_never_creates_output() {
            let tmp = tempfile::tempdir().unwrap();
            let repo = tmp.path();
            let file = repo.join("publication");
            let output = repo.join("out");
            let binary = env::current_exe().unwrap();
            assert!(assemble(repo, &binary, &file, &output).is_err());
            fs::write(&file, []).unwrap();
            for path in [&file, &repo.to_path_buf()] {
                assert!(assemble(repo, &binary, path, &output)
                    .unwrap_err()
                    .to_string()
                    .contains("native executable"));
            }
            assert!(!output.exists());
        }

        #[test]
        fn never_replaces_files_or_dangling_symlinks() {
            let tmp = tempfile::tempdir().unwrap();
            let binary = env::current_exe().unwrap();
            let repo = tmp.path();
            let file = repo.join("out");
            let link = repo.join("link");
            fs::write(&file, "prior").unwrap();
            symlink("missing", &link).unwrap();
            for output in [&file, &link] {
                assert!(assemble(repo, &binary, &binary, output)
                    .unwrap_err()
                    .to_string()
                    .contains("already exists"));
            }
            assert_eq!(fs::read(file).unwrap(), b"prior");
            assert_eq!(fs::read_link(link).unwrap(), Path::new("missing"));
        }
    }
}
