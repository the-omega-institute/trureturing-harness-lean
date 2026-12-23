//! Assemble the three-argument compiled judge runtime distribution.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count == 181 && unique == 181 && license && valid_paths),
))]
fn runtime_manifest(count: usize, unique: usize, license: bool, valid_paths: bool) -> bool {
    count == 181 && unique == 181 && license && valid_paths
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && (mode & 0o111u32) != 0),
))]
fn executable(regular: bool, mode: u32) -> bool {
    regular && mode & 0o111 != 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (nonempty && ordered && disjoint_and_scoped),
))]
fn supplement(nonempty: bool, ordered: bool, disjoint_and_scoped: bool) -> bool {
    nonempty && ordered && disjoint_and_scoped
}

#[cfg(not(verus_keep_ghost))]
mod issued_inputs;
#[cfg(not(verus_keep_ghost))]
mod worker_package_archive;
#[cfg(not(verus_keep_ghost))]
mod worker_package_source;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    native::run()
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{runtime_manifest, supplement};
    use crate::worker_package_archive::package;
    use crate::worker_package_source::{extract, file_error};
    use serde_json::{json, Value};
    use std::collections::HashSet;
    use std::env;
    use std::fs;
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitCode, ExitStatus};

    pub(super) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    const TOOLS: &str = "https://github.com/the-omega-institute/trureturing-tools.git";
    pub(super) const REVISION: &str = "46ede580147cee8cf0cf0f717e274ee7b7e017a7";
    pub(super) const BUILD: &str = "beac0d256a8e748a1ec0ea8e37c4840190463162";
    pub(super) const PREPARE: &str = "50ebb299a24d9f9b46ba2c280def6783ae619cb4";
    pub(super) const READER: &str = "e47d7b50eb43b4f01b37c3882c1a86aee9cdecf4";
    pub(super) const REPORT: &str = "cce70baf8f653afdac1bd832a5c7ccbb2ea0999d";
    const FACETS: &str = "tools/scripts/worktree/lean_generation_facets.py";
    const INVENTORY: &str = "tools/scripts/worktree/lean_artifact_inventory.py";
    pub(super) const REPORT_SOURCES: [&str; 2] = [INVENTORY, FACETS];
    pub(super) const FETCH: &str = "tools/StrataLint.Lean/Lean/LeanArchiveFetch.cs";
    pub(super) const PR_FACETS: &str = "pr-report-readers/lean_generation_facets.py";
    const LAUNCHER: &str = "tools/scripts/worktree/lean-cache-run.sh";
    pub(super) const BUILD_LAUNCHER: &str = "tools/scripts/worktree/lean-cache-public-build.sh";
    pub(super) const PREPARE_ROOT: &str = "tools/lean-inspector";
    pub(super) const DRIVERS: [(&str, &str); 2] = [
        ("build_inputs.py", "cache_prepare_inputs.py"),
        ("native.py", "cache_prepare_native.py"),
    ];
    const RUNTIME: &str = "trureturing-compiled-judge-runtime";
    const PROJECT: &str = "tools/StrataLint.Lean/StrataLint.Lean.csproj";
    pub(super) const MANAGED: &[&str] = &[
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
    pub(super) const FILES: &str = include_str!("../runtime-files.txt");
    pub(super) const FROZEN: &str = include_str!("../frozen-inputs.txt");
    pub(super) const ARCHIVE: &str = include_str!("../archive-inputs.txt");
    const RESTORE: &[u8] = include_bytes!("../restore_pr_reports.py");

    pub(super) fn manifest<'a>(
        files: &'a str,
        frozen: &'a str,
        archive: &'a str,
    ) -> Result<Vec<&'a str>> {
        let mut paths: Vec<_> = files.lines().collect();
        let mut used: HashSet<_> = paths.iter().copied().collect();
        if !runtime_manifest(
            paths.len(),
            used.len(),
            used.contains("LICENSE"),
            paths
                .iter()
                .all(|p| *p == "LICENSE" || p.starts_with("tools/")),
        ) {
            return Err("invalid runtime source manifest".into());
        }
        for (content, prefix, name) in [
            (frozen, "tools/", "frozen report"),
            (archive, "tools/scripts/", "archive reader"),
        ] {
            let group: Vec<_> = content.lines().collect();
            if !supplement(
                !group.is_empty(),
                group.windows(2).all(|p| p[0] < p[1]),
                group
                    .iter()
                    .all(|p| p.starts_with(prefix) && used.insert(*p)),
            ) {
                return Err(format!("invalid {name} source manifest").into());
            }
            paths.extend(group);
        }
        Ok(paths)
    }

    pub(super) fn inputs(
        stage: &Path,
        payload: &Path,
        paths: &[&str],
        mut extract: impl FnMut(&Path, &[&str], &str) -> Result<()>,
    ) -> Result<()> {
        let source = stage.join("source");
        extract(payload, paths, REVISION)?;
        extract(&source, MANAGED, REVISION)?;
        // The shared workspace retains the original files. Only the private
        // archive reader and its managed counterpart use the Report revision.
        for path in REPORT_SOURCES {
            let shared = payload.join("workspace").join(path);
            fs::create_dir_all(shared.parent().ok_or("missing workspace parent")?)?;
            fs::rename(payload.join(path), shared)?;
        }
        extract(payload, &REPORT_SOURCES, REPORT)?;
        fs::remove_file(source.join(FETCH))?;
        extract(&source, &[FETCH], REPORT)?;
        let launcher = stage.join("launcher");
        extract(&launcher, &[LAUNCHER], BUILD)?;
        fs::rename(launcher.join(LAUNCHER), payload.join(BUILD_LAUNCHER))?;
        let prepare = stage.join("prepare");
        let names = DRIVERS.map(|(name, _)| format!("{PREPARE_ROOT}/{name}"));
        extract(&prepare, &names.each_ref().map(String::as_str), PREPARE)?;
        for (old, new) in DRIVERS {
            fs::rename(
                prepare.join(PREPARE_ROOT).join(old),
                payload.join(PREPARE_ROOT).join(new),
            )?;
        }
        let report = stage.join("report");
        extract(&report, &[FACETS], READER)?;
        let readers = payload.join("pr-report-readers");
        fs::create_dir(&readers)?;
        fs::rename(report.join(FACETS), payload.join(PR_FACETS))?;
        fs::write(readers.join("restore_pr_reports.py"), RESTORE)?;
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
            .output()
            .map_err(|e| file_error(e, Path::new("dotnet")))?;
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
            .status()
            .map_err(|e| file_error(e, Path::new("dotnet")))?;
        dotnet_ok(status)?;
        check_publish(&managed)?;
        Ok(version)
    }

    // The archive records insertion order, including the nested driver map.
    fn provenance(sdk: &str) -> Result<String> {
        let sdk = serde_json::to_string(sdk)?;
        let [(first, first_target), (second, second_target)] = DRIVERS;
        Ok(format!(
            r#"{{
  "source": "{TOOLS}",
  "revision": "{REVISION}",
  "managed_project": "{PROJECT}",
  "dotnet_sdk": {sdk},
  "archive_report_reader": {{
    "revision": "{REPORT}",
    "sources": [
      "{FETCH}",
      "{INVENTORY}",
      "{FACETS}"
    ],
    "shared_workspace_revision": "{REVISION}"
  }},
  "build_launcher": {{
    "revision": "{BUILD}",
    "source_path": "{LAUNCHER}",
    "installed_path": "{BUILD_LAUNCHER}"
  }},
  "cache_regeneration": {{
    "revision": "{PREPARE}",
    "directory": "{PREPARE_ROOT}",
    "drivers": {{
      "{first}": "{first_target}",
      "{second}": "{second_target}"
    }}
  }},
  "pr_report_reader": {{
    "revision": "{READER}",
    "source_path": "{FACETS}",
    "installed_path": "{PR_FACETS}"
  }}
}}
"#
        ))
    }

    fn staging_error(error: std::io::Error) -> String {
        // tempfile adds the attempted path to the OS error.
        let diagnostic = error.to_string();
        let Some((reason, rest)) = diagnostic.split_once(" (os error ") else {
            return diagnostic;
        };
        let Some((errno, path)) = rest.split_once(") at path ") else {
            return diagnostic;
        };
        if let (Ok(code), Ok(path)) = (errno.parse::<i32>(), serde_json::from_str::<String>(path)) {
            return format!("[Errno {code}] {reason}: '{path}'");
        }
        diagnostic
    }

    fn assemble(repo: &Path, runtime: &Path, output: &Path) -> Result<()> {
        let output = std::path::absolute(output)?;
        let paths = manifest(FILES, FROZEN, ARCHIVE)?;
        let executable = runtime.canonicalize().map_err(|e| file_error(e, runtime))?;
        let meta = executable.metadata()?;
        if !super::executable(meta.is_file(), meta.permissions().mode()) {
            return Err(format!("expected a native executable at {}", executable.display()).into());
        }
        if output.symlink_metadata().is_ok() {
            return Err(format!("output already exists: {}", output.display()).into());
        }
        let parent = output.parent().ok_or("missing output parent")?;
        let temp = tempfile::Builder::new()
            .prefix(".compiled-judge-")
            .rand_bytes(8)
            .tempdir_in(parent)
            .map_err(staging_error)?;
        let stage = temp.path().canonicalize()?;
        let payload = stage.join("payload");
        let repo = repo.canonicalize().or_else(|_| std::path::absolute(repo))?;
        match env::var_os("TRURETURING_RUNTIME_ISSUER") {
            Some(platform) => {
                let issued = crate::issued_inputs::Issued::open(
                    &repo,
                    platform.to_str().ok_or("invalid issuer platform")?,
                )?;
                inputs(&stage, &payload, &paths, |dest, paths, revision| {
                    issued.extract(dest, paths, revision)
                })?;
            }
            None => inputs(&stage, &payload, &paths, |dest, paths, revision| {
                extract(&repo, dest, paths, revision)
            })?,
        }
        let sdk = publish(&stage.join("source"), &payload)?;
        fs::write(payload.join("runtime-files.txt"), FILES)?;
        let installed = payload.join(RUNTIME);
        fs::copy(&executable, &installed).map_err(|e| file_error(e, &executable))?;
        fs::set_permissions(&installed, fs::Permissions::from_mode(0o755))?;
        fs::write(payload.join("provenance.json"), provenance(&sdk)?)?;
        let archive = stage.join("runtime.tar.gz");
        package(&payload, &archive)?;
        fs::hard_link(archive, output)?;
        Ok(())
    }

    const USAGE: &str = "usage: package.py [-h] tools_git runtime_binary output";
    const HELP: &str = "Package the original compiled-judge inputs and managed cache reader.

positional arguments:
  tools_git       local Git repository containing the pinned tools commit
  runtime_binary  built native runtime executable for this platform
  output          new .tar.gz path with an existing parent directory

options:
  -h, --help      show this help message and exit";

    fn arguments(args: impl Iterator<Item = std::ffi::OsString>) -> Result<Option<[PathBuf; 3]>> {
        let mut paths = Vec::new();
        let mut unknown = Vec::new();
        let mut options = true;
        for arg in args {
            let text = arg.to_string_lossy();
            if options && text == "--" {
                options = false;
                continue;
            }
            if options && matches!(text.as_ref(), "-h" | "--h" | "--he" | "--hel" | "--help") {
                return Ok(None);
            }
            if paths.len() == 3
                || (options
                    && text.starts_with('-')
                    && text != "-"
                    && text[1..].parse::<f64>().is_err())
            {
                unknown.push(text.into_owned());
            } else {
                paths.push(PathBuf::from(arg));
            }
        }
        if paths.len() < 3 {
            let names = ["tools_git", "runtime_binary", "output"];
            return Err(format!(
                "the following arguments are required: {}",
                names[paths.len()..].join(", ")
            )
            .into());
        }
        if !unknown.is_empty() {
            return Err(format!("unrecognized arguments: {}", unknown.join(" ")).into());
        }
        Ok(Some(paths.try_into().map_err(|_| "expected three paths")?))
    }

    pub(super) fn run() -> ExitCode {
        let [repo, binary, output] = match arguments(env::args_os().skip(1)) {
            Ok(Some(paths)) => paths,
            Ok(None) => {
                println!("{USAGE}\n\n{HELP}");
                return ExitCode::SUCCESS;
            }
            Err(error) => {
                eprintln!("{USAGE}\npackage.py: error: {error}");
                return ExitCode::from(2);
            }
        };
        match assemble(&repo, &binary, &output) {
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
        fn private_readers_do_not_replace_the_shared_sources() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let payload = dir.path().join("payload");
            let mut revisions = Vec::new();
            let paths = manifest(FILES, FROZEN, ARCHIVE)?;
            inputs(dir.path(), &payload, &paths, |dest, paths, rev| {
                revisions.push(rev.to_owned());
                let paths = if paths == MANAGED {
                    &[FETCH][..]
                } else {
                    paths
                };
                for name in paths {
                    let file = dest.join(name);
                    fs::create_dir_all(file.parent().unwrap())?;
                    assert!(!file.exists(), "unexpected replacement of {name}");
                    fs::write(file, rev)?;
                }
                Ok(())
            })?;
            assert_eq!(
                revisions,
                [REVISION, REVISION, REPORT, REPORT, BUILD, PREPARE, READER]
            );
            for file in REPORT_SOURCES {
                assert_eq!(
                    fs::read_to_string(payload.join("workspace").join(file))?,
                    REVISION
                );
                assert_eq!(fs::read_to_string(payload.join(file))?, REPORT);
            }
            assert_eq!(
                fs::read_to_string(dir.path().join("source").join(FETCH))?,
                REPORT
            );
            assert_eq!(fs::read_to_string(payload.join(PR_FACETS))?, READER);
            assert_eq!(fs::read_to_string(payload.join(BUILD_LAUNCHER))?, BUILD);
            assert_eq!(
                fs::read(payload.join("pr-report-readers/restore_pr_reports.py"))?,
                RESTORE
            );
            for (_, dest) in DRIVERS {
                assert_eq!(
                    fs::read_to_string(payload.join(PREPARE_ROOT).join(dest))?,
                    PREPARE
                );
            }
            Ok(())
        }

        #[test]
        fn argument_diagnostics_and_literal_dash_paths() -> Result<()> {
            assert!(arguments(["--help"].into_iter().map(Into::into))?.is_none());
            assert_eq!(
                arguments(["repo"].into_iter().map(Into::into))
                    .unwrap_err()
                    .to_string(),
                "the following arguments are required: runtime_binary, output"
            );
            let args = ["repo", "binary", "--", "-out"].into_iter().map(Into::into);
            assert_eq!(arguments(args)?.unwrap()[2], Path::new("-out"));
            Ok(())
        }

        #[test]
        fn missing_output_parent_reports_the_attempted_directory() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let output = dir.path().join("missing/out");
            let error = assemble(dir.path(), &env::current_exe()?, &output)
                .unwrap_err()
                .to_string();
            assert!(
                error.starts_with("[Errno 2]") && error.contains("/missing/.compiled-judge-"),
                "{error}"
            );
            Ok(())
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
        fn source_lists_are_disjoint_and_ordered() {
            let all = manifest(FILES, FROZEN, ARCHIVE).unwrap();
            for name in REPORT_SOURCES {
                assert_eq!(all.iter().filter(|p| **p == name).count(), 1);
            }
            assert!(manifest(&FILES.replace("LICENSE", "tools/other"), FROZEN, ARCHIVE).is_err());
            assert!(manifest(FILES, FROZEN, INVENTORY).is_err());
            assert!(manifest(FILES, "tools/z\ntools/a", ARCHIVE).is_err());
            assert!(manifest(FILES, FROZEN, "tools/x").is_err());
        }

        #[test]
        fn provenance_preserves_the_three_reader_bindings() -> Result<()> {
            let text = provenance("10.0.103")?;
            let doc: Value = serde_json::from_str(&text)?;
            let archive = &doc["archive_report_reader"];
            assert_eq!(archive["revision"], REPORT);
            assert_eq!(archive["shared_workspace_revision"], REVISION);
            assert_eq!(archive["sources"], json!([FETCH, INVENTORY, FACETS]));
            assert_eq!(doc["pr_report_reader"]["revision"], READER);
            assert_eq!(doc["pr_report_reader"]["installed_path"], PR_FACETS);
            assert!(!doc.as_object().unwrap().contains_key("native_sha256"));
            assert!(text.starts_with("{\n  \"source\": "));
            assert!(text.ends_with("}\n"));
            Ok(())
        }

        #[test]
        fn executable_check_precedes_output_and_git() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let output = dir.path().join("output");
            let file = dir.path().join("input");
            fs::write(&output, b"keep")?;
            fs::write(&file, b"no")?;
            let error = assemble(dir.path(), &file, &output).unwrap_err();
            assert!(error
                .to_string()
                .starts_with("expected a native executable at "));
            fs::set_permissions(&file, fs::Permissions::from_mode(0o100))?;
            let error = assemble(dir.path(), &file, &output).unwrap_err();
            assert!(error.to_string().starts_with("output already exists: "));
            assert_eq!(fs::read(&output)?, b"keep");
            let link = dir.path().join("link");
            symlink("missing", &link)?;
            let error = assemble(dir.path(), &file, &link).unwrap_err();
            assert!(error.to_string().starts_with("output already exists: "));
            assert!(link.is_symlink());
            Ok(())
        }
    }
}
