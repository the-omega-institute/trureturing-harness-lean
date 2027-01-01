//! Assemble the three-argument compiled judge runtime distribution.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(test, derive(Debug, PartialEq))]
enum Issuer {
    Runtime,
    Restore,
    Profiles,
    Lake,
    Dependencies,
    Report,
    Reject,
}

#[path = "byte_match.rs"]
mod byte_match;
#[path = "report_inputs.rs"]
mod report_inputs;
#[path = "report_package.rs"]
mod report_package;
use self::byte_match::same_bytes;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && first && mode == (if launcher { 0o755u32 } else { 0o644u32 })),
))]
fn member_header(regular: bool, first: bool, mode: u32, launcher: bool) -> bool {
    regular && first && mode == if launcher { 0o755 } else { 0o644 }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && !seen && mode == 0o755u32 && actual@ == expected@),
))]
fn launcher_matches(regular: bool, seen: bool, mode: u32, actual: &[u8], expected: &[u8]) -> bool {
    member_header(regular, !seen, mode, true) && same_bytes(actual, expected)
}

// The caller splits at most once. A second slash cannot match a platform.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    ({
        let supported = platform.spec_bytes() == "linux-x86_64".spec_bytes()
            || platform.spec_bytes() == "linux-aarch64".spec_bytes()
            || platform.spec_bytes() == "macos-aarch64".spec_bytes();
        let restore = prefix matches Some(s) && s.spec_bytes() == "restore633".spec_bytes();
        let lake = prefix matches Some(s) && s.spec_bytes() == "lake".spec_bytes();
        let dependencies = prefix matches Some(s) && s.spec_bytes() == "dependencies".spec_bytes();
        let report = prefix matches Some(s) && s.spec_bytes() == "report".spec_bytes();
        let profiles = prefix matches Some(s) && s.spec_bytes() == "profiles".spec_bytes();
        (selected is Runtime) == (supported && (prefix is None))
        && (selected is Restore) == (supported && restore)
        && (selected is Profiles) == (supported && profiles)
        && (selected is Lake) == (supported && lake)
        && (selected is Dependencies) == (supported && dependencies)
        && (selected is Report) == (supported && report)
        && (selected is Reject) == (!supported || ((prefix is Some) && !restore && !profiles && !lake && !dependencies && !report))
    }),
))]
fn issuer(prefix: Option<&str>, platform: &str) -> Issuer {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("restore633");
        reveal_strlit("profiles");
        reveal_strlit("lake");
        reveal_strlit("report");
        assert("report".is_ascii());
        vstd::string::is_ascii_spec_bytes("report");
        reveal_strlit("dependencies");
        assert("dependencies".is_ascii());
        vstd::string::is_ascii_spec_bytes("dependencies");
        assert("lake".is_ascii());
        vstd::string::is_ascii_spec_bytes("lake");
        assert("restore633".is_ascii());
        assert("profiles".is_ascii());
        vstd::string::is_ascii_spec_bytes("restore633");
        vstd::string::is_ascii_spec_bytes("profiles");
        assert("dependencies".spec_bytes().len() != "lake".spec_bytes().len());
        assert("dependencies".spec_bytes().len() != "profiles".spec_bytes().len());
        assert("dependencies".spec_bytes().len() != "restore633".spec_bytes().len());
        assert("lake".spec_bytes().len() != "profiles".spec_bytes().len());
        assert("lake".spec_bytes().len() != "restore633".spec_bytes().len());
        assert("report".spec_bytes().len() != "lake".spec_bytes().len());
        assert("report".spec_bytes().len() != "restore633".spec_bytes().len());
        assert("report".spec_bytes().len() != "dependencies".spec_bytes().len());
        assert("report".spec_bytes().len() != "profiles".spec_bytes().len());
        assert("restore633".spec_bytes().len() != "profiles".spec_bytes().len());
    }
    if !same_bytes(platform.as_bytes(), "linux-x86_64".as_bytes())
        && !same_bytes(platform.as_bytes(), "linux-aarch64".as_bytes())
        && !same_bytes(platform.as_bytes(), "macos-aarch64".as_bytes())
    {
        return Issuer::Reject;
    }
    match prefix {
        None => Issuer::Runtime,
        Some(kind) if same_bytes(kind.as_bytes(), "restore633".as_bytes()) => Issuer::Restore,
        Some(kind) if same_bytes(kind.as_bytes(), "profiles".as_bytes()) => Issuer::Profiles,
        Some(kind) if same_bytes(kind.as_bytes(), "lake".as_bytes()) => Issuer::Lake,
        Some(kind) if same_bytes(kind.as_bytes(), "dependencies".as_bytes()) => {
            Issuer::Dependencies
        }
        Some(kind) if same_bytes(kind.as_bytes(), "report".as_bytes()) => Issuer::Report,
        _ => Issuer::Reject,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count == 179 && unique == 179 && license && valid_paths),
))]
fn runtime_manifest(count: usize, unique: usize, license: bool, valid_paths: bool) -> bool {
    count == 179 && unique == 179 && license && valid_paths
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

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (mode == 0o644u32 && original && upgraded),
))]
fn locked_input(mode: u32, original: bool, upgraded: bool) -> bool {
    mode == 0o644 && original && upgraded
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (engine && runtime && lock),
))]
fn yaml_dependencies(engine: bool, runtime: bool, lock: bool) -> bool {
    engine && runtime && lock
}

#[cfg(not(verus_keep_ghost))]
#[path = "../../shared/gzip.rs"]
mod gzip;
#[cfg(not(verus_keep_ghost))]
mod issued_inputs;
#[cfg(not(verus_keep_ghost))]
#[path = "lake/inputs.rs"]
mod lake_inputs;
#[cfg(not(verus_keep_ghost))]
mod profile_package;
#[cfg(not(verus_keep_ghost))]
mod worker_package_archive;

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    native::run()
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{issuer, runtime_manifest, supplement, Issuer};
    use crate::worker_package_archive::package;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256, Sha512};
    use std::collections::HashSet;
    use std::env;
    use std::fs;
    use std::io::{Read, Write};
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitCode, ExitStatus};

    pub(super) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    const TOOLS: &str = "https://github.com/the-omega-institute/trureturing-tools.git";
    pub(super) const REVISION: &str = "46ede580147cee8cf0cf0f717e274ee7b7e017a7";
    pub(super) const READER: &str = "e47d7b50eb43b4f01b37c3882c1a86aee9cdecf4";
    pub(super) const REPORT: &str = "cce70baf8f653afdac1bd832a5c7ccbb2ea0999d";
    const FACETS: &str = "tools/scripts/worktree/lean_generation_facets.py";
    const INVENTORY: &str = "tools/scripts/worktree/lean_artifact_inventory.py";
    pub(super) const REPORT_SOURCES: [&str; 2] = [INVENTORY, FACETS];
    pub(super) const FETCH: &str = "tools/StrataLint.Lean/Lean/LeanArchiveFetch.cs";
    pub(super) const PR_FACETS: &str = "pr-report-readers/lean_generation_facets.py";
    pub(super) const RUNTIME: &str = "trureturing-compiled-judge-runtime";
    pub(super) const WORKER: &str = "trureturing-report-worker";
    const PROJECT: &str = "tools/StrataLint.Lean/StrataLint.Lean.csproj";
    const YAML_DOTNET_OLD: &str = "16.3.0";
    const YAML_DOTNET_NEW: &str = "18.1.2";
    const YAML_DOTNET_OLD_HASH: &str =
        "SgMOdxbz8X65z8hraIs6hOEdnkH6hESTAIUa7viEngHOYaH+6q5XJmwr1+yb9vJpNQ19hCQY69xbFsLtXpobQA==";
    const YAML_DOTNET_NEW_HASH: &str =
        "tICOyA2dfHxfaz1zYUQuos988sMUk/EMjmZ+BR97Y0I6vdjwSdAsIiZM5ev8abxYc+8Sbej1mYCYT2J3sjJ98w==";
    const YAML_DOTNET_ARCHIVE_SHA512_HEX: &str =
        "951d735fb1db2a534cca319767cde8361a9d20187b1ac1b0ed3662d0ee924a652dcbf0044a2fb15a651e4caaf25f4dd9580fa69709b4f9a3ecfe7738ebf25445";
    const YAML_DOTNET_DLL_SHA256: &str =
        "e8540564580cf8cf319dcfe6273a871e27a1a829067180a2495b9688d5863c18";
    // Exact private build inputs from Tools 3015b12a. The payload keeps REVISION.
    const YAML_DOTNET_INPUTS: [(&str, &str); 3] = [
        (
            "Directory.Packages.props",
            "ad9ad78e2e4f7c9d50352f51c215364fd6bd9a75fe5ac8f89b15d0fb0204376b",
        ),
        (
            "tools/StrataLint.Engine/packages.lock.json",
            "ef6f02bff6f0e3504bd7f64b60b3a4027b121231a8ce264bb8adea22b7d10da1",
        ),
        (
            "tools/StrataLint.Lean/packages.lock.json",
            "60433f5d73844d74e014ce0871742ea5735b18b50d3170469f8a811b1c2a6470",
        ),
    ];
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

    fn file_error(error: std::io::Error, path: &Path) -> String {
        let Some(n) = error.raw_os_error() else {
            return error.to_string();
        };
        let message = error.to_string();
        let reason = message.split(" (os error ").next().unwrap_or(&message);
        format!("[Errno {n}] {reason}: '{}'", path.display())
    }

    pub(super) fn write_blob(target: &Path, bytes: &[u8], mode: u32) -> Result<()> {
        let parent = target.parent().ok_or("missing source parent")?;
        fs::create_dir_all(parent).map_err(|e| file_error(e, parent))?;
        let mut file = fs::File::create_new(target).map_err(|e| file_error(e, target))?;
        file.write_all(bytes)?;
        drop(file);
        fs::set_permissions(target, fs::Permissions::from_mode(mode))
            .map_err(|e| file_error(e, target))?;
        Ok(())
    }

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

    fn check_publish_structure(directory: &Path) -> Result<()> {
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
            "YamlDotNet.dll",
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

    fn check_publish(directory: &Path) -> Result<()> {
        check_publish_structure(directory)?;
        let dll = fs::read(directory.join("YamlDotNet.dll"))?;
        if format!("{:x}", Sha256::digest(dll)) != YAML_DOTNET_DLL_SHA256 {
            return Err("published YamlDotNet.dll does not match the audited package".into());
        }
        let deps: Value =
            serde_json::from_reader(fs::File::open(directory.join("StrataLint.Lean.deps.json"))?)?;
        check_dependencies(&deps)
    }

    fn check_dependencies(deps: &Value) -> Result<()> {
        let target = deps["runtimeTarget"]["name"]
            .as_str()
            .ok_or("missing runtime target in StrataLint.Lean.deps.json")?;
        let key = format!("YamlDotNet/{YAML_DOTNET_NEW}");
        let runtime = &deps["targets"][target];
        if !super::yaml_dependencies(
            runtime["StrataLint.Engine/1.0.0"]["dependencies"]["YamlDotNet"] == YAML_DOTNET_NEW,
            runtime[&key]["runtime"]["lib/net10.0/YamlDotNet.dll"].is_object(),
            deps["libraries"][&key]["sha512"] == format!("sha512-{YAML_DOTNET_NEW_HASH}"),
        ) {
            return Err("published YamlDotNet dependencies are not locked to 18.1.2".into());
        }
        Ok(())
    }

    fn patch_yaml_dotnet(root: &Path) -> Result<()> {
        let mut patched = Vec::new();
        for (relative, expected) in YAML_DOTNET_INPUTS {
            let path = root.join(relative);
            let meta = fs::symlink_metadata(&path)?;
            if !meta.is_file() {
                return Err(format!("expected a regular managed input: {relative}").into());
            }
            let original = fs::read_to_string(&path)?;
            let text = original
                .replace(YAML_DOTNET_OLD_HASH, YAML_DOTNET_NEW_HASH)
                .replace(YAML_DOTNET_OLD, YAML_DOTNET_NEW);
            let row = format!("{:x}  {relative}", Sha256::digest(&original));
            if !super::locked_input(
                meta.permissions().mode() & 0o7777,
                crate::issued_inputs::MANIFEST
                    .lines()
                    .any(|line| line == row),
                format!("{:x}", Sha256::digest(&text)) == expected,
            ) {
                return Err(format!("unexpected YamlDotNet input: {relative}").into());
            }
            patched.push((path, text));
        }
        for (path, text) in patched {
            fs::write(path, text)?;
        }
        Ok(())
    }

    fn check_archive(cache: &Path) -> Result<()> {
        let packages = cache.join("packages");
        let archive = packages.join(format!(
            "yamldotnet/{YAML_DOTNET_NEW}/yamldotnet.{YAML_DOTNET_NEW}.nupkg"
        ));
        let mut hash = Sha512::new();
        std::io::copy(
            &mut fs::File::open(&archive).map_err(|e| file_error(e, &archive))?,
            &mut hash,
        )?;
        if format!("{:x}", hash.finalize()) != YAML_DOTNET_ARCHIVE_SHA512_HEX {
            return Err("unexpected YamlDotNet archive SHA-512".into());
        }
        Ok(())
    }

    fn publish_command(root: &Path, managed: &Path, cache: &Path) -> Command {
        let mut cmd = Command::new("dotnet");
        cmd.current_dir(root)
            .env("NUGET_PACKAGES", cache.join("packages"))
            .env("NUGET_HTTP_CACHE_PATH", cache.join("http-cache"))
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
            .arg(managed);
        cmd
    }

    pub(super) fn publish(
        root: &Path,
        payload: &Path,
        cache: &Path,
        symbols: Option<&Path>,
    ) -> Result<String> {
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
        patch_yaml_dotnet(root)?;
        let managed = payload.join("managed");
        let status = publish_command(root, &managed, cache)
            .status()
            .map_err(|e| file_error(e, Path::new("dotnet")))?;
        dotnet_ok(status)?;
        if let Some(symbols) = symbols {
            // check_publish removes debug files from the 39-file layout.
            fs::create_dir(symbols)?;
            for name in [
                "StrataLint.Engine.pdb",
                "StrataLint.Lean.pdb",
                "Trureturing.Truth.pdb",
            ] {
                fs::rename(managed.join(name), symbols.join(name))?;
            }
        }
        check_publish(&managed)?;
        check_archive(cache)?;
        Ok(version)
    }

    // The archive records insertion order.
    fn provenance(sdk: &str) -> Result<String> {
        let sdk = serde_json::to_string(sdk)?;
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

    // Read the staged archive before publishing it. A pinned launcher is data only.
    pub(super) fn package_runtime(
        payload: &Path,
        output: &Path,
        launcher: &str,
        expected: &[u8],
    ) -> Result<()> {
        package(payload, output)?;
        let reader = flate2::read::GzDecoder::new(fs::File::open(output)?);
        let mut archive = tar::Archive::new(reader);
        let mut seen = false;
        let mut inputs = (launcher == WORKER).then(|| {
            crate::lake_inputs::manifest(true)
                .lines()
                .map(str::to_owned)
                .collect::<HashSet<_>>()
        });
        for item in archive.entries()? {
            let mut item = item?;
            if item.path_bytes().as_ref() != launcher.as_bytes() {
                if let Some(expected) = &mut inputs {
                    let name = String::from_utf8(item.path_bytes().into_owned())?;
                    if !super::member_header(
                        item.header().entry_type().is_file(),
                        expected.remove(&name),
                        item.header().mode()?,
                        false,
                    ) {
                        return Err("unexpected dependency input, type, count or mode".into());
                    }
                    let mut actual = Vec::new();
                    item.read_to_end(&mut actual)?;
                    if !super::same_bytes(&actual, &fs::read(payload.join(name))?) {
                        return Err("changed dependency input".into());
                    }
                }
                continue;
            }
            let mut actual = Vec::new();
            item.read_to_end(&mut actual)?;
            if !super::launcher_matches(
                item.header().entry_type().is_file(),
                seen,
                item.header().mode()?,
                &actual,
                expected,
            ) {
                return Err("unexpected runtime launcher bytes, type, count or mode".into());
            }
            seen = true;
        }
        if !seen {
            return Err("missing runtime launcher".into());
        }
        if inputs.is_some_and(|names| !names.is_empty()) {
            return Err("missing dependency input".into());
        }
        Ok(())
    }

    fn select(raw: Option<&std::ffi::OsStr>) -> (Issuer, &str) {
        let value = raw.and_then(|s| s.to_str()).unwrap_or_default();
        let (prefix, platform) = match value.split_once('/') {
            Some((prefix, platform)) => (Some(prefix), platform),
            None => (None, value),
        };
        (issuer(prefix, platform), platform)
    }

    fn assemble(
        raw: Option<&std::ffi::OsStr>,
        issued_dir: &Path,
        runtime: &Path,
        output: &Path,
    ) -> Result<()> {
        let (mode, platform) = select(raw);
        let restore = match mode {
            Issuer::Reject => return Err("missing or invalid TRURETURING_RUNTIME_ISSUER".into()),
            Issuer::Profiles => {
                return crate::profile_package::assemble(
                    issued_dir,
                    runtime,
                    &std::path::absolute(output)?,
                    platform,
                );
            }
            Issuer::Report => {
                return super::report_package::assemble(
                    issued_dir,
                    runtime,
                    &std::path::absolute(output)?,
                    platform,
                );
            }
            Issuer::Restore => true,
            Issuer::Runtime | Issuer::Lake | Issuer::Dependencies => false,
        };
        let output = std::path::absolute(output)?;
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
        let archive = stage.join("runtime.tar.gz");
        let source = stage.join("source");
        let dependencies = matches!(mode, Issuer::Dependencies);
        let native_only = dependencies || matches!(mode, Issuer::Lake);
        let program = if dependencies { WORKER } else { RUNTIME };
        let launcher = if restore {
            crate::issued_inputs::Issued::restore633(
                issued_dir,
                platform,
                &executable,
                &source,
                &payload,
            )?
        } else {
            if native_only {
                crate::profile_package::lake_inputs(issued_dir, platform, &payload, dependencies)?;
            } else {
                let paths = manifest(FILES, FROZEN, ARCHIVE)?;
                let issued = crate::issued_inputs::Issued::open(issued_dir, platform)?;
                inputs(&stage, &payload, &paths, |dest, paths, revision| {
                    issued.extract(dest, paths, revision)
                })?;
            }
            let bytes = fs::read(&executable).map_err(|e| file_error(e, &executable))?;
            write_blob(&payload.join(program), &bytes, 0o755)?;
            bytes
        };
        if !native_only {
            let sdk = publish(&source, &payload, &stage.join("nuget"), None)?;
            // The restore archive already contains its authenticated launcher and metadata.
            if !restore {
                fs::write(payload.join("runtime-files.txt"), FILES)?;
                fs::write(payload.join("provenance.json"), provenance(&sdk)?)?;
            }
        }
        package_runtime(&payload, &archive, program, &launcher)?;
        fs::hard_link(archive, output)?;
        Ok(())
    }

    const USAGE: &str = "usage: package-runtime [-h] issued_dir runtime_or_profiles output";
    const HELP: &str =
        "Set TRURETURING_RUNTIME_ISSUER to PLATFORM, lake/PLATFORM, dependencies/PLATFORM, restore633/PLATFORM or profiles/PLATFORM.
PLATFORM must be linux-x86_64, linux-aarch64 or macos-aarch64.

  issued_dir           directory containing pinned inputs for the selected issuer
  runtime_or_profiles  native launcher or, for profiles, original archive directory
  output               new archive or profile directory under an existing parent";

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
            if options && matches!(text.as_ref(), "-h" | "--help") {
                return Ok(None);
            }
            if paths.len() == 3 || (options && text.starts_with('-') && text != "-") {
                unknown.push(text.into_owned());
            } else {
                paths.push(PathBuf::from(arg));
            }
        }
        if paths.len() < 3 {
            let names = ["issued_dir", "runtime_or_profiles", "output"];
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
        let [issued_dir, binary, output] = match arguments(env::args_os().skip(1)) {
            Ok(Some(paths)) => paths,
            Ok(None) => {
                println!("{USAGE}\n\n{HELP}");
                return ExitCode::SUCCESS;
            }
            Err(error) => {
                eprintln!("{USAGE}\npackage-runtime: error: {error}");
                return ExitCode::from(2);
            }
        };
        match assemble(
            env::var_os("TRURETURING_RUNTIME_ISSUER").as_deref(),
            &issued_dir,
            &binary,
            &output,
        ) {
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
            assert_eq!(revisions, [REVISION, REVISION, REPORT, REPORT, READER]);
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
            assert_eq!(
                fs::read(payload.join("pr-report-readers/restore_pr_reports.py"))?,
                RESTORE
            );
            Ok(())
        }

        #[test]
        fn argument_diagnostics_and_literal_dash_paths() -> Result<()> {
            assert!(arguments(["--help"].into_iter().map(Into::into))?.is_none());
            assert_eq!(
                arguments(["issued"].into_iter().map(Into::into))
                    .unwrap_err()
                    .to_string(),
                "the following arguments are required: runtime_or_profiles, output"
            );
            let args = ["issued", "binary", "--", "-out"]
                .into_iter()
                .map(Into::into);
            assert_eq!(arguments(args)?.unwrap()[2], Path::new("-out"));
            Ok(())
        }

        #[test]
        fn all_issued_routes_preserve_the_selected_platform() {
            for platform in ["macos-aarch64", "linux-aarch64", "linux-x86_64"] {
                for (prefix, mode) in [
                    ("", Issuer::Runtime),
                    ("restore633/", Issuer::Restore),
                    ("profiles/", Issuer::Profiles),
                    ("lake/", Issuer::Lake),
                    ("dependencies/", Issuer::Dependencies),
                    ("report/", Issuer::Report),
                ] {
                    let value = format!("{prefix}{platform}");
                    assert_eq!(select(Some(value.as_ref())), (mode, platform));
                }
            }
        }

        #[test]
        fn reject_invalid_issuer_before_any_io() -> Result<()> {
            use std::ffi::OsStr;
            use std::os::unix::ffi::OsStrExt;
            let dir = tempfile::tempdir()?;
            let missing = dir.path().join("missing");
            let output = dir.path().join("output");
            for raw in [
                None,
                Some(OsStr::from_bytes(b"\xff")),
                Some(OsStr::new("")),
                Some(OsStr::new("/linux-aarch64")),
                Some(OsStr::new("linux-x86_64/")),
                Some(OsStr::new("linux-x86_64\n")),
                Some(OsStr::new("report/")),
                Some(OsStr::new("report/linux-x86_64/extra")),
                Some(OsStr::new("restore633/")),
                Some(OsStr::new("restore633/windows")),
                Some(OsStr::new("lake/../linux-x86_64")),
                Some(OsStr::new("dependencies/../linux-x86_64")),
                Some(OsStr::new("dependencies/windows")),
                Some(OsStr::new("profiles/../macos-aarch64")),
                Some(OsStr::new("profiles/restore633/macos-aarch64")),
                Some(OsStr::new("preparation/linux-x86_64")),
                Some(OsStr::new("other/linux-x86_64")),
            ] {
                let err = assemble(raw, &missing, &missing, &output).unwrap_err();
                assert_eq!(
                    err.to_string(),
                    "missing or invalid TRURETURING_RUNTIME_ISSUER"
                );
                assert_eq!(fs::read_dir(dir.path())?.count(), 0);
            }
            Ok(())
        }

        #[test]
        fn missing_inputs_leave_no_partial_package() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let output = dir.path().join("out");
            for raw in [
                "linux-x86_64",
                "restore633/linux-aarch64",
                "profiles/macos-aarch64",
                "lake/macos-aarch64",
            ] {
                let input = if raw.starts_with("profiles/") {
                    dir.path().to_owned()
                } else {
                    env::current_exe()?
                };
                let err = assemble(Some(raw.as_ref()), dir.path(), &input, &output).unwrap_err();
                assert_eq!(
                    err.downcast_ref::<std::io::Error>()
                        .map(std::io::Error::kind),
                    Some(std::io::ErrorKind::NotFound)
                );
                assert_eq!(fs::read_dir(dir.path())?.count(), 0);
            }
            Ok(())
        }

        #[test]
        fn issued_members_are_exclusive_and_keep_the_requested_mode() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let path = dir.path().join("nested/launcher");
            write_blob(&path, b"original", 0o755)?;
            assert!(write_blob(&path, b"duplicate", 0o644).is_err());
            assert_eq!(fs::read(&path)?, b"original");
            assert_eq!(path.metadata()?.permissions().mode() & 0o7777, 0o755);
            Ok(())
        }

        #[test]
        fn dependency_archive_requires_only_the_worker_and_selected_inputs() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let payload = dir.path().join("payload");
            let output = dir.path().join("dependencies.tar.gz");
            let check = || package_runtime(&payload, &output, WORKER, b"worker");
            write_blob(&payload.join(WORKER), b"worker", 0o755)?;
            assert_eq!(check().unwrap_err().to_string(), "missing dependency input");
            for name in crate::lake_inputs::manifest(true).lines() {
                write_blob(&payload.join(name), name.as_bytes(), 0o644)?;
            }
            check()?;
            let license = payload.join("LICENSE");
            fs::set_permissions(&license, fs::Permissions::from_mode(0o755))?;
            assert_eq!(
                check().unwrap_err().to_string(),
                "unexpected dependency input, type, count or mode"
            );
            fs::set_permissions(&license, fs::Permissions::from_mode(0o644))?;
            check()?;
            write_blob(&payload.join(RUNTIME), b"wrong launcher", 0o755)?;
            assert!(check().is_err());
            Ok(())
        }

        #[test]
        fn archived_launcher_must_match_bytes_and_mode_before_publication() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let payload = dir.path().join("payload");
            let launcher = payload.join(RUNTIME);
            let output = dir.path().join("staged.tar.gz");
            fs::create_dir(&payload)?;
            let check = || package_runtime(&payload, &output, RUNTIME, b"original");
            assert_eq!(check().unwrap_err().to_string(), "missing runtime launcher");
            write_blob(&launcher, b"modified", 0o755)?;
            assert!(check().is_err());
            fs::write(&launcher, b"original")?;
            fs::set_permissions(&launcher, fs::Permissions::from_mode(0o644))?;
            assert!(check().is_err());
            fs::set_permissions(&launcher, fs::Permissions::from_mode(0o755))?;
            check()?;
            Ok(())
        }

        #[test]
        fn only_a_first_regular_member_with_the_selected_mode_is_accepted() {
            use super::super::member_header;
            for (launcher, mode, wrong) in [(true, 0o755, 0o644), (false, 0o644, 0o755)] {
                assert!(member_header(true, true, mode, launcher));
                assert!(!member_header(false, true, mode, launcher));
                assert!(!member_header(true, false, mode, launcher));
                assert!(!member_header(true, true, wrong, launcher));
                assert!(!member_header(true, true, 0o700, launcher));
            }
        }

        #[test]
        fn missing_output_parent_reports_the_attempted_directory() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let output = dir.path().join("missing/out");
            let error = assemble(
                Some("macos-aarch64".as_ref()),
                dir.path(),
                &env::current_exe()?,
                &output,
            )
            .unwrap_err()
            .to_string();
            assert!(
                error.starts_with("[Errno 2]") && error.contains("/missing/.compiled-judge-"),
                "{error}"
            );
            Ok(())
        }

        #[test]
        #[ignore = "requires pinned runtime and Scribe release archives"]
        fn upgrade_only_the_three_private_build_inputs() -> Result<()> {
            let dir = env::var_os("TRURETURING_ISSUED_FIXTURE").ok_or("missing fixture")?;
            let platform = env::var("TRURETURING_FIXTURE_PLATFORM")?;
            let issued = crate::issued_inputs::Issued::open(Path::new(&dir), &platform)?;
            let stage = tempfile::tempdir()?;
            let payload = stage.path().join("payload");
            let paths = manifest(FILES, FROZEN, ARCHIVE)?;
            inputs(stage.path(), &payload, &paths, |dest, names, rev| {
                issued.extract(dest, names, rev)
            })?;
            let source = stage.path().join("source");
            let props = source.join(YAML_DOTNET_INPUTS[0].0);
            let original = fs::read(&props)?;
            let last = source.join(YAML_DOTNET_INPUTS[2].0);
            let lock = fs::read_to_string(&last)?;
            for invalid in [
                lock.replace(YAML_DOTNET_OLD, YAML_DOTNET_NEW),
                lock.replace(YAML_DOTNET_OLD_HASH, YAML_DOTNET_NEW_HASH),
                format!("{lock} "),
            ] {
                fs::write(&last, invalid)?;
                assert!(patch_yaml_dotnet(&source).is_err());
                assert_eq!(fs::read(&props)?, original);
            }
            fs::write(&last, lock)?;
            fs::set_permissions(&last, fs::Permissions::from_mode(0o755))?;
            assert!(patch_yaml_dotnet(&source).is_err());
            fs::set_permissions(&last, fs::Permissions::from_mode(0o644))?;
            patch_yaml_dotnet(&source)?;
            for row in crate::issued_inputs::MANIFEST.lines() {
                let (old, path) = row.split_once("  ").unwrap();
                let expected = YAML_DOTNET_INPUTS
                    .iter()
                    .find(|(name, _)| *name == path)
                    .map_or(old, |(_, hash)| *hash);
                let digest = |file| fs::read(file).map(|b| format!("{:x}", Sha256::digest(b)));
                assert_eq!(digest(source.join(path))?, expected, "{path}");
                if expected != old && FROZEN.lines().any(|p| p == path) {
                    assert_eq!(digest(payload.join(path))?, old, "{path}");
                }
            }
            assert!(patch_yaml_dotnet(&source).is_err());
            Ok(())
        }

        #[test]
        #[ignore = "requires the generic and restore release fixtures"]
        fn restore633_checks_the_selected_issuer_and_frozen_locks() -> Result<()> {
            let platform = env::var("TRURETURING_FIXTURE_PLATFORM")?;
            let stage = tempfile::tempdir()?;
            let source = stage.path().join("source");
            let payload = stage.path().join("payload");
            let generic =
                PathBuf::from(env::var_os("TRURETURING_ISSUED_FIXTURE").ok_or("missing fixture")?);
            let err = crate::issued_inputs::Issued::restore633(
                &generic,
                &platform,
                &generic.join(RUNTIME),
                &source,
                &payload,
            )
            .unwrap_err();
            assert!(err.to_string().contains("archive digest mismatch"));
            assert!(!source.exists() && !payload.exists());
            let dir = PathBuf::from(
                env::var_os("TRURETURING_633_FIXTURE").ok_or("missing restore fixture")?,
            );
            let binary = dir.join(RUNTIME);
            let prepare = |p, file: &Path| {
                crate::issued_inputs::Issued::restore633(&dir, p, file, &source, &payload)
            };
            assert!(prepare("../invalid", &binary).is_err());
            assert!(prepare(&platform, &dir.join("trureturing-scribe.tar.gz")).is_err());
            assert!(!payload.exists() && !source.exists());
            let launcher = prepare(&platform, &binary)?;
            assert_eq!(launcher, fs::read(binary)?);
            assert_eq!(fs::read(payload.join(RUNTIME))?, launcher);
            assert_eq!(
                fs::read(source.join(FETCH))?,
                fs::read(payload.join(FETCH))?
            );
            for name in [
                "lean_generation_facets.py",
                "lean_artifact_inventory.py",
                "restore_pr_reports.py",
            ] {
                assert!(payload.join("pr-report-readers").join(name).is_file());
            }
            let lean = source.join(YAML_DOTNET_INPUTS[2].0);
            let old = fs::read(&lean)?;
            let props = source.join(YAML_DOTNET_INPUTS[0].0);
            let original = fs::read(&props)?;
            fs::write(&lean, b"stale")?;
            assert!(patch_yaml_dotnet(&source).is_err());
            assert_eq!(fs::read(&props)?, original);
            fs::write(&lean, old)?;
            patch_yaml_dotnet(&source)?;
            for row in crate::issued_inputs::MANIFEST.lines() {
                let (old, path) = row.split_once("  ").unwrap();
                if path == FETCH {
                    assert_eq!(fs::read(source.join(path))?, fs::read(payload.join(path))?);
                    continue;
                }
                let expected = YAML_DOTNET_INPUTS
                    .iter()
                    .find(|(p, _)| *p == path)
                    .map_or(old, |(_, sha)| *sha);
                let digest = |file| fs::read(file).map(|b| format!("{:x}", Sha256::digest(b)));
                assert_eq!(digest(source.join(path))?, expected, "{path}");
                if expected != old && path.ends_with("packages.lock.json") {
                    assert_eq!(digest(payload.join(path))?, old, "{path}");
                }
            }
            Ok(())
        }

        #[test]
        fn published_dependency_must_match_the_engine_runtime_and_lock() -> Result<()> {
            let deps = json!({
                "runtimeTarget": {"name": "net10"},
                "targets": {"net10": {
                    "StrataLint.Engine/1.0.0": {"dependencies": {"YamlDotNet": "18.1.2"}},
                    "YamlDotNet/18.1.2": {"runtime": {"lib/net10.0/YamlDotNet.dll": {}}}
                }},
                "libraries": {"YamlDotNet/18.1.2": {"sha512": format!("sha512-{YAML_DOTNET_NEW_HASH}")}}
            });
            check_dependencies(&deps)?;
            for key in [
                "/runtimeTarget/name",
                "/targets/net10/StrataLint.Engine~11.0.0/dependencies/YamlDotNet",
                "/targets/net10/YamlDotNet~118.1.2/runtime/lib~1net10.0~1YamlDotNet.dll",
                "/libraries/YamlDotNet~118.1.2/sha512",
            ] {
                let mut wrong = deps.clone();
                *wrong.pointer_mut(key).unwrap() = json!("16.3.0");
                assert!(check_dependencies(&wrong).is_err(), "{key}");
            }
            Ok(())
        }

        #[test]
        fn publish_always_uses_private_nuget_caches() {
            let root = Path::new("private stage/source");
            let managed = Path::new("private stage/payload/managed");
            let cache = Path::new("private stage/nuget");
            let cmd = publish_command(root, managed, cache);
            assert_eq!(cmd.get_program(), "dotnet");
            assert_eq!(cmd.get_current_dir(), Some(root));
            assert!(cmd.get_args().eq([
                "publish",
                PROJECT,
                "--configuration",
                "Release",
                "--self-contained",
                "false",
                "-p:UseAppHost=false",
                "-p:RestoreLockedMode=true",
                "-p:ContinuousIntegrationBuild=true",
                "-p:PathMap=private stage/source=/trureturing-tools",
                "--output",
                "private stage/payload/managed",
            ]));
            let expected = [
                ("MSBUILDDISABLENODEREUSE", Some("1")),
                (
                    "NUGET_HTTP_CACHE_PATH",
                    Some("private stage/nuget/http-cache"),
                ),
                ("NUGET_PACKAGES", Some("private stage/nuget/packages")),
            ];
            let mut vars: Vec<_> = cmd
                .get_envs()
                .map(|(k, v)| (k.to_str().unwrap(), v.and_then(|p| p.to_str())))
                .collect();
            vars.sort_unstable();
            assert_eq!(vars, expected);
        }

        #[test]
        fn missing_or_stale_private_archive_is_rejected() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let cache = dir.path().join("private cache");
            let archive = cache.join("packages/yamldotnet/18.1.2/yamldotnet.18.1.2.nupkg");
            fs::create_dir_all(archive.parent().unwrap())?;
            assert!(check_archive(&cache)
                .unwrap_err()
                .to_string()
                .contains("yamldotnet.18.1.2.nupkg"));
            fs::write(archive, b"stale")?;
            assert_eq!(
                check_archive(&cache).unwrap_err().to_string(),
                "unexpected YamlDotNet archive SHA-512"
            );
            Ok(())
        }

        #[test]
        fn debug_symbols_are_removed_before_counting() {
            let tmp = tempfile::tempdir().unwrap();
            let root = tmp.path();
            let nested = root.join("sub");
            fs::create_dir(&nested).unwrap();
            for i in 0..35 {
                fs::write(nested.join(i.to_string()), []).unwrap();
            }
            fs::write(nested.join("debug.pdb"), []).unwrap();
            for name in [
                "StrataLint.Lean.dll",
                "StrataLint.Lean.deps.json",
                "StrataLint.Lean.runtimeconfig.json",
                "YamlDotNet.dll",
            ] {
                assert!(check_publish(root).unwrap_err().to_string().ends_with(name));
                fs::write(root.join(name), []).unwrap();
            }
            check_publish_structure(root).unwrap();
            assert_eq!(
                check_publish(root).unwrap_err().to_string(),
                "published YamlDotNet.dll does not match the audited package"
            );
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
        fn executable_check_precedes_output_and_archives() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let output = dir.path().join("output");
            let file = dir.path().join("input");
            fs::write(&output, b"keep")?;
            fs::write(&file, b"no")?;
            let error =
                assemble(Some("macos-aarch64".as_ref()), dir.path(), &file, &output).unwrap_err();
            assert!(error
                .to_string()
                .starts_with("expected a native executable at "));
            fs::set_permissions(&file, fs::Permissions::from_mode(0o100))?;
            let error =
                assemble(Some("macos-aarch64".as_ref()), dir.path(), &file, &output).unwrap_err();
            assert!(error.to_string().starts_with("output already exists: "));
            assert_eq!(fs::read(&output)?, b"keep");
            let link = dir.path().join("link");
            symlink("missing", &link)?;
            let error =
                assemble(Some("macos-aarch64".as_ref()), dir.path(), &file, &link).unwrap_err();
            assert!(error.to_string().starts_with("output already exists: "));
            assert!(link.is_symlink());
            Ok(())
        }
    }
}
