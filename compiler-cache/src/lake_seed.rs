#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
const CURRENT: &str = "3965a19507e1736dfd1a6239cd9b0d0b4c12df32";
#[cfg(not(verus_keep_ghost))]
const HISTORICAL: &str = "2357651bf339ec2e691a62f4a8dc8445a09276d4";

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Issuer {
    Current,
    Historical,
    Installed,
    Unsupported,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Issuer::Current) <==> current,
    (result == Issuer::Historical) <==> !current && historical,
    (result == Issuer::Installed) <==> !current && !historical && installed,
    (result == Issuer::Unsupported) <==> !current && !historical && !installed,
))]
fn select_issuer(current: bool, historical: bool, installed: bool) -> Issuer {
    if current {
        Issuer::Current
    } else if historical {
        Issuer::Historical
    } else if installed {
        Issuer::Installed
    } else {
        Issuer::Unsupported
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> !installed && inspector_member,
))]
fn use_packaged_input(installed: bool, inspector_member: bool) -> bool {
    !installed && inspector_member
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> current && !aggregate && authenticated,
))]
fn allow_report_workspace(current: bool, aggregate: bool, authenticated: bool) -> bool {
    current && !aggregate && authenticated
}

#[cfg(test)]
#[test]
fn only_authenticated_standalone_current_reader_can_use_workspace() {
    for mask in 0..8 {
        assert_eq!(
            allow_report_workspace(mask & 4 != 0, mask & 2 != 0, mask & 1 != 0),
            mask == 5
        );
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{
        CURRENT, HISTORICAL, Issuer, allow_report_workspace, select_issuer, use_packaged_input,
    };
    use serde::Deserialize;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::io;
    use std::os::unix::process::CommandExt;
    use std::path::{Component, Path, PathBuf};
    use std::process::{Command, ExitCode};

    const INSPECTOR: &[&str] = &[
        "tools/lean-inspector",
        "tools/lean-inspector-reg",
        "tools/lean-inspector-interface",
    ];

    #[derive(Deserialize)]
    struct Pin {
        source_sha: String,
        sha256: String,
    }

    fn source_pin(root: &Path, issuer: &str) -> Result<Option<Pin>, Box<dyn std::error::Error>> {
        match fs::read(root.join("Meta/tools-release.json")) {
            Ok(bytes) => {
                let pin: Pin = serde_json::from_slice(&bytes)?;
                if pin.source_sha != issuer {
                    return Err(format!(
                        "installed tools issuer {} differs from requested {issuer}",
                        pin.source_sha
                    )
                    .into());
                }
                let stamp = fs::read_to_string(root.join("tools/.release-sha256"))?;
                if stamp.trim() != pin.sha256 {
                    return Err("installed tools stamp differs from its issuer pin".into());
                }
                Ok(Some(pin))
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error.into()),
        }
    }

    fn report_workspace(
        repository: &Path,
        source: Issuer,
        program: &OsStr,
    ) -> Result<PathBuf, Box<dyn std::error::Error>> {
        let aggregate = match fs::symlink_metadata(repository.join("Meta/tools-release.json")) {
            Ok(_) => true,
            Err(error) if error.kind() == io::ErrorKind::NotFound => false,
            Err(error) => return Err(error.into()),
        };
        let workspace = Path::new(program).canonicalize()?;
        if !workspace.is_file() {
            return Err("report workspace must be a regular file".into());
        }
        let config: toml::Value =
            fs::read_to_string(repository.join("Meta/scoped-report-workspace/mise.toml"))?
                .parse()?;
        let platform = match (env::consts::OS, env::consts::ARCH) {
            ("linux", "aarch64") => "linux_arm64",
            ("linux", "x86_64") => "linux_x64",
            ("macos", "aarch64") => "macos_arm64",
            _ => return Err("unsupported report workspace platform".into()),
        };
        let key = format!("filemap_validate_inputs_sha256_{platform}");
        let registered = config
            .get("vars")
            .and_then(|vars| vars.get(&key))
            .and_then(toml::Value::as_str)
            .ok_or("missing report workspace digest")?;
        let digest = format!("{:x}", Sha256::digest(fs::read(&workspace)?));
        if !allow_report_workspace(source == Issuer::Current, aggregate, digest == registered) {
            return Err("report workspace requires the current reader without an aggregate and a matching registered digest".into());
        }
        Ok(workspace)
    }

    fn inputs(
        root: &Path,
        package: &Path,
        issuer: &str,
        installed: bool,
    ) -> Result<BTreeMap<String, PathBuf>, Box<dyn std::error::Error>> {
        let mut inputs = BTreeMap::new();
        if installed {
            return Ok(inputs);
        }
        let git = Command::new("git")
            .current_dir(root)
            .args([
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
            ])
            .args(INSPECTOR)
            .output()?;
        if !git.status.success() {
            return Err(format!(
                "Git Inspector inventory failed: {}",
                String::from_utf8_lossy(&git.stderr)
            )
            .into());
        }
        let sources: BTreeSet<_> = git.stdout.split(|&byte| byte == 0).collect();
        // When the independent interface is configured, the issuer's own
        // interface inventory selects its manifest and config paths.
        let standalone_interface = issuer == CURRENT
            && root
                .join(".config/mise/conf.d/reg-interface.toml")
                .is_file();
        for row in fs::read_to_string(package.join("INPUTS.sha256"))?.lines() {
            let (digest, name) = row.split_once("  ").ok_or("invalid reader manifest row")?;
            let path = Path::new(name);
            if !path
                .components()
                .all(|part| matches!(part, Component::Normal(_)))
            {
                return Err(format!("invalid reader input path: {name}").into());
            }
            let inspector_member = INSPECTOR
                .iter()
                .any(|directory| path.starts_with(directory))
                && !(standalone_interface && path.starts_with(INSPECTOR[2]));
            if use_packaged_input(installed, inspector_member) {
                let host = root.join(path);
                if sources.contains(name.as_bytes()) && host.is_file() {
                    // The original Git query already lists this workspace input.
                    continue;
                }
                let file = if host.is_file() {
                    if format!("{:x}", Sha256::digest(fs::read(&host)?)) != digest {
                        return Err(format!(
                            "installed Inspector file differs from reader manifest: {name}"
                        )
                        .into());
                    }
                    host
                } else {
                    package.join(path)
                };
                if !fs::symlink_metadata(&file)?.is_file() {
                    return Err(
                        format!("reader input must be a regular file: {}", file.display()).into(),
                    );
                }
                inputs.insert(name.to_owned(), file);
            }
        }
        Ok(inputs)
    }

    pub fn package(args: &[OsString]) -> Result<(), Box<dyn std::error::Error>> {
        let [current, historical, output] = args else {
            return Err("expected current source, historical source, and package directory".into());
        };
        let directory = Path::new(env!("CARGO_MANIFEST_DIR")).canonicalize()?;
        let cwd = env::current_dir()?;
        for (issuer, source, stem) in [
            (CURRENT, current, "lake-seed-inputs"),
            (HISTORICAL, historical, "lake-seed-historical"),
        ] {
            let target = cwd.join(output).join(issuer);
            let manifest = fs::read_to_string(directory.join(format!("{stem}.sha256")))?;
            for row in manifest.lines() {
                let (digest, name) = row.split_once("  ").ok_or("invalid reader manifest row")?;
                let relative = Path::new(name);
                if !relative.starts_with("tools")
                    || !relative
                        .components()
                        .all(|part| matches!(part, Component::Normal(_)))
                {
                    return Err(format!("invalid reader input path: {name}").into());
                }
                let original = Path::new(source).join(relative);
                if !fs::symlink_metadata(&original)?.is_file() {
                    return Err(format!(
                        "reader input must be a regular file: {}",
                        original.display()
                    )
                    .into());
                }
                let bytes = fs::read(&original)?;
                if format!("{:x}", Sha256::digest(&bytes)) != digest {
                    return Err(format!(
                        "issuer {issuer} reader input differs from its pin: {name}"
                    )
                    .into());
                }
                let file = target.join(relative);
                fs::create_dir_all(file.parent().ok_or("missing package directory")?)?;
                fs::write(file, bytes)?;
            }
            fs::write(target.join("INPUTS.sha256"), manifest)?;
            let status = Command::new("patch")
                .current_dir(&target)
                .args(["-p1", "-F", "0", "-i"])
                .arg(directory.join(format!("{stem}.patch")))
                .status()?;
            if !status.success() {
                return Err(format!("adaptation failed for issuer {issuer}: {status}").into());
            }
        }
        Ok(())
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        let [repo_option, root, targets_option, targets, options @ ..] = args else {
            return usage();
        };
        if repo_option != "--repository" || targets_option != "--targets-file" {
            return usage();
        }
        let mut issuer = None;
        let mut utility = None;
        let mut workspace = None;
        let mut version = None;
        let mut options = options.chunks_exact(2);
        for pair in &mut options {
            match pair[0].to_str() {
                Some("--issuer") if issuer.is_none() => issuer = Some(pair[1].as_os_str()),
                Some("--utility-reader") if utility.is_none() => {
                    utility = Some(pair[1].as_os_str())
                }
                Some("--report-workspace") if workspace.is_none() => {
                    workspace = Some(pair[1].as_os_str())
                }
                Some("--version") if version.is_none() => version = Some(pair[1].as_os_str()),
                _ => return usage(),
            }
        }
        if !options.remainder().is_empty() {
            return usage();
        }
        match restore(root, targets, issuer, utility, workspace, version) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("Lake seed restore: {error}");
                ExitCode::FAILURE
            }
        }
    }

    fn usage() -> ExitCode {
        eprintln!(
            "usage: trureturing-compiler-publication restore-lake-seed --repository PATH --targets-file FILE [--issuer SHA] [--utility-reader DLL] [--report-workspace PROGRAM] [--version RELEASE]"
        );
        ExitCode::from(2)
    }

    fn restore(
        root: &OsStr,
        targets: &OsStr,
        requested_issuer: Option<&OsStr>,
        utility: Option<&OsStr>,
        workspace: Option<&OsStr>,
        version: Option<&OsStr>,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let issuer = requested_issuer
            .unwrap_or_else(|| OsStr::new(CURRENT))
            .to_str()
            .filter(|sha| {
                sha.len() == 40
                    && sha
                        .bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            })
            .ok_or("expected a full tools issuer SHA")?;
        let repository = Path::new(root).canonicalize()?;
        // An explicit issuer identifies the selected tools checkout. The default
        // uses this release's reader even when measuring a different historical tree.
        let installed = requested_issuer.is_some() && source_pin(&repository, issuer)?.is_some();
        let source = select_issuer(issuer == CURRENT, issuer == HISTORICAL, installed);
        let entry = Path::new("tools/scripts/worktree/lean_module_cache.py");
        let (entry, projected_inputs) = match source {
            Issuer::Unsupported => {
                return Err(
                    "unsupported Lake seed reader issuer without an installed archive".into(),
                );
            }
            Issuer::Installed => (repository.join(entry), BTreeMap::new()),
            Issuer::Current | Issuer::Historical => {
                let binary = env::current_exe()?.canonicalize()?;
                let package = binary
                    .parent()
                    .ok_or("missing binary directory")?
                    .join("../lib/lake-seed")
                    .join(issuer)
                    .canonicalize()?;
                let inputs = inputs(&repository, &package, issuer, installed)?;
                (package.join(entry), inputs)
            }
        };
        let mut command = Command::new("python3");
        command
            .args(["-I", "-B", "-c", "import pathlib, runpy, sys; sys.argv.pop(0); sys.path.insert(0, str(pathlib.Path(sys.argv[0]).parent)); runpy.run_path(sys.argv[0], run_name='__main__')"])
            .arg(entry)
            .arg("--repository")
            .arg(&repository)
            .args(["restore", "--lake-seed", "--targets-file"])
            .arg(targets)
            .env("COMPILER_CACHE_INSPECTOR_INPUTS", serde_json::to_string(&projected_inputs)?)
            .env_remove("COMPILER_CACHE_UTILITY_READER")
            .env_remove("COMPILER_CACHE_REPORT_WORKSPACE");
        if source != Issuer::Installed {
            command.env_remove("TRURETURING_COMPILER_CACHE_COMPONENT");
        }
        if let Some(workspace) = workspace {
            command.env(
                "COMPILER_CACHE_REPORT_WORKSPACE",
                report_workspace(&repository, source, workspace)?,
            );
        }
        if let Some(version) = version {
            command.arg("--version").arg(version);
        }
        if let Some(utility) = utility {
            let utility = Path::new(utility).canonicalize()?;
            if !utility.is_file() {
                return Err("utility reader must be a regular file".into());
            }
            command.env("COMPILER_CACHE_UTILITY_READER", utility);
        }
        Err(command.exec().into())
    }
}
