#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::policy::{build_scope, BuildScope};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(complete => ensures
    complete == (finished > 0 && pending == 0)))]
fn complete_plan(finished: usize, pending: usize) -> bool {
    finished != 0 && pending == 0
}

#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let bytes = checked_output(
        command("git").current_dir(root).args(args),
        "query build checkout",
    )?;
    Ok(bytes.strip_suffix(b"\n").unwrap_or(&bytes).to_vec())
}

#[cfg(not(verus_keep_ghost))]
fn common_dir(root: &Path) -> Result<PathBuf> {
    Ok(OsString::from_vec(git(
        root,
        &["rev-parse", "--path-format=absolute", "--git-common-dir"],
    )?)
    .into())
}

#[cfg(not(verus_keep_ghost))]
fn warming_allowed(root: &Path) -> Result<bool> {
    let dir = git(root, &["rev-parse", "--absolute-git-dir"])?;
    Ok(
        git(root, &["symbolic-ref", "--quiet", "--short", "HEAD"])? == b"dev"
            && Path::new(OsStr::from_bytes(&dir)).canonicalize()?
                == common_dir(root)?.canonicalize()?
            && git(root, &["status", "--porcelain", "--untracked-files=normal"])?.is_empty(),
    )
}

// Validate the entire NUL-delimited plan before starting any workspace.
#[cfg(not(verus_keep_ghost))]
fn groups(bytes: &[u8]) -> Option<Vec<Vec<&OsStr>>> {
    let mut groups = Vec::new();
    let mut args = Vec::new();
    for field in bytes.strip_suffix(&[0])?.split(|b| *b == 0) {
        if field.is_empty() {
            if args.is_empty() {
                return None;
            }
            groups.push(std::mem::take(&mut args));
        } else {
            args.push(OsStr::from_bytes(field));
        }
    }
    complete_plan(groups.len(), args.len()).then_some(groups)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn run(root: &Path, package: &Path, targets: &[OsString], guard: &File) -> Result<u8> {
    let enabled = |key: &str| env::var_os(key).as_deref() == Some(OsStr::new("1"));
    let blank = targets
        .iter()
        .any(|arg| arg.as_bytes().iter().all(u8::is_ascii_whitespace));
    let full = match build_scope(targets.len(), blank, enabled("FULL_BUILD")) {
        BuildScope::Full => true,
        BuildScope::Named => false,
        BuildScope::Refuse => {
            eprintln!(
                "{}",
                if blank {
                    "empty module target is forbidden"
                } else {
                    "full build requires explicit FULL_BUILD=1"
                }
            );
            return Ok(2);
        }
    };
    let warm = full && enabled("STRATALINT_WARM_DONOR");
    if warm && !matches!(warming_allowed(root), Ok(true)) {
        eprintln!("warm publication requires a clean dev checkout");
        return Ok(2);
    }
    let dedicated = root.join("Meta/lake-build-plan");
    let profile = if kind(&dedicated.join("mise.toml"))?.is_some() {
        dedicated
    } else {
        root.join("Meta/lean-build-workspace")
    };
    let tool = "http:trureturing-lake-build-plan";
    install_tool(&profile, "mise.toml", tool)?;
    let planner = which(&profile, "mise.toml", tool, PLANNER)?;

    // The install guard comes first. The common lock spans every Lake group.
    let _build_lock = if enabled("LEAN_SKIP_LOCK") {
        None
    } else {
        let path = common_dir(root)?.join("stratalint-lean-build.lock");
        let lock = OpenOptions::new()
            .append(true)
            .create(true)
            .custom_flags(libc::O_NOFOLLOW)
            .open(path)?;
        if let Err(error) = lock.try_lock() {
            match error {
                fs::TryLockError::WouldBlock => {
                    eprintln!("lean-cache-run: waiting for another Lean build to finish");
                    lock.lock()?;
                }
                fs::TryLockError::Error(error) => return Err(error.into()),
            }
        }
        Some(lock)
    };
    let mut reader = match lake_reader(root, package) {
        Ok(reader) => reader,
        Err(error) => {
            eprintln!("{error}");
            return Ok(2);
        }
    };
    if full {
        reader.env("FULL_BUILD", "1");
    }
    if warm {
        reader
            .env("LAKE_ARTIFACT_CACHE", "true")
            .env("LAKE_RESTORE_ARTIFACTS", "true")
            .env("STRATALINT_ACCEPT_COLD_BUILD", "1");
    }
    let plan = command(planner)
        .current_dir(root)
        .envs(reader.get_envs().filter_map(|(k, v)| v.map(|v| (k, v))))
        .arg(root)
        .arg("--")
        .args(targets)
        .stderr(Stdio::inherit())
        .output()?;
    if !plan.status.success() {
        return Ok(exit_status(plan.status));
    }
    let Some(groups) = groups(&plan.stdout) else {
        eprintln!("incomplete Lake invocation");
        return Ok(2);
    };
    for args in groups {
        let mut driver = command(reader.get_program());
        driver
            .current_dir(root)
            .envs(reader.get_envs().filter_map(|(k, v)| v.map(|v| (k, v))))
            .args(reader.get_args())
            .args(["--", "lake", "--log-level=error"])
            .args(args);
        let code = run_driver(&mut driver, "dotnet", guard);
        if code != 0 {
            return Ok(code);
        }
    }
    Ok(0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_partial_plans_and_preserves_arguments() {
        for bad in [
            &b""[..],
            b"\0",
            b"build\0",
            b"build\0\0\0",
            b"build\0\0x",
            b"build\0\0x\0",
        ] {
            assert!(groups(bad).is_none());
        }
        let plan = groups(b"build\0a b\0\0-d\0Reg\0build\0\0").unwrap();
        assert_eq!(
            plan,
            [["build", "a b"].to_vec(), ["-d", "Reg", "build"].to_vec()]
        );
    }
}
