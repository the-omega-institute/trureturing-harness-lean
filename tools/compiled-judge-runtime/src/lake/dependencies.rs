#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(clean => ensures
    clean <==> (success && empty),
))]
fn verified_clean(success: bool, empty: bool) -> bool {
    success && empty
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::process::Output;
#[cfg(not(verus_keep_ghost))]
use std::time::Duration;

#[cfg(not(verus_keep_ghost))]
const OMEGA: &str = "omegamath";
#[cfg(not(verus_keep_ghost))]
const INTERFACE: &str = "leanInspectorInterface";

#[cfg(not(verus_keep_ghost))]
fn timeout(value: Option<&str>) -> Duration {
    let seconds = value
        .and_then(|v| {
            v.trim_matches(|c: char| c.is_ascii_whitespace())
                .parse::<i32>()
                .ok()
        })
        .unwrap_or(21600);
    Duration::from_secs(crate::lake::policy::dependency_seconds(seconds))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn fetch_budget() -> Duration {
    timeout(
        env::var("STRATALINT_LEAN_CACHE_TIMEOUT_SECONDS")
            .ok()
            .as_deref(),
    )
}

#[cfg(not(verus_keep_ghost))]
impl admission::Admission {
    pub(super) fn run_dependency(
        &self,
    ) -> impl Fn(&Path, &str, &[&str], Duration) -> Result<Output> + Copy + '_ {
        move |root, program, args, budget| {
            let mut cmd = command(program);
            if program == "lake" {
                self.protect(&mut cmd);
            }
            Ok(process::run_for(
                cmd.current_dir(root).args(args),
                if self.reader.is_some() && program == "lake" {
                    process::Check::Producer
                } else {
                    process::Check::Workspace(program)
                },
                budget,
            )?)
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn run(root: &Path, program: &str, args: &[&str], budget: Duration) -> Result<Output> {
    Ok(process::run_for(
        command(program).current_dir(root).args(args),
        process::Check::Workspace(program),
        budget,
    )?)
}

#[cfg(not(verus_keep_ghost))]
fn checkout(root: &Path, name: &str) -> Result<PathBuf> {
    let packages = root.join(".lake/packages");
    let dir = packages.join(name);
    if packages.is_symlink() || dir.is_symlink() {
        return Err(format!(
            "Cannot verify pinned Git dependency through a symlink at {}",
            dir.display()
        )
        .into());
    }
    Ok(dir)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn inspect_omega(
    root: &Path,
    revision: &str,
    invoke: impl Fn(&Path, &str, &[&str], Duration) -> Result<Output> + Copy,
) -> Result<bool> {
    let dir = checkout(root, OMEGA)?;
    if !dir.exists() {
        return Ok(false);
    }
    if !dir.join(".git").exists() {
        return Err(format!(
            "Pinned dependency at {} is not a Git checkout",
            dir.display()
        )
        .into());
    }
    let limit = Duration::from_secs(300);
    let head = invoke(&dir, "git", &["rev-parse", "--verify", "HEAD"], limit)?;
    let actual = std::str::from_utf8(&head.stdout)?.trim();
    if !head.status.success() || !pins::revision(actual) {
        return Err(format!("Could not read the Git revision at {}", dir.display()).into());
    }
    let status = invoke(
        &dir,
        "git",
        &[
            "--no-optional-locks",
            "status",
            "--porcelain=v1",
            "--untracked-files=normal",
        ],
        limit,
    )?;
    if !verified_clean(status.status.success(), status.stdout.is_empty()) {
        return Err(format!(
            "Pinned Git dependency {OMEGA} could not be verified clean. Check {}",
            dir.display()
        )
        .into());
    }
    Ok(actual == revision)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn omega(
    root: &Path,
    revision: &str,
    invoke: impl Fn(&Path, &str, &[&str], Duration) -> Result<Output> + Copy,
) -> Result<()> {
    if inspect_omega(root, revision, invoke)? {
        return Ok(());
    }
    let output = invoke(root, "lake", &["env", "lean", "--version"], fetch_budget())?;
    if !output.status.success() {
        return Err(format!(
            "Lake could not prepare {OMEGA} at {revision}: {}",
            std::str::from_utf8(&output.stderr)?.trim()
        )
        .into());
    }
    if inspect_omega(root, revision, invoke)? {
        return Ok(());
    }
    let reason = if root.join(".lake/packages").join(OMEGA).is_dir() {
        format!("Pinned Git dependency {OMEGA} is not checked out at {revision}")
    } else {
        format!("Missing pinned Git dependency {OMEGA} at {revision}")
    };
    Err(format!("{reason}. Run make lean-report-prepare for the selected scope.").into())
}

// The Report launcher passes no --prebuilt. The inventory checks the resolved
// workspace even when the initial Git checkout already had the requested HEAD.
#[cfg(not(verus_keep_ghost))]
fn prepare_interface(
    root: &Path,
    revision: &str,
    invoke: impl Fn(&Path, &str, &[&str], Duration) -> Result<Output> + Copy,
) -> Result<()> {
    let dir = checkout(root, INTERFACE)?;
    let valid = if dir.join(".git").exists() {
        let head = invoke(
            &dir,
            "git",
            &["rev-parse", "--verify", "HEAD"],
            fetch_budget(),
        )?;
        head.status.success() && String::from_utf8_lossy(&head.stdout).trim() == revision
    } else {
        false
    };
    if !valid {
        let output = invoke(root, "lake", &["-d", "Reg", "env", "true"], fetch_budget())?;
        if !output.status.success() {
            return Err(format!(
                "Lake could not prepare {INTERFACE} at {revision}: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            )
            .into());
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
impl admission::Admission {
    pub(super) fn interface(&self, revision: &str) -> Result<()> {
        let root = self.root();
        prepare_interface(root, revision, self.run_dependency())?;
        let program = self
            .reader
            .as_ref()
            .and_then(|reader| reader.inventory())
            .or_else(|| env::var("TRURETURING_INTERFACE_INVENTORY").ok())
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "trureturing-interface-inventory".into());
        // The interface inventory itself runs a Lake script in Reg.
        let mut inventory = command(&program);
        self.protect(&mut inventory);
        let bytes = reg::output(root, &program, inventory.arg(root), self.reader.is_some())
            .map_err(|e| format!("Reg interface inventory failed: {e}"))?;
        let manifest: serde_json::Value = serde_json::from_slice(&bytes)
            .map_err(|e| format!("Reg interface inventory failed: {e}"))?;
        let actual = manifest.get("revision").ok_or(
            "Reg interface inventory failed: The given key was not present in the dictionary.",
        )?;
        if actual != revision {
            return Err(format!("Reg interface inventory selected a different revision than the workspace owner ({revision})").into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn output(status: i32, stdout: &str, stderr: &str) -> Result<Output> {
        Ok(Output {
            status: ExitStatus::from_raw(status << 8),
            stdout: stdout.into(),
            stderr: stderr.into(),
        })
    }

    #[test]
    fn configured_budget_matches_integer_bounds() {
        for (input, seconds) in [
            (None, 21600),
            (Some("  +301 "), 301),
            (Some("-1"), 300),
            (Some("40000"), 21600),
            (Some("-2147483649"), 21600),
            (Some("5.5"), 21600),
        ] {
            assert_eq!(timeout(input).as_secs(), seconds);
        }
    }

    #[test]
    fn missing_checkouts_request_their_respective_lake_workspace() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let revision = "a".repeat(40);
        let err = omega(temp.path(), &revision, |_, program, args, _| {
            assert_eq!(program, "lake");
            assert_eq!(args, ["env", "lean", "--version"]);
            output(1, "", "offline\n")
        })
        .unwrap_err();
        assert_eq!(
            err.to_string(),
            format!("Lake could not prepare omegamath at {revision}: offline")
        );
        let err = prepare_interface(temp.path(), &revision, |_, program, args, _| {
            assert_eq!(program, "lake");
            assert_eq!(args, ["-d", "Reg", "env", "true"]);
            output(1, "", "offline\n")
        })
        .unwrap_err();
        assert_eq!(
            err.to_string(),
            format!("Lake could not prepare leanInspectorInterface at {revision}: offline")
        );
        Ok(())
    }

    #[test]
    fn omega_rechecks_after_lake_and_preserves_dirty_checkout() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let dir = checkout(root, OMEGA)?;
        fs::create_dir_all(dir.join(".git"))?;
        let requested = "a".repeat(40);
        omega(root, &requested, |cwd, program, args, budget| {
            match (program, args) {
                ("git", ["rev-parse", "--verify", "HEAD"]) => {
                    assert_eq!(budget, Duration::from_secs(300));
                    output(
                        0,
                        &(if cwd.join("prepared").is_file() {
                            "a"
                        } else {
                            "b"
                        })
                        .repeat(40),
                        "",
                    )
                }
                (
                    "git",
                    ["--no-optional-locks", "status", "--porcelain=v1", "--untracked-files=normal"],
                ) => output(0, "", ""),
                ("lake", ["env", "lean", "--version"]) => {
                    fs::write(cwd.join(".lake/packages/omegamath/prepared"), "")?;
                    output(0, "", "")
                }
                _ => panic!("unexpected command {program} {args:?}"),
            }
        })?;
        assert!(dir.join("prepared").is_file());
        let err = omega(root, &requested, |_, program, args, _| {
            assert_eq!(program, "git");
            if args[0] == "rev-parse" {
                output(0, &"b".repeat(40), "")
            } else {
                output(0, "?? dirty", "")
            }
        })
        .unwrap_err();
        assert!(err.to_string().contains("could not be verified clean"));
        Ok(())
    }
}
