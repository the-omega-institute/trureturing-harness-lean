//! The two dedicated cache preparation profiles enter here for their last
//! Report build. The scoped writer also uses the same local-only runner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (nonblank && !relative && !separator && revision),
))]
fn valid_pin(nonblank: bool, relative: bool, separator: bool, revision: bool) -> bool {
    nonblank && !relative && !separator && revision
}

#[cfg_attr(verus_keep_ghost, verus_spec(needed => ensures
    needed == (git && !omega),
))]
fn check_head(git: bool, omega: bool) -> bool {
    git && !omega
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (success && same),
))]
fn checked_out(success: bool, same: bool) -> bool {
    success && same
}

#[cfg_attr(verus_keep_ghost, verus_spec(wrap => ensures
    wrap == (budget && !active),
))]
fn compute(budget: bool, active: bool) -> bool {
    budget && !active
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use admission::Admission;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;

#[cfg(not(verus_keep_ghost))]
fn local(cmd: &mut Command) -> &mut Command {
    cmd.env_remove("LAKE_ARTIFACT_CACHE")
        .env("LAKE_NO_CACHE", "true")
        .env("MATHLIB_NO_CACHE_ON_UPDATE", "1")
        .env("CURL", "false")
}

#[cfg(not(verus_keep_ghost))]
fn package(root: &Path, name: &str, revision: &str) -> Result<()> {
    if !valid_pin(
        !name.trim().is_empty(),
        matches!(name, "." | ".."),
        name.contains(['/', '\\']),
        pins::revision(revision),
    ) {
        return Err("Invalid pinned Git package in lake-manifest.json".into());
    }
    // Ordinary manifest entries can share a checkout. Only Omega and the
    // Reg interface have an independent no-symlink ownership requirement.
    let dir = root.join(".lake/packages").join(name);
    if !dir.join(".git").exists() {
        return Err(format!("Missing prebuilt Git dependency {name} at {revision}").into());
    }
    let head = dependencies::run(
        &dir,
        "git",
        &["rev-parse", "--verify", "HEAD"],
        dependencies::fetch_budget(),
    )?;
    if !checked_out(
        head.status.success(),
        String::from_utf8_lossy(&head.stdout).trim() == revision,
    ) {
        return Err(
            format!("Prebuilt Git dependency {name} is not checked out at {revision}").into(),
        );
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn packages(admission: &Admission) -> Result<()> {
    let root = admission.root();
    // Use the exact bytes already admitted under the install lock. A map
    // keyed by name would lose manifest order and repeated dependencies.
    let manifest: serde_json::Value = serde_json::from_str(&admission.pins.manifest)?;
    for row in manifest["packages"]
        .as_array()
        .ok_or("missing package list")?
    {
        if check_head(row["type"] == "git", row["name"] == "omegamath") {
            package(
                root,
                row["name"].as_str().unwrap_or_default(),
                row["rev"].as_str().unwrap_or_default(),
            )?;
        }
    }
    if let Some(revision) = admission
        .workspace
        .as_ref()
        .and_then(|pins| pins.interface.as_deref())
    {
        dependencies::checkout(root, "leanInspectorInterface")?;
        package(root, "leanInspectorInterface", revision)?;
        let mut cmd = command("python3");
        local(&mut cmd)
            .arg("-B")
            .arg(root.join("tools/lean-inspector/native.py"))
            .arg("prebuilt-interface-inventory")
            .arg(dependencies::inventory_program())
            .arg(root);
        dependencies::inventory(root, revision, "python3", &mut cmd)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn validate(admission: &Admission) -> Result<()> {
    admission.owned_lake()?;
    let root = admission.root();
    if let Some(revision) = admission.omega_pin()? {
        if !dependencies::inspect_omega(root, revision, dependencies::run)? {
            return Err(dependencies::omega_mismatch(root, revision));
        }
    }
    packages(admission)
        .map_err(|e| format!("{e}. Run make lean-report-prepare for the selected scope.").into())
}

#[cfg(not(verus_keep_ghost))]
fn invocation(
    root: &Path,
    exe: &Path,
    view: Option<&Path>,
    args: &[OsString],
    wrap: bool,
) -> Command {
    let mut cmd = if wrap {
        let mut budget = command("python3");
        budget
            .arg(root.join("tools/scripts/workflow/ci_compute.py"))
            .args(["run", "--"])
            .arg(exe);
        budget
    } else {
        command(exe)
    };
    local(&mut cmd).current_dir(root);
    if let Some(dir) = view {
        cmd.arg("prebuilt-workspace").arg(dir);
    }
    cmd.args(args);
    cmd
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn in_view(root: &Path, execute: impl FnOnce(&Path) -> Result<u8>) -> Result<u8> {
    // The budget wrapper can kill its entire group, including the callback.
    // Keep the sole directory owner with the writer, outside that group.
    let tools = root.join("tools");
    if tools.canonicalize()? != tools {
        return Err("expected the report tools directory".into());
    }
    let view = tempfile::Builder::new()
        .prefix(".report-workspace-")
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in(tools)?;
    let result = execute(view.path());
    if let Err(error) = view.close() {
        if matches!(result, Ok(0)) {
            return Err(error.into());
        }
        eprintln!("cannot remove private Report workspace: {error}");
    }
    result
}

#[cfg(not(verus_keep_ghost))]
pub(crate) const CANCEL: &str = "TRURETURING_PREBUILT_CANCEL";

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run(
    root: &Path,
    exe: &Path,
    args: &[OsString],
    forward: fn(u32, Option<&File>) -> io::Result<()>,
) -> Result<u8> {
    let admission = match admission::enter(root) {
        Ok(owner) => owner,
        Err(failure) => {
            io::stderr().write_all(&failure.render(root)?)?;
            return Ok(2);
        }
    };
    if let Err(error) = validate(&admission) {
        eprintln!("{error}");
        return Ok(2);
    }
    in_view(root, |view| invoke(root, exe, Some(view), args, forward))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn scoped(
    root: &Path,
    args: &[OsString],
    forward: fn(i32) -> io::Result<()>,
    check_plan: impl FnOnce() -> Result<bool>,
) -> Result<u8> {
    let admission = match admission::enter(root) {
        Ok(owner) => owner,
        Err(failure) => {
            io::stderr().write_all(&failure.render(root)?)?;
            return Ok(2);
        }
    };
    // Recheck the selected group and input table while the physical writer
    // is held, before retiring anything or materializing dependencies.
    if !check_plan()? {
        return Err("scoped command differs from the selected preparation plan".into());
    }
    let state = cache::State::inspect(admission.owned_lake()?);
    let mut receipt = receipt::Receipt::new("ready", root, Some(&admission.pins.identity));
    receipt.method = "lake-local";
    receipt.archive_status = "skipped";
    receipt.archive_skip_reason = Some("scoped build");
    writer::admitted(&admission, state, receipt, false, |bytes| {
        io::stdout().write_all(bytes)?;
        io::stdout().flush()?;
        use std::os::unix::process::CommandExt;
        let wrap = budgeted();
        let (program, tail) = args.split_first().ok_or("missing scoped command")?;
        let mut cmd = invocation(root, Path::new(program), None, tail, wrap);
        cmd.env_remove(CANCEL).process_group(0);
        command::guarded(
            &mut cmd,
            dependencies::fetch_budget(),
            command::Control::Scoped {
                timed: wrap,
                send: forward,
            },
        )
    })
}

#[cfg(not(verus_keep_ghost))]
fn budgeted() -> bool {
    compute(
        env::var_os("STRATALINT_CI_COMPUTE_BUDGET").is_some_and(|s| !s.is_empty()),
        env::var_os("STRATALINT_CI_COMPUTE_ACTIVE").as_deref() == Some(OsStr::new("1")),
    )
}

#[cfg(not(verus_keep_ghost))]
fn invoke(
    root: &Path,
    exe: &Path,
    view: Option<&Path>,
    args: &[OsString],
    forward: fn(u32, Option<&File>) -> io::Result<()>,
) -> Result<u8> {
    let wrap = budgeted();
    let mut cmd = invocation(root, exe, view, args, wrap);
    // ci_compute owns the allowance and timeout owns its process group.
    // Interrupting Python here would orphan the callback and lose accounting.
    // A private file survives the wrapper closing all non-stdio descriptors.
    cmd.env_remove(CANCEL);
    let relay = wrap.then(tempfile::NamedTempFile::new).transpose()?;
    if let Some(file) = &relay {
        cmd.env(CANCEL, file.path());
    }
    command::guarded(
        &mut cmd,
        dependencies::fetch_budget(),
        command::Control::Prebuilt(&|pid| forward(pid, relay.as_ref().map(|file| file.as_file()))),
    )
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn only_manifest_git_rows_except_omega_require_a_head() {
        assert!(check_head(true, false));
        for (git, omega) in [(false, false), (false, true), (true, true)] {
            assert!(!check_head(git, omega));
        }
        for (ok, same) in [(false, false), (true, false), (false, true)] {
            assert!(!checked_out(ok, same));
        }
    }

    #[test]
    fn reject_invalid_pins_before_git_or_lake() -> Result<()> {
        let fixture = tempfile::tempdir()?;
        let root = fixture.path();
        let revision = "a".repeat(40);
        for name in ["", "  ", ".", "..", "pkg/subdir", "pkg\\file"] {
            assert_eq!(
                package(root, name, &revision).unwrap_err().to_string(),
                "Invalid pinned Git package in lake-manifest.json"
            );
        }
        assert!(package(root, "pkg", &"A".repeat(40)).is_err());
        let dir = root.join(".lake/packages");
        fs::create_dir_all(&dir)?;
        symlink("missing", dir.join("pkg"))?;
        assert!(package(root, "pkg", &revision)
            .unwrap_err()
            .to_string()
            .contains("Missing prebuilt Git dependency pkg"));
        symlink("missing", dir.join("leanInspectorInterface"))?;
        assert!(dependencies::checkout(root, "leanInspectorInterface")
            .unwrap_err()
            .to_string()
            .contains("symlink"));
        Ok(())
    }

    #[test]
    fn only_the_guarded_callback_uses_an_inactive_selected_budget() {
        let root = Path::new("/one host");
        let exe = root.join("bin/prepare");
        for (budget, active, wrapper) in [
            (false, false, false),
            (false, true, false),
            (true, false, true),
            (true, true, false),
        ] {
            let cmd = invocation(
                root,
                &exe,
                Some(Path::new("/private view")),
                &["one target".into()],
                compute(budget, active),
            );
            let mut expected = vec![];
            if wrapper {
                assert_eq!(cmd.get_program(), "python3");
                expected.extend([
                    "/one host/tools/scripts/workflow/ci_compute.py",
                    "run",
                    "--",
                    "/one host/bin/prepare",
                ]);
            } else {
                assert_eq!(cmd.get_program(), exe);
            }
            expected.extend(["prebuilt-workspace", "/private view", "one target"]);
            assert_eq!(cmd.get_args().collect::<Vec<_>>(), expected);
            let get = |key: &str| cmd.get_envs().find(|(k, _)| *k == key).map(|(_, v)| v);
            assert_eq!(get("LAKE_ARTIFACT_CACHE"), Some(None));
            for (key, value) in [
                ("LAKE_NO_CACHE", "true"),
                ("MATHLIB_NO_CACHE_ON_UPDATE", "1"),
                ("CURL", "false"),
            ] {
                assert_eq!(get(key), Some(Some(OsStr::new(value))));
            }
        }
    }
}
