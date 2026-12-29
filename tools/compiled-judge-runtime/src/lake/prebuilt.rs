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
pub(super) fn local(cmd: &mut Command) -> &mut Command {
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

// The installed inventory owns source and revision checks. Only its Lake
// child uses a projected Reg. Keep both directories outside the child group.
#[cfg(not(verus_keep_ghost))]
pub(crate) const REG_VIEW: &str = "TRURETURING_INVENTORY_VIEW";

#[cfg(not(verus_keep_ghost))]
fn inventory(root: &Path, revision: &str, exe: &Path) -> Result<()> {
    use std::os::unix::fs::symlink;

    let program = dependencies::inventory_program();
    let git = env::var_os("STRATALINT_LEAN_READER_GIT")
        .filter(|git| !git.is_empty())
        .ok_or("missing reader Git")?;
    let adapter = root.join(GIT_ADAPTER);
    require_file(&adapter)?;
    if adapter.canonicalize()? != adapter
        || fs::metadata(&adapter)?.permissions().mode() & 0o111 == 0
    {
        return Err("reader Git adapter is unavailable".into());
    }
    let bin = tempfile::Builder::new()
        .prefix("lean-interface-bin-")
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir()?;
    let shim = bin.path().canonicalize()?;
    symlink(exe, shim.join("lake"))?;
    symlink(adapter, shim.join("git"))?;
    let path = env::var_os("PATH").ok_or("missing reader PATH")?;
    let path = env::join_paths(std::iter::once(shim).chain(env::split_paths(&path)))?;
    let view = tempfile::Builder::new()
        .prefix(".reg-inventory-")
        .permissions(fs::Permissions::from_mode(0o700))
        .tempdir_in(root)?;
    let mut cmd = command(&program);
    local(&mut cmd)
        .current_dir(root)
        .arg(root)
        .env("PATH", path)
        .env(REG_VIEW, view.path())
        .env("STRATALINT_LEAN_READER_GIT", root.join(git))
        .env("STRATALINT_LEAN_INVENTORY_READ_ONLY", "1")
        .env("GIT_NO_LAZY_FETCH", "1")
        .env("GIT_OPTIONAL_LOCKS", "0")
        .env("PYTHONDONTWRITEBYTECODE", "1");
    let output = process::run(&mut cmd, process::Check::Inventory(&program))
        .map_err(Into::into)
        .and_then(|out| reg::checked(&program, out));
    let result = dependencies::inventory(revision, output);
    let cleanup = view.close().and(bin.close());
    if let Err(error) = cleanup {
        if result.is_ok() {
            return Err(error.into());
        }
        eprintln!("cannot remove private interface workspace: {error}");
    }
    result
}

#[cfg(not(verus_keep_ghost))]
fn packages(admission: &Admission, exe: &Path) -> Result<()> {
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
        inventory(root, revision, exe)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn validate(admission: &Admission, exe: &Path) -> Result<()> {
    admission.owned_lake()?;
    let root = admission.root();
    if let Some(revision) = admission.omega_pin()? {
        if !dependencies::inspect_omega(root, revision, dependencies::run)? {
            return Err(dependencies::omega_mismatch(root, revision));
        }
    }
    packages(admission, exe)
        .map_err(|e| format!("{e}. Run make lean-report-prepare for the selected scope.").into())
}

#[cfg(not(verus_keep_ghost))]
fn invocation(
    root: &Path,
    exe: &Path,
    view: &Path,
    args: &[OsString],
    seconds: Option<f64>,
) -> Command {
    let mut cmd = scoped::invocation(|name| command(name), exe.as_os_str(), seconds);
    local(&mut cmd).current_dir(root);
    cmd.arg("prebuilt-workspace").arg(view);
    cmd.args(args);
    cmd
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn in_view(root: &Path, execute: impl FnOnce(&Path) -> Result<u8>) -> Result<u8> {
    // The timer can kill its entire group, including the callback.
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
    if let Err(error) = validate(&admission, exe) {
        eprintln!("{error}");
        return Ok(2);
    }
    in_view(root, |view| invoke(root, exe, view, args, forward))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn budgeted() -> bool {
    compute(
        env::var_os("STRATALINT_CI_COMPUTE_BUDGET").is_some_and(|s| !s.is_empty()),
        env::var_os("STRATALINT_CI_COMPUTE_ACTIVE").as_deref() == Some(OsStr::new("1")),
    )
}

#[cfg(not(verus_keep_ghost))]
fn invoke(
    root: &Path,
    exe: &Path,
    view: &Path,
    args: &[OsString],
    forward: fn(u32, Option<&File>) -> io::Result<()>,
) -> Result<u8> {
    scoped::with_allowance(root, |seconds| {
        let mut cmd = invocation(root, exe, view, args, seconds);
        // Keep forwarding to the callback, not to timeout. The timer owns
        // its group and must survive cancellation until the callback exits.
        let relay = seconds
            .map(|_| tempfile::NamedTempFile::new())
            .transpose()?;
        if let Some(file) = &relay {
            cmd.env(CANCEL, file.path());
        }
        command::guarded(
            &mut cmd,
            dependencies::fetch_budget(),
            command::Control::Group {
                timed: seconds.is_some(),
                send: &|pid| forward(pid, relay.as_ref().map(|file| file.as_file())),
            },
        )
    })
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
                Path::new("/private view"),
                &["one target".into()],
                compute(budget, active).then_some(13.25),
            );
            let mut expected = vec![];
            if wrapper {
                assert_eq!(cmd.get_program(), "timeout");
                expected.extend(["--kill-after=5s", "13.25s", "/one host/bin/prepare"]);
            } else {
                assert_eq!(cmd.get_program(), exe);
            }
            expected.extend(["prebuilt-workspace", "/private view", "one target"]);
            assert_eq!(cmd.get_args().collect::<Vec<_>>(), expected);
            let get = |key: &str| cmd.get_envs().find(|(k, _)| *k == key).map(|(_, v)| v);
            assert_eq!(
                get("STRATALINT_CI_COMPUTE_ACTIVE"),
                wrapper.then_some(Some(OsStr::new("1")))
            );
            assert_eq!(get(CANCEL), Some(None));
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
