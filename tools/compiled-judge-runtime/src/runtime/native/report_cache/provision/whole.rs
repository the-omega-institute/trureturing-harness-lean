#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == ((48 <= c && c <= 57) || (65 <= c && c <= 90) ||
        (97 <= c && c <= 122) || c == 95 || c == 45),
))]
fn release_suffix_byte(c: u8) -> bool {
    (c >= 48 && c <= 57) || (c >= 65 && c <= 90) || (c >= 97 && c <= 122) || c == 95 || c == 45
}

#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg(not(verus_keep_ghost))]
fn absent(path: &Path) -> Result<()> {
    if path.exists() || path.is_symlink() {
        return Err(format!(
            "new worktree unexpectedly contains .lake: {}",
            path.display()
        )
        .into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn unavailable(donor: &Path, revision: &str, busy: &str) -> Result<Option<String>> {
    let current = stamp(&donor.join(".lake"), revision);
    if let Some(reason) = report_donor::stamp_reason(&current) {
        return Ok(Some(reason.to_owned()));
    }
    Ok(report_donor::busy(donor)?.then(|| busy.to_owned()))
}

#[cfg(not(verus_keep_ghost))]
fn strip_release_dirs(staged: &Path) -> Result<()> {
    for entry in fs::read_dir(staged)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(suffix) = name.as_bytes().strip_prefix(b".release-") else {
            continue;
        };
        if !suffix.is_empty()
            && suffix.iter().all(|&c| release_suffix_byte(c))
            && entry.path().is_dir()
        {
            clonefile::remove(&entry.path())?;
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn install(
    admission: &Admission,
    donor: &Path,
    linked: bool,
    trace: &mut Trace,
) -> Result<(Option<usize>, Vec<String>)> {
    let lake = admission.owned_lake()?;
    let revision = &admission.pins.mathlib;
    absent(lake)?;
    let staged = stage_path(admission.root(), ".lake");
    let fail = |warning: String| {
        if linked {
            format!("{warning}; required main-checkout donor clonefile seeding failed")
        } else {
            format!("{warning}; donor clonefile seeding failed")
        }
    };
    if let Some(message) = unavailable(donor, revision, "donor worktree is busy")? {
        return Err(fail(message).into());
    }
    absent(&staged)?;
    if let Err(message) = trace.stage(&donor.join(".lake"), &staged) {
        let mut warning = Some(format!("clonefile failed ({message})"));
        trace.cleanup(&staged, "staging cleanup", &mut warning);
        return Err(fail(warning.unwrap_or_default()).into());
    }
    let publish = || -> Result<_> {
        private(&staged)?;
        let copy = staged.join(FILE);
        if copy.is_dir() {
            return Err(
                "staging cache contains a producer stamp that is not a regular file".into(),
            );
        }
        if copy.exists() || copy.is_symlink() {
            fs::remove_file(copy)?;
        }
        let observed = inventory(&staged);
        if let Some(message) = unavailable(
            donor,
            revision,
            "donor became busy after staging; discarded staging copy",
        )? {
            clonefile::remove(&staged)?;
            return Ok(Err(fail(message)));
        }
        strip_release_dirs(&staged)?;
        absent(lake)?;
        fs::rename(&staged, lake)?;
        fetch::publish(lake, revision, true)?;
        Ok(Ok(observed))
    };
    match publish() {
        Ok(result) => result.map_err(Into::into),
        Err(e) => Err(cleanup_error(trace, &staged, Some(lake), None, e.to_string()).into()),
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn release_suffix_matches_ascii_rule_for_every_byte() {
        for c in 0..=u8::MAX {
            assert_eq!(
                release_suffix_byte(c),
                c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'),
                "byte {c}"
            );
        }
    }

    #[test]
    fn lsof_cancellation_refuses_admission_and_cleans_staging() -> Result<()> {
        const PROBE: &str = "REPORT_LSOF_CANCEL_TEST";
        let Some(home) = env::var_os(PROBE).map(PathBuf::from) else {
            let home = tempfile::tempdir()?;
            let name = concat!(
                module_path!(),
                "::lsof_cancellation_refuses_admission_and_cleans_staging"
            );
            let path = env::join_paths(
                std::iter::once(home.path().to_owned())
                    .chain(env::split_paths(&env::var_os("PATH").unwrap_or_default())),
            )?;
            let output = Command::new(env::current_exe()?)
                .args(["--exact", name.split_once("::").unwrap().1, "--nocapture"])
                .env_clear()
                .env("HOME", home.path())
                .env("PATH", path)
                .env(PROBE, home.path())
                .process_group(0)
                .output()?;
            assert!(output.status.success(), "{output:?}");
            assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
            return Ok(());
        };
        let host = report_pins::tests::fixture()?;
        let source = report_pins::tests::fixture()?;
        let root = host.path().canonicalize()?;
        let donor = source.path();
        assert!(Command::new("git")
            .current_dir(donor)
            .args(["init", "-q"])
            .status()?
            .success());
        let admission =
            report_admission::acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        let lake = admission.owned_lake()?;
        let cache = donor.join(".lake");
        fetch::publish(&cache, &admission.pins.mathlib, false)?;
        fs::create_dir_all(cache.join("build/lib/lean"))?;
        fs::write(cache.join("build/lib/lean/A.olean"), "seed")?;
        fs::create_dir_all(cache.join("packages/mathlib"))?;
        let probe = home.join("lsof");
        fs::write(
            &probe,
            r#"#!/bin/sh
if [ -f "$HOME/skip" ]; then rm "$HOME/skip"; exit 0; fi
kill -TERM "$PPID"
exec sleep 5
"#,
        )?;
        fs::set_permissions(&probe, fs::Permissions::from_mode(0o755))?;
        let scope = report_process::start()?;
        let Preparation::Refused(line) = ensure::prepare(&admission, "unused", Some(donor))? else {
            panic!("expected refusal during donor selection");
        };
        assert_eq!(scope.finish(), Some(143));
        let receipt: Value = serde_json::from_slice(line.strip_prefix(b"LEAN_CACHE ").unwrap())?;
        assert_eq!(receipt["status"], "failed");
        assert_eq!(receipt["reason"], "Report admission interrupted");
        assert!(!lake.exists());

        #[cfg(target_os = "macos")]
        {
            let mut trace = Trace::default();
            fs::write(home.join("skip"), "")?;
            let scope = report_process::start()?;
            let error = install(&admission, donor, false, &mut trace).unwrap_err();
            assert_eq!(scope.finish(), Some(143));
            assert_eq!(error.to_string(), "Report admission interrupted");
            assert_eq!(trace.attempts, 1);
            assert!(!lake.exists());
            assert!(!fs::read_dir(&root)?.any(|e| e
                .unwrap()
                .file_name()
                .as_bytes()
                .starts_with(b".lake.stage-")));

            fs::create_dir(lake)?;
            fs::write(lake.join("original"), "keep")?;
            let scope = report_process::start()?;
            let Err(error) = build::restore(&admission, donor, false, &mut trace) else {
                panic!("cancelled build must not return a fallback");
            };
            assert_eq!(scope.finish(), Some(143));
            assert_eq!(error.to_string(), "Report admission interrupted");
            assert_eq!(fs::read_dir(lake)?.count(), 1);

            fs::write(home.join("skip"), "")?;
            let scope = report_process::start()?;
            let error = overlay::restore(&admission, donor, &mut trace).unwrap_err();
            assert_eq!(scope.finish(), Some(143));
            assert_eq!(error.to_string(), "Report admission interrupted");
            assert_eq!(fs::read_dir(lake)?.count(), 1);
            assert_eq!(fs::read(lake.join("original"))?, b"keep");
        }
        Ok(())
    }

    #[test]
    fn private_release_transients_only_and_no_link_traversal() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let stage = tmp.path().join("stage");
        fs::create_dir(&stage)?;
        for name in [".release-", ".release-a.b", ".release-1_b-Z", "keep"] {
            fs::create_dir(stage.join(name))?;
        }
        fs::write(stage.join(".release-file"), "keep")?;
        std::os::unix::fs::symlink(stage.join("keep"), stage.join(".release-link"))?;
        strip_release_dirs(&stage)?;
        for name in [".release-", ".release-a.b", ".release-file", "keep"] {
            assert!(stage.join(name).exists());
        }
        assert!(!stage.join(".release-1_b-Z").exists());
        assert!(!stage.join(".release-link").is_symlink());
        Ok(())
    }
}
