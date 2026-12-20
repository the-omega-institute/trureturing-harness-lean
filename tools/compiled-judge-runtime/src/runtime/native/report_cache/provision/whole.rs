use super::*;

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

fn unavailable(donor: &Path, revision: &str, busy: &str) -> Option<String> {
    let current = stamp(&donor.join(".lake"), revision);
    report_donor::stamp_reason(&current)
        .map(str::to_owned)
        .or_else(|| report_donor::busy(donor).then(|| busy.to_owned()))
}

fn strip_release_dirs(staged: &Path) -> Result<()> {
    for entry in fs::read_dir(staged)? {
        let entry = entry?;
        let name = entry.file_name();
        let Some(suffix) = name.as_bytes().strip_prefix(b".release-") else {
            continue;
        };
        if !suffix.is_empty()
            && suffix
                .iter()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-'))
            && entry.path().is_dir()
        {
            clonefile::remove(&entry.path())?;
        }
    }
    Ok(())
}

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
    if let Some(message) = unavailable(donor, revision, "donor worktree is busy") {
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
        ) {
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

#[cfg(test)]
mod tests {
    use super::*;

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
