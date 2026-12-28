#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == ((48 <= c && c <= 57) || (65 <= c && c <= 90) ||
        (97 <= c && c <= 122) || c == 95 || c == 45),
))]
fn release_suffix_byte(c: u8) -> bool {
    matches!(c, 48..=57 | 65..=90 | 97..=122 | 95 | 45)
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
    if let Some(reason) = donor::stamp_reason(&current) {
        return Ok(Some(reason.to_owned()));
    }
    Ok(donor::busy(donor)?.then(|| busy.to_owned()))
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
