#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::super::Warmth;

#[cfg_attr(verus_keep_ghost, verus_spec(discard => ensures
    !discard <==> (!busy && *project == Warmth::Warm),
))]
fn discard_staged_build(busy: bool, project: &Warmth) -> bool {
    busy || !matches!(project, Warmth::Warm)
}

#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg(not(verus_keep_ghost))]
pub(super) enum Attempt {
    Restored(Option<String>),
    Discarded(String),
}

#[cfg(not(verus_keep_ghost))]
fn changed(donor: &Path, revision: &str) -> Result<Option<String>> {
    let lake = donor.join(".lake");
    if !lake.is_dir() {
        return Ok(Some("donor .lake disappeared after staging".into()));
    }
    if lake.is_symlink() {
        return Ok(Some("donor .lake became a symlink after staging".into()));
    }
    let project = Warmth::probe(&lake.join("build/lib/lean"));
    if let Some(reason) = report_donor::stamp_reason(&stamp(&lake, revision)) {
        return Ok(Some(reason.to_owned()));
    }
    if discard_staged_build(report_donor::busy(donor)?, &project) {
        return Ok(Some(match project {
            Warmth::Failed(error) => error,
            _ => "donor changed or became busy after staging; discarded staging build".into(),
        }));
    }
    Ok(None)
}

#[cfg(not(verus_keep_ghost))]
fn can_publish(target: &Path, merge: bool, linked: bool) -> Result<bool> {
    if merge {
        private(target)?;
        return Ok(true);
    }
    match inspect(target) {
        Ok(None) => Ok(true),
        Ok(Some(kind)) if linked && kind.is_dir() => Ok(fs::read_dir(target)?.next().is_none()),
        Err(e) if linked => Err(e.into()),
        _ => Ok(false),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn restore(
    admission: &Admission,
    donor: &Path,
    linked: bool,
    trace: &mut Trace,
) -> Result<Attempt> {
    let lake = admission.owned_lake()?;
    private(lake)?;
    let target = lake.join("build");
    let staged = stage_path(lake, "build");
    let merge = linked && inspect(&target)?.is_some();
    if linked {
        overlay::compatible(admission, donor)?;
    }
    if let Err(message) = trace.stage(&donor.join(".lake/build"), &staged) {
        let mut warning = Some(format!("clonefile failed ({message})"));
        trace.cleanup(&staged, "staging cleanup", &mut warning);
        return Err(format!(
            "{}; donor build clonefile seeding failed",
            warning.unwrap_or_default()
        )
        .into());
    }
    let mut warning = None;
    let result = (|| -> Result<Attempt> {
        private(&staged)?;
        if let Some(reason) = changed(donor, &admission.pins.mathlib)? {
            clonefile::remove(&staged)?;
            return Ok(Attempt::Discarded(reason));
        }
        private(lake)?;
        if !can_publish(&target, merge, linked)? {
            clonefile::remove(&staged)?;
            return Ok(Attempt::Discarded(
                "target .lake/build changed before publication; discarded staging build".into(),
            ));
        }
        if inspect(&lake.join(FILE))?.is_some() {
            return Err("target cache stamp changed during staging; refusing to replace it".into());
        }

        if linked {
            let mut dependency = Trace::default();
            let restored = overlay::restore(admission, donor, &mut dependency);
            trace.combine(dependency);
            warning = Some(restored?);
            overlay::prepare_build(&staged)?;
            if !can_publish(&target, merge, linked)? || inspect(&lake.join(FILE))?.is_some() {
                return Err("target build or stamp changed during dependency staging".into());
            }
        }
        if linked && target.is_dir() {
            overlay::add_build(&staged, &target)?;
            clonefile::remove(&staged)?;
        } else {
            if inspect(&target)?.is_some() {
                return Err(io::Error::from(io::ErrorKind::AlreadyExists).into());
            }
            fs::rename(&staged, &target)?;
        }
        fetch::publish(lake, &admission.pins.mathlib, false)?;
        Ok(Attempt::Restored(warning.take()))
    })();
    result.map_err(|e| cleanup_error(trace, &staged, None, warning, e.to_string()).into())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn only_linked_recovery_can_merge_a_private_build() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let target = tmp.path().join("build");
        assert!(can_publish(&target, false, false)?);
        fs::create_dir(&target)?;
        assert!(!can_publish(&target, false, false)?);
        assert!(can_publish(&target, false, true)?);
        fs::write(target.join("existing"), "keep")?;
        assert!(!can_publish(&target, false, true)?);
        assert!(can_publish(&target, true, true)?);
        let link = tmp.path().join("link");
        std::os::unix::fs::symlink(&target, &link)?;
        assert!(can_publish(&link, true, true).is_err());
        assert!(!can_publish(&link, false, true)?);
        Ok(())
    }

    #[test]
    fn publication_never_overwrites_an_existing_stamp() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        fs::write(tmp.path().join(FILE), "original")?;
        assert!(fetch::publish(tmp.path(), &"b".repeat(40), false).is_err());
        assert_eq!(fs::read(tmp.path().join(FILE))?, b"original");
        assert_eq!(fs::read_dir(tmp.path())?.count(), 1);
        Ok(())
    }
}
