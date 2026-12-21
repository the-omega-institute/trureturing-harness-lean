//! Add missing dependency and build entries without replacing local outputs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

use super::Stamp;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (*before == Stamp::Match || *before == Stamp::Missing),
))]
fn can_overlay(before: &Stamp) -> bool {
    matches!(before, Stamp::Match | Stamp::Missing)
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::collections::HashSet;
#[cfg(not(verus_keep_ghost))]
use std::ffi::CString;

#[cfg(not(verus_keep_ghost))]
pub(super) fn restore(
    admission: &report_admission::Admission,
    donor: &Path,
    trace: &mut clonefile::Trace,
) -> Result<String> {
    let lake = admission.owned_lake()?;
    let donor_lake = donor.join(".lake");
    let _guard = report_donor::shared(&donor_lake)?.ok_or("donor cache guard is busy")?;
    compatible(admission, donor)?;
    let source = donor_lake.join("packages");
    require_directory(&source)?;
    let target = lake.join("packages");
    if kind(&target)?.is_some() {
        require_directory(&target)?;
    }
    let before = stamp(lake, &admission.pins.mathlib);
    if !can_overlay(&before) {
        return Err("dependency target stamp is incompatible or unreadable".into());
    }

    let staged = stage_path(lake, "packages");
    let result = (|| -> Result<String> {
        trace
            .stage(&source, &staged)
            .map_err(|message| format!("dependency clonefile staging failed ({message})"))?;
        require_directory(&staged)?;
        let manifest = serde_json::from_str(&admission.pins.manifest)?;
        let packages = package_names(&manifest)?;
        for entry in fs::read_dir(&staged)? {
            let entry = entry?;
            if !packages.iter().any(|name| entry.file_name() == *name) {
                clonefile::remove(&entry.path())?;
            }
        }
        for name in &packages {
            let package = staged.join(name);
            prepare(&package, Some(&package))?;
        }
        compatible(admission, donor)?;
        if stamp(lake, &admission.pins.mathlib) != before {
            return Err("dependency target stamp changed during staging".into());
        }
        if kind(&target)?.is_none() {
            fs::create_dir(&target)?;
        }
        require_directory(&target)?;
        let mut counts = Counts::default();
        for name in packages {
            merge_package(&staged.join(name), &target.join(name), &mut counts)?;
        }
        clonefile::remove(&staged)?;
        Ok(format!(
            "additive dependency restore added {} missing entries; retained {} existing entries; existing bytes remain authoritative; native Lake must validate traces and artifacts; no kernel or report validation performed",
            counts.added, counts.retained
        ))
    })();
    result.map_err(|error| {
        let mut warning = None;
        trace.cleanup(&staged, "dependency staging cleanup", &mut warning);
        match warning {
            Some(warning) if !warning.trim().is_empty() => format!("{error}; {warning}").into(),
            _ => error,
        }
    })
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn compatible(admission: &report_admission::Admission, donor: &Path) -> Result<()> {
    let lake = donor.join(".lake");
    require_directory(&lake)?;
    require_directory(&admission.root().join(".lake"))?;
    let source = report_pins::read(donor);
    let target = report_pins::read(admission.root());
    let same = |pins: &report_pins::Snapshot| admission.pins.same_bytes(pins);
    if !source.as_ref().is_ok_and(same) || !target.as_ref().is_ok_and(same) {
        let reason = |result: Result<report_pins::Snapshot>| {
            result.err().map(|e| e.to_string()).unwrap_or_default()
        };
        return Err(format!(
            "dependency restore toolchain or resolved dependency pins differ or are unreadable ({}; {})",
            reason(source), reason(target)
        ).into());
    }
    if let Some(reason) = report_donor::stamp_reason(&stamp(&lake, &admission.pins.mathlib)) {
        return Err(reason.to_owned().into());
    }
    if report_donor::busy(donor)? {
        return Err("donor worktree is busy".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn package_names(manifest: &Value) -> Result<Vec<&str>> {
    const INVALID: &str = "dependency restore requires unique resolved git packages";
    if manifest
        .get("packagesDir")
        .is_some_and(|dir| dir != ".lake/packages")
    {
        return Err("dependency restore requires canonical .lake/packages layout".into());
    }
    let mut seen = HashSet::new();
    let mut names = Vec::new();
    for package in manifest["packages"].as_array().ok_or(INVALID)? {
        let name = package["name"].as_str().ok_or(INVALID)?;
        if name.trim().is_empty()
            || matches!(name, "." | "..")
            || name.contains(['/', '\\'])
            || package["type"] != "git"
            || !package["rev"].as_str().is_some_and(report_pins::revision)
            || !seen.insert(name)
        {
            return Err(INVALID.into());
        }
        names.push(name);
    }
    Ok(names)
}

#[cfg(not(verus_keep_ghost))]
fn require_directory(path: &Path) -> Result<()> {
    if !fs::symlink_metadata(path)?.is_dir() {
        return Err(format!(
            "dependency cache requires a private directory: {}",
            path.display()
        )
        .into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn prepare_build(staged: &Path) -> Result<()> {
    prepare(staged, None)
}

#[cfg(not(verus_keep_ghost))]
fn prepare(path: &Path, package: Option<&Path>) -> Result<()> {
    require_directory(path)?;
    for entry in fs::read_dir(path)? {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        let name = entry.file_name();
        if kind.is_symlink() {
            require_link(&path, package, &path)?;
        } else if matches!(
            name.as_bytes(),
            b".release" | b"staging" | b".staging" | b"reports" | b"stratalint"
        ) || name.as_bytes().windows(7).any(|s| s == b".stage-")
        {
            clonefile::remove(&path)?;
        } else if kind.is_dir() {
            prepare(&path, package)?;
        }
    }
    Ok(())
}

// Use the original components: "alias/../file" must reject a link at alias
// before interpreting "..". For new links validate against the target tree.
#[cfg(not(verus_keep_ghost))]
fn require_link(path: &Path, package: Option<&Path>, source: &Path) -> Result<()> {
    let refuse = || {
        format!(
            "dependency cache contains a forbidden symlink: {}",
            path.display()
        )
    };
    let root = package.ok_or_else(refuse)?;
    let link = fs::read_link(source)?;
    if link.is_absolute() || link.as_os_str().is_empty() {
        return Err(refuse().into());
    }
    let mut current = path.parent().ok_or_else(refuse)?.to_owned();
    let mut parts = link.as_os_str().as_bytes().split(|&b| b == b'/').peekable();
    while let Some(part) = parts.next() {
        match part {
            b"" | b"." => continue,
            b".." => {
                if current == root || !current.pop() {
                    return Err(refuse().into());
                }
            }
            _ => {
                current.push(OsStr::from_bytes(part));
                let kind = fs::symlink_metadata(&current)?.file_type();
                if kind.is_symlink() || (parts.peek().is_some() && !kind.is_dir()) {
                    return Err(refuse().into());
                }
            }
        }
    }
    let kind = fs::symlink_metadata(current)?.file_type();
    if kind.is_dir() || kind.is_symlink() {
        return Err(refuse().into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
struct Counts {
    added: usize,
    retained: usize,
}

#[cfg(not(verus_keep_ghost))]
fn merge_package(staged: &Path, target: &Path, counts: &mut Counts) -> Result<()> {
    if kind(target)?.is_some() {
        require_directory(target)?;
    }
    let mut retained_links = Vec::new();
    add_material(staged, target, counts, &mut retained_links)?;
    add_missing(staged, target, counts, Some(target))?;
    for link in retained_links {
        require_link(&link, Some(target), &link)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn add_material(
    staged: &Path,
    target: &Path,
    counts: &mut Counts,
    retained_links: &mut Vec<PathBuf>,
) -> Result<()> {
    let incoming = fs::symlink_metadata(staged)?.file_type();
    if incoming.is_symlink() {
        return Ok(());
    }
    match kind(target)? {
        None if incoming.is_dir() => {
            fs::create_dir(target)?;
            counts.added += 1;
            require_directory(target)?;
        }
        None => {
            move_new(staged, target)?;
            counts.added += 1;
            return Ok(());
        }
        Some(existing) if existing.is_dir() && incoming.is_dir() => (),
        Some(existing) => {
            if existing.is_symlink() {
                retained_links.push(target.to_owned());
            }
            counts.retained += 1;
            return Ok(());
        }
    }
    for entry in fs::read_dir(staged)? {
        let entry = entry?;
        add_material(
            &entry.path(),
            &target.join(entry.file_name()),
            counts,
            retained_links,
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn add_build(staged: &Path, target: &Path) -> Result<()> {
    add_missing(staged, target, &mut Counts::default(), None)
}

// The second package pass only publishes links. For builds the same walk
// admits whole missing subtrees after prepare_build has checked their contents.
#[cfg(not(verus_keep_ghost))]
fn add_missing(
    staged: &Path,
    target: &Path,
    counts: &mut Counts,
    package: Option<&Path>,
) -> Result<()> {
    let incoming = fs::symlink_metadata(staged)?.file_type();
    if incoming.is_symlink() && package.is_none() {
        return Err(format!(
            "dependency staging contains a forbidden symlink: {}",
            staged.display()
        )
        .into());
    }
    let existing = kind(target)?;
    if package.is_some() && !incoming.is_symlink() {
        if !incoming.is_dir() || !existing.is_some_and(|k| k.is_dir()) {
            return Ok(());
        }
    } else {
        match existing {
            None => {
                if incoming.is_symlink() {
                    require_link(target, package, staged)?;
                }
                move_new(staged, target)?;
                counts.added += 1;
                return Ok(());
            }
            Some(kind) if kind.is_dir() && incoming.is_dir() => (),
            Some(kind) => {
                if kind.is_symlink() {
                    require_link(target, package, target)?;
                }
                counts.retained += 1;
                return Ok(());
            }
        }
    }
    for entry in fs::read_dir(staged)? {
        let entry = entry?;
        add_missing(
            &entry.path(),
            &target.join(entry.file_name()),
            counts,
            package,
        )?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn move_new(staged: &Path, target: &Path) -> Result<()> {
    let from = CString::new(staged.as_os_str().as_bytes())?;
    let to = CString::new(target.as_os_str().as_bytes())?;
    // SAFETY: both paths are live C strings. Exclusive rename prevents a
    // concurrent creation after our metadata probe from being overwritten.
    #[cfg(target_os = "macos")]
    let result = unsafe { libc::renamex_np(from.as_ptr(), to.as_ptr(), libc::RENAME_EXCL) };
    #[cfg(target_os = "linux")]
    let result = unsafe {
        libc::renameat2(
            libc::AT_FDCWD,
            from.as_ptr(),
            libc::AT_FDCWD,
            to.as_ptr(),
            libc::RENAME_NOREPLACE,
        )
    };
    if result != 0 {
        return Err(io::Error::last_os_error().into());
    }
    Ok(())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn compatibility_checks_both_original_byte_sequences() -> Result<()> {
        let host = report_pins::tests::fixture()?;
        let donor = report_pins::tests::fixture()?;
        let root = host.path().canonicalize()?;
        let source = donor.path();
        fs::create_dir(root.join(".lake"))?;
        fs::create_dir(source.join(".lake"))?;
        let admission =
            report_admission::acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        let error = || compatible(&admission, source).unwrap_err().to_string();
        assert_eq!(error(), "cache producer stamp is absent");
        for (base, file) in [
            (source, "lean-toolchain"),
            (root.as_path(), "lake-manifest.json"),
        ] {
            let path = base.join(file);
            let bytes = fs::read(&path)?;
            fs::write(&path, [&bytes[..], b"\n"].concat())?;
            assert_eq!(report_pins::read(base)?.identity, admission.pins.identity);
            assert_eq!(error(), "dependency restore toolchain or resolved dependency pins differ or are unreadable (; )");
            fs::write(path, bytes)?;
        }
        Ok(())
    }

    #[cfg(target_os = "macos")]
    #[test]
    fn staged_restore_rechecks_stamp_and_only_publishes_declared_packages() -> Result<()> {
        const PROBE: &str = "REPORT_OVERLAY_TEST";
        if env::var_os(PROBE).is_none() {
            let home = tempfile::tempdir()?;
            let name = concat!(
                module_path!(),
                "::staged_restore_rechecks_stamp_and_only_publishes_declared_packages"
            );
            let out = Command::new(env::current_exe()?)
                .args(["--exact", name.split_once("::").unwrap().1, "--nocapture"])
                .env_clear()
                .env("HOME", home.path())
                .env("PATH", home.path())
                .env(PROBE, "yes")
                .output()?;
            assert!(out.status.success(), "{out:?}");
            assert!(String::from_utf8_lossy(&out.stdout).contains("1 passed"));
            return Ok(());
        }
        let home = env::home_dir().unwrap();
        let host = report_pins::tests::fixture()?;
        let donor = report_pins::tests::fixture()?;
        let root = host.path().canonicalize()?;
        let lake = root.join(".lake");
        let source = donor.path().join(".lake");
        let target = lake.join("packages/mathlib");
        fs::create_dir_all(&target)?;
        fs::write(target.join("local"), "mine")?;
        fs::create_dir_all(source.join("packages/mathlib/reports"))?;
        fs::create_dir(source.join("packages/extra"))?;
        fs::write(source.join("packages/mathlib/local"), "theirs")?;
        fs::write(source.join("packages/mathlib/new"), "fresh")?;
        let admission =
            report_admission::acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        fs::write(
            source.join(FILE),
            json!({"schema":SCHEMA, "arch":ARCH,"os":OS,
            "mathlib_revision":admission.pins.mathlib})
            .to_string(),
        )?;
        let probe = home.join("lsof");
        fs::write(
            &probe,
            format!(
                "#!/bin/sh\nif [ -f \"$HOME/seen\" ]; then : > '{}'; fi\n: > \"$HOME/seen\"\n",
                lake.join(FILE).display()
            ),
        )?;
        fs::set_permissions(&probe, fs::Permissions::from_mode(0o755))?;
        let mut trace = clonefile::Trace::default();
        assert_eq!(
            restore(&admission, donor.path(), &mut trace)
                .unwrap_err()
                .to_string(),
            "dependency target stamp changed during staging"
        );
        assert_eq!(trace.attempts, 1);
        assert!(!target.join("new").exists());
        fs::remove_file(lake.join(FILE))?;
        fs::write(&probe, "#!/bin/sh\nexit 0\n")?;
        let notice = restore(&admission, donor.path(), &mut trace)?;
        assert_eq!(notice, "additive dependency restore added 1 missing entries; retained 1 existing entries; existing bytes remain authoritative; native Lake must validate traces and artifacts; no kernel or report validation performed");
        assert_eq!(fs::read(target.join("local"))?, b"mine");
        assert_eq!(fs::read(target.join("new"))?, b"fresh");
        assert!(!target.join("reports").exists());
        assert!(!lake.join("packages/extra").exists());
        assert_eq!(fs::read_dir(lake)?.count(), 1);
        Ok(())
    }

    #[test]
    fn packages_require_distinct_resolved_names_in_manifest_order() -> Result<()> {
        let git = |name| json!({"name":name,"type":"git","rev":"a".repeat(40)});
        let mut doc = json!({"packages":[git("z"),git("mathlib")]});
        assert_eq!(package_names(&doc)?, ["z", "mathlib"]);
        doc["packagesDir"] = json!("../.lake/packages");
        assert!(package_names(&doc).is_err());
        doc["packagesDir"] = json!(".lake/packages");
        for name in ["", " ", ".", "..", "a/b", "a\\b", "z"] {
            doc["packages"][1] = git(name);
            assert!(package_names(&doc).is_err(), "{name}");
        }
        doc["packages"][1] = git("x");
        doc["packages"][1]["type"] = json!("path");
        assert!(package_names(&doc).is_err());
        doc["packages"][1] = git("x");
        doc["packages"][1]["rev"] = json!("deadbeef");
        assert!(package_names(&doc).is_err());
        Ok(())
    }

    #[test]
    fn build_prunes_transient_entries_and_preserves_conflicts() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let staged = tmp.path().join("staged");
        let target = tmp.path().join("target");
        fs::create_dir_all(staged.join("local-file/inner"))?;
        fs::create_dir_all(target.join("local-dir"))?;
        fs::write(staged.join("local-dir"), "new")?;
        fs::write(target.join("local-file"), "mine")?;
        fs::create_dir(staged.join("fresh"))?;
        fs::write(staged.join("fresh/F.olean"), "fresh")?;
        for name in [
            ".release",
            "staging",
            ".staging",
            "reports",
            "stratalint",
            "x.stage-y",
        ] {
            fs::create_dir(staged.join("fresh").join(name))?;
        }
        prepare_build(&staged)?;
        add_build(&staged, &target)?;
        assert_eq!(fs::read_dir(target.join("fresh"))?.count(), 1);
        assert_eq!(fs::read(target.join("fresh/F.olean"))?, b"fresh");
        assert!(target.join("local-dir").is_dir());
        assert_eq!(fs::read(target.join("local-file"))?, b"mine");
        assert!(move_new(&staged.join("local-dir"), &target.join("local-file")).is_err());
        assert_eq!(fs::read(target.join("local-file"))?, b"mine");
        symlink("local-dir", staged.join("reports"))?;
        assert!(prepare_build(&staged).is_err());
        assert!(add_build(&staged.join("reports"), &target.join("local-file")).is_err());
        symlink("local-file", target.join("link"))?;
        assert!(add_build(&staged.join("local-dir"), &target.join("link")).is_err());
        Ok(())
    }

    #[test]
    fn material_restores_referents_before_incoming_and_retained_links() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let staged = tmp.path().join("staged");
        let target = tmp.path().join("target");
        fs::create_dir_all(staged.join("dir"))?;
        fs::create_dir(&target)?;
        symlink("../data", staged.join("dir/new"))?;
        symlink("data", target.join("kept"))?;
        fs::write(staged.join("data"), "payload")?;
        fs::write(staged.join("kept"), "unused")?;
        prepare(&staged, Some(&staged))?;
        let mut counts = Counts::default();
        merge_package(&staged, &target, &mut counts)?;
        assert_eq!((counts.added, counts.retained), (3, 1));
        assert_eq!(fs::read_link(target.join("kept"))?, Path::new("data"));
        assert_eq!(fs::read(target.join("dir/new"))?, b"payload");
        Ok(())
    }

    #[test]
    fn link_components_cannot_escape_or_hide_a_link_before_dotdot() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("pkg");
        fs::create_dir(&root)?;
        fs::create_dir(root.join("dir"))?;
        fs::write(root.join("data"), "x")?;
        symlink("data", root.join("alias"))?;
        let path = root.join("link");
        for link in [
            "../pkg/data",
            "/data",
            "dir",
            "alias",
            "alias/../data",
            "link",
            "missing",
            "data/.",
        ] {
            symlink(link, &path)?;
            assert!(prepare(&root, Some(&root)).is_err(), "{link}");
            fs::remove_file(&path)?;
        }
        symlink("dir/../data", &path)?;
        prepare(&root, Some(&root))?;
        Ok(())
    }

    #[test]
    fn target_topology_refusal_keeps_prior_additions_for_retry() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let staged = tmp.path().join("staged");
        let target = tmp.path().join("target");
        fs::create_dir(&staged)?;
        fs::create_dir(&target)?;
        fs::write(staged.join("referent"), "source")?;
        fs::write(staged.join("added"), "new")?;
        symlink("referent", staged.join("new-link"))?;
        fs::write(target.join("local"), "local")?;
        symlink("local", target.join("referent"))?;
        prepare(&staged, Some(&staged))?;
        assert!(merge_package(&staged, &target, &mut Counts::default()).is_err());
        assert!(!target.join("new-link").is_symlink());
        assert_eq!(fs::read(target.join("added"))?, b"new");
        assert_eq!(fs::read(target.join("referent"))?, b"local");
        fs::remove_file(target.join("referent"))?;
        merge_package(&staged, &target, &mut Counts::default())?;
        assert_eq!(fs::read(target.join("new-link"))?, b"source");
        Ok(())
    }
}
