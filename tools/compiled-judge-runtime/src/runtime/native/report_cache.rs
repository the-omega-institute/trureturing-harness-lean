//! Live cache observations under the Report writer guard.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;
use crate::policy::ExistingStamp;
#[cfg(not(verus_keep_ghost))]
use crate::policy::{existing_cache, report_cache_probe, CacheProbe, ExistingCache};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;

mod clonefile;
mod ensure;
mod fetch;
mod overlay;
mod prepared;
mod provision;

#[cfg(not(verus_keep_ghost))]
pub(super) use ensure::{prepare, Preparation};
#[cfg(not(verus_keep_ghost))]
use prepared::Prepared;

#[cfg(not(verus_keep_ghost))]
fn stage_path(parent: &Path, prefix: &str) -> PathBuf {
    let name = std::hash::BuildHasher::hash_one(&std::hash::RandomState::new(), prefix);
    let suffix = format!("{name:016x}");
    parent.join(format!(
        "{prefix}.stage-{}.{}",
        &suffix[..8],
        &suffix[8..11]
    ))
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub(super) enum Warmth {
    Cold,
    Warm,
    Failed(String),
}

#[cfg(not(verus_keep_ghost))]
fn inspect(path: &Path) -> io::Result<Option<FileType>> {
    match path.symlink_metadata() {
        Ok(info) => Ok(Some(info.file_type())),
        Err(e)
            if matches!(
                e.kind(),
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory
            ) =>
        {
            Ok(None)
        }
        Err(e) => Err(e),
    }
}

#[cfg(not(verus_keep_ghost))]
fn search(root: &Path) -> io::Result<bool> {
    match inspect(root)? {
        None => return Ok(false),
        Some(kind) if kind.is_dir() => (),
        Some(_) => return Err(io::Error::other("olean root is not a private directory")),
    }
    let mut pending = vec![root.to_path_buf()];
    while let Some(dir) = pending.pop() {
        for item in fs::read_dir(dir)? {
            let path = item?.path();
            let Some(kind) = inspect(&path)? else {
                continue;
            };
            if kind.is_dir() {
                pending.push(path);
            } else if kind.is_file() && path.as_os_str().as_bytes().ends_with(b".olean") {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

#[cfg(not(verus_keep_ghost))]
impl Warmth {
    pub(super) fn probe(root: &Path) -> Self {
        match search(root) {
            Ok(true) => Self::Warm,
            Ok(false) => Self::Cold,
            Err(e) => Self::Failed(format!(
                "olean enumeration failed at {}: {e}",
                root.display()
            )),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct State {
    pub(super) mathlib: Warmth,
    pub(super) project: Warmth,
}

#[cfg(not(verus_keep_ghost))]
impl State {
    pub(super) fn inspect(lake: &Path) -> Self {
        Self {
            mathlib: Warmth::probe(&lake.join("packages/mathlib/.lake/build/lib/lean")),
            project: Warmth::probe(&lake.join("build/lib/lean")),
        }
    }

    pub(super) fn route(&self, full: bool) -> CacheProbe {
        report_cache_probe(
            matches!(self.mathlib, Warmth::Failed(_)),
            matches!(self.project, Warmth::Failed(_)),
            full,
            self.project == Warmth::Cold,
        )
    }

    // True only if the receipt should include cold_build_consent.
    pub(super) fn consent(
        &self,
        root: &Path,
        full: bool,
        read: impl FnOnce() -> bool,
    ) -> Result<bool> {
        let quote = || format!("'{}'", root.to_string_lossy().replace('\'', "'\"'\"'"));
        let fetch = || {
            format!(
                "Fetch caches with: make -C {} lean-cache-ensure FULL_BUILD=1\n",
                quote()
            )
        };
        match self.route(full) {
            CacheProbe::Ready => Ok(false),
            CacheProbe::Consent if read() => Ok(true),
            CacheProbe::Consent => Err(format!(
                "COLD_BUILD_REFUSED project olean cache is cold.\n{}for a scoped build from local Lake artifacts run: make -C {} lean LEAN_TARGETS=\"<nonempty module list>\"; full cache seeding requires make lean-cache-ensure FULL_BUILD=1\n",
                fetch(), quote()
            ).into()),
            CacheProbe::Refuse => {
                let mut failures = Vec::new();
                for (label, warmth) in [("mathlib", &self.mathlib), ("project", &self.project)] {
                    if let Warmth::Failed(message) = warmth {
                        failures.push(format!("{label}: {message}"));
                    }
                }
                Err(format!("COLD_BUILD_REFUSED cache warmth probe failed (fail-closed): {}\n{}", failures.join("; "), fetch()).into())
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
const FILE: &str = ".stratalint-lean-cache-stamp.json";

// The receipt distinguishes unavailable source inventory from zero missing
// products. Enumeration failures do not veto an otherwise usable checkout.
#[cfg(not(verus_keep_ghost))]
pub(super) fn inventory(lake: &Path) -> (Option<usize>, Vec<String>) {
    fn scan(mathlib: &Path) -> io::Result<(Option<usize>, Vec<String>)> {
        let build = mathlib.join(".lake/build/lib/lean");
        let mut pending = std::collections::VecDeque::from([PathBuf::from("Mathlib")]);
        let mut missing = 0;
        let mut samples = Vec::new();
        let mut saw_source = false;
        while let Some(dir) = pending.pop_front() {
            for entry in fs::read_dir(mathlib.join(&dir))? {
                let entry = entry?;
                let relative = dir.join(entry.file_name());
                if entry.path().is_dir() {
                    pending.push_back(relative);
                } else if entry.file_name().as_bytes().ends_with(b".lean") {
                    saw_source = true;
                    let stem = relative.to_string_lossy();
                    let stem = stem.strip_suffix(".lean").expect("source suffix");
                    if !build.join(format!("{stem}.olean")).is_file() {
                        missing += 1;
                        if samples.len() < 5 {
                            samples.push(stem.to_owned());
                        }
                    }
                }
            }
        }
        Ok((saw_source.then_some(missing), samples))
    }
    scan(&lake.join("packages/mathlib")).unwrap_or_default()
}
#[cfg(not(verus_keep_ghost))]
const SCHEMA: &str = "stratalint-lean-cache-v2";
#[cfg(not(verus_keep_ghost))]
const OS: &str = if cfg!(target_os = "macos") {
    "darwin"
} else {
    "linux"
};
#[cfg(not(verus_keep_ghost))]
const ARCH: &str = if cfg!(target_arch = "aarch64") {
    "arm64"
} else {
    "x64"
};

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub(super) enum Stamp {
    Missing,
    Corrupt(String),
    Mismatch,
    Match,
}

#[cfg_attr(verus_keep_ghost, verus_spec(kind => ensures
    (kind == ExistingStamp::Missing) <==> (*stamp == Stamp::Missing),
    (kind == ExistingStamp::Corrupt) <==> (stamp is Corrupt),
    (kind == ExistingStamp::Mismatch) <==> (*stamp == Stamp::Mismatch),
    (kind == ExistingStamp::Match) <==> (*stamp == Stamp::Match),
))]
fn stamp_kind(stamp: &Stamp) -> ExistingStamp {
    match stamp {
        Stamp::Missing => ExistingStamp::Missing,
        Stamp::Corrupt(_) => ExistingStamp::Corrupt,
        Stamp::Mismatch => ExistingStamp::Mismatch,
        Stamp::Match => ExistingStamp::Match,
    }
}

#[cfg(not(verus_keep_ghost))]
impl Stamp {
    pub(super) fn route(&self, project: &Warmth, linked: bool) -> ExistingCache {
        existing_cache(stamp_kind(self), project == &Warmth::Cold, linked)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn stamp(lake: &Path, revision: &str) -> Stamp {
    let path = lake.join(FILE);
    if !path.is_file() {
        return if path.is_dir() {
            Stamp::Corrupt("cache producer stamp is not a regular file".into())
        } else {
            Stamp::Missing
        };
    }
    let document = fs::read(path)
        .map_err(|e| e.to_string())
        .and_then(|bytes| serde_json::from_slice::<Value>(&bytes).map_err(|e| e.to_string()));
    let value = match document {
        Ok(value) => value,
        Err(reason) => {
            return Stamp::Corrupt(format!("cache producer stamp is unreadable: {reason}"))
        }
    };
    if value["schema"] != SCHEMA
        || !value["mathlib_revision"]
            .as_str()
            .is_some_and(report_pins::revision)
        || !value["os"].is_string()
        || !value["arch"].is_string()
    {
        return Stamp::Corrupt("cache producer stamp has an unknown or invalid schema".into());
    }
    if value["mathlib_revision"] != revision || value["os"] != OS || value["arch"] != ARCH {
        Stamp::Mismatch
    } else {
        Stamp::Match
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn probe_failures_precede_consent_and_scoped_builds_skip_consent() -> Result<()> {
        let root = Path::new("/ws/a'b");
        let mut state = State {
            mathlib: Warmth::Failed("first".into()),
            project: Warmth::Failed("second".into()),
        };
        let error = state.consent(root, true, || panic!()).unwrap_err();
        assert_eq!(error.to_string(), "COLD_BUILD_REFUSED cache warmth probe failed (fail-closed): mathlib: first; project: second\nFetch caches with: make -C '/ws/a'\"'\"'b' lean-cache-ensure FULL_BUILD=1\n");
        state.mathlib = Warmth::Cold;
        state.project = Warmth::Cold;
        assert!(!state.consent(root, false, || panic!())?);
        assert!(state.consent(root, true, || true)?);
        assert!(state
            .consent(root, true, || false)
            .unwrap_err()
            .to_string()
            .contains("LEAN_TARGETS=\"<nonempty module list>\""));
        state.project = Warmth::Warm;
        assert!(!state.consent(root, true, || panic!())?);
        Ok(())
    }

    #[test]
    fn inventory_records_unknown_complete_and_missing_separately() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let lake = tmp.path();
        let mathlib = lake.join("packages/mathlib");
        assert_eq!(inventory(lake), (None, vec![]));
        fs::create_dir_all(mathlib.join("Mathlib/Nested"))?;
        assert_eq!(inventory(lake), (None, vec![]));
        fs::write(mathlib.join("Mathlib/Nested/A.B.lean"), "")?;
        assert_eq!(
            inventory(lake),
            (Some(1), vec!["Mathlib/Nested/A.B".to_owned()])
        );
        let products = mathlib.join(".lake/build/lib/lean/Mathlib/Nested");
        fs::create_dir_all(&products)?;
        fs::write(products.join("A.B.olean"), "")?;
        assert_eq!(inventory(lake), (Some(0), vec![]));
        for i in 0..7 {
            fs::write(mathlib.join(format!("Mathlib/{i}.lean")), "")?;
        }
        let (count, sample) = inventory(lake);
        assert_eq!(count, Some(7));
        assert_eq!(sample.len(), 5);
        Ok(())
    }

    #[test]
    fn existing_checkout_routes_match_the_writer() {
        use ExistingCache::*;
        for (stamp, warm, cold, linked_warm, linked_cold) in [
            (Stamp::Match, Present, ArchiveIfClear, Present, LinkedCold),
            (
                Stamp::Missing,
                Reproduce,
                DonorIfClear,
                LinkedBuild,
                LinkedBuild,
            ),
            (
                Stamp::Mismatch,
                MainReplace,
                MainReplace,
                LinkedReplace,
                LinkedReplace,
            ),
            (
                Stamp::Corrupt("invalid".into()),
                Reproduce,
                Reproduce,
                LinkedReplace,
                LinkedReplace,
            ),
        ] {
            for project in [Warmth::Warm, Warmth::Failed("unreadable".into())] {
                assert_eq!(stamp.route(&project, false), warm);
                assert_eq!(stamp.route(&project, true), linked_warm);
            }
            assert_eq!(stamp.route(&Warmth::Cold, false), cold);
            assert_eq!(stamp.route(&Warmth::Cold, true), linked_cold);
        }
    }

    #[test]
    fn warmth_is_live_and_only_project_cold_needs_consent() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let project = root.join("build/lib/lean");
        assert_eq!(State::inspect(root).route(false), CacheProbe::Ready);
        assert_eq!(State::inspect(root).route(true), CacheProbe::Consent);
        fs::create_dir_all(project.join("D5"))?;
        fs::write(project.join("D5/File.OLEAN"), "")?;
        fs::write(project.join("D5/File.olean.private"), "")?;
        symlink("D5/File.OLEAN", project.join("alias.olean"))?;
        assert_eq!(State::inspect(root).route(true), CacheProbe::Consent);
        fs::write(project.join("D5/Target.olean"), "")?;
        let state = State::inspect(root);
        assert_eq!(state.mathlib, Warmth::Cold);
        assert_eq!(state.route(true), CacheProbe::Ready);
        fs::rename(&project, root.join("outside"))?;
        symlink(root.join("outside"), &project)?;
        assert_eq!(State::inspect(root).route(true), CacheProbe::Refuse);
        assert_eq!(State::inspect(root).route(false), CacheProbe::Refuse);
        fs::remove_file(&project)?;
        let math = root.join("packages/mathlib/.lake/build/lib");
        fs::create_dir_all(&math)?;
        fs::write(math.join("lean"), "")?;
        assert_eq!(State::inspect(root).route(true), CacheProbe::Refuse);
        Ok(())
    }

    #[test]
    fn stamp_is_only_revision_and_platform_identity() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let path = root.join(FILE);
        let revision = "1".repeat(40);
        let check = || stamp(root, &revision);
        assert_eq!(check(), Stamp::Missing);
        fs::create_dir(&path)?;
        assert!(matches!(check(), Stamp::Corrupt(_)));
        fs::remove_dir(&path)?;
        for bad in ["[", "{}", "null"] {
            fs::write(&path, bad)?;
            assert!(matches!(check(), Stamp::Corrupt(_)));
        }
        let value = serde_json::json!({"schema": SCHEMA, "arch": ARCH, "os": OS,
            "mathlib_revision": revision, "other": true});
        fs::write(&path, value.to_string())?;
        assert_eq!(check(), Stamp::Match);
        assert_eq!(State::inspect(root).route(true), CacheProbe::Consent);
        for key in ["mathlib_revision", "os", "arch"] {
            let mut other = value.clone();
            other[key] = Value::String("a".repeat(40));
            fs::write(&path, other.to_string())?;
            assert_eq!(check(), Stamp::Mismatch);
        }
        Ok(())
    }
}
