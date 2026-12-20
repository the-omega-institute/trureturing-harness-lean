//! Live cache observations under the Report writer guard.
use super::*;
use crate::policy::{existing_cache, report_cache_probe, CacheProbe, ExistingCache, ExistingStamp};
use serde_json::Value;

#[derive(Debug, PartialEq)]
pub(super) enum Warmth {
    Cold,
    Warm,
    Failed(String),
}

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

impl Warmth {
    fn probe(root: &Path) -> Self {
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

pub(super) struct State {
    pub(super) mathlib: Warmth,
    pub(super) project: Warmth,
}

impl State {
    pub(super) fn recheck_project(&mut self, lake: &Path) {
        self.project = Warmth::probe(&lake.join("build/lib/lean"));
    }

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
}

const FILE: &str = ".stratalint-lean-cache-stamp.json";
const SCHEMA: &str = "stratalint-lean-cache-v2";
const OS: &str = if cfg!(target_os = "macos") {
    "darwin"
} else {
    "linux"
};
const ARCH: &str = if cfg!(target_arch = "aarch64") {
    "arm64"
} else {
    "x64"
};

#[derive(Debug, PartialEq)]
pub(super) enum Stamp {
    Missing,
    Corrupt(String),
    Mismatch,
    Match,
}

impl Stamp {
    pub(super) fn route(&self, project: &Warmth, linked: bool) -> ExistingCache {
        let current = match self {
            Self::Missing => ExistingStamp::Missing,
            Self::Corrupt(_) => ExistingStamp::Corrupt,
            Self::Mismatch => ExistingStamp::Mismatch,
            Self::Match => ExistingStamp::Match,
        };
        existing_cache(current, project == &Warmth::Cold, linked)
    }
}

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

#[cfg(test)]
mod tests {
    use super::*;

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
