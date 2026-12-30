//! Live cache observations under the Report writer guard.

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use crate::lake::policy::{report_cache_probe, CacheProbe};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(super) mod ci;
mod ensure;
mod fallback;
mod fetch;
mod observation;
mod prepared;

#[cfg(not(verus_keep_ghost))]
pub(super) use ensure::prepare;
#[cfg(not(verus_keep_ghost))]
use prepared::Prepared;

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

    pub(super) fn route(&self) -> CacheProbe {
        report_cache_probe(
            matches!(self.mathlib, Warmth::Failed(_)),
            matches!(self.project, Warmth::Failed(_)),
            self.project == Warmth::Cold,
        )
    }

    // True only if the receipt should include cold_build_consent.
    pub(super) fn consent(&self, root: &Path, read: impl FnOnce() -> bool) -> Result<bool> {
        let quote = || format!("'{}'", root.to_string_lossy().replace('\'', "'\"'\"'"));
        match self.route() {
            CacheProbe::Ready => Ok(false),
            CacheProbe::Consent if read() => Ok(true),
            CacheProbe::Consent => Err(format!(
                "COLD_BUILD_REFUSED project olean cache is cold.\nFor a scoped build run make -C {} lean LEAN_TARGETS=\"<nonempty module list>\"\n",
                quote()
            ).into()),
            CacheProbe::Refuse => {
                let mut failures = Vec::new();
                for (label, warmth) in [("mathlib", &self.mathlib), ("project", &self.project)] {
                    if let Warmth::Failed(message) = warmth {
                        failures.push(format!("{label}: {message}"));
                    }
                }
                Err(format!("COLD_BUILD_REFUSED cache warmth probe failed (fail-closed): {}\n", failures.join("; ")).into())
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
const FILE: &str = ".stratalint-lean-cache-stamp.json";

// None until the first source. Each observation preserves the prefix of
// missing names already collected, even if a later product is present.
struct Inventory {
    missing: Option<usize>,
    samples: Vec<String>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r.missing == None::<usize>, r.samples@.len() == 0,
))]
fn empty_inventory() -> Inventory {
    Inventory {
        missing: None,
        samples: Vec::new(),
    }
}

impl Inventory {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
        r.is_none() <==> (!built && self.missing == Some(usize::MAX)),
        r.is_some() ==> r.unwrap().missing.is_some(),
        r.is_some() ==> r.unwrap().missing.unwrap() as int
            == (if self.missing.is_some() { self.missing.unwrap() as int } else { 0 })
                + (if built { 0int } else { 1int }),
        r.is_some() && self.samples@.len() <= 5 ==> r.unwrap().samples@.len() <= 5,
        r.is_some() ==> if !built && self.samples@.len() < 5 {
            r.unwrap().samples@.len() == self.samples@.len() + 1
            && r.unwrap().samples@.drop_last() == self.samples@
            && r.unwrap().samples@.last()@ == stem@
        } else {
            r.unwrap().samples@ == self.samples@
        },
    ))]
    fn observe(self, stem: &str, built: bool) -> Option<Self> {
        let mut count = self.missing.unwrap_or(0);
        let mut samples = self.samples;
        if !built {
            count = count.checked_add(1)?;
            if samples.len() < 5 {
                samples.push(stem.to_string());
            }
        }
        Some(Self {
            missing: Some(count),
            samples,
        })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(present => ensures
    present <==> (regular && size > 0),
))]
fn product_present(regular: bool, size: u64) -> bool {
    regular && size != 0
}

// No sources and an incomplete traversal both yield an unknown receipt.
// A caller checking a successful fetch must distinguish the two.
#[cfg(not(verus_keep_ghost))]
pub(super) fn inventory(lake: &Path) -> (Option<usize>, Vec<String>) {
    scan(lake, |_| {}).unwrap_or_default()
}

#[cfg(not(verus_keep_ghost))]
fn scan(lake: &Path, mut source: impl FnMut(PathBuf)) -> io::Result<(Option<usize>, Vec<String>)> {
    let mathlib = lake.join("packages/mathlib");
    if inspect(&mathlib.join("Mathlib"))?.is_none() {
        return Ok((None, vec![]));
    }
    let build = mathlib.join(".lake/build/lib/lean");
    let mut pending = std::collections::VecDeque::from([PathBuf::from("Mathlib")]);
    let mut result = empty_inventory();
    while let Some(dir) = pending.pop_front() {
        for entry in fs::read_dir(mathlib.join(&dir))? {
            let entry = entry?;
            let relative = dir.join(entry.file_name());
            if entry.path().metadata()?.is_dir() {
                pending.push_back(relative);
            } else if entry.file_name().as_bytes().ends_with(b".lean") {
                let stem = relative.to_string_lossy();
                let stem = stem.strip_suffix(".lean").expect("source suffix");
                let built = build
                    .join(format!("{stem}.olean"))
                    .metadata()
                    .is_ok_and(|m| product_present(m.is_file(), m.len()));
                result = result
                    .observe(stem, built)
                    .ok_or_else(|| io::Error::other("Mathlib missing count overflow"))?;
                source(relative);
            }
        }
    }
    Ok((result.missing, result.samples))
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

#[cfg(not(verus_keep_ghost))]
#[derive(PartialEq)]
enum StampFile {
    Absent,
    Other(u64, u64, FileType),
    Regular(u64, u64, Vec<u8>),
    Unreadable(u64, u64, i64, i64, u64, String),
}

#[cfg(not(verus_keep_ghost))]
impl StampFile {
    // Never follow an exchanged name or wait for a FIFO writer. Classify
    // the very same bytes used to authorize in-place repair.
    fn read(lake: &Path) -> io::Result<Self> {
        use std::io::Read;
        use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
        let path = lake.join(FILE);
        let observed = match path.symlink_metadata() {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Self::Absent),
            other => other?,
        };
        if !observed.is_file() {
            return Ok(Self::Other(
                observed.dev(),
                observed.ino(),
                observed.file_type(),
            ));
        }
        let mut file = match OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)
        {
            Err(e) if e.kind() == io::ErrorKind::PermissionDenied => {
                return Ok(Self::Unreadable(
                    observed.dev(),
                    observed.ino(),
                    observed.ctime(),
                    observed.ctime_nsec(),
                    observed.len(),
                    e.to_string(),
                ))
            }
            result => result?,
        };
        let meta = file.metadata()?;
        if !meta.is_file() || (observed.dev(), observed.ino()) != (meta.dev(), meta.ino()) {
            return Err(io::Error::other(
                "cache producer stamp changed while opening",
            ));
        }
        let mut bytes = Vec::new();
        file.read_to_end(&mut bytes)?;
        Ok(Self::Regular(meta.dev(), meta.ino(), bytes))
    }

    fn classify(&self, revision: &str) -> Stamp {
        let bytes = match self {
            Self::Absent => return Stamp::Missing,
            Self::Other(..) => {
                return Stamp::Corrupt("cache producer stamp is not a regular file".into())
            }
            Self::Unreadable(_, _, _, _, _, reason) => {
                return Stamp::Corrupt(format!("cache producer stamp is unreadable: {reason}"))
            }
            Self::Regular(_, _, bytes) => bytes,
        };
        let value = match serde_json::from_slice::<Value>(bytes) {
            Ok(value) => value,
            Err(e) => return Stamp::Corrupt(format!("cache producer stamp is unreadable: {e}")),
        };
        if value["schema"] != SCHEMA
            || !value["mathlib_revision"]
                .as_str()
                .is_some_and(pins::revision)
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
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn stamp(lake: &Path, revision: &str) -> Stamp {
    match StampFile::read(lake) {
        Ok(file) => file.classify(revision),
        Err(e) => Stamp::Corrupt(format!("cache producer stamp is unreadable: {e}")),
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn probe_failures_precede_consent() -> Result<()> {
        let root = Path::new("/ws/a'b");
        let mut state = State {
            mathlib: Warmth::Failed("first".into()),
            project: Warmth::Failed("second".into()),
        };
        let error = state.consent(root, || panic!()).unwrap_err();
        assert_eq!(error.to_string(), "COLD_BUILD_REFUSED cache warmth probe failed (fail-closed): mathlib: first; project: second\n");
        state.mathlib = Warmth::Cold;
        state.project = Warmth::Cold;
        assert!(state.consent(root, || true)?);
        assert!(state
            .consent(root, || false)
            .unwrap_err()
            .to_string()
            .contains("LEAN_TARGETS=\"<nonempty module list>\""));
        state.project = Warmth::Warm;
        assert!(!state.consent(root, || panic!())?);
        Ok(())
    }

    #[test]
    fn inventory_does_not_wrap_to_complete() {
        let full = || Inventory {
            missing: Some(usize::MAX),
            samples: vec!["Mathlib/A".to_owned(); 5],
        };
        assert!(full().observe("Mathlib/Missing", false).is_none());
        let same = full().observe("Mathlib/Present", true).unwrap();
        assert_eq!(same.missing, Some(usize::MAX));
        assert_eq!(same.samples, full().samples);
    }

    #[test]
    fn inventory_records_unknown_complete_and_missing_separately() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let lake = tmp.path();
        let mathlib = lake.join("packages/mathlib");
        assert_eq!(inventory(lake), (None, vec![]));
        fs::create_dir_all(mathlib.join("Mathlib/Nested"))?;
        assert_eq!(inventory(lake), (None, vec![]));
        fs::write(mathlib.join("Mathlib/Nested/A.B.lean"), "-- source")?;
        assert_eq!(
            inventory(lake),
            (Some(1), vec!["Mathlib/Nested/A.B".to_owned()])
        );
        let products = mathlib.join(".lake/build/lib/lean/Mathlib/Nested");
        fs::create_dir_all(&products)?;
        let product = products.join("A.B.olean");
        fs::write(&product, "")?;
        assert_eq!(
            inventory(lake),
            (Some(1), vec!["Mathlib/Nested/A.B".to_owned()])
        );
        fs::remove_file(&product)?;
        let target = products.join("old.olean");
        symlink(&target, &product)?;
        assert_eq!(inventory(lake).0, Some(1));
        fs::write(&target, "")?;
        assert_eq!(inventory(lake).0, Some(1));
        fs::write(&target, "ready")?;
        assert_eq!(inventory(lake), (Some(0), vec![]));
        fs::remove_file(&product)?;
        fs::write(&product, "ready")?;
        assert_eq!(inventory(lake), (Some(0), vec![]));
        // One source per depth makes traversal order independent of read_dir.
        let mut dir = PathBuf::from("Mathlib");
        let mut expected = Vec::new();
        for name in ["Z", "A", "B.C", "X", "Y", "D", "E"] {
            dir.push("Next");
            fs::create_dir_all(mathlib.join(&dir))?;
            fs::write(mathlib.join(&dir).join(format!("{name}.lean")), "")?;
            expected.push(dir.join(name).to_string_lossy().into_owned());
        }
        assert_eq!(inventory(lake), (Some(7), expected[..5].to_vec()));

        // A late enumeration failure invalidates even the first five samples.
        let last = mathlib.join(dir);
        let original = last.metadata()?.permissions();
        fs::set_permissions(&last, fs::Permissions::from_mode(0o000))?;
        let denied =
            fs::read_dir(&last).is_err_and(|e| e.kind() == io::ErrorKind::PermissionDenied);
        let observed = inventory(lake);
        let strict = scan(lake, |_| {});
        fs::set_permissions(&last, original)?;
        if denied {
            assert_eq!(observed, (None, vec![]));
            assert_eq!(strict.unwrap_err().kind(), io::ErrorKind::PermissionDenied);
        }
        assert_eq!(inventory(lake), (Some(7), expected[..5].to_vec()));
        Ok(())
    }

    #[test]
    fn warmth_is_live_and_only_project_cold_needs_consent() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let project = root.join("build/lib/lean");
        assert_eq!(State::inspect(root).route(), CacheProbe::Consent);
        fs::create_dir_all(project.join("D5"))?;
        fs::write(project.join("D5/File.OLEAN"), "")?;
        fs::write(project.join("D5/File.olean.private"), "")?;
        symlink("D5/File.OLEAN", project.join("alias.olean"))?;
        assert_eq!(State::inspect(root).route(), CacheProbe::Consent);
        fs::write(project.join("D5/Target.olean"), "")?;
        let state = State::inspect(root);
        assert_eq!(state.mathlib, Warmth::Cold);
        assert_eq!(state.route(), CacheProbe::Ready);
        fs::rename(&project, root.join("outside"))?;
        symlink(root.join("outside"), &project)?;
        assert_eq!(State::inspect(root).route(), CacheProbe::Refuse);
        fs::remove_file(&project)?;
        let math = root.join("packages/mathlib/.lake/build/lib");
        fs::create_dir_all(&math)?;
        fs::write(math.join("lean"), "")?;
        assert_eq!(State::inspect(root).route(), CacheProbe::Refuse);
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
        symlink("absent", &path)?;
        assert!(matches!(check(), Stamp::Corrupt(_)));
        fs::remove_file(&path)?;
        assert!(matches!(
            stamp(&root.join("absent"), &revision),
            Stamp::Missing
        ));
        fs::write(root.join("not-a-directory"), "")?;
        assert!(matches!(
            stamp(&root.join("not-a-directory"), &revision),
            Stamp::Corrupt(_)
        ));
        for bad in ["[", "{}", "null"] {
            fs::write(&path, bad)?;
            assert!(matches!(check(), Stamp::Corrupt(_)));
        }
        let value = serde_json::json!({"schema": SCHEMA, "arch": ARCH, "os": OS,
            "mathlib_revision": revision, "other": true});
        fs::write(&path, value.to_string())?;
        assert_eq!(check(), Stamp::Match);
        assert_eq!(State::inspect(root).route(), CacheProbe::Consent);
        for key in ["mathlib_revision", "os", "arch"] {
            let mut other = value.clone();
            other[key] = Value::String("a".repeat(40));
            fs::write(&path, other.to_string())?;
            assert_eq!(check(), Stamp::Mismatch);
        }
        Ok(())
    }
}
