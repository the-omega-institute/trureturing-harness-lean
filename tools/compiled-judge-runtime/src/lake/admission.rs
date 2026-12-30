//! Check installation, dependency pins, the physical writer and Reg in order.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;

mod retirement;

#[cfg_attr(verus_keep_ghost, verus_spec(literal => ensures
    literal == (32 <= unit && unit <= 126 && unit != 38 && unit != 39 &&
        unit != 43 && unit != 60 && unit != 62 && unit != 96)
))]
fn literal_fragment_unit(unit: u16) -> bool {
    // Exclude ampersand, apostrophe, plus, angle brackets and backtick.
    matches!(unit, 0x20..=0x7e) && !matches!(unit, 0x26 | 0x27 | 0x2b | 0x3c | 0x3e | 0x60)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, PartialEq)]
pub(super) enum Failure {
    InstallBusy,
    Pin(String),
    WriterBusy(String),
    Producer(String),
    Symlink(String),
    Workspace(String),
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
struct Guard(File);

#[cfg(not(verus_keep_ghost))]
impl Drop for Guard {
    fn drop(&mut self) {
        // Unlock even when a concurrent fork temporarily inherits the descriptor.
        let _ = self.0.unlock();
    }
}

// Field drop order releases the writer first, then the installation.
#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub(super) struct Admission {
    checkout: File,
    pub(super) reader: Option<git::Reader>,
    writer: Option<File>,
    installation: Option<Guard>,
    lake: PathBuf,
    pub(super) pins: pins::Snapshot,
    pub(super) workspace: Option<reg::Pins>,
}

#[cfg(not(verus_keep_ghost))]
impl Admission {
    // A killed proxy cannot reap a surviving writer. Inherit the same open
    // file descriptions and let the last writer's close release them.
    pub(super) fn protect(&self, cmd: &mut Command) {
        if let Some(reader) = &self.reader {
            reader.apply(cmd);
        }
        inherit_guard(cmd, &self.checkout);
        if let Some(writer) = &self.writer {
            inherit_guard(cmd, writer);
        }
        if let Some(installation) = &self.installation {
            inherit_guard(cmd, &installation.0);
        }
    }

    pub(super) fn owned_lake(&self) -> Result<&Path> {
        let target = self
            .lake
            .canonicalize()
            .unwrap_or_else(|_| self.lake.clone());
        if target != self.lake {
            return Err(format!(
                "cache writer guard owns {}, not the requested target {}",
                self.lake.display(),
                target.display()
            )
            .into());
        }
        Ok(&self.lake)
    }

    pub(super) fn root(&self) -> &Path {
        self.lake.parent().expect("writer path ends in .lake")
    }

    // Provisioning can update the checkout. Inspect the root pin for a dirty
    // working copy even when the workspace owner selected another revision.
    pub(super) fn before_provision(&self) -> Result<()> {
        if let Some(revision) = self.pins.omega_revision() {
            dependencies::inspect_omega(self.root(), revision, dependencies::run)?;
        }
        Ok(())
    }

    pub(super) fn materialize(&self) -> Result<()> {
        use crate::lake::policy::{report_omega, OmegaSelection};
        use dependencies::omega;
        let run = self.run_dependency();
        let workspace = self.workspace.as_ref();
        let selected = workspace.and_then(|pins| pins.omega.as_deref());
        let pin = self.pins.omega_revision();
        let root = self.root();
        match report_omega(workspace.is_some(), selected.is_some(), pin.is_some()) {
            OmegaSelection::Overrides => {
                self.pins.check_overrides(root)?;
                omega(root, pin.expect("root revision"), run)?;
            }
            OmegaSelection::Workspace => omega(root, selected.expect("workspace revision"), run)?,
            OmegaSelection::Absent => (),
        }
        if let Some(revision) = workspace.and_then(|pins| pins.interface.as_deref()) {
            self.interface(revision)?;
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn lock_file(path: &Path) -> io::Result<File> {
    OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(path)
}

#[cfg(not(verus_keep_ghost))]
fn installation(root: &Path) -> Result<Guard> {
    let cache = Path::new("build/tools-releases");
    directories(root, cache, true)?;
    let path = root.join(cache).join("install.lock");
    if path.is_symlink() {
        return Err("installation guard is a symlink".into());
    }
    let guard = lock_file(&path)?;
    guard.try_lock_shared()?;
    Ok(Guard(guard))
}

// Opening the writer file can raise UnauthorizedAccessException in the
// managed reader. A failed nonblocking flock still means contention.
#[cfg_attr(verus_keep_ghost, verus_spec(denied => ensures
    denied == (permission_denied || is_directory)
))]
fn writer_open_denied(permission_denied: bool, is_directory: bool) -> bool {
    permission_denied || is_directory
}

#[cfg(not(verus_keep_ghost))]
pub(super) use super::guard::access_denied;

#[cfg(not(verus_keep_ghost))]
fn writer(lake: &Path, guards: &Path, pin: &str) -> std::result::Result<File, Failure> {
    // A dangling .lake link still gets a writer before the symlink refusal.
    // The parent checkout passed to this function is already canonical.
    let physical = lake.canonicalize().unwrap_or_else(|_| lake.to_owned());
    let busy = || Failure::WriterBusy(pin.to_owned());
    // The managed reader creates the guard directory before it opens the
    // file. A refusal there names the directory, not the hashed lock.
    let path = lake_guard_path(&physical, guards).map_err(|error| match error.kind() {
        io::ErrorKind::PermissionDenied => Failure::Producer(access_denied(guards)),
        io::ErrorKind::AlreadyExists => {
            Failure::Producer(format!("The file '{}' already exists.", guards.display()))
        }
        _ => busy(),
    })?;
    let file = lock_file(&path).map_err(|error| {
        if writer_open_denied(
            error.kind() == io::ErrorKind::PermissionDenied,
            error.kind() == io::ErrorKind::IsADirectory,
        ) {
            Failure::Producer(access_denied(&path))
        } else {
            busy()
        }
    })?;
    file.try_lock().map_err(|_| busy())?;
    Ok(file)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn enter(root: &Path) -> std::result::Result<Admission, Failure> {
    let config = env::var_os("TRURETURING_REG_CONFIG_DIR")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".config/mise/conf.d"));
    let home = env::home_dir().unwrap_or_default();
    acquire(
        root,
        &config,
        &home.join(".cache/stratalint-lean-cache-guards"),
    )
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn acquire(
    root: &Path,
    config: &Path,
    guards: &Path,
) -> std::result::Result<Admission, Failure> {
    let installation = reg::needs_guard(root, config)
        .then(|| installation(root))
        .transpose()
        .map_err(|_| Failure::InstallBusy)?;
    let pins = pins::read(root).map_err(|e| Failure::Pin(e.to_string()))?;
    let lake = root.join(".lake");
    let writer = writer(&lake, guards, &pins.identity)?;
    if lake.is_symlink() {
        return Err(Failure::Symlink(pins.identity));
    }
    let checkout = checkout(root, &pins)?;
    let workspace = reg::check(root, config).map_err(|e| Failure::Workspace(e.to_string()))?;
    Ok(Admission {
        checkout,
        reader: None,
        writer: Some(writer),
        installation,
        lake,
        pins,
        workspace,
    })
}

#[cfg(not(verus_keep_ghost))]
fn checkout(root: &Path, pins: &pins::Snapshot) -> std::result::Result<File, Failure> {
    guard::checkout(root).map_err(|failure| match failure {
        guard::Failure::Busy(_contention) => Failure::WriterBusy(pins.identity.clone()),
        guard::Failure::Failed(message) => Failure::Producer(message),
    })
}

// Actions owns only this checkout. Its private input directory is never
// installed in the checkout's tools tree.
#[cfg(not(verus_keep_ghost))]
pub(super) fn actions(
    root: &Path,
    pins: pins::Snapshot,
) -> std::result::Result<Admission, Failure> {
    let checkout = checkout(root, &pins)?;
    let lake = root.join(".lake");
    if lake.is_symlink() {
        return Err(Failure::Symlink(pins.identity));
    }
    Ok(Admission {
        checkout,
        reader: None,
        writer: None,
        installation: None,
        lake,
        pins,
        workspace: None,
    })
}

// System.Text.Json's default encoder also escapes HTML-sensitive ASCII.
#[cfg(not(verus_keep_ghost))]
pub(super) struct ReceiptFormat;

#[cfg(not(verus_keep_ghost))]
impl serde_json::ser::Formatter for ReceiptFormat {
    fn write_string_fragment<W: ?Sized + io::Write>(
        &mut self,
        out: &mut W,
        fragment: &str,
    ) -> io::Result<()> {
        for unit in fragment.encode_utf16() {
            if literal_fragment_unit(unit) {
                out.write_all(&[unit as u8])?;
            } else {
                write!(out, "\\u{unit:04X}")?;
            }
        }
        Ok(())
    }

    fn write_char_escape<W: ?Sized + io::Write>(
        &mut self,
        out: &mut W,
        escape: serde_json::ser::CharEscape,
    ) -> io::Result<()> {
        use serde_json::ser::CharEscape;
        match escape {
            CharEscape::Quote => out.write_all(br"\u0022"),
            CharEscape::AsciiControl(n) => write!(out, "\\u{n:04X}"),
            other => serde_json::ser::CompactFormatter.write_char_escape(out, other),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Failure {
    pub(super) fn render(&self, root: &Path) -> Result<Vec<u8>> {
        let (status, reason, pin) = match self {
            Self::InstallBusy => (
                "busy",
                "tools installation guard is busy or unavailable",
                None,
            ),
            Self::Pin(reason) => ("failed", reason.as_str(), None),
            Self::Producer(message) => return Err(message.clone().into()),
            Self::WriterBusy(pin) => (
                "busy",
                "canonical cache writer guard is busy",
                Some(pin.as_str()),
            ),
            Self::Symlink(pin) => (
                "refused",
                ".lake is a symlink; shared Lean caches are forbidden",
                Some(pin.as_str()),
            ),
            Self::Workspace(message) => return Ok(format!("{message}\n").into_bytes()),
        };
        let mut receipt = receipt::Receipt::new(status, root, pin);
        receipt.reason = Some(reason);
        receipt.render()
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn literal_units_match_the_receipt_encoder() {
        for unit in u16::MIN..=u16::MAX {
            let expected = (32..=126).contains(&unit) && !b"&'+<>\x60".contains(&(unit as u8));
            assert_eq!(literal_fragment_unit(unit), expected, "{unit:04X}");
        }
    }

    #[test]
    fn preflight_receipt_matches_the_managed_reader() -> Result<()> {
        let root = Path::new("/c<d+&=~'\"\x60\u{4e2d}\u{6587}\u{1f600}");
        let message = Failure::Pin("pin files are absent".into()).render(root)?;
        let expected = r#"LEAN_CACHE {"status":"failed","worktree":"/c\u003Cd\u002B\u0026=~\u0027\u0022\u0060\u4E2D\u6587\uD83D\uDE00","donor":null,"method":"none","reason":"pin files are absent","stamp_miss":null,"pin_sha256":null,"clonefile_errno":null,"clonefile_errnos":[],"clonefile_attempts":0,"clonefile_cleanup_error":null,"mathlib_missing_olean_files":null,"mathlib_missing_olean_samples":[],"archive_status":"not_attempted","archive_mode":null,"archive_skip_reason":null,"archive_reason":null,"archive_producer_commit_sha":null,"archive_workflow_run_id":null}
"#;
        assert_eq!(message, expected.as_bytes());
        assert_eq!(
            Failure::Workspace("bad pin".into()).render(root)?,
            b"bad pin\n"
        );
        Ok(())
    }

    #[test]
    fn workspace_selection_precedes_overrides_and_omega_precedes_interface() -> Result<()> {
        let fixture = pins::tests::fixture()?;
        let root = fixture.path().canonicalize()?;
        let mut admission = acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        let packages = root.join(".lake/packages");
        fs::create_dir_all(&packages)?;
        symlink("missing", packages.join("omegamath"))?;
        symlink("missing", packages.join("leanInspectorInterface"))?;
        admission.before_provision()?;
        admission.materialize()?;
        admission.workspace = Some(reg::Pins::default());
        admission.materialize()?;
        admission.workspace = Some(reg::Pins {
            omega: Some("b".repeat(40)),
            interface: Some("a".repeat(40)),
        });
        let refused = |name: &str| {
            format!(
                "Cannot verify pinned Git dependency through a symlink at {}",
                packages.join(name).display()
            )
        };
        assert_eq!(
            admission.materialize().unwrap_err().to_string(),
            refused("omegamath")
        );
        admission.workspace.as_mut().unwrap().omega = None;
        assert_eq!(
            admission.materialize().unwrap_err().to_string(),
            refused("leanInspectorInterface")
        );
        Ok(())
    }

    #[test]
    fn installation_precedes_pins_and_releases_on_failure() -> Result<()> {
        let fixture = tempfile::tempdir()?;
        let root = fixture.path();
        let config = root.join("config");
        let guards = root.join("guards");
        let attempt = || acquire(root, &config, &guards).unwrap_err();
        let missing = Failure::Pin("pin files are absent".into());
        assert_eq!(attempt(), missing);
        assert!(!root.join("build").exists());
        fs::create_dir(root.join("Meta"))?;
        fs::write(root.join(ISSUER), "")?;
        assert_eq!(attempt(), missing);
        let path = root.join("build/tools-releases/install.lock");
        let guard = installation(root)?;
        let inherited = guard.0.try_clone()?;
        drop(guard);
        let held = lock_file(&path)?;
        held.try_lock()?;
        drop(inherited);
        assert_eq!(attempt(), Failure::InstallBusy);
        held.unlock()?;
        drop(held);
        fs::remove_file(&path)?;
        symlink("other", &path)?;
        assert_eq!(attempt(), Failure::InstallBusy);
        assert!(!path.exists());
        assert!(!guards.exists());
        Ok(())
    }

    #[test]
    fn inaccessible_writer_is_a_producer_error_and_releases_installation() -> Result<()> {
        let _exclusive = super::super::TEST_CHILDREN.write().unwrap();
        let fixture = pins::tests::fixture()?;
        let root = fixture.path().canonicalize()?;
        fs::create_dir(root.join("Meta"))?;
        fs::write(root.join(ISSUER), "")?;
        let guards = root.join("guards");
        let attempt = || acquire(&root, &root.join("config"), &guards);
        fs::write(&guards, "occupied")?;
        assert_eq!(
            attempt().unwrap_err(),
            Failure::Producer(format!("The file '{}' already exists.", guards.display()))
        );
        assert_eq!(fs::read(&guards)?, b"occupied");
        fs::remove_file(&guards)?;
        let path = lake_guard_path(&root.join(".lake"), &guards)?;
        // A directory fails even when running the test as a privileged user.
        fs::create_dir(&path)?;
        let failure = attempt().unwrap_err();
        assert_eq!(failure, Failure::Producer(access_denied(&path)));
        assert_eq!(
            failure.render(&root).unwrap_err().to_string(),
            format!("Access to the path '{}' is denied.", path.display())
        );
        lock_file(&root.join("build/tools-releases/install.lock"))?.try_lock()?;
        fs::remove_dir(path)?;
        drop(attempt().unwrap());
        Ok(())
    }

    #[test]
    fn admission_holds_both_locks_until_the_call_finishes() -> Result<()> {
        let _exclusive = super::super::TEST_CHILDREN.write().unwrap();
        let fixture = pins::tests::fixture()?;
        let root = fixture.path().canonicalize()?;
        let config = root.join("config");
        let guards = root.join("guards");
        let attempt = || acquire(&root, &config, &guards);
        fs::create_dir(root.join("Meta"))?;
        fs::write(root.join(ISSUER), "")?;
        let admitted = attempt().unwrap();
        assert!(admitted.workspace.is_none());
        let pin = admitted.pins.identity.clone();
        let install = lock_file(&root.join("build/tools-releases/install.lock"))?;
        assert!(install.try_lock().is_err());
        assert_eq!(attempt().unwrap_err(), Failure::WriterBusy(pin.clone()));
        assert_eq!(
            acquire(&root, &config, &root.join("another-home")).unwrap_err(),
            Failure::WriterBusy(pin.clone())
        );
        drop(admitted);
        install.try_lock()?;
        install.unlock()?;
        drop(install);
        let lake = root.join(".lake");
        symlink("missing", &lake)?;
        assert_eq!(attempt().unwrap_err(), Failure::Symlink(pin.clone()));
        fs::create_dir(root.join("missing"))?;
        let held = writer(&root.join("missing"), &guards, &pin).unwrap();
        assert_eq!(attempt().unwrap_err(), Failure::WriterBusy(pin.clone()));
        drop(held);
        assert_eq!(attempt().unwrap_err(), Failure::Symlink(pin));
        fs::remove_file(&lake)?;
        let declared = root.join(".config/mise/conf.d/reg-workspace.toml");
        fs::create_dir_all(declared.parent().unwrap())?;
        fs::write(&declared, "")?;
        assert!(matches!(attempt(), Err(Failure::Workspace(_))));
        fs::remove_file(&declared)?;
        drop(attempt().unwrap());
        Ok(())
    }
}
