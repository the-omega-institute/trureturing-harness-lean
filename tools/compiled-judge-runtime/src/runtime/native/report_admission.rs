//! Report preflight, in the order used by RunWithWriter in the #226 package.
use super::*;

mod retirement;

#[derive(Debug, PartialEq)]
pub(super) enum Failure {
    InstallBusy,
    Pin(String),
    WriterBusy(String),
    Symlink(String),
    Workspace(String),
}

#[derive(Debug)]
struct Guard(File);

impl Drop for Guard {
    fn drop(&mut self) {
        // Unlock even when a concurrent fork temporarily inherits the descriptor.
        let _ = self.0.unlock();
    }
}

// Field drop order releases the writer first, then the installation.
#[derive(Debug)]
pub(super) struct Admission {
    _writer: Guard,
    _installation: Option<Guard>,
    lake: PathBuf,
    pub(super) pins: report_pins::Snapshot,
    pub(super) workspace: Option<report_reg::Pins>,
}

impl Admission {
    pub(super) fn root(&self) -> &Path {
        self.lake.parent().expect("writer path ends in .lake")
    }

    // Provisioning can update the checkout. Inspect the root pin for a dirty
    // working copy even when the workspace owner selected another revision.
    pub(super) fn before_provision(&self) -> Result<()> {
        if let Some(revision) = self.pins.omega_revision() {
            report_dependencies::inspect_omega(self.root(), revision, report_dependencies::run)?;
        }
        Ok(())
    }

    pub(super) fn materialize(&self) -> Result<()> {
        use crate::policy::{report_omega, OmegaSelection};
        use report_dependencies::{interface, omega, run};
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
            interface(root, revision, run)?;
        }
        Ok(())
    }
}

fn lock_file(path: &Path) -> io::Result<File> {
    OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(path)
}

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

fn writer(lake: &Path, guards: &Path) -> Result<Guard> {
    // A dangling .lake link still gets a writer before the symlink refusal.
    // The parent checkout passed to this function is already canonical.
    let physical = lake.canonicalize().unwrap_or_else(|_| lake.to_owned());
    let file = lock_file(&recovery::lake_guard_path(&physical, guards)?)?;
    file.try_lock()?;
    Ok(Guard(file))
}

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

fn acquire(root: &Path, config: &Path, guards: &Path) -> std::result::Result<Admission, Failure> {
    let installation = report_reg::needs_guard(root, config)
        .then(|| installation(root))
        .transpose()
        .map_err(|_| Failure::InstallBusy)?;
    let pins = report_pins::read(root).map_err(|e| Failure::Pin(e.to_string()))?;
    let lake = root.join(".lake");
    let writer = writer(&lake, guards).map_err(|_| Failure::WriterBusy(pins.identity.clone()))?;
    if lake.is_symlink() {
        return Err(Failure::Symlink(pins.identity));
    }
    let workspace =
        report_reg::check(root, config).map_err(|e| Failure::Workspace(e.to_string()))?;
    Ok(Admission {
        _writer: writer,
        _installation: installation,
        lake,
        pins,
        workspace,
    })
}

// System.Text.Json's default encoder also escapes HTML-sensitive ASCII.
struct ReceiptFormat;

impl serde_json::ser::Formatter for ReceiptFormat {
    fn write_string_fragment<W: ?Sized + io::Write>(
        &mut self,
        out: &mut W,
        fragment: &str,
    ) -> io::Result<()> {
        for unit in fragment.encode_utf16() {
            if (32..=126).contains(&unit) && !b"&'+<>\x60".contains(&(unit as u8)) {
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

#[derive(serde::Serialize)]
struct PreflightReceipt<'a> {
    status: &'a str,
    worktree: &'a Path,
    donor: (),
    method: &'a str,
    reason: &'a str,
    stamp_miss: (),
    pin_sha256: Option<&'a str>,
    clonefile_errno: (),
    clonefile_errnos: [(); 0],
    clonefile_attempts: u32,
    clonefile_cleanup_error: (),
    mathlib_missing_olean_files: (),
    mathlib_missing_olean_samples: [(); 0],
    archive_status: &'a str,
    archive_mode: (),
    archive_skip_reason: (),
    archive_reason: (),
    archive_producer_commit_sha: (),
    archive_workflow_run_id: (),
}

impl Failure {
    fn render(&self, root: &Path) -> Result<Vec<u8>> {
        use serde::Serialize;
        let (status, reason, pin) = match self {
            Self::InstallBusy => (
                "busy",
                "tools installation guard is busy or unavailable",
                None,
            ),
            Self::Pin(reason) => ("failed", reason.as_str(), None),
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
        let receipt = PreflightReceipt {
            status,
            worktree: root,
            donor: (),
            method: "none",
            reason,
            stamp_miss: (),
            pin_sha256: pin,
            clonefile_errno: (),
            clonefile_errnos: [],
            clonefile_attempts: 0,
            clonefile_cleanup_error: (),
            mathlib_missing_olean_files: (),
            mathlib_missing_olean_samples: [],
            archive_status: "not_attempted",
            archive_mode: (),
            archive_skip_reason: (),
            archive_reason: (),
            archive_producer_commit_sha: (),
            archive_workflow_run_id: (),
        };
        let mut bytes = b"LEAN_CACHE ".to_vec();
        receipt.serialize(&mut serde_json::Serializer::with_formatter(
            &mut bytes,
            ReceiptFormat,
        ))?;
        bytes.push(b'\n');
        Ok(bytes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
        let fixture = report_pins::tests::fixture()?;
        let root = fixture.path().canonicalize()?;
        let mut admission = acquire(&root, &root.join("config"), &root.join("guards")).unwrap();
        let packages = root.join(".lake/packages");
        fs::create_dir_all(&packages)?;
        symlink("missing", packages.join("omegamath"))?;
        symlink("missing", packages.join("leanInspectorInterface"))?;
        admission.before_provision()?;
        admission.materialize()?;
        admission.workspace = Some(report_reg::Pins::default());
        admission.materialize()?;
        admission.workspace = Some(report_reg::Pins {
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
    fn admission_holds_both_locks_until_the_call_finishes() -> Result<()> {
        let fixture = report_pins::tests::fixture()?;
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
        drop(admitted);
        install.try_lock()?;
        install.unlock()?;
        drop(install);
        let lake = root.join(".lake");
        symlink("missing", &lake)?;
        assert_eq!(attempt().unwrap_err(), Failure::Symlink(pin.clone()));
        fs::create_dir(root.join("missing"))?;
        let held = writer(&root.join("missing"), &guards)?;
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
