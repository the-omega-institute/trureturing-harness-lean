//! Read the Reg workspace owner's selection without installing or preparing it.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use serde::de::{self, MapAccess, Visitor};
#[cfg(not(verus_keep_ghost))]
use std::fmt;

#[cfg_attr(verus_keep_ghost, verus_spec(probe => ensures
    probe == !(issuer || local)
))]
fn probe_configured_pin(issuer: bool, local: bool) -> bool {
    !issuer && !local
}

#[cfg(not(verus_keep_ghost))]
const PIN: &str = "reg-workspace.toml";
#[cfg(not(verus_keep_ghost))]
const PROGRAM: &str = "trureturing-reg-workspace";
#[cfg(not(verus_keep_ghost))]
const TOOL: &str = "http:trureturing-reg-workspace";
#[cfg(not(verus_keep_ghost))]
const INVALID: &str = "invalid trureturing-reg-workspace check response";

#[cfg(not(verus_keep_ghost))]
#[derive(Debug, Default, Eq, PartialEq)]
pub(super) struct Pins {
    pub(super) omega: Option<String>,
    pub(super) interface: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
fn declared(root: &Path) -> bool {
    root.join("lake-manifest.json").is_file()
        && root.join(".config/mise/conf.d").join(PIN).is_file()
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn needs_guard(root: &Path, config: &Path) -> bool {
    let issuer = root.join(ISSUER).is_file();
    let local = !issuer && declared(root);
    let configured = probe_configured_pin(issuer, local) && config.join(PIN).is_file();
    crate::lake::policy::report_install_guard(issuer, local, configured)
}

// Visit the wire map directly so escaped spellings cannot hide a duplicate.
#[cfg(not(verus_keep_ghost))]
struct WorkspacePins;

#[cfg(not(verus_keep_ghost))]
impl<'de> Visitor<'de> for WorkspacePins {
    type Value = Pins;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a Reg workspace revision object")
    }

    fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<Pins, M::Error> {
        let mut pins = Pins::default();
        while let Some(name) = map.next_key::<String>()? {
            let slot = match name.as_str() {
                "omegamath" => &mut pins.omega,
                "leanInspectorInterface" => &mut pins.interface,
                _ => return Err(de::Error::custom(INVALID)),
            };
            let revision = map.next_value::<String>()?;
            if slot.is_some()
                || revision.len() != 40
                || !revision
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            {
                return Err(de::Error::custom(INVALID));
            }
            *slot = Some(revision);
        }
        Ok(pins)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn parse(bytes: &[u8]) -> Result<Pins> {
    let mut json = serde_json::Deserializer::from_slice(bytes);
    let pins = match serde::Deserializer::deserialize_map(&mut json, WorkspacePins) {
        Err(error) if error.is_data() => return Err(INVALID.into()),
        result => result?,
    };
    json.end()?;
    Ok(pins)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn output(
    root: &Path,
    program: &str,
    cmd: &mut Command,
    private: bool,
) -> Result<Vec<u8>> {
    let check = if private {
        process::Check::PrivateWorkspace(program)
    } else {
        process::Check::Workspace(program)
    };
    let output = process::run(cmd.current_dir(root), check)?;
    if !output.status.success() {
        return Err(format!(
            "{program} exited {}: {}",
            exit_status(output.status),
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into());
    }
    Ok(output.stdout)
}

#[cfg(not(verus_keep_ghost))]
fn workspace(root: &Path, config: &Path) -> Result<Pins> {
    let path = output(
        root,
        "env",
        mise(config, PIN).args(["which", PROGRAM, "--tool", TOOL]),
        false,
    )?;
    let path = String::from_utf8_lossy(&path);
    let path = path.trim();
    let bytes = output(root, path, command(path).arg("check").arg(root), false)?;
    parse(&bytes)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn check(root: &Path, config: &Path) -> Result<Option<Pins>> {
    let failure = |error: Box<dyn std::error::Error>| {
        format!("Reg workspace check failed: {error}. Run make install-tools")
    };
    // The override need not exist. Resolving symlinks here would change the pin lookup.
    let config = std::path::absolute(config).map_err(|e| failure(e.into()))?;
    let pin = config.join(PIN);
    if !pin.is_file() {
        if declared(root) {
            return Err(format!(
                "Missing declared Reg workspace pin: {}. Run make install-tools",
                pin.display()
            )
            .into());
        }
        return Ok(None);
    }
    Ok(Some(workspace(root, &config).map_err(failure)?))
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn accepts_empty_partial_and_complete_selections() -> Result<()> {
        let omega = "0123456789abcdef".repeat(2) + "01234567";
        let interface = "0".repeat(40);
        assert_eq!(parse(b"{}")?, Pins::default());
        for (has_omega, has_interface) in [(true, false), (false, true), (true, true)] {
            let mut response = serde_json::json!({});
            if has_omega {
                response["omegamath"] = serde_json::json!(omega);
            }
            if has_interface {
                response["leanInspectorInterface"] = serde_json::json!(interface);
            }
            let pins = parse(&serde_json::to_vec(&response)?)?;
            assert_eq!(pins.omega.as_ref(), has_omega.then_some(&omega));
            assert_eq!(pins.interface.as_ref(), has_interface.then_some(&interface));
        }
        Ok(())
    }

    #[test]
    fn rejects_invalid_or_repeated_pins() {
        let rev = "a".repeat(40);
        for invalid in [
            r#"[]"#.to_owned(),
            r#"{} {}"#.to_owned(),
            r#"{"omegamath":null}"#.to_owned(),
            r#"{"leanInspectorInterface":1}"#.to_owned(),
            format!(r#"{{"OmegaMath":"{rev}"}}"#),
            format!(r#"{{"omegamath":"{rev}","omegamath":"{rev}"}}"#),
            format!(
                r#"{{"leanInspectorInterface":"{rev}","leanInspectorInterfac\u0065":"{rev}"}}"#
            ),
        ] {
            assert!(parse(invalid.as_bytes()).is_err(), "{invalid}");
        }
        for bad in [
            "a".repeat(39),
            "a".repeat(41),
            "F".repeat(40),
            "g".repeat(40),
        ] {
            let response = serde_json::json!({"omegamath": rev, "leanInspectorInterface": bad});
            assert_eq!(
                parse(response.to_string().as_bytes())
                    .unwrap_err()
                    .to_string(),
                INVALID
            );
        }
    }

    #[test]
    fn distinguishes_a_missing_override_from_an_undeclared_workspace() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let config = root.join("override");
        let local = root.join(".config/mise/conf.d");
        fs::create_dir_all(&local)?;
        fs::write(local.join(PIN), "")?;
        assert!(!needs_guard(root, &config));
        assert_eq!(check(root, &config)?, None);
        assert!(needs_guard(root, &local));
        fs::create_dir(root.join("Meta"))?;
        fs::write(root.join(ISSUER), "{}")?;
        assert!(needs_guard(root, &config));
        assert_eq!(check(root, &config)?, None);
        fs::remove_file(root.join(ISSUER))?;
        fs::write(root.join("lake-manifest.json"), "{}")?;
        assert!(needs_guard(root, &config));
        assert_eq!(
            check(root, &config).unwrap_err().to_string(),
            format!(
                "Missing declared Reg workspace pin: {}. Run make install-tools",
                config.join(PIN).display()
            )
        );
        Ok(())
    }
}
