//! Inputs shared by named and compatible sparse Release selection.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

enum Peer {
    LinuxArm64,
    DarwinArm64,
    None,
}

#[cfg_attr(verus_keep_ghost, verus_spec(peer => ensures
    (peer is LinuxArm64) == (host@ == "darwin-arm64".spec_bytes()),
    (peer is DarwinArm64) == (host@ != "darwin-arm64".spec_bytes()
        && host@ == "linux-arm64".spec_bytes()),
    (peer is None) == (host@ != "darwin-arm64".spec_bytes() && host@ != "linux-arm64".spec_bytes()),
))]
fn compatible_peer(host: &[u8]) -> Peer {
    if equal_bytes(host, "darwin-arm64".as_bytes()) {
        Peer::LinuxArm64
    } else if equal_bytes(host, "linux-arm64".as_bytes()) {
        Peer::DarwinArm64
    } else {
        Peer::None
    }
}

enum ConfigInput {
    Reject,
    Hash,
    Skip,
}

#[cfg_attr(verus_keep_ghost, verus_spec(input => ensures
    (input is Reject) == link,
    (input is Hash) == (!link && regular),
    (input is Skip) == (!link && !regular),
))]
fn config_input(link: bool, regular: bool) -> ConfigInput {
    if link {
        ConfigInput::Reject
    } else if regular {
        ConfigInput::Hash
    } else {
        ConfigInput::Skip
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{ConfigInput, Peer, compatible_peer, config_input};
    use crate::compiler_keys::runtime::file_sha;
    use crate::publication_policy::{commit_id, resolved_mathlib, unoverridden};
    use crate::report_selection::runtime::require_execution;
    use crate::source_graph::runtime::{INSPECTOR, REG, interface_config_with};
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Value, json};
    use std::{env, fs, io::ErrorKind, path::Path};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn host_platform() -> String {
        let system = match env::consts::OS {
            "macos" => "darwin",
            os => os,
        };
        let machine = match env::consts::ARCH {
            "aarch64" => "arm64",
            "x86_64" | "amd64" => "x64",
            arch => arch,
        };
        format!("{system}-{machine}")
    }

    fn platforms(host: &str) -> Vec<&str> {
        match compatible_peer(host.as_bytes()) {
            Peer::LinuxArm64 => vec![host, "linux-arm64"],
            Peer::DarwinArm64 => vec![host, "darwin-arm64"],
            Peer::None => vec![host],
        }
    }

    // Sparse seeds bind the resolved revision even when the manifest omits inputRev.
    fn mathlib_revision(manifest: &Value) -> Result<&str> {
        let packages = manifest["packages"]
            .as_array()
            .filter(|items| items.iter().all(Value::is_object))
            .ok_or("manifest packages must be an array of objects")?;
        let names: Vec<_> = packages
            .iter()
            .map(|p| p["name"].as_str().unwrap_or_default().as_bytes())
            .collect();
        resolved_mathlib(&names)
            .and_then(|i| packages[i]["rev"].as_str())
            .filter(|rev| commit_id(rev.as_bytes()))
            .ok_or_else(|| {
                "manifest requires exactly one mathlib package with a resolved 40-hex revision"
                    .into()
            })
    }

    fn manifest() -> Result<Value> {
        Ok(serde_json::from_slice(&fs::read("lake-manifest.json")?)?)
    }

    pub(crate) fn partition() -> Result<String> {
        let manifest = manifest()?;
        let revision = mathlib_revision(&manifest)?;
        Ok(format!("{revision}/{}", host_platform()))
    }

    pub(crate) fn partitions() -> Result<Vec<String>> {
        let manifest = manifest()?;
        let revision = mathlib_revision(&manifest)?;
        Ok(platforms(&host_platform())
            .into_iter()
            .map(|platform| format!("{revision}/{platform}"))
            .collect())
    }

    fn execution_key(host: &str, toolchain: &str, elan: &str) -> Result<Value> {
        // The key is shared across compatible hosts. Lookup order stays host-first.
        let mut family = platforms(host);
        family.sort_unstable();
        let digest = fingerprint(&json!({
            "toolchain": toolchain.trim(),
            "tools": ["lake", "lean"],
            "platform": family.join("+"),
            "environment": {
                "LEAN_PATH": "", "LEAN_SRC_PATH": "", "LEAN_SYSROOT": "",
                "LEAN_OPTS": "", "ELAN_TOOLCHAIN": elan,
            },
        }))?;
        Ok(json!({"report_format": "stratalint-raw-lean-report-v4", "execution_sha256": digest}))
    }

    pub(crate) fn release_key() -> Result<Value> {
        require_execution()?;
        let overrides = ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]
            .map(|name| env::var_os(name).unwrap_or_default());
        let [path, src, sysroot, opts] = overrides.each_ref().map(|v| v.as_encoded_bytes());
        if !unoverridden(path, src, sysroot, opts) {
            return Err("Release key requires a registered semantic environment".into());
        }
        let elan = env::var_os("ELAN_TOOLCHAIN").unwrap_or_default();
        execution_key(
            &host_platform(),
            &fs::read_to_string("lean-toolchain")?,
            elan.to_str().ok_or("invalid ELAN_TOOLCHAIN")?,
        )
    }

    fn configuration(root: &Path, interface: &Path) -> Result<String> {
        let directories = [
            Path::new(""),
            Path::new("Reg"),
            Path::new(INSPECTOR),
            Path::new(REG),
            interface,
        ];
        let files = directories.into_iter().flat_map(|dir| {
            ["lakefile.lean", "lakefile.toml", "lake-manifest.json"].map(|name| dir.join(name))
        });
        let mut config = serde_json::Map::new();
        for relative in std::iter::once("lean-toolchain".into()).chain(files) {
            let path = root.join(&relative);
            let meta = match fs::symlink_metadata(&path) {
                Ok(meta) => meta,
                Err(e) if e.kind() == ErrorKind::NotFound => continue,
                Err(e) => return Err(e.into()),
            };
            let name = relative.to_str().ok_or("invalid Lake configuration path")?;
            match config_input(meta.is_symlink(), meta.is_file()) {
                ConfigInput::Reject => {
                    return Err(format!("Lake config is a symlink: {name}").into());
                }
                ConfigInput::Hash => {
                    config.insert(name.to_owned(), Value::String(file_sha(&path)?));
                }
                ConfigInput::Skip => {}
            }
        }
        fingerprint(&Value::Object(config))
    }

    pub(crate) fn lake_configuration() -> Result<String> {
        let root = env::current_dir()?;
        let interface = interface_config_with(&root, crate::sparse_select::runtime::output)?;
        configuration(&root, &interface)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::module_promotion::runtime::Scratch;
        use std::os::unix::fs::symlink;

        #[test]
        fn sparse_revision_needs_one_resolved_mathlib_without_input_rev() -> Result<()> {
            let rev = "a".repeat(40);
            let package = json!({"name": "mathlib", "rev": rev});
            let manifest = json!({"packages": [{}, package]});
            assert_eq!(mathlib_revision(&manifest)?, rev);
            for packages in [
                json!([]),
                json!([null, package]),
                json!([package, package]),
                json!([{"name": "mathlib", "rev": "A".repeat(40)}]),
            ] {
                assert!(mathlib_revision(&json!({"packages": packages})).is_err());
            }
            Ok(())
        }

        #[test]
        fn native_first_lookup_shares_only_the_arm_execution_key() -> Result<()> {
            let toolchain = "leanprover/lean4:v4.35.0\n";
            assert_eq!(platforms("linux-arm64"), ["linux-arm64", "darwin-arm64"]);
            assert_eq!(platforms("darwin-arm64"), ["darwin-arm64", "linux-arm64"]);
            assert_eq!(platforms("linux-x64"), ["linux-x64"]);
            let key = execution_key("linux-arm64", toolchain, "")?;
            assert_eq!(key, execution_key("darwin-arm64", toolchain, "")?);
            assert_eq!(key["report_format"], "stratalint-raw-lean-report-v4");
            assert_eq!(
                key["execution_sha256"],
                "5a2260e991281f5ed9e9673ec7a36a997e45f3b9931bffd0b1c4b10d5631f75a"
            );
            assert_eq!(
                execution_key("linux-x64", toolchain, "lean/\u{1f600}")?["execution_sha256"],
                "e99b6b76a6f010b2a03e574542fbb511f7f7eb81b6a2331bf0def020433025a9"
            );
            Ok(())
        }

        #[test]
        fn lake_inputs_use_relative_paths_and_reject_dangling_links() -> Result<()> {
            let scratch = Scratch::named(&env::temp_dir(), "sparse-inputs")?;
            let root = &scratch.0;
            let interface = Path::new("custom/interface");
            for (name, contents) in [
                ("lean-toolchain", "v1\n"),
                ("lakefile.toml", "a"),
                ("Reg/lakefile.lean", "b"),
                ("tools/lean-inspector/lake-manifest.json", "{}"),
                ("tools/lean-inspector-reg/lakefile.lean", "c"),
                ("custom/interface/lakefile.toml", "d"),
                ("tools/lean-inspector-interface/lakefile.toml", "ignored"),
            ] {
                let path = root.join(name);
                fs::create_dir_all(path.parent().ok_or("missing parent")?)?;
                fs::write(path, contents)?;
            }
            assert_eq!(
                configuration(root, interface)?,
                "1285aaabf8ffd5646a47661e0449669dbb3aee9e70f68ec0c142d600ef3a01b5"
            );
            symlink("missing", root.join("Reg/lakefile.toml"))?;
            assert!(configuration(root, interface).is_err());
            Ok(())
        }
    }
}
