//! Compiler and combined shard inventories shared by promotion and final Report restoration.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!facts && (!report || combined))
))]
fn archive_flags(combined: bool, report: bool, facts: bool) -> bool {
    !facts && (!report || combined)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (owned && unique)
))]
pub(crate) fn archive_owner(owned: bool, unique: bool) -> bool {
    owned && unique
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::archive_flags;
    use serde_json::Value;
    use std::{collections::BTreeSet, env};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // Assembly is stored on the least module name, independent of wire
    // order or the subset selected for installation.
    pub(crate) fn provenance(row: &Value, first: &Value) -> Result<()> {
        if let Some(origins) = row.get("origins") {
            let group = row["group"].as_str().ok_or("invalid group")?;
            if !origins.is_object()
                || first["compiler_assembly"]
                    != serde_json::json!({"group":group,"origins":origins})
            {
                return Err("wrong compiler archive provenance".into());
            }
        }
        Ok(())
    }

    pub(crate) fn plugin_paths(name: &str, root: &str, portable: bool) -> BTreeSet<String> {
        let prefix = if root == "." {
            String::new()
        } else {
            format!("{root}/")
        };
        let stem = name.replace('.', "/");
        let mut outputs = vec![format!("{prefix}ir/{stem}.c.o.export")];
        if name == "OmegaChecks.InitCompiler" {
            for (lib, ext) in [("lib", "so"), ("lib", "dylib"), ("", "dll")] {
                if portable || ext == env::consts::DLL_EXTENSION {
                    outputs.push(format!(
                        "{prefix}lib/{lib}trureturing_OmegaChecks_InitCompiler.{ext}"
                    ));
                }
            }
        }
        outputs
            .into_iter()
            .flat_map(|output| ["", ".hash", ".trace"].map(|suffix| format!("{output}{suffix}")))
            .collect()
    }

    pub(crate) fn declared_paths(
        name: &str,
        member: &Value,
        combined: bool,
        portable: bool,
    ) -> Result<BTreeSet<String>> {
        let flag = |key: &str| {
            member
                .get(key)
                .map_or(Some(false), Value::as_bool)
                .ok_or("invalid compiler archive flag")
        };
        let plugin = flag("plugin_input")?;
        let report = flag("report")?;
        if !archive_flags(combined, report, member.get("report_facts").is_some()) {
            return Err("unexpected report in compiler shard".into());
        }
        let mut roots = BTreeSet::new();
        let primary = member["build"].as_str().ok_or("invalid build")?;
        roots.insert(primary);
        if let Some(extra) = member.get("extra_builds") {
            for root in extra.as_array().ok_or("invalid build variants")? {
                let extra = root.as_str().ok_or("invalid build root")?;
                if extra == "." || !roots.insert(extra) {
                    return Err("duplicate compiler build root".into());
                }
            }
        }
        let stem = name.replace('.', "/");
        let mut allowed = BTreeSet::new();
        for root in roots {
            let prefix = if root == "." {
                String::new()
            } else {
                if root.contains(['\\', '\0'])
                    || root.split('/').any(|p| matches!(p, "" | "." | ".."))
                {
                    return Err("invalid compiler build root".into());
                }
                format!("{root}/")
            };
            for (location, suffixes) in [
                (
                    "lib/lean",
                    &[
                        "olean",
                        "olean.server",
                        "olean.private",
                        "ilean",
                        "ir",
                        "ir.sig",
                        "trace",
                    ][..],
                ),
                ("ir", &["c", "bc"][..]),
            ] {
                for suffix in suffixes {
                    let file = format!("{prefix}{location}/{stem}.{suffix}");
                    allowed.insert(format!("{file}.hash"));
                    allowed.insert(file);
                }
            }
        }
        // A portable archive may contain unselected siblings built on other hosts.
        if plugin
            && (portable
                || member
                    .get("extra_builds")
                    .is_none_or(|v| v.as_array().is_some_and(Vec::is_empty)))
        {
            allowed.extend(plugin_paths(name, primary, portable));
        }
        if report {
            let files = member["paths"].as_array().ok_or("missing report paths")?;
            for suffix in [".zip", ".zip.hash", ".zip.trace"] {
                let file = format!("lean-inspector/modules/{name}{suffix}");
                if !files
                    .iter()
                    .any(|entry| entry.as_str() == Some(file.as_str()))
                {
                    return Err("incomplete combined report inventory".into());
                }
                allowed.insert(file);
            }
        }
        Ok(allowed)
    }
}
