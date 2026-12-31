//! Source-owned contracts for the compiler publisher. Never run a tool from the
//! source checkout to decide whether a controller may plan it.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (absent && clear && local && pinned)
))]
fn native(absent: bool, clear: bool, local: bool, pinned: bool) -> bool {
    absent && clear && local && pinned
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (verifier && receipt && declaration && root && inherited),
))]
fn isolated(verifier: bool, receipt: bool, declaration: bool, root: bool, inherited: bool) -> bool {
    verifier && receipt && declaration && root && inherited
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (source@ == requested@ && source@ == resolved@ && source@.len() == 40
        && forall|i: int| 0 <= i < source@.len() ==>
            (48 <= #[trigger] source@[i] <= 57 || 97 <= source@[i] <= 102))
))]
fn revision(source: &[u8], requested: &[u8], resolved: &[u8]) -> bool {
    crate::publication_policy::commit_id(source)
        && crate::publication_policy::equal_bytes(source, requested)
        && crate::publication_policy::equal_bytes(source, resolved)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use crate::publication_policy::{commit_id, report_digest};
    use serde_json::Value;
    use std::{fs, io, path::Path};

    pub(crate) const OMEGA: &str = "the-omega-institute/omegamath";
    const SCRIPT: &str = "src/D5Checks/host_lake.py";
    pub(crate) const OVERLAY: &str = "src/OmegaChecks/strict_lake.py";
    const RELEASES: &str =
        "https://github.com/the-omega-institute/trureturing-harness-lean/releases/download";

    pub(crate) fn legacy() -> bool {
        Path::new(SCRIPT).is_file()
    }

    // These are fixed relative source paths. An absent ancestor is a miss,
    // while a redirected ancestor or a non-file leaf is never a miss.
    fn regular(path: &str) -> Option<bool> {
        let mut p = std::path::PathBuf::new();
        let mut parts = Path::new(path).iter().peekable();
        while let Some(part) = parts.next() {
            p.push(part);
            match fs::symlink_metadata(&p) {
                Ok(m) if parts.peek().is_some() && m.is_dir() => {}
                Ok(m) if m.is_file() && parts.peek().is_none() => return Some(true),
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Some(false),
                _ => return None,
            }
        }
        None
    }

    fn read(path: &str) -> Option<String> {
        regular(path)?
            .then(|| fs::read_to_string(path).ok())
            .flatten()
    }

    fn config(path: &str) -> Option<Value> {
        let table: toml::Table = toml::from_str(&read(path)?).ok()?;
        serde_json::to_value(table).ok()
    }

    fn json(path: &str) -> Option<Value> {
        crate::unique_json::decode(read(path)?.as_bytes()).ok()
    }

    // This recognizes a declared interface. Installation, digest verification
    // and actual execution stay with the protected workflow.
    fn fixed(profile: &str, bin: &str, prefix: &str) -> bool {
        let Some(table) = config(profile) else {
            return false;
        };
        let tool = &table["tools"][format!("http:{bin}")];
        let Some(version) = tool["version"].as_str() else {
            return false;
        };
        let (core, suffix) = version.split_once('-').unwrap_or((version, ""));
        if tool["bin"] != bin
            || core.split('.').count() != 3
            || !core
                .split('.')
                .all(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
            || version.ends_with('-')
            || (!suffix.is_empty() && suffix.split('.').any(str::is_empty))
            || !tool.as_object().is_some_and(|t| {
                t.keys()
                    .all(|k| matches!(k.as_str(), "version" | "bin" | "headers" | "platforms"))
            })
            || !suffix
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b".-".contains(&b))
        {
            return false;
        }
        let tag = format!("{RELEASES}/{prefix}v{version}");
        [
            ("linux-arm64", "linux-aarch64"),
            ("linux-x64", "linux-x86_64"),
            ("macos-arm64", "macos-aarch64"),
        ]
        .into_iter()
        .all(|(platform, target)| {
            let asset = &tool["platforms"][platform];
            let Some(url) = asset["url"].as_str() else {
                return false;
            };
            asset.as_object().is_some_and(|a| a.len() == 2)
                && url
                    .strip_suffix("?chrono_refresh={{ now(timestamp=true) }}")
                    .unwrap_or(url)
                    == format!("{tag}/{bin}-{target}")
                && asset["checksum"]
                    .as_str()
                    .and_then(|s| s.strip_prefix("sha256:"))
                    .is_some_and(|s| report_digest(s.as_bytes()))
        })
    }

    fn registered(profile: &str, bin: &str, prefix: &str) -> bool {
        super::native(
            regular(SCRIPT) == Some(false),
            regular(OVERLAY) == Some(false),
            regular("Meta/tools-release.json") == Some(false),
            fixed(profile, bin, prefix),
        )
    }

    pub(crate) fn planner() -> bool {
        legacy()
            || registered(
                "Meta/publication-planner/mise.toml",
                "trureturing-compiler-publication",
                "compiler-publication-",
            )
    }

    fn upstream(url: &str) -> bool {
        url.strip_suffix(".git").unwrap_or(url)
            == "https://github.com/the-omega-institute/omegamath"
    }

    pub(crate) fn omega_lock(omega: &Value) -> bool {
        omega["type"] == "git"
            && omega["url"].as_str().is_some_and(upstream)
            && (omega["subDir"].is_null() || omega["subDir"] == "")
            && omega["rev"].as_str().is_some_and(|s| !s.is_empty())
    }

    pub(crate) fn declaration(r: &Value) -> bool {
        r.as_object().is_some_and(|obj| {
            obj.keys()
                .all(|k| matches!(k.as_str(), "name" | "git" | "rev" | "scope"))
        }) && r
            .get("git")
            .is_none_or(|g| g.as_str().is_some_and(upstream))
    }

    fn one<'a>(rows: &'a Value, name: &str) -> Option<&'a Value> {
        let mut named = rows.as_array()?.iter().filter(|r| r["name"] == name);
        let row = named.next()?;
        named.next().is_none().then_some(row)
    }

    // The installed verifier checks both locks, the checkout and the product's
    // independence from Mathlib. Bind the source side of that same contract.
    pub(crate) fn isolation() -> Option<String> {
        let verifier = registered(
            "Meta/omegamath-verifier/mise.toml",
            "trureturing-omega-release",
            "",
        );
        if !verifier || regular("lakefile.lean")? || regular("Reg/lakefile.lean")? {
            return None;
        }
        let receipt = json("Meta/omegamath-release.json")?;
        let source = receipt["source"].as_str()?;
        let toolchain = read("lean-toolchain")?;
        let host = config("lakefile.toml")?;
        let reg = config("Reg/lakefile.toml")?;
        let direct = one(&host["require"], "omegamath")?;
        let primary = json("lake-manifest.json")?;
        let inherited = json("Reg/lake-manifest.json")?;
        let mathlib = one(&primary["packages"], "mathlib")?;
        let parent = one(&inherited["packages"], "trureturing")?;
        let matches = |lock: &Value, inherit: bool| {
            let Some(omega) = one(&lock["packages"], "omegamath") else {
                return false;
            };
            omega_lock(omega)
                && omega["inherited"] == inherit
                && super::revision(
                    source.as_bytes(),
                    omega["inputRev"].as_str().unwrap_or_default().as_bytes(),
                    omega["rev"].as_str().unwrap_or_default().as_bytes(),
                )
        };
        super::isolated(
            verifier,
            receipt["repository"] == OMEGA
                && !toolchain.trim().is_empty()
                && receipt["toolchain"] == toolchain.trim(),
            host["name"] == "trureturing"
                && declaration(direct)
                && direct["git"].as_str().is_some_and(upstream)
                && direct["rev"] == source,
            matches(&primary, false)
                && mathlib["inherited"] == false
                && commit_id(mathlib["rev"].as_str()?.as_bytes()),
            matches(&inherited, true)
                && reg["name"] == "reg"
                && parent["type"] == "path"
                && parent["dir"] == ".."
                && one(&reg["require"], "trureturing")?["path"] == ".."
                && !reg["require"]
                    .as_array()?
                    .iter()
                    .any(|r| r["name"] == "omegamath")
                && one(&inherited["packages"], "mathlib")?["rev"] == mathlib["rev"],
        )
        .then(|| source.to_owned())
    }
}
