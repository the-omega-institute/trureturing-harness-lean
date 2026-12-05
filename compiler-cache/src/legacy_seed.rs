//! Identify a complete legacy Actions seed before consulting its publisher and cache inventory.
use crate::{digest, policy};
use serde::Deserialize;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::path::Path;
use std::process::Command;

type Fields<T> = BTreeMap<String, T>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Owner {
    commit: String,
    #[serde(rename = "ref")]
    reference: String,
    run: String,
    attempt: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Index {
    state: String,
    binding: Binding,
    owner: Owner,
    layout: Fields<(String, Vec<Vec<String>>)>,
    entries: Fields<String>,
    fingerprints: Fields<String>,
    sources: Fields<String>,
    required: Fields<Vec<String>>,
}

#[derive(Deserialize)]
struct Binding {
    canonical: String,
    fields: Option<Fields<String>>,
    has_runtime: bool,
}

fn sha(text: &str) -> String {
    format!("{:x}", Sha256::digest(text.as_bytes()))
}

impl Binding {
    fn prefix(&self) -> Result<String, Box<dyn Error>> {
        if !self.has_runtime {
            return Ok(format!(
                "lean-shard-index-v1-{}-snapshot-",
                sha(&self.canonical)
            ));
        }
        let fields = self
            .fields
            .as_ref()
            .ok_or("runtime binding must be an object")?;
        let mut domain = Vec::new();
        for key in ["arch", "mathlib", "os", "runtime", "schema"] {
            domain.push(
                fields
                    .get(key)
                    .ok_or("missing runtime binding field")?
                    .as_str(),
            );
        }
        let legacy: Vec<_> = fields
            .iter()
            .filter(|(key, _)| key.as_str() != "runtime")
            .map(|(_, value)| value.as_str())
            .collect();
        let hash_fields = |values: &[&str]| sha(&format!("{{{}}}", values.join(",")));
        Ok(format!(
            "lean-shard-index-v2-{}-snapshot-{}-",
            hash_fields(&domain),
            hash_fields(&legacy)
        ))
    }
}

fn decimal(value: &str) -> bool {
    value
        .as_bytes()
        .first()
        .is_some_and(|b| matches!(b, b'1'..=b'9'))
        && value.bytes().all(|b| b.is_ascii_digit())
}

fn valid_owner(owner: &Owner) -> bool {
    let reference = owner.reference == "refs/heads/dev"
        || owner
            .reference
            .strip_prefix("refs/heads/integration-")
            .is_some_and(|suffix| {
                !suffix.is_empty()
                    && suffix
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b"._/-".contains(&b))
            });
    owner.commit.len() == 40
        && owner
            .commit
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        && reference
        && decimal(&owner.run)
        && decimal(&owner.attempt)
}

fn valid_path(path: &str) -> bool {
    path.split('/')
        .all(|part| !part.is_empty() && part != "." && part != "..")
}

impl Index {
    fn module_inventory(&self) -> Option<BTreeSet<&str>> {
        let mut modules = BTreeSet::new();
        for (name, (canonical, group)) in &self.layout {
            if !policy::seed_group(name == &sha(canonical), group.len()) {
                return None;
            }
            for shard in group {
                if !policy::seed_shard(shard.len())
                    || !shard
                        .iter()
                        .all(|name| !name.is_empty() && modules.insert(name.as_str()))
                {
                    return None;
                }
            }
        }
        Some(modules)
    }

    fn snapshot_key(&self) -> Result<String, Box<dyn Error>> {
        let modules = self
            .module_inventory()
            .ok_or("invalid Actions shard layout or module")?;
        let entries = self.entries.iter().all(|(key, value)| {
            (self.layout.contains_key(key) || matches!(key.as_str(), "extras" | "report"))
                && digest(value)
        });
        let fingerprints = self.entries.keys().eq(self.fingerprints.keys())
            && self.fingerprints.values().all(|value| digest(value));
        let sources = modules
            .into_iter()
            .eq(self.sources.keys().map(String::as_str))
            && self.sources.values().all(|value| digest(value));
        let coverage = self
            .required
            .keys()
            .any(|key| self.layout.contains_key(key))
            && self.required.iter().all(|(key, paths)| {
                let mut seen = BTreeSet::new();
                self.entries.contains_key(key)
                    && !paths.is_empty()
                    && paths.iter().all(|p| valid_path(p) && seen.insert(p))
            });
        if !policy::complete_seed(
            self.state == "complete",
            valid_owner(&self.owner),
            entries,
            fingerprints,
            sources,
            coverage,
        ) {
            return Err("invalid complete Actions shard index".into());
        }
        let prefix = self.binding.prefix()?;
        Ok(format!("{prefix}{}-{}", self.owner.run, self.owner.attempt))
    }
}

pub(super) fn validate(path: &Path) -> Result<String, Box<dyn Error>> {
    // The legacy wire format specifies Python JSON encoding (including Unicode and numeric values).
    let decoded = Command::new("python3")
        .args(["-I", "-B", "-c", include_str!("legacy_seed_wire.py")])
        .arg(path)
        .output()?;
    if !decoded.status.success() {
        return Err(String::from_utf8_lossy(&decoded.stderr).into_owned().into());
    }
    let index: Index = serde_json::from_slice(&decoded.stdout)?;
    index.snapshot_key()
}
