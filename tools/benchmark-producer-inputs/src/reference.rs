#![cfg(not(verus_keep_ghost))]

use crate::command::{apply_selection, git, git_with_index, pattern, tree, Result, MANIFEST};
use crate::comparison::{blob, hash, regular, write_json};
use serde::Serialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::path::Path;
use std::process::Command;

const PAIR: &str = "reference-input-pair.json";
const LOCK: &str = "Meta/tools-release.json";
const REPORT: &str = "reference/scoped-lean-report.json";
const PARTS: [&str; 5] = [
    "",
    ".sha256",
    ".materials.zip",
    ".input.attestation",
    ".provenance.json",
];

fn read(path: &Path) -> Result<Value> {
    Ok(serde_json::from_slice(&regular(path)?)?)
}

fn additions(previous: &Value, current: &Value) -> Result<BTreeSet<String>> {
    let old = previous["include"]
        .as_array()
        .ok_or("missing historical report input registration")?;
    let new = current["include"]
        .as_array()
        .ok_or("missing candidate report input registration")?;
    if previous["exclude"] != current["exclude"] || !old.iter().all(|row| new.contains(row)) {
        return Err("candidate removed a historical report input".into());
    }
    let mut added = BTreeSet::new();
    for row in new.iter().filter(|row| !old.contains(row)) {
        let name = pattern(
            row["pattern"]
                .as_str()
                .ok_or("missing report profile path")?,
        )?;
        if row["optional"] != false
            || !name.starts_with(".config/mise/conf.d/")
            || !name.ends_with(".toml")
            || name.contains('*')
            || !added.insert(name.to_owned())
        {
            return Err(format!("unsupported additional report input registration {name}").into());
        }
    }
    Ok(added)
}

const SELECTOR: &str = "tools/scripts/report/lean-report-selection.py";

// The deployed historical reader owns both the registered path set and the
// canonical registration projection used by its report publisher.
const SOURCE_EVIDENCE: &str = r#"
import hashlib, json, runpy, sys
from pathlib import Path
root = Path(sys.argv[1])
reader = runpy.run_path(str(root / sys.argv[2]))
selection = reader['Selection'](root)
selection.validate('lean-report')
paths = selection.producer_paths('lean-report')
manifest = reader['MANIFEST']
if manifest not in paths:
    raise ValueError('missing registered producer manifest')
files = {}
for path in paths:
    if path != manifest:
        files[path] = hashlib.sha256(selection.safe_file(path).read_bytes()).hexdigest()
paired = selection.projection('lean-report')
selection.data = json.loads(sys.argv[3])
historical = selection.projection('lean-report')
print(json.dumps(dict(files=files, historical=historical, paired=paired)))
"#;

fn sources(repository: &str, prior: &[u8]) -> Result<Value> {
    let output = Command::new("python3")
        .args([
            "-I",
            "-B",
            "-c",
            SOURCE_EVIDENCE,
            repository,
            SELECTOR,
            std::str::from_utf8(prior)?,
        ])
        .output()?;
    if !output.status.success() {
        return Err(format!(
            "historical producer selection failed: {}",
            String::from_utf8_lossy(&output.stderr)
        )
        .into());
    }
    Ok(serde_json::from_slice(&output.stdout)?)
}

fn digest_text(value: &Value) -> Result<&str> {
    let s = value.as_str().ok_or("missing SHA-256 digest")?;
    if s.len() != 64
        || !s
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return Err("invalid SHA-256 digest".into());
    }
    Ok(s)
}

fn issuer_digests(pair: &Value) -> Result<(String, String)> {
    let evidence = &pair["issuer_sources"];
    let files = evidence["files"]
        .as_object()
        .ok_or("missing historical producer sources")?;
    let registered = pair["profiles"]
        .as_object()
        .ok_or("missing bound comparison profiles")?;
    if !files.contains_key(SELECTOR)
        || files.get(LOCK) != Some(&pair["historical_lock"]["sha256"])
        || files.contains_key(MANIFEST)
        || registered.keys().any(|p| files.contains_key(p))
    {
        return Err("historical producer inventory differs from its registration or lock".into());
    }
    let mut entries = BTreeMap::new();
    for (path, digest) in files {
        entries.insert(pattern(path)?, digest_text(digest)?);
    }
    let project = |side: &str| -> Result<(Value, String)> {
        let projection = evidence[side]
            .as_str()
            .ok_or("missing historical registration projection")?;
        let projected = hash(projection.as_bytes());
        let mut parts = entries.clone();
        parts.insert(MANIFEST, &projected);
        let mut fingerprint = Sha256::new();
        for (path, digest) in parts {
            fingerprint.update(path.as_bytes());
            fingerprint.update([0]);
            fingerprint.update(digest.as_bytes());
            fingerprint.update(b"\n");
        }
        Ok((
            serde_json::from_str(projection)?,
            format!("{:x}", fingerprint.finalize()),
        ))
    };
    let (mut prior, historical_digest) = project("historical")?;
    let (paired, paired_digest) = project("paired")?;
    let added = additions(&prior["config_inputs"], &paired["config_inputs"])?;
    prior["config_inputs"] = paired["config_inputs"].clone();
    if prior != paired || added != registered.keys().cloned().collect() {
        return Err("historical registration projection differs outside bound profiles".into());
    }
    Ok((historical_digest, paired_digest))
}

pub(super) fn pair(
    candidate: &str,
    revision: &str,
    historical: &str,
    head: &str,
    area: &str,
) -> Result<()> {
    let current = tree(candidate, revision)?;
    let old = tree(historical, head)?;
    let dir = Path::new(area);
    let comparison = read(&dir.join("comparison.json"))?;
    if comparison["candidate_sha"] != revision || comparison["historical_head"] != head {
        return Err("comparison identifies different checkouts".into());
    }
    let get = |repo: &str,
               sha: &str,
               entries: &std::collections::BTreeMap<String, String>,
               name: &str| {
        blob(
            repo,
            sha,
            name,
            entries.get(name).ok_or("missing selected blob")?,
        )
    };
    let prior = get(historical, head, &old, MANIFEST)?;
    let latest = get(candidate, revision, &current, MANIFEST)?;
    let mut legacy: Value = serde_json::from_slice(&prior)?;
    let issued: Value = serde_json::from_slice(&latest)?;
    let mut paths = additions(&legacy["config_inputs"], &issued["config_inputs"])?;
    let mut profiles = serde_json::Map::new();
    for name in &paths {
        let data = get(candidate, revision, &current, name)?;
        let digest = hash(&data);
        if old.contains_key(name) || comparison["candidate_files_sha256"][name] != digest {
            return Err(format!("unbound added report profile {name}").into());
        }
        profiles.insert(
            name.clone(),
            json!({"sha256":digest,"blob":current[name],"profile":std::str::from_utf8(&data)?}),
        );
    }
    let historical_lock = get(historical, head, &old, LOCK)?;
    if regular(&Path::new(historical).join(LOCK))? != historical_lock {
        return Err("historical tools lock differs from its issued Git blob".into());
    }
    let candidate_lock = if current.contains_key(LOCK) {
        Some(get(candidate, revision, &current, LOCK)?)
    } else {
        None
    };
    let frame = |bytes: &[u8]| -> Result<Value> {
        Ok(json!({"sha256":hash(bytes),"value":serde_json::from_slice::<Value>(bytes)?}))
    };
    let mut selected = current.clone();
    let effective = if paths.is_empty() {
        prior.clone()
    } else {
        legacy["config_inputs"] = issued["config_inputs"].clone();
        let mut data = serde_json::to_vec(&legacy)?;
        data.push(b'\n');
        data
    };
    let id = String::from_utf8(git(
        candidate,
        &["hash-object", "-w", "--stdin"],
        Some(&effective),
    )?)?;
    selected.insert(MANIFEST.into(), format!("100644 blob {}", id.trim()));
    paths.insert(MANIFEST.into());
    let temporary = tempfile::tempdir()?;
    let index = temporary.path().join("selected");
    let mut entries = Vec::new();
    for name in &paths {
        let identity = selected[name].replace(" blob ", " ");
        entries.extend(format!("{identity}\t{name}\0").bytes());
    }
    git_with_index(
        candidate,
        &["update-index", "-z", "--index-info"],
        Some(&entries),
        Some(&index),
    )?;
    let target = String::from_utf8(git_with_index(
        candidate,
        &["write-tree"],
        None,
        Some(&index),
    )?)?;
    apply_selection(
        candidate,
        target.trim(),
        historical,
        head,
        &selected,
        &old,
        paths,
    )?;
    let receipt = json!({"candidate":revision,"historical":head,"candidate_registration":hash(&latest),
        "historical_registration":hash(&prior),"paired_registration":hash(&effective),"profiles":profiles,
        "candidate_lock":candidate_lock.as_deref().map(frame).transpose()?,"historical_lock":frame(&historical_lock)?,
        "issuer_sources":sources(historical,&prior)?});
    issuer_digests(&receipt)?;
    write_json(&dir.join(PAIR), &receipt)
}

// Match the historical producer's sorted UTF-8 JSON and default separators.
struct InputFormat;
impl serde_json::ser::Formatter for InputFormat {
    fn begin_array_value<W: ?Sized + Write>(&mut self, w: &mut W, first: bool) -> io::Result<()> {
        if first {
            Ok(())
        } else {
            w.write_all(b", ")
        }
    }
    fn begin_object_key<W: ?Sized + Write>(&mut self, w: &mut W, first: bool) -> io::Result<()> {
        self.begin_array_value(w, first)
    }
    fn begin_object_value<W: ?Sized + Write>(&mut self, w: &mut W) -> io::Result<()> {
        w.write_all(b": ")
    }
}
fn input_digest(value: &Value) -> Result<String> {
    let mut bytes = Vec::new();
    value.serialize(&mut serde_json::Serializer::with_formatter(
        &mut bytes,
        InputFormat,
    ))?;
    Ok(hash(&bytes))
}

fn report(area: &Path) -> Result<(Value, Value)> {
    let manifest = read(&area.join("reference.json"))?;
    let outputs = manifest["outputs"]
        .as_object()
        .ok_or("missing report outputs")?;
    if outputs.len() != PARTS.len() {
        return Err("incomplete report outputs".into());
    }
    for suffix in PARTS {
        if outputs.get(suffix)
            != Some(&json!(hash(&regular(
                &area.join(format!("{REPORT}{suffix}"))
            )?)))
        {
            return Err(format!("report output digest mismatch {suffix}").into());
        }
    }
    let provenance = read(&area.join(format!("{REPORT}.provenance.json")))?;
    let names = manifest["names"]
        .as_array()
        .ok_or("missing report module names")?;
    let origins = provenance["module_origins"]
        .as_object()
        .ok_or("missing report module origins")?;
    let origin = &manifest["production_origin"];
    let inspector = digest_text(&origin["inspector_executable_sha256"])?;
    let sources = digest_text(&origin["producer_sources_sha256"])?;
    if names.is_empty()
        || names.len() != origins.len()
        || provenance["report_sha256"] != manifest["outputs"][""]
    {
        return Err(
            "report provenance differs from the measured module inventory or report".into(),
        );
    }
    let mut seen = BTreeSet::new();
    for module in names {
        let name = module.as_str().ok_or("invalid report module name")?;
        let actual = origins.get(name).ok_or("missing module origin")?;
        if !seen.insert(name)
            || actual["module"] != name
            || actual["inspector_executable_sha256"] != inspector
            || actual["producer_sources_sha256"] != sources
        {
            return Err(format!("report module issuer differs for {name}").into());
        }
    }
    let inputs = provenance
        .get("inputs")
        .ok_or("missing report inputs")?
        .clone();
    if manifest["source_inputs_sha256"] != input_digest(&inputs)? {
        return Err("report input digest differs from its actual provenance".into());
    }
    Ok((manifest, inputs))
}

pub(super) fn verify(candidate: &str, historical: &str, paired: &str) -> Result<()> {
    let candidate = Path::new(candidate);
    let historical = Path::new(historical);
    let paired = Path::new(paired);
    if candidate.canonicalize()? == historical.canonicalize()?
        || paired.canonicalize()? == candidate.canonicalize()?
        || paired.canonicalize()? == historical.canonicalize()?
    {
        return Err("the three report directories must be distinct".into());
    }
    let pair = read(&candidate.join(PAIR))?;
    let (current, inputs) = report(candidate)?;
    let (prior, mut original) = report(historical)?;
    let (controlled, matched) = report(paired)?;
    let added = pair["profiles"]
        .as_object()
        .ok_or("missing bound comparison profiles")?;
    let files = original["files"]
        .as_object_mut()
        .ok_or("missing untouched source files")?;
    for (name, profile) in added {
        if files
            .insert(name.clone(), profile["sha256"].clone())
            .is_some()
        {
            return Err(format!("untouched report already contained {name}").into());
        }
    }
    if inputs != matched
        || original != matched
        || current["source_inputs_sha256"] != controlled["source_inputs_sha256"]
    {
        return Err("same-input comparison or untouched input reconstruction differs".into());
    }
    for key in ["names", "omitted", "semantic_origins_sha256"] {
        if current[key] != prior[key] || current[key] != controlled[key] {
            return Err(format!("reference comparison differs for {key}").into());
        }
    }
    for suffix in ["", ".sha256", ".materials.zip"] {
        if current["outputs"][suffix] != prior["outputs"][suffix]
            || current["outputs"][suffix] != controlled["outputs"][suffix]
        {
            return Err(format!("report bytes differ for {suffix}").into());
        }
    }
    if current["outputs"][".input.attestation"] != controlled["outputs"][".input.attestation"] {
        return Err("paired input attestations differ".into());
    }
    let mut expected = prior["production_origin"].clone();
    // Older receipts attest only to an identical issuer on both sides.
    if pair.get("issuer_sources").is_some() {
        let (historical_sources, paired_sources) = issuer_digests(&pair)?;
        if expected["producer_sources_sha256"] != historical_sources {
            return Err(
                "untouched historical issuer differs from registered producer sources".into(),
            );
        }
        expected["producer_sources_sha256"] = json!(paired_sources);
    }
    if expected != controlled["production_origin"] {
        return Err(
            "paired historical issuer differs from registered producer sources or executable"
                .into(),
        );
    }
    write_json(
        &paired.join("reference-input-verdict.json"),
        &json!({"pair":pair,"candidate":current,"historical":prior,"paired":controlled}),
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn additional_profile_requires_a_literal_required_registration() {
        let shared = json!({"pattern":"Reg/lakefile.toml","optional":false});
        let prior = json!({"include":[shared],"exclude":[]});
        let path = ".config/mise/conf.d/inspector.toml";
        let mut next = json!({"include":[{"pattern":path,"optional":false},shared],"exclude":[]});
        assert_eq!(
            additions(&prior, &next).unwrap(),
            BTreeSet::from([path.to_owned()])
        );
        next["include"][0]["optional"] = json!(true);
        assert!(additions(&prior, &next).is_err());
        next["include"] = json!([]);
        assert!(additions(&prior, &next).is_err());
    }
    #[test]
    fn issuer_fingerprints_bind_shared_sources_and_both_registrations() {
        let path = ".config/mise/conf.d/inspector.toml";
        let old = json!({"config_inputs":{"include":[],"exclude":[]},"schema_version":1});
        let mut paired = old.clone();
        paired["config_inputs"]["include"] = json!([{"pattern":path,"optional":false}]);
        let lock = hash(b"released tools");
        let mut receipt = json!({
            "profiles":{(path):{"sha256":hash(b"profile")}},
            "historical_lock":{"sha256":lock},
            "issuer_sources":{
                "files":{(SELECTOR):hash(b"selection"),(LOCK):lock},
                "historical":old.to_string(), "paired":paired.to_string()
            }
        });
        let original = issuer_digests(&receipt).unwrap();
        assert_ne!(original.0, original.1);
        receipt["issuer_sources"]["files"][SELECTOR] = json!(hash(b"changed selection"));
        let changed = issuer_digests(&receipt).unwrap();
        assert_ne!(original.0, changed.0);
        assert_ne!(original.1, changed.1);
        paired["schema_version"] = json!(2);
        receipt["issuer_sources"]["paired"] = json!(paired.to_string());
        assert!(issuer_digests(&receipt).is_err());
    }

    #[test]
    fn source_identifier_uses_the_original_sorted_unicode_json() {
        let value = json!({"β":["漢",1],"a":true});
        assert_eq!(
            input_digest(&value).unwrap(),
            hash(r#"{"a": true, "β": ["漢", 1]}"#.as_bytes())
        );
    }
}
