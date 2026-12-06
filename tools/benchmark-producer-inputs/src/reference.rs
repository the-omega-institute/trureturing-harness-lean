#![cfg(not(verus_keep_ghost))]

use crate::command::{apply_selection, git, git_with_index, pattern, tree, Result, MANIFEST};
use crate::comparison::{blob, hash, regular, write_json};
use serde::Serialize;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::io::{self, Write};
use std::path::Path;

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
        "candidate_lock":candidate_lock.as_deref().map(frame).transpose()?,"historical_lock":frame(&historical_lock)?});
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
    if prior["production_origin"] != controlled["production_origin"]
        || current["outputs"][""] != prior["outputs"][""]
        || prior["outputs"][""] != controlled["outputs"][""]
    {
        return Err("historical issuer or emitted report changed in paired measurement".into());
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
    fn source_identifier_uses_the_original_sorted_unicode_json() {
        let value = json!({"β":["漢",1],"a":true});
        assert_eq!(
            input_digest(&value).unwrap(),
            hash(r#"{"a": true, "β": ["漢", 1]}"#.as_bytes())
        );
    }
}
