#![cfg(not(verus_keep_ghost))]

use crate::command::{git, matches, pattern, project, tree, Result};
use serde::Deserialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::PermissionsExt;
use std::path::Path;
use std::process::Command;

const MANIFEST: &str = "lean-report-inputs.json";
const BINDING: &str = "Meta/ReportProducers/inspector-report-inputs.json";
const SCRIBE_BINDING: &str = "Meta/ReportProducers/scribe-published-inputs.json";
const PROFILE: &str = "Meta/benchmark-producer-inputs/mise.toml";
const LOCK: &str = "Meta/tools-release.json";
const INSPECTOR: &str = "tools/lean-inspector/";

#[derive(Deserialize)]
struct Pin {
    source_sha: String,
    sha256: String,
}

fn blob(repo: &str, revision: &str, path: &str) -> Result<Vec<u8>> {
    git(repo, &["show", &format!("{revision}:{path}")], None)
}

fn includes(manifest: &Value) -> Result<&Vec<Value>> {
    manifest
        .pointer("/producer_scopes/lean-report/include")
        .and_then(Value::as_array)
        .ok_or_else(|| "missing Lean report scope".into())
}

fn inspector(rule: &Value) -> bool {
    rule["pattern"]
        .as_str()
        .is_some_and(|name| name.starts_with(INSPECTOR))
}

fn materialize(
    source: &str,
    entries: &BTreeMap<String, String>,
    manifest: &Value,
    root: &Path,
) -> Result<String> {
    let exclusions = manifest
        .pointer("/producer_scopes/lean-report/exclude")
        .and_then(Value::as_array)
        .ok_or("missing report exclusions")?
        .iter()
        .map(|value| pattern(value.as_str().ok_or("invalid exclusion")?))
        .collect::<Result<Vec<_>>>()?;
    let mut paths = BTreeSet::new();
    for rule in includes(manifest)?.iter().filter(|rule| inspector(rule)) {
        let name = pattern(rule["pattern"].as_str().ok_or("invalid Inspector path")?)?;
        if name.contains(['*', '[', ']']) || !paths.insert(name) {
            return Err(format!("expected a unique literal Inspector input: {name}").into());
        }
        if rule["optional"] != false
            || exclusions
                .iter()
                .any(|exclude| matches(exclude.as_bytes(), name.as_bytes()))
        {
            return Err(format!("expected a required Inspector input: {name}").into());
        }
    }
    if paths.is_empty() {
        return Err("no historical Inspector inputs".into());
    }
    let mut digest = Sha256::new();
    for path in paths {
        let entry = entries
            .get(path)
            .ok_or_else(|| format!("missing historical input {path}"))?;
        let fields: Vec<_> = entry.split_ascii_whitespace().collect();
        let [mode, "blob", oid] = fields[..] else {
            return Err(format!("invalid historical input {path}").into());
        };
        let flags = crate::policy::inspector_permissions(u32::from_str_radix(mode, 8)?);
        if flags == 0 {
            return Err(format!("unsupported mode {mode} for {path}").into());
        }
        let bytes = git(source, &["cat-file", "blob", oid], None)?;
        let dest = root.join(path);
        fs::create_dir_all(dest.parent().ok_or("invalid Inspector destination")?)?;
        fs::write(&dest, &bytes)?;
        fs::set_permissions(&dest, fs::Permissions::from_mode(flags))?;
        digest.update(format!("{path}\0{mode}\0{:x}\n", Sha256::digest(bytes)));
    }
    Ok(format!("{:x}", digest.finalize()))
}

fn bind_published_scribe(profile: &str, declaration: &[u8]) -> Result<Vec<u8>> {
    let profile = profile.parse::<toml_edit::DocumentMut>()?;
    let digest = profile
        .get("vars")
        .and_then(|vars| vars.get("scribe_compiled_project_sources_sha256"))
        .and_then(toml_edit::Item::as_str)
        .ok_or("missing reviewed Scribe source digest")?;
    if digest.len() != 64
        || !digest
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err("invalid reviewed Scribe source digest".into());
    }
    let mut binding: Value = serde_json::from_slice(declaration)?;
    if binding["schema"] != "scribe-published-inputs-v1"
        || !binding["compiled_project_sources_sha256"].is_string()
    {
        return Err("unsupported published Scribe source binding".into());
    }
    binding["compiled_project_sources_sha256"] = digest.into();
    Ok(serde_json::to_vec(&binding)?)
}

pub(super) fn run(
    scope: &str,
    changed: &str,
    scribe: &str,
    output: &str,
    controller: &str,
    host: &str,
    reviewed: &str,
    revision: &str,
    source: &str,
) -> Result<()> {
    let historical = crate::plan::historical_head(scope.parse()?)?;
    if git(".", &["rev-parse", "HEAD"], None)? != format!("{historical}\n").as_bytes() {
        return Err("incorrect historical benchmark checkout".into());
    }
    tree(reviewed, revision)?;
    let pin: Pin = serde_json::from_slice(&blob(reviewed, revision, LOCK)?)?;
    if pin.sha256.len() != 64
        || !pin
            .sha256
            .bytes()
            .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    {
        return Err("invalid archive digest in the selected Git lock".into());
    }
    let entries = tree(source, &pin.source_sha)?;
    if Path::new("tools").try_exists()? {
        let marker = fs::read_to_string("tools/.release-sha256")?;
        if !crate::policy::matching_archive(pin.sha256.as_bytes(), marker.trim().as_bytes()) {
            return Err("installed tools differ from the reviewed Git lock".into());
        }
    }
    let mut native: Value = serde_json::from_slice(&blob(reviewed, revision, MANIFEST)?)?;
    let deployed: Value = serde_json::from_slice(&blob(controller, host, MANIFEST)?)?;
    for key in ["schema_version", "report_modules", "inspector_sources"] {
        if native.get(key).is_none() || native[key] != deployed[key] {
            return Err(format!("incompatible reviewed {key}").into());
        }
    }
    let output = std::path::absolute(output)?;
    let area = tempfile::tempdir_in(output.parent().ok_or("missing output parent")?)?;
    let inputs = area.path().join("inputs");
    let digest = materialize(source, &entries, &native, &inputs)?;
    let mut rules = includes(&deployed)?.clone();
    rules.retain(|rule| !inspector(rule));
    rules.extend(
        includes(&native)?
            .iter()
            .filter(|rule| inspector(rule))
            .cloned(),
    );
    native["producer_scopes"] = deployed["producer_scopes"].clone();
    native["producer_scopes"]["lean-report"]["include"] = Value::Array(rules);

    // Only this private clone receives the projected declarations. Later consumer
    // and historical benchmark steps continue from the original checkout.
    let checkout = area.path().join("historical");
    let private = checkout.to_str().ok_or("invalid checkout path")?;
    git(
        ".",
        &[
            "clone",
            "--quiet",
            "--shared",
            "--no-checkout",
            "--",
            ".",
            private,
        ],
        None,
    )?;
    git(
        private,
        &["checkout", "--quiet", "--detach", historical],
        None,
    )?;
    project(controller, host, private, historical)?;
    git(private, &["rm", "--quiet", "--", LOCK], None)?;
    fs::write(
        checkout.join("Meta/FILEMAP.toml"),
        blob(reviewed, revision, "Meta/FILEMAP.toml")?,
    )?;
    let mut binding: Value = serde_json::from_slice(&fs::read(checkout.join(BINDING))?)?;
    if binding["schema"] != "inspector-report-inputs-v1" {
        return Err("unsupported installed Inspector binding".into());
    }
    binding["schema"] = "inspector-report-inputs-v2".into();
    binding["files_sha256"] = digest.into();
    fs::write(checkout.join(BINDING), serde_json::to_vec(&binding)?)?;
    fs::write(checkout.join(MANIFEST), serde_json::to_vec(&native)?)?;
    let source_binding = checkout.join(SCRIBE_BINDING);
    let profile = String::from_utf8(blob(controller, host, PROFILE)?)?;
    fs::write(
        &source_binding,
        bind_published_scribe(&profile, &fs::read(&source_binding)?)?,
    )?;
    git(
        private,
        &["add", "--", BINDING, MANIFEST, SCRIBE_BINDING],
        None,
    )?;
    let status = Command::new(std::env::current_exe()?)
        .arg("plan")
        .arg(scope)
        .arg(fs::canonicalize(changed)?)
        .arg(fs::canonicalize(scribe)?)
        .arg(output)
        .current_dir(checkout)
        .env("TRURETURING_SCRIBE_INSPECTOR_INPUTS", inputs)
        .status()?;
    if !status.success() {
        return Err(format!("reviewed plan failed with {status}").into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn uses_the_reviewed_scribe_digest_and_preserves_its_resource_registration() {
        let binding = json!({"schema":"scribe-published-inputs-v1","sources":[{"path":"parser.js","sha256":"old-resource"}],
            "compiled_project_sources_sha256":"old-compiler"});
        let digest = "ac".repeat(32);
        let profile = format!("[vars]\nscribe_compiled_project_sources_sha256 = '{digest}'\n");
        let raw = serde_json::to_vec(&binding).unwrap();
        let actual: Value =
            serde_json::from_slice(&bind_published_scribe(&profile, &raw).unwrap()).unwrap();
        assert_eq!(actual["sources"], binding["sources"]);
        assert_eq!(actual["compiled_project_sources_sha256"], digest);
        assert!(bind_published_scribe("", &raw).is_err());
        assert!(bind_published_scribe(&profile.replace(&digest, "invalid"), &raw).is_err());
    }

    #[test]
    fn uses_committed_inspector_bytes_and_mode() {
        const FILE: &str = "tools/lean-inspector/report.py";
        let temp = tempfile::tempdir().unwrap();
        let repo = temp.path().to_str().unwrap();
        git(repo, &["init", "-q"], None).unwrap();
        let bytes = b"print(123)\n";
        let oid =
            String::from_utf8(git(repo, &["hash-object", "-w", "--stdin"], Some(bytes)).unwrap())
                .unwrap();
        let entry = format!("100755 blob {}", oid.trim());
        let tree = BTreeMap::from([(FILE.to_owned(), entry.clone())]);
        let rules = json!({"producer_scopes":{"lean-report":{"include":[{"pattern":FILE,"optional":false}],"exclude":[]}}});
        let output = temp.path().join("inputs");
        let digest = materialize(repo, &tree, &rules, &output).unwrap();
        let row = format!("{FILE}\0100755\0{:x}\n", Sha256::digest(bytes));
        assert_eq!(digest, format!("{:x}", Sha256::digest(row)));
        assert_eq!(fs::read(output.join(FILE)).unwrap(), bytes);
        assert_eq!(
            fs::metadata(output.join(FILE))
                .unwrap()
                .permissions()
                .mode()
                & 0o777,
            0o755
        );

        let invalid = BTreeMap::from([(FILE.to_owned(), entry.replacen("100755", "120000", 1))]);
        assert!(materialize(repo, &invalid, &rules, &output).is_err());
        assert!(materialize(repo, &BTreeMap::new(), &rules, &output).is_err());
        assert_eq!(materialize(repo, &tree, &rules, &output).unwrap(), digest);
    }

    #[test]
    fn only_unique_required_literal_inspector_members_are_selected() {
        let temp = tempfile::tempdir().unwrap();
        let path = "tools/lean-inspector/report.py";
        let required = json!({"pattern":path,"optional":false});
        for (include, exclude, message) in [
            (
                json!([required.clone(), required.clone()]),
                json!([]),
                "unique literal",
            ),
            (
                json!([{"pattern":path,"optional":true}]),
                json!([]),
                "required Inspector",
            ),
            (json!([required]), json!([path]), "required Inspector"),
            (
                json!([{"pattern":"tools/lean-inspector/*.py","optional":false}]),
                json!([]),
                "unique literal",
            ),
            (json!([]), json!([]), "no historical Inspector"),
        ] {
            let manifest =
                json!({"producer_scopes":{"lean-report":{"include":include,"exclude":exclude}}});
            let error = materialize(".", &BTreeMap::new(), &manifest, temp.path()).unwrap_err();
            assert!(error.to_string().contains(message), "{error}");
        }
    }
}
