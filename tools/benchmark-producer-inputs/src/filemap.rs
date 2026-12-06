#![cfg(not(verus_keep_ghost))]

use crate::command::{git, matches, pattern, tree, Result, CONTENT};
use std::collections::{BTreeMap, BTreeSet};
use toml_edit::{Array, DocumentMut, Item, Value};

pub(super) const ROOT: &str = "Meta/FILEMAP.toml";

fn document(repo: &str, commit: &str, path: &str) -> Result<DocumentMut> {
    let raw = git(repo, &["show", &format!("{commit}:{path}")], None)?;
    let text = std::str::from_utf8(&raw)?;
    Ok(text.parse()?)
}

fn rows(doc: &DocumentMut) -> Result<Array> {
    let Some(files) = doc.get("files") else {
        return Ok(Array::new());
    };
    let value = files
        .clone()
        .into_value()
        .map_err(|_| "invalid FILEMAP files")?;
    value
        .as_array()
        .cloned()
        .ok_or_else(|| "invalid FILEMAP files".into())
}

fn rule(row: &Value) -> Result<&str> {
    let table = row.as_inline_table().ok_or("invalid FILEMAP row")?;
    pattern(
        table
            .get("pattern")
            .and_then(Value::as_str)
            .ok_or("missing FILEMAP pattern")?,
    )
}

struct Registration {
    row: Value,
    excluded: Vec<String>,
}

impl Registration {
    fn matches(&self, path: &str) -> Result<bool> {
        Ok(matches(rule(&self.row)?.as_bytes(), path.as_bytes())
            && !self
                .excluded
                .iter()
                .any(|p| matches(p.as_bytes(), path.as_bytes())))
    }
}

// The workflow overlays the candidate root document. Its included files come from
// the historical worktree, exactly as they do for the CLI that admits the report.
fn registered(root: &DocumentMut, repo: &str, commit: &str) -> Result<Vec<Registration>> {
    let mut docs = vec![rows(root)?];
    if let Some(include) = root.get("include") {
        for name in include.as_array().ok_or("invalid FILEMAP includes")? {
            let name = name.as_str().ok_or("invalid FILEMAP fragment")?;
            let scope = name
                .strip_prefix("FILEMAP.")
                .and_then(|s| s.strip_suffix(".toml"))
                .ok_or("invalid FILEMAP fragment name")?;
            if scope.split('.').any(|part| {
                part.is_empty()
                    || !part
                        .bytes()
                        .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
            }) {
                return Err(format!("invalid FILEMAP fragment {name}").into());
            }
            docs.push(rows(&document(repo, commit, &format!("Meta/{name}"))?)?);
        }
    }
    let mut result = Vec::new();
    for doc in docs {
        for row in doc {
            rule(&row)?;
            let mut excluded = Vec::new();
            if let Some(values) = row.as_inline_table().unwrap().get("exclude") {
                for value in values.as_array().ok_or("invalid FILEMAP exclusions")? {
                    excluded.push(
                        pattern(value.as_str().ok_or("invalid FILEMAP exclusion")?)?.to_string(),
                    );
                }
            }
            result.push(Registration { row, excluded });
        }
    }
    Ok(result)
}

fn owner<'a>(rows: &'a [Registration], path: &str) -> Result<Option<&'a Value>> {
    let mut found = None;
    for row in rows {
        if row.matches(path)? && found.replace(&row.row).is_some() {
            return Err(format!("multiple FILEMAP registrations for {path}").into());
        }
    }
    Ok(found)
}

fn historical_row(row: &Value, path: &str) -> Result<Value> {
    let mut selected = row.clone();
    if rule(row)? != path {
        // Give only this retained Git entry its historical ownership. Carrying
        // forward a wildcard could assign other paths to the retired owner.
        if path.contains(['*', '?']) || pattern(path).is_err() {
            return Err(
                format!("historical path cannot be a literal FILEMAP pattern: {path}").into(),
            );
        }
        let table = selected
            .as_inline_table_mut()
            .ok_or("invalid historical row")?;
        table.insert("pattern", Value::from(path));
    }
    Ok(selected)
}

pub(super) fn paired(
    candidate: &str,
    revision: &str,
    historical: &str,
    base: &str,
) -> Result<String> {
    let current = tree(candidate, revision)?;
    let old = tree(historical, base)?;
    let mut root = document(candidate, revision, ROOT)?;
    let previous = document(historical, base, ROOT)?;
    let effective = registered(&root, historical, base)?;
    let original = registered(&previous, historical, base)?;
    let mut additions = BTreeMap::new();
    for name in old.keys().filter(|name| !current.contains_key(*name)) {
        if name == "Meta/tools-release.json" {
            continue;
        }
        let content = CONTENT.iter().any(|prefix| name.starts_with(prefix));
        let covered = !content && owner(&effective, name)?.is_some();
        if !crate::policy::needs_retired_registration(content, covered) {
            continue;
        }
        let original_row = owner(&original, name)?
            .ok_or_else(|| format!("missing historical FILEMAP registration for {name}"))?;
        if effective
            .iter()
            .any(|entry| rule(&entry.row).ok() == Some(name))
        {
            return Err(format!("candidate FILEMAP explicitly excludes {name}").into());
        }
        let row = historical_row(original_row, name)?;
        additions.insert(name.as_str(), row);
    }
    insert_rows(&mut root, additions)?;
    Ok(root.to_string())
}

fn insert_rows(root: &mut DocumentMut, additions: BTreeMap<&str, Value>) -> Result<()> {
    if !additions.is_empty() {
        let mut files = rows(root)?;
        for (name, row) in additions {
            let mut location = files.len();
            for (index, existing) in files.iter().enumerate() {
                if rule(existing)? > name {
                    location = index;
                    break;
                }
            }
            files.insert_formatted(location, row);
        }
        root["files"] = Item::Value(Value::Array(files));
    }
    Ok(())
}

/// Keep the historical owners and give each newly projected input its selected owner.
pub(super) fn reference_profiles(
    candidate: &str,
    revision: &str,
    historical: &str,
    head: &str,
    paths: &BTreeSet<String>,
) -> Result<String> {
    let mut root = document(historical, head, ROOT)?;
    let original = registered(&root, historical, head)?;
    let current = registered(&document(candidate, revision, ROOT)?, candidate, revision)?;
    let mut additions = BTreeMap::new();
    for path in paths {
        let selected = owner(&current, path)?
            .ok_or_else(|| format!("missing candidate FILEMAP registration for {path}"))?;
        if crate::policy::add_profile_owner(owner(&original, path)?.is_some()) {
            if original
                .iter()
                .any(|entry| rule(&entry.row).ok() == Some(path.as_str()))
            {
                return Err(format!("historical FILEMAP explicitly excludes {path}").into());
            }
            additions.insert(path.as_str(), historical_row(selected, path)?);
        }
    }
    insert_rows(&mut root, additions)?;
    Ok(root.to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn report_profiles_fill_only_missing_historical_owners() {
        use std::fs;
        let repo = tempfile::tempdir().unwrap();
        let cwd = repo.path().to_str().unwrap();
        let run = |args: &[&str]| git(cwd, args, None).unwrap();
        run(&["init", "-q"]);
        fs::create_dir(repo.path().join("Meta")).unwrap();
        let commit = |document: &str| {
            fs::write(repo.path().join(ROOT), document).unwrap();
            run(&["add", "Meta"]);
            run(&[
                "-c",
                "user.name=Benchmark",
                "-c",
                "user.email=benchmark@invalid",
                "commit",
                "-qm",
                "register",
            ]);
            crate::comparison::oid(run(&["rev-parse", "HEAD"])).unwrap()
        };
        let prefix = ".config/mise/conf.d";
        let literal =
            |file: &str| format!(r#"{{ pattern = "{prefix}/{file}.toml", kind = "program" }}"#);
        let row = |file: &str| format!("  {},\n", literal(file));
        let root = |entries: &str| {
            format!(
                "# historical owners\ninclude = [\"FILEMAP.tools.toml\"]\nfiles = [\n{entries}]\n"
            )
        };
        fs::write(
            repo.path().join("Meta/FILEMAP.tools.toml"),
            format!("files = [{}]\n", literal("existing")),
        )
        .unwrap();
        let historical = root(&row("legacy"));
        let prior = commit(&historical);
        let expected = root(&(row("inspector") + &row("legacy") + &row("scoped")));
        let candidate = commit(&root(&(row("inspector") + &row("scoped"))));
        let profiles: BTreeSet<_> = ["existing", "inspector", "scoped"]
            .map(|p| format!("{prefix}/{p}.toml"))
            .into();
        let project =
            |current: &str, old: &str| reference_profiles(cwd, current, cwd, old, &profiles);
        assert_eq!(project(&candidate, &prior).unwrap(), expected);
        let paired = commit(&expected);
        assert_eq!(project(&candidate, &paired).unwrap(), expected);
        assert!(project(&prior, &prior)
            .unwrap_err()
            .to_string()
            .contains("missing candidate"));
        let ambiguous = commit(&root(&(row("inspector") + &row("scoped") + &row("*"))));
        for result in [project(&ambiguous, &prior), project(&candidate, &ambiguous)] {
            assert!(result
                .unwrap_err()
                .to_string()
                .contains("multiple FILEMAP registrations"));
        }
    }

    #[test]
    fn a_retired_wildcard_registers_only_the_single_observed_path() {
        let source: DocumentMut =
            r#"files = [{ pattern = "old/**/*.py", exclude = ["old/run.py"], kind = "program" }]"#
                .parse()
                .unwrap();
        let raw = rows(&source).unwrap();
        let original = raw.get(0).unwrap();
        let selected = historical_row(original, "old/helper.py").unwrap();
        assert_eq!(rule(&selected).unwrap(), "old/helper.py");
        assert_eq!(
            selected.as_inline_table().unwrap()["kind"].as_str(),
            Some("program")
        );
        assert_eq!(
            selected.as_inline_table().unwrap()["exclude"].to_string(),
            original.as_inline_table().unwrap()["exclude"].to_string()
        );
        assert!(historical_row(original, "old/*.py").is_err());
    }
}
