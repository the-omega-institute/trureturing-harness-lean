#![cfg(not(verus_keep_ghost))]

use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::process::{Command, Stdio};

pub(super) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
pub(super) const CONTENT: &[&str] = &[
    "Blueprint/",
    "D5/",
    "Golden/Frozen/state/",
    "Library/",
    "Problems/",
    "Reg/",
];
pub(super) const BOUND: &[&str] = &[
    "Meta/tools-release.json",
    "Meta/FILEMAP.toml",
    "lean-report-inputs.json",
];
const MANIFEST: &str = "lean-report-inputs.json";

pub(super) fn git(repo: &str, args: &[&str], data: Option<&[u8]>) -> Result<Vec<u8>> {
    git_with_index(repo, args, data, None)
}

pub(super) fn git_with_index(
    repo: &str,
    args: &[&str],
    data: Option<&[u8]>,
    index: Option<&std::path::Path>,
) -> Result<Vec<u8>> {
    let mut command = Command::new("git");
    if let Some(index) = index {
        command.env("GIT_INDEX_FILE", index);
    }
    let mut child = command
        .arg("--literal-pathspecs")
        .arg("-C")
        .arg(repo)
        .args(args)
        .stdin(if data.is_some() {
            Stdio::piped()
        } else {
            Stdio::null()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()?;
    if let Some(data) = data {
        child.stdin.take().unwrap().write_all(data)?;
    }
    let result = child.wait_with_output()?;
    if !result.status.success() {
        return Err(format!("git {} failed in {repo}", args[0]).into());
    }
    Ok(result.stdout)
}

pub(super) fn tree(repo: &str, sha: &str) -> Result<BTreeMap<String, String>> {
    if sha.len() != 40
        || !sha
            .bytes()
            .all(|x| x.is_ascii_hexdigit() && !x.is_ascii_uppercase())
        || git(repo, &["rev-parse", "HEAD"], None)? != format!("{sha}\n").as_bytes()
    {
        return Err("the selected commit differs from checkout HEAD".into());
    }
    let raw = git(repo, &["ls-tree", "-rz", sha], None)?;
    let mut entries = BTreeMap::new();
    for row in raw.split(|&c| c == 0).filter(|s| !s.is_empty()) {
        let (identity, path) = std::str::from_utf8(row)?
            .split_once('\t')
            .ok_or("malformed Git tree")?;
        entries.insert(path.to_owned(), identity.to_owned());
    }
    Ok(entries)
}

/// Match the case-sensitive FILEMAP language used by the released Inspector.
/// A double star followed by slash includes zero directory components.
pub(super) fn matches(pattern: &[u8], path: &[u8]) -> bool {
    if pattern.starts_with(b"**/") {
        return matches(&pattern[3..], path)
            || path
                .iter()
                .enumerate()
                .any(|(i, &c)| c == b'/' && matches(&pattern[3..], &path[i + 1..]));
    }
    if pattern.starts_with(b"**") {
        return (0..=path.len()).any(|i| matches(&pattern[2..], &path[i..]));
    }
    if pattern.starts_with(b"*") {
        let end = path.iter().position(|&c| c == b'/').unwrap_or(path.len());
        return (0..=end).any(|i| matches(&pattern[1..], &path[i..]));
    }
    let end = pattern
        .iter()
        .position(|&c| c == b'*')
        .unwrap_or(pattern.len());
    if end == 0 {
        return path.is_empty();
    }
    path.starts_with(&pattern[..end]) && matches(&pattern[end..], &path[end..])
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Include {
    pattern: String,
    optional: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PathSet {
    include: Vec<Include>,
    exclude: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
struct ProducerScopes {
    lean_report: PathSet,
    scribe_content: PathSet,
}

#[derive(Deserialize)]
struct Registration {
    schema_version: u32,
    producer_scopes: ProducerScopes,
    inspector_sources: PathSet,
}

pub(super) fn pattern(s: &str) -> Result<&str> {
    if s.trim() != s
        || s.bytes()
            .any(|b| !(32..=126).contains(&b) || b == b'?' || b == b'\\')
        || s.split('/').any(|c| matches!(c, "" | "." | ".."))
    {
        return Err(format!("invalid producer pattern {s:?}").into());
    }
    Ok(s)
}

const RULE_BINDING: &str = "Meta/ReportProducers/source-rule-build-inputs.json";
const ADMISSION_PROFILE: &str = "Meta/current-admission/mise.toml";

fn protected_rule_inputs(
    current: &BTreeMap<String, String>,
    old: &BTreeMap<String, String>,
    selected: &mut BTreeSet<String>,
) -> Result<()> {
    if !crate::policy::project_protected_admission(
        current.contains_key("Meta/tools-release.json"),
        current.contains_key(RULE_BINDING),
    ) {
        return Ok(());
    }
    // The protected-base reader selects its published rule materials using both
    // registrations in the same Git snapshot. Older hosts retain their own files.
    for path in [RULE_BINDING, ADMISSION_PROFILE] {
        let candidate = current
            .get(path)
            .ok_or_else(|| format!("missing protected rule input: {path}"))?;
        if !candidate.starts_with("100644 blob ") {
            return Err(format!("protected rule input is not a regular file: {path}").into());
        }
        if let Some(historical) = old.get(path) {
            if !historical.starts_with("100644 blob ") {
                return Err(format!(
                    "historical protected rule input is not a regular file: {path}"
                )
                .into());
            }
        } else {
            selected.insert(path.to_owned());
        }
    }
    Ok(())
}

pub(super) fn supplemental_paths(
    candidate: &str,
    revision: &str,
    current: &BTreeMap<String, String>,
    old: &BTreeMap<String, String>,
) -> Result<BTreeSet<String>> {
    let manifest: Registration = serde_json::from_slice(&git(
        candidate,
        &["show", &format!("{revision}:{MANIFEST}")],
        None,
    )?)?;
    if manifest.schema_version != 1 {
        return Err("unsupported declaration schema".into());
    }
    let mut selected = BTreeSet::new();
    for set in [
        &manifest.producer_scopes.lean_report,
        &manifest.inspector_sources,
        &manifest.producer_scopes.scribe_content,
    ] {
        let excludes = set
            .exclude
            .iter()
            .map(|rule| pattern(rule))
            .collect::<Result<Vec<_>>>()?;
        for row in &set.include {
            let include = pattern(&row.pattern)?;
            let prefix = include.split('*').next().unwrap();
            let mut count = 0;
            for (name, identity) in current.range(prefix.to_string()..) {
                if !name.starts_with(prefix) {
                    break;
                }
                if !matches(include.as_bytes(), name.as_bytes())
                    || excludes
                        .iter()
                        .any(|e| matches(e.as_bytes(), name.as_bytes()))
                {
                    continue;
                }
                count += 1;
                if crate::policy::supplemental(
                    true,
                    old.contains_key(name),
                    CONTENT.iter().any(|p| name.starts_with(p)),
                    BOUND.contains(&name.as_str()),
                ) {
                    if !(identity.starts_with("100644 blob ")
                        || identity.starts_with("100755 blob "))
                        || name.contains(['\n', '\r'])
                    {
                        return Err(format!("invalid supplemental input {name:?}").into());
                    }
                    selected.insert(name.clone());
                }
            }
            // The full report issuer validates required release-owned files.
            // This projection only admits committed host files into the historical tree.
            if count == 0 && !row.optional && !include.starts_with("tools/") {
                return Err(format!("missing registered host producer input {include}").into());
            }
        }
    }
    protected_rule_inputs(current, old, &mut selected)?;
    Ok(selected)
}

fn project(candidate: &str, revision: &str, historical: &str, base: &str) -> Result<Vec<String>> {
    let current = tree(candidate, revision)?;
    let old = tree(historical, base)?;
    let selected = supplemental_paths(candidate, revision, &current, &old)?;
    if selected.is_empty() {
        return Ok(Vec::new());
    }
    // Git applies all additions together and validates paths, modes and existing files.
    // A retry can reuse imports only when their index and working bytes are identical.
    let mut remaining = Vec::new();
    for name in &selected {
        let staged = git(historical, &["ls-files", "--stage", "-z", "--", name], None)?;
        if staged.is_empty() {
            remaining.push(name.as_str());
            continue;
        }
        let identity: Vec<_> = current[name].split_ascii_whitespace().collect();
        let expected = format!("{} {} 0\t{}\0", identity[0], identity[2], name);
        if staged != expected.as_bytes() {
            return Err(format!("conflicting index entry for {name}").into());
        }
        git(historical, &["diff", "--quiet", "--", name], None)?;
    }
    if !remaining.is_empty() {
        let empty = String::from_utf8(git(
            candidate,
            &["hash-object", "-t", "tree", "--stdin"],
            Some(&[]),
        )?)?;
        let mut diff = vec![
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-renames",
            "--binary",
            "--full-index",
            empty.trim(),
            revision,
            "--",
        ];
        diff.extend(remaining);
        let patch = git(candidate, &diff, None)?;
        git(
            historical,
            &["apply", "--index", "--whitespace=nowarn", "-"],
            Some(&patch),
        )?;
    }
    Ok(selected.into_iter().collect())
}

pub(super) fn entry() {
    let a: Vec<_> = std::env::args().skip(1).collect();
    if a == ["--help"] {
        println!("usage: trureturing-benchmark-producer-inputs [paired-filemap] CANDIDATE CANDIDATE_SHA HISTORICAL HISTORICAL_SHA");
        println!("       trureturing-benchmark-producer-inputs plan SCOPE CHANGED SCRIBE OUTPUT_DIRECTORY");
        println!("       trureturing-benchmark-producer-inputs bind-comparison CANDIDATE CANDIDATE_SHA HISTORICAL HISTORICAL_SHA AREA CHRONO_CI CONTROLLER_SHA MODE");
        return;
    }
    if let [operation, candidate, revision, historical, head, area, chrono, controller, mode] =
        a.as_slice()
    {
        if operation == "bind-comparison" {
            if let Err(error) = crate::comparison::run(
                candidate, revision, historical, head, area, chrono, controller, mode,
            ) {
                eprintln!("{error}");
                std::process::exit(2);
            }
            return;
        }
    }
    if let [operation, scope, changed, scribe, directory] = a.as_slice() {
        if operation == "plan" {
            if let Err(error) = crate::plan::run(scope, changed, scribe, directory) {
                eprintln!("{error}");
                std::process::exit(2);
            }
            return;
        }
    }
    if let [operation, candidate, revision, historical, base] = a.as_slice() {
        if operation == "paired-filemap" {
            match crate::filemap::paired(candidate, revision, historical, base) {
                Ok(text) => print!("{text}"),
                Err(error) => {
                    eprintln!("{error}");
                    std::process::exit(2);
                }
            }
            return;
        }
    }
    let result: Result<_> = match a.as_slice() {
        [candidate, revision, historical, base] => project(candidate,revision,historical,base),
        _ => Err("usage: trureturing-benchmark-producer-inputs CANDIDATE CANDIDATE_SHA HISTORICAL HISTORICAL_SHA".into()),
    };
    match result {
        Ok(paths) => {
            let mut output = io::BufWriter::new(io::stdout().lock());
            for path in paths {
                writeln!(output, "{path}").unwrap();
            }
        }
        Err(e) => {
            eprintln!("{e}");
            std::process::exit(2);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::matches;
    #[test]
    fn filemap_wildcards_are_case_sensitive_and_brackets_are_literal() {
        for (pattern, path, expected) in [
            ("**/*.cs", "a.cs", true),
            ("a/**/*.cs", "a/b/c.cs", true),
            ("a/*.cs", "a/b/c.cs", false),
            ("a/[x]", "a/x", false),
            ("a/[x]", "a/[x]", true),
            ("a", "A", false),
        ] {
            assert_eq!(matches(pattern.as_bytes(), path.as_bytes()), expected);
        }
    }
}

#[cfg(test)]
mod registered_inputs {
    use super::*;

    #[test]
    fn an_issuer_cannot_supply_two_different_rules_for_the_same_field() {
        let invalid =
            r#"{"include":[{"pattern":"X","pattern":"Y","optional":false}],"exclude":[]}"#;
        assert!(serde_json::from_str::<PathSet>(invalid).is_err());
    }

    #[test]
    fn every_pattern_admitted_by_the_host_stays_within_the_tree() {
        for name in ["/X", "../X", "a/./b", "a//b", "a\\b", "a?b", "a\nb"] {
            assert!(pattern(name).is_err(), "{name}");
        }
    }
}

#[cfg(test)]
mod protected_rule_input_tests {
    use super::*;

    #[test]
    fn retired_candidate_supplies_the_protected_reader_to_a_legacy_snapshot() {
        let regular = "100644 blob 0123456789012345678901234567890123456789".to_owned();
        let mut candidate = BTreeMap::from([
            (RULE_BINDING.to_owned(), regular.clone()),
            (ADMISSION_PROFILE.to_owned(), regular.clone()),
        ]);
        let mut selected = BTreeSet::new();
        protected_rule_inputs(&candidate, &BTreeMap::new(), &mut selected).unwrap();
        assert_eq!(
            selected,
            BTreeSet::from([RULE_BINDING.to_owned(), ADMISSION_PROFILE.to_owned()])
        );
        selected.clear();
        protected_rule_inputs(&candidate, &candidate, &mut selected).unwrap();
        assert!(selected.is_empty());
        candidate.insert("Meta/tools-release.json".into(), regular);
        protected_rule_inputs(&candidate, &BTreeMap::new(), &mut selected).unwrap();
        assert!(selected.is_empty());
        candidate.remove("Meta/tools-release.json");
        candidate.remove(ADMISSION_PROFILE);
        assert!(protected_rule_inputs(&candidate, &BTreeMap::new(), &mut selected).is_err());
    }
}
