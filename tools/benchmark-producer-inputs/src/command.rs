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
pub(super) const MANIFEST: &str = "lean-report-inputs.json";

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

const ENGINEERING_PROJECTS: &str = "Meta/engineering-projects.json";
const ENGINEERING_INVENTORY: &str = "Meta/ReportProducers/engineering-project-inventory.json";
const CHECKS: &str = "Meta/ci-checks.json";
const INSPECTOR_PROFILE: &str = "Meta/inspector-manifests/mise.toml";
const VERIFIER_PROFILE: &str = "Meta/scoped-report-verifier/mise.toml";

#[derive(Deserialize)]
struct CheckMaterials {
    materials: Vec<String>,
}

#[derive(Deserialize)]
struct CheckRegistration {
    #[serde(default)]
    published_materials: BTreeMap<String, String>,
    checks: Vec<CheckMaterials>,
}

fn released_material_inputs(
    candidate: &str,
    revision: &str,
    current: &BTreeMap<String, String>,
    old: &BTreeMap<String, String>,
    selected: &mut BTreeSet<String>,
) -> Result<()> {
    let mut project = |path: &str| -> Result<()> {
        let regular = |entry: &String| entry.starts_with("100644 blob ");
        let source = current
            .get(path)
            .filter(|row| regular(row))
            .ok_or_else(|| format!("missing regular released material registration: {path}"))?;
        if old.get(path).is_some_and(|row| !regular(row)) {
            return Err(format!("invalid historical material registration: {path}").into());
        }
        if old.get(path) != Some(source) {
            selected.insert(path.to_owned());
        }
        Ok(())
    };
    if current.contains_key("Meta/tools-release.json") {
        // The historical checkout installs the selected Tools archive. Scribe reads
        // its registered project paths before calculating the affected Lean inputs.
        if current.contains_key(ENGINEERING_PROJECTS) {
            project(ENGINEERING_PROJECTS)?;
        }
        return Ok(());
    }
    if current.contains_key(ENGINEERING_INVENTORY) {
        // The released runtime supplies the project files used by the candidate
        // plan. Pair their inventory with the candidate's registered projects.
        project(ENGINEERING_INVENTORY)?;
        project(ENGINEERING_PROJECTS)?;
    }
    // Admission resolves the scoped verifier from the paired checkout.
    for profile in [INSPECTOR_PROFILE, VERIFIER_PROFILE] {
        if current.contains_key(profile) {
            project(profile)?;
        }
    }
    if current.contains_key(CHECKS) {
        let identity = &current[CHECKS];
        if !identity.starts_with("100644 blob ") {
            return Err("invalid check material registration mode".into());
        }
        let registration: CheckRegistration = serde_json::from_slice(&git(
            candidate,
            &["show", &format!("{revision}:{CHECKS}")],
            None,
        )?)?;
        if !registration.published_materials.is_empty() {
            project(CHECKS)?;
            for path in [
                ".config/mise/conf.d/reg-interface.toml",
                ".config/mise/conf.d/reg-workspace.toml",
            ] {
                if registration
                    .checks
                    .iter()
                    .any(|row| row.materials.iter().any(|p| p == path))
                {
                    project(path)?;
                }
            }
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
    released_material_inputs(candidate, revision, current, old, &mut selected)?;
    Ok(selected)
}

pub(super) fn project(
    candidate: &str,
    revision: &str,
    historical: &str,
    base: &str,
) -> Result<Vec<String>> {
    let current = tree(candidate, revision)?;
    let old = tree(historical, base)?;
    let selected = supplemental_paths(candidate, revision, &current, &old)?;
    apply_selection(
        candidate, revision, historical, base, &current, &old, selected,
    )
}

pub(super) fn apply_selection(
    candidate: &str,
    revision: &str,
    historical: &str,
    base: &str,
    current: &BTreeMap<String, String>,
    old: &BTreeMap<String, String>,
    selected: BTreeSet<String>,
) -> Result<Vec<String>> {
    if selected.is_empty() {
        return Ok(Vec::new());
    }
    // Build one patch so a conflict cannot leave part of a registration installed.
    // Unselected paths have no entries in the temporary patch-base tree.
    let temp = tempfile::tempdir()?;
    let index = temp.path().join("index");
    let indexed =
        |args: &[&str], input: Option<&[u8]>| git_with_index(candidate, args, input, Some(&index));
    indexed(&["read-tree", "--empty"], None)?;
    let mut remaining = Vec::new();
    for name in &selected {
        let staged = git(historical, &["ls-files", "--stage", "-z", "--", name], None)?;
        let index_entry = |identity: &str| {
            let fields: Vec<_> = identity.split_ascii_whitespace().collect();
            format!("{} {} 0\t{}\0", fields[0], fields[2], name)
        };
        if staged == index_entry(&current[name]).as_bytes() {
            git(historical, &["diff", "--quiet", "--", name], None)?;
            continue;
        }
        if let Some(original) = old.get(name) {
            if staged != index_entry(original).as_bytes() {
                return Err(format!("conflicting historical index entry for {name}").into());
            }
            let data = git(historical, &["show", &format!("{base}:{name}")], None)?;
            let object = git(candidate, &["hash-object", "-w", "--stdin"], Some(&data))?;
            let expected = original
                .split_ascii_whitespace()
                .last()
                .ok_or("invalid Git entry")?;
            if object != format!("{expected}\n").as_bytes() {
                return Err(format!("historical material identity differs for {name}").into());
            }
            indexed(
                &["update-index", "-z", "--index-info"],
                Some(index_entry(original).as_bytes()),
            )?;
        } else if !staged.is_empty() {
            return Err(format!("conflicting index entry for {name}").into());
        }
        remaining.push(name.as_str());
    }
    if !remaining.is_empty() {
        let before = String::from_utf8(indexed(&["write-tree"], None)?)?;
        let mut diff = vec![
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-renames",
            "--binary",
            "--full-index",
            before.trim(),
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
        println!("       trureturing-benchmark-producer-inputs [plan|reviewed-plan] SCOPE CHANGED SCRIBE OUTPUT_DIRECTORY");
        println!("       trureturing-benchmark-producer-inputs reviewed-inputs-plan SCOPE CHANGED SCRIBE OUTPUT_DIRECTORY CONTROLLER CONTROLLER_SHA REVIEWED REVIEWED_SHA INSPECTOR_SOURCE");
        println!("       trureturing-benchmark-producer-inputs bind-comparison CANDIDATE CANDIDATE_SHA HISTORICAL HISTORICAL_SHA AREA CHRONO_CI CONTROLLER_SHA MODE");
        println!("       trureturing-benchmark-producer-inputs pair-reference-inputs CANDIDATE SHA HISTORICAL HEAD AREA");
        println!("       trureturing-benchmark-producer-inputs bind-reference-base HISTORICAL HEAD CANDIDATE_AREA PAIRED_AREA");
        println!("       trureturing-benchmark-producer-inputs verify-reference-inputs CANDIDATE_AREA HISTORICAL_AREA PAIRED_AREA");
        return;
    }
    let reference = match a.as_slice() {
        [op, candidate, revision, historical, head, area] if op == "pair-reference-inputs" => Some(
            crate::reference::pair(candidate, revision, historical, head, area),
        ),
        [op, historical, head, candidate, paired] if op == "bind-reference-base" => Some(
            crate::reference::bind_base(historical, head, candidate, paired),
        ),
        [op, candidate, historical, paired] if op == "verify-reference-inputs" => {
            Some(crate::reference::verify(candidate, historical, paired))
        }
        _ => None,
    };
    if let Some(result) = reference {
        if let Err(error) = result {
            eprintln!("{error}");
            std::process::exit(2);
        }
        return;
    }
    if let [operation, scope, changed, scribe, output, controller, host, reviewed, revision, source] =
        a.as_slice()
    {
        if operation == "reviewed-inputs-plan" {
            if let Err(error) = crate::reviewed::run(
                scope, changed, scribe, output, controller, host, reviewed, revision, source,
            ) {
                eprintln!("{error}");
                std::process::exit(1);
            }
            return;
        }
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
        let reviewed = operation == "reviewed-plan";
        if reviewed || operation == "plan" {
            if let Err(error) = crate::plan::run(scope, changed, scribe, directory, reviewed) {
                eprintln!("{error}");
                std::process::exit(if reviewed { 1 } else { 2 });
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

#[cfg(test)]
mod material_tests {
    use super::*;
    use std::fs;
    use std::path::Path;

    #[test]
    fn paired_admission_uses_the_candidates_scoped_verifier_without_the_archive() {
        let entry = |mode: &str, ch: char| format!("{mode} blob {}", ch.to_string().repeat(40));
        let mut current = BTreeMap::new();
        let mut old = BTreeMap::new();
        let select = |candidate: &BTreeMap<String, String>,
                      historical: &BTreeMap<String, String>| {
            let mut paths = BTreeSet::new();
            released_material_inputs("", "", candidate, historical, &mut paths).map(|_| paths)
        };
        assert!(select(&current, &old).unwrap().is_empty());
        current.insert(VERIFIER_PROFILE.to_owned(), entry("100644", 'a'));
        let expected = BTreeSet::from([VERIFIER_PROFILE.to_owned()]);
        assert_eq!(select(&current, &old).unwrap(), expected);
        assert!(select(&current, &current).unwrap().is_empty());
        old.insert(VERIFIER_PROFILE.to_owned(), entry("100644", 'b'));
        assert_eq!(select(&current, &old).unwrap(), expected);
        current.insert(BOUND[0].to_owned(), entry("100644", 'c'));
        assert!(select(&current, &old).unwrap().is_empty());
        current.remove(BOUND[0]);
        old.insert(VERIFIER_PROFILE.to_owned(), entry("120000", 'd'));
        assert!(select(&current, &old).is_err());
        assert!(select(&old, &current).is_err());
    }

    #[test]
    fn pinned_tools_select_the_matching_engineering_registry() {
        let blob = |ch: char| format!("100644 blob {}", ch.to_string().repeat(40));
        let current = BTreeMap::from([
            (BOUND[0].to_owned(), blob('a')),
            (ENGINEERING_PROJECTS.to_owned(), blob('b')),
        ]);
        let old = BTreeMap::from([(ENGINEERING_PROJECTS.to_owned(), blob('c'))]);
        let select = |candidate: &BTreeMap<String, String>,
                      historical: &BTreeMap<String, String>| {
            let mut paths = BTreeSet::new();
            released_material_inputs("", "", candidate, historical, &mut paths).map(|_| paths)
        };
        let expected = BTreeSet::from([ENGINEERING_PROJECTS.to_owned()]);
        assert_eq!(select(&current, &old).unwrap(), expected);
        assert_eq!(select(&current, &BTreeMap::new()).unwrap(), expected);
        assert!(select(&current, &current).unwrap().is_empty());
        let early = BTreeMap::from([(BOUND[0].to_owned(), blob('a'))]);
        assert!(select(&early, &old).unwrap().is_empty());
        let bad = BTreeMap::from([(
            ENGINEERING_PROJECTS.to_owned(),
            "120000 blob invalid".into(),
        )]);
        assert!(select(&current, &bad).is_err());
    }

    #[test]
    fn released_engineering_inventory_uses_its_host_project_registry() {
        let blob = |ch: char| format!("100644 blob {}", ch.to_string().repeat(40));
        let old = BTreeMap::from([
            (ENGINEERING_PROJECTS.to_owned(), blob('a')),
            (ENGINEERING_INVENTORY.to_owned(), blob('c')),
        ]);
        let mut current = BTreeMap::from([(ENGINEERING_PROJECTS.to_owned(), blob('b'))]);
        let select = |current: &BTreeMap<String, String>| {
            let mut paths = BTreeSet::new();
            released_material_inputs("", "", current, &old, &mut paths).map(|_| paths)
        };
        assert!(select(&current).unwrap().is_empty());
        current.insert(ENGINEERING_INVENTORY.to_owned(), blob('c'));
        assert_eq!(
            select(&current).unwrap(),
            BTreeSet::from([ENGINEERING_PROJECTS.to_owned()])
        );
        current.insert(ENGINEERING_INVENTORY.to_owned(), blob('d'));
        assert_eq!(
            select(&current).unwrap(),
            BTreeSet::from([
                ENGINEERING_PROJECTS.to_owned(),
                ENGINEERING_INVENTORY.to_owned()
            ])
        );
        current.remove(ENGINEERING_PROJECTS);
        assert!(select(&current).is_err());
    }

    #[test]
    fn retired_materials_replace_an_authentic_historical_registration_atomically() {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path();
        let src = path.join("source");
        let old = path.join("snapshot");
        let source = src.to_str().unwrap();
        let snapshot = old.to_str().unwrap();
        fs::create_dir(&src).unwrap();
        let run = |args: &[&str]| git(source, args, None).unwrap();
        let commit = |name: &str| {
            run(&["add", "-A"]);
            run(&[
                "-c",
                "user.email=test@invalid",
                "-c",
                "user.name=Test",
                "commit",
                "-qm",
                name,
            ]);
            String::from_utf8(run(&["rev-parse", "HEAD"]))
                .unwrap()
                .trim()
                .to_string()
        };
        let write = |repo: &Path, name: &str, bytes: &str| {
            let file = repo.join(name);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, bytes).unwrap();
        };
        let empty = serde_json::json!({"include":[],"exclude":[]});
        let manifest = serde_json::json!({"schema_version":1,"producer_scopes":{"lean-report":empty,"scribe-content":empty},"inspector_sources":empty});
        run(&["init", "-q"]);
        write(&src, MANIFEST, &manifest.to_string());
        write(
            &src,
            CHECKS,
            r#"{"schema":"ci-check-input-registration-v2","checks":[]}"#,
        );
        write(&src, BOUND[0], "old pin");
        let base = commit("historical registration");
        run(&["clone", "-q", "--no-local", source, snapshot]);
        let interface = ".config/mise/conf.d/reg-interface.toml";
        let reg = serde_json::json!({"schema":"ci-check-input-registration-v2","published_materials":{"tools/TOWER.yaml":"digest"},"checks":[{"materials":[interface]}]});
        write(&src, CHECKS, &reg.to_string());
        write(&src, interface, "interface");
        write(&src, INSPECTOR_PROFILE, "profile");
        let pinned = commit("install released inputs");
        assert!(project(source, &pinned, snapshot, &base)
            .unwrap()
            .is_empty());
        fs::remove_file(src.join(BOUND[0])).unwrap();
        let retired = commit("retire pin");
        write(&old, CHECKS, "local edit");
        assert!(project(source, &retired, snapshot, &base).is_err());
        assert!(!old.join(INSPECTOR_PROFILE).exists() && !old.join(interface).exists());
        git(snapshot, &["checkout", "--", CHECKS], None).unwrap();
        let selected = project(source, &retired, snapshot, &base).unwrap();
        assert_eq!(selected, [interface, CHECKS, INSPECTOR_PROFILE]);
        assert_eq!(
            project(source, &retired, snapshot, &base).unwrap(),
            selected
        );
        for name in selected {
            assert_eq!(
                fs::read(old.join(&name)).unwrap(),
                fs::read(src.join(&name)).unwrap()
            );
        }
    }
}
