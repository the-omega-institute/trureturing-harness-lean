//! Validate the link text in the Inspector snapshot without opening a referent.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (plain_member && !link_member)
))]
fn plain_directory(plain_member: bool, link_member: bool) -> bool {
    plain_member && !link_member
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{Snapshot, referent};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use crate::report_glob::matches_glob;
    use std::collections::{BTreeMap, BTreeSet};
    use toml::Value;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const MAIN: &str = "Meta/FILEMAP.toml";

    #[derive(Default)]
    pub(crate) struct Snapshot {
        pub(crate) documents: BTreeMap<String, String>,
        pub(crate) regular: BTreeSet<String>,
        pub(crate) links: BTreeMap<String, String>,
    }

    fn reject(path: &str, why: &str) -> Box<dyn std::error::Error> {
        format!("non-regular repository entry {path}: {why}").into()
    }

    fn invalid(path: &str, why: &str) -> Box<dyn std::error::Error> {
        format!("non-regular repository entry: Invalid FILEMAP at {path}: {why}.").into()
    }

    fn unsafe_pattern(pattern: &str) -> Box<dyn std::error::Error> {
        format!("non-regular repository entry: unsafe FILEMAP pattern: {pattern}").into()
    }

    fn literal(part: &str) -> bool {
        !matches!(part, "" | "." | "..")
            && !part.contains(['*', '?', '[', ']', ':', '\\'])
            && !part.chars().any(|c| c.is_control() || c.is_whitespace())
    }

    fn fragment_name(name: &str) -> bool {
        let Some(scope) = name
            .strip_prefix("FILEMAP.")
            .and_then(|name| name.strip_suffix(".toml"))
        else {
            return false;
        };
        !scope.is_empty()
            && scope.split('.').all(|segment| {
                !segment.is_empty()
                    && segment.bytes().enumerate().all(|(index, byte)| {
                        byte.is_ascii_lowercase() || index > 0 && byte.is_ascii_digit()
                    })
            })
    }

    fn reserved(path: &str) -> bool {
        path.split('/')
            .any(|part| part.eq_ignore_ascii_case(".git") || part.eq_ignore_ascii_case(".lake"))
    }

    fn policy_path(path: &str) -> bool {
        path == MAIN || path.strip_prefix("Meta/").is_some_and(fragment_name)
    }

    fn resolve(
        path: &str,
        value: &str,
        directory: bool,
    ) -> std::result::Result<String, &'static str> {
        let invalid = || "symlink target must be a canonical relative path within the repository";
        let mut parts = path.split('/').collect::<Vec<_>>();
        if !parts.iter().all(|s| literal(s)) {
            return Err(invalid());
        }
        parts.pop();
        let mut descending = false;
        for part in value.split('/') {
            if part == ".." && !descending {
                parts.pop().ok_or_else(invalid)?;
            } else if literal(part) {
                descending = true;
                parts.push(part);
            } else {
                return Err(invalid());
            }
        }
        let target = parts.join("/");
        if target.is_empty() {
            return Err("symlink cannot target the repository root");
        }
        if target == path
            || target.starts_with(&format!("{path}/"))
            || directory && path.starts_with(&format!("{target}/"))
            || reserved(path)
            || reserved(&target)
            || policy_path(path)
            || policy_path(&target)
            || MAIN.starts_with(&format!("{path}/"))
        {
            return Err(
                "symlink cannot alias Git/cache state, FILEMAP, itself or an ancestor directory",
            );
        }
        Ok(target)
    }

    pub(crate) fn referent(path: &str, value: &str) -> Option<String> {
        resolve(path, value, false).ok()
    }

    fn canonical(text: &str, path: &str) -> Result<()> {
        if text.starts_with('\u{feff}') {
            return Err(invalid(path, "bytes contain a UTF-8 BOM"));
        }
        if text.is_empty() || text.contains('\r') || !text.ends_with('\n') {
            return Err(invalid(
                path,
                "bytes must be strict UTF-8 without BOM/CR and end in LF",
            ));
        }
        Ok(())
    }

    // Only diagnose an already rejected document. Confirm the missing tokens
    // with the TOML parser without using its version-specific message text.
    fn bracket_diagnostic(path: &str, text: &str, error: &toml::de::Error) -> Option<String> {
        let span = error.span()?;
        if span == (text.len()..text.len()) {
            // At EOF a missing value and a missing closing bracket have
            // different diagnostics. Tomlyn anchors the second error at 1,1.
            toml::from_str::<Value>(&format!("{text}0]\n")).ok()?;
            let line = text.lines().count() + 1;
            return Some(format!(
                "{path}({line},1) : error : Unexpected token `<eof>` for a value\n\
                 {path}(1,1) : error : Unexpected token `<eof>` (token: `Eof`). Expecting a closing `]` for an array\n"
            ));
        }

        let body = text.strip_suffix('\n')?;
        if span != (body.len()..text.len()) {
            return None;
        }
        let header = body.rsplit('\n').next()?;
        let key = header.trim_start_matches([' ', '\t']).strip_prefix('[')?;
        if key.starts_with('[') {
            return None;
        }
        toml::from_str::<Value>(&format!("{body}]\n")).ok()?;
        let line = text.lines().count();
        let column = header.chars().count() + 1;
        Some(format!(
            "{path}({line},{column}) : error : Unexpected token found `\u{2424}` (token: `newline`) while expecting `]` (token: `closebracket`)\n"
        ))
    }

    fn check_pattern(pattern: &str) -> Result<()> {
        matches_glob(pattern, "")
            .map(|_| ())
            .map_err(|_| unsafe_pattern(pattern))
    }

    fn strings(value: &Value) -> Option<Vec<&str>> {
        value
            .as_array()?
            .iter()
            .map(Value::as_str)
            .collect::<Option<Vec<_>>>()
            .filter(|values| !values.is_empty())
    }

    fn ordered(values: &[&str]) -> bool {
        // StringComparer.Ordinal compares UTF-16 units before glob validation.
        values
            .windows(2)
            .all(|pair| pair[0].encode_utf16().lt(pair[1].encode_utf16()))
    }

    fn check_exclude<'a>(value: Option<&'a Value>, location: &str) -> Result<Vec<&'a str>> {
        let Some(value) = value else {
            return Ok(Vec::new());
        };
        let values = strings(value)
            .ok_or_else(|| invalid(location, "exclude must be a non-empty string array"))?;
        if !ordered(&values) {
            return Err(invalid(
                location,
                "exclude must be unique and ordinally sorted",
            ));
        }
        for value in &values {
            check_pattern(value)?;
        }
        Ok(values)
    }

    impl Snapshot {
        fn policy(&self, path: &str) -> Result<Value> {
            let text = self
                .documents
                .get(path)
                .filter(|_| !self.links.contains_key(path))
                .ok_or_else(|| {
                    if path == MAIN {
                        reject(path, "a plain FILEMAP must be present in the same snapshot")
                    } else {
                        invalid(
                            path,
                            "a plain included FILEMAP must be present in the same snapshot",
                        )
                    }
                })?;
            canonical(text, path)?;
            toml::from_str(text).map_err(|error| {
                let detail =
                    bracket_diagnostic(path, text, &error).unwrap_or_else(|| error.to_string());
                invalid(path, &format!("invalid TOML: {detail}"))
            })
        }

        fn files<'a>(document: &'a Value, location: &str) -> Result<Vec<&'a Value>> {
            let Some(files) = document.get("files").and_then(Value::as_array) else {
                return Err(invalid(
                    location,
                    "files must be an array containing only tables",
                ));
            };
            if files.is_empty() {
                return Err(invalid(location, "files must contain at least one entry"));
            }
            if files.iter().any(|entry| entry.as_table().is_none()) {
                return Err(invalid(
                    location,
                    "files must be an array containing only tables",
                ));
            }
            Ok(files.iter().collect())
        }

        fn declaration(
            entry: &Value,
            location: &str,
        ) -> Result<Option<(String, String, String, bool)>> {
            let Some(raw_link) = entry.get("symlink") else {
                return Ok(None);
            };
            let bad = || {
                invalid(
                    location,
                    "symlink requires a literal committed-source path and exactly target and kind (file or directory)",
                )
            };
            let link = raw_link
                .as_table()
                .filter(|t| t.len() == 2)
                .ok_or_else(bad)?;
            let target = link.get("target").and_then(Value::as_str).ok_or_else(bad)?;
            let kind = link.get("kind").and_then(Value::as_str).ok_or_else(bad)?;
            let path = entry
                .get("pattern")
                .and_then(Value::as_str)
                .ok_or_else(bad)?;
            if !path.split('/').all(literal)
                || !matches!(kind, "file" | "directory")
                || entry.get("runtime_disposition").and_then(Value::as_str)
                    != Some("committed-source")
            {
                return Err(bad());
            }
            let directory = kind == "directory";
            let resolved =
                resolve(path, target, directory).map_err(|why| invalid(location, why))?;
            Ok(Some((
                path.to_owned(),
                target.to_owned(),
                resolved,
                directory,
            )))
        }

        fn validate_fragment(&self, path: &str, document: &Value, version: i64) -> Result<()> {
            let message = format!(
                "included files require exactly schema_version = {version} and nonempty files tables; nested include, resources, and residence_policy are not allowed"
            );
            let Some(table) = document.as_table() else {
                return Err(invalid(path, &message));
            };
            if table.len() != 2
                || !table.contains_key("files")
                || !table.contains_key("schema_version")
                || table.get("schema_version").and_then(Value::as_integer) != Some(version)
            {
                return Err(invalid(path, &message));
            }
            Self::files(document, path).map(|_| ())
        }

        pub(crate) fn validate(&self) -> Result<()> {
            if self.links.is_empty() {
                return Ok(());
            }
            let root = self.policy(MAIN)?;
            let version = root
                .get("schema_version")
                .and_then(Value::as_integer)
                .filter(|version| (2..=6).contains(version))
                .ok_or_else(|| invalid(MAIN, "root schema_version must be 2, 3, 4, 5 or 6"))?;
            let mut docs = Vec::new();
            if let Some(includes) = root.get("include") {
                let names = strings(includes)
                    .filter(|names| names.iter().all(|name| fragment_name(name)))
                    .ok_or_else(|| invalid(MAIN, "include must be a nonempty array of FILEMAP.<scope>.toml names; scope segments use lowercase letters and digits, separated by dots"))?;
                if !ordered(&names) {
                    return Err(invalid(
                        MAIN,
                        "include names must be unique and ordinally sorted",
                    ));
                }
                for name in names {
                    let path = format!("Meta/{name}");
                    let document = self.policy(&path)?;
                    self.validate_fragment(&path, &document, version)?;
                    docs.push((path, document));
                }
            }

            docs.insert(0, (MAIN.to_owned(), root));
            let mut entries = Vec::new();
            for (document_path, document) in &docs {
                if document.get("files").is_none() && document.get("include").is_some() {
                    continue;
                }
                for (index, entry) in Self::files(document, document_path)?
                    .into_iter()
                    .enumerate()
                {
                    entries.push((document_path, index, entry));
                }
            }

            let mut declarations = Vec::new();
            for (document_path, index, entry) in &entries {
                let location = format!("{document_path}:files[{index}]");
                if let Some(declaration) = Self::declaration(entry, &location)? {
                    declarations.push(declaration);
                }
            }

            let mut patterns = Vec::new();
            for (document_path, index, entry) in &entries {
                let location = format!("{document_path}:files[{index}]");
                let pattern = entry
                    .get("pattern")
                    .and_then(Value::as_str)
                    .ok_or_else(|| invalid(&location, "file pattern must be a string"))?;
                check_pattern(pattern)?;
                patterns.push((pattern, check_exclude(entry.get("exclude"), &location)?));
            }

            for (path, _, _, _) in &declarations {
                let mut count = 0;
                for (pattern, exclude) in &patterns {
                    if !matches_glob(pattern, path)? {
                        continue;
                    }
                    let mut excluded = false;
                    for rule in exclude {
                        if matches_glob(rule, path)? {
                            excluded = true;
                            break;
                        }
                    }
                    if !excluded {
                        count += 1;
                    }
                }
                if count != 1 {
                    return Err(invalid(
                        MAIN,
                        &format!("symlink path {path} must match exactly one FILEMAP entry"),
                    ));
                }
            }
            for (path, value) in &self.links {
                let Some((_, _, target, directory)) = declarations
                    .iter()
                    .find(|(expected, _, _, _)| expected == path)
                    .filter(|(_, expected, _, _)| expected == value)
                else {
                    return Err(reject(
                        path,
                        "symlink target must exactly match its FILEMAP declaration",
                    ));
                };
                if self
                    .links
                    .keys()
                    .any(|p| target == p || target.starts_with(&format!("{p}/")))
                {
                    return Err(reject(
                        path,
                        "symlink target must have no symlink ancestors or chains",
                    ));
                }
                if *directory {
                    let prefix = format!("{target}/");
                    if !super::plain_directory(
                        self.regular.iter().any(|p| p.starts_with(&prefix)),
                        self.links.keys().any(|p| p.starts_with(&prefix)),
                    ) {
                        return Err(reject(
                            path,
                            "target directory must contain plain files, all present in the same snapshot",
                        ));
                    }
                } else if !self.regular.contains(target) {
                    return Err(reject(
                        path,
                        "plain target file must be present in the same snapshot",
                    ));
                }
            }
            Ok(())
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        const LINK: &str = "[[files]]\npattern='D5/Alias.lean'\nruntime_disposition='committed-source'\nsymlink={target='Test.lean',kind='file'}\n";

        fn fixture(content: &str) -> Snapshot {
            let mut snapshot = Snapshot::default();
            snapshot
                .documents
                .insert(MAIN.into(), format!("schema_version=2\n{content}"));
            snapshot
                .links
                .insert("D5/Alias.lean".into(), "Test.lean".into());
            snapshot.regular.insert("D5/Test.lean".into());
            snapshot
        }

        #[test]
        fn includes_are_checked_before_reading_fragments() -> Result<()> {
            for names in [
                "[]",
                "['FILEMAP.1.toml']",
                "['FILEMAP.a..b.toml']",
                "['FILEMAP.A.toml']",
            ] {
                let error = fixture(&format!("include={names}\n{LINK}"))
                    .validate()
                    .unwrap_err();
                assert!(
                    error
                        .to_string()
                        .contains("include must be a nonempty array")
                );
            }
            let bad = fixture("include=['FILEMAP.z.toml','FILEMAP.a.toml']\n");
            assert_eq!(
                bad.validate().unwrap_err().to_string(),
                invalid(MAIN, "include names must be unique and ordinally sorted").to_string()
            );
            let mut snapshot = fixture("include=['FILEMAP.abc.d1.toml']\n");
            let path = "Meta/FILEMAP.abc.d1.toml";
            for prefix in ["schema_version=3\n", "schema_version=2\nextra=1\n"] {
                snapshot
                    .documents
                    .insert(path.into(), format!("{prefix}{LINK}"));
                assert!(
                    snapshot
                        .validate()
                        .unwrap_err()
                        .to_string()
                        .contains("included files require exactly schema_version = 2")
                );
            }
            snapshot
                .documents
                .insert(path.into(), format!("schema_version=2\n{LINK}"));
            snapshot.validate()
        }

        #[test]
        fn unmatched_rules_still_validate_patterns_and_exclusions() -> Result<()> {
            for (rule, expected) in [
                ("pattern='bad?'", unsafe_pattern("bad?")),
                (
                    "pattern='Else/*'\nexclude=['../bad']",
                    unsafe_pattern("../bad"),
                ),
                (
                    "pattern='Else/*'\nexclude=[]",
                    invalid(
                        "Meta/FILEMAP.toml:files[1]",
                        "exclude must be a non-empty string array",
                    ),
                ),
                (
                    "pattern='Else/*'\nexclude=['a','a']",
                    invalid(
                        "Meta/FILEMAP.toml:files[1]",
                        "exclude must be unique and ordinally sorted",
                    ),
                ),
                (
                    "pattern='D5/**'",
                    invalid(
                        MAIN,
                        "symlink path D5/Alias.lean must match exactly one FILEMAP entry",
                    ),
                ),
            ] {
                let snapshot = fixture(&format!("{LINK}[[files]]\n{rule}\n"));
                assert_eq!(
                    snapshot.validate().unwrap_err().to_string(),
                    expected.to_string()
                );
            }
            fixture(&format!(
                "{LINK}[[files]]\npattern='D5/**'\nexclude=['D5/Alias.lean']\n"
            ))
            .validate()
        }

        #[test]
        fn truncated_arrays_report_the_missing_value_and_closing_bracket() {
            for (content, line) in [("items = [\n", 3), ("data.x = [1,\n  # continued\n", 4)] {
                let error = fixture(content).validate().unwrap_err();
                assert_eq!(
                    error.to_string(),
                    format!(
                        "non-regular repository entry: Invalid FILEMAP at {MAIN}: invalid TOML: \
                         {MAIN}({line},1) : error : Unexpected token `<eof>` for a value\n\
                         {MAIN}(1,1) : error : Unexpected token `<eof>` (token: `Eof`). Expecting a closing `]` for an array\n."
                    )
                );
            }
        }

        #[test]
        fn truncated_table_header_uses_fragment_path_and_character_column() {
            let mut snapshot = fixture("include=['FILEMAP.scope.toml']\n");
            let path = "Meta/FILEMAP.scope.toml";
            snapshot
                .documents
                .insert(path.into(), "schema_version=2\n['\u{e9}\u{1f600}'\n".into());
            assert_eq!(
                snapshot.validate().unwrap_err().to_string(),
                format!(
                    "non-regular repository entry: Invalid FILEMAP at {path}: invalid TOML: \
                     {path}(2,6) : error : Unexpected token found `\u{2424}` (token: `newline`) while expecting `]` (token: `closebracket`)\n."
                )
            );
        }

        #[test]
        fn other_parse_errors_keep_the_original_diagnostic() {
            for content in [
                "items=[1\n",
                "items=[[\n",
                "items=[1,,\n",
                "items=\"\"\"\nmore=[\n",
                "[[scope\n",
                "[foo.\n",
                "[scope\nkey=1\n",
            ] {
                let snapshot = fixture(content);
                let error = toml::from_str::<Value>(&snapshot.documents[MAIN]).unwrap_err();
                assert_eq!(
                    snapshot.validate().unwrap_err().to_string(),
                    invalid(MAIN, &format!("invalid TOML: {error}")).to_string(),
                    "{content:?}"
                );
            }
        }

        #[test]
        fn malformed_toml_keeps_the_stable_rejection_boundary() {
            for text in ["schema_version=2\nfiles=[\n", "schema_version=2\n[bad\n"] {
                let mut snapshot = Snapshot::default();
                snapshot.documents.insert(MAIN.into(), text.into());
                snapshot
                    .links
                    .insert("D5/Alias.lean".into(), "Test.lean".into());
                let error = snapshot.validate().unwrap_err().to_string();
                assert!(error.starts_with(
                    "non-regular repository entry: Invalid FILEMAP at Meta/FILEMAP.toml: invalid TOML:"
                ));
            }
        }

        #[test]
        fn link_text_and_referent_must_match_the_snapshot() -> Result<()> {
            let mut snapshot = Snapshot::default();
            let link = "D5/Alias.lean";
            snapshot.documents.insert(MAIN.into(), format!("schema_version = 2\n\n[[files]]\npattern = \"{link}\"\nruntime_disposition = \"committed-source\"\nsymlink = {{ target = \"Test.lean\", kind = \"file\" }}\n"));
            snapshot.links.insert(link.into(), "Test.lean".into());
            assert!(snapshot.validate().is_err());
            snapshot.regular.insert("D5/Test.lean".into());
            snapshot.validate()?;
            snapshot.links.insert(link.into(), "Other.lean".into());
            assert!(snapshot.validate().is_err());
            assert_eq!(
                referent(link, "../Other/Source.lean").as_deref(),
                Some("Other/Source.lean")
            );
            assert_eq!(referent(link, "../../outside"), None);
            assert!(resolve(link, "../.git/index", false).is_err());
            Ok(())
        }
    }
}
