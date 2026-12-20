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
pub(crate) use runtime::Snapshot;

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

    fn literal(part: &str) -> bool {
        !matches!(part, "" | "." | "..")
            && !part.contains(['*', '?', '[', ']', ':', '\\'])
            && !part.chars().any(|c| c.is_control() || c.is_whitespace())
            && !part.eq_ignore_ascii_case(".git")
            && !part.eq_ignore_ascii_case(".lake")
    }

    fn resolve(path: &str, value: &str, directory: bool) -> Result<String> {
        let invalid = || {
            reject(
                path,
                "symlink target must be a canonical relative path within the repository",
            )
        };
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
        if target.is_empty()
            || target == path
            || target.starts_with(&format!("{path}/"))
            || directory && path.starts_with(&format!("{target}/"))
            || [path, &target]
                .iter()
                .any(|p| p.starts_with("Meta/FILEMAP.") && p.ends_with(".toml"))
            || MAIN.starts_with(&format!("{path}/"))
        {
            return Err(invalid());
        }
        Ok(target)
    }

    impl Snapshot {
        fn policy(&self, path: &str) -> Result<Value> {
            let text = self.documents.get(path).ok_or_else(|| {
                reject(
                    path,
                    if path == MAIN {
                        "a plain FILEMAP must be present in the same snapshot"
                    } else {
                        "a plain included FILEMAP must be present in the same snapshot"
                    },
                )
            })?;
            if text.starts_with('\u{feff}') || text.contains('\r') || !text.ends_with('\n') {
                return Err(reject(path, "invalid FILEMAP bytes"));
            }
            let policy: Value = toml::from_str(text)?;
            if !matches!(
                policy.get("schema_version").and_then(Value::as_integer),
                Some(2..=6)
            ) {
                return Err(reject(
                    path,
                    "symlink declarations require schema_version 2, 3, 4, 5 or 6",
                ));
            }
            Ok(policy)
        }

        pub(crate) fn validate(&self) -> Result<()> {
            if self.links.is_empty() {
                return Ok(());
            }
            let root = self.policy(MAIN)?;
            let mut docs = Vec::new();
            if let Some(includes) = root.get("include") {
                let mut previous = "";
                for include in includes.as_array().ok_or("invalid FILEMAP includes")? {
                    let name = include.as_str().ok_or("invalid FILEMAP name")?;
                    if !name.starts_with("FILEMAP.")
                        || !name.ends_with(".toml")
                        || name.contains('/')
                        || name <= previous
                    {
                        return Err(reject(MAIN, "invalid FILEMAP includes"));
                    }
                    let doc = self.policy(&format!("Meta/{name}"))?;
                    if doc.get("include").is_some()
                        || doc.get("schema_version") != root.get("schema_version")
                    {
                        return Err(reject(name, "invalid included FILEMAP"));
                    }
                    docs.push(doc);
                    previous = name;
                }
            }
            docs.push(root);
            let mut patterns = Vec::new();
            let mut declarations = BTreeMap::new();
            for doc in &docs {
                if doc.get("files").is_none() && doc.get("include").is_some() {
                    continue;
                }
                for entry in doc
                    .get("files")
                    .and_then(Value::as_array)
                    .ok_or("missing FILEMAP files")?
                {
                    let path = entry
                        .get("pattern")
                        .and_then(Value::as_str)
                        .ok_or("file pattern must be a string")?;
                    patterns.push((path, entry.get("exclude")));
                    if let Some(link) = entry.get("symlink") {
                        let target = link
                            .get("target")
                            .and_then(Value::as_str)
                            .ok_or("missing link target")?;
                        let dir = match link.get("kind").and_then(Value::as_str) {
                            Some("file") => false,
                            Some("directory") => true,
                            _ => return Err(reject(path, "invalid symlink kind")),
                        };
                        if entry.get("runtime_disposition").and_then(Value::as_str)
                            != Some("committed-source")
                            || link.as_table().is_none_or(|t| t.len() != 2)
                            || declarations
                                .insert(path, (target, resolve(path, target, dir)?, dir))
                                .is_some()
                        {
                            return Err(reject(path, "invalid symlink declaration"));
                        }
                    }
                }
            }

            for path in declarations.keys() {
                let mut count = 0;
                for (pattern, exclude) in &patterns {
                    if !matches_glob(pattern, path)? {
                        continue;
                    }
                    let mut excluded = false;
                    if let Some(rules) = exclude {
                        for rule in rules.as_array().ok_or("invalid FILEMAP exclusion")? {
                            excluded |= matches_glob(
                                rule.as_str().ok_or("invalid FILEMAP exclusion")?,
                                path,
                            )?;
                        }
                    }
                    if !excluded {
                        count += 1;
                    }
                }
                if count != 1 {
                    return Err(reject(
                        path,
                        "symlink path must match exactly one FILEMAP entry",
                    ));
                }
            }
            for (path, value) in &self.links {
                let Some((_, target, dir)) = declarations
                    .get(path.as_str())
                    .filter(|(expected, _, _)| *expected == value)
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
                if *dir {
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
            assert!(resolve(link, "../../outside", false).is_err());
            assert!(resolve(link, "../.git/index", false).is_err());
            Ok(())
        }
    }
}
