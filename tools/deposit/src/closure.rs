//! Validate the scoped report before the ledger consumes its declarations.
//! Axiom allowlisting belongs to admission, not to this structural check.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
enum Verdict {
    Missing,
    MissingReport,
    Unread,
    Malformed,
    Accepted,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Verdict::Missing => !present,
    Verdict::MissingReport => present && !reported,
    Verdict::Unread => present && reported && !read,
    Verdict::Malformed => present && reported && read && (!imports || !declarations),
    Verdict::Accepted => present && reported && read && imports && declarations,
}))]
fn classify(
    present: bool,
    reported: bool,
    read: bool,
    imports: bool,
    declarations: bool,
) -> Verdict {
    if !present {
        Verdict::Missing
    } else if !reported {
        Verdict::MissingReport
    } else if !read {
        Verdict::Unread
    } else if !imports || !declarations {
        Verdict::Malformed
    } else {
        Verdict::Accepted
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use stream::{check, parse, Report, ReportModule};

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (module_order && import_order && error_order && declarations)
))]
fn ordered(module_order: bool, import_order: bool, error_order: bool, declarations: bool) -> bool {
    module_order && import_order && error_order && declarations
}

#[cfg(not(verus_keep_ghost))]
mod stream {
    use super::{classify, Verdict};
    use crate::state::address;
    use serde::Deserialize;
    use std::io::BufRead;

    // A flattened map forces object decoding. Positional arrays cannot stand in for records.
    type Extra = std::collections::BTreeMap<String, serde::de::IgnoredAny>;
    #[derive(Deserialize)]
    pub(crate) struct Report {
        #[serde(flatten)]
        extra: Extra,
        pub schema: String,
        pub modules: Vec<ReportModule>,
    }

    #[derive(Deserialize)]
    pub(crate) struct ReportModule {
        #[serde(flatten)]
        extra: Extra,
        pub module: String,
        pub source_path: String,
        pub source_sha256: String,
        pub imports: Vec<String>,
        pub declarations: Vec<ReportDeclaration>,
        #[serde(default)]
        information_registration_errors: Vec<String>,
        #[serde(rename = "information_templates")]
        _templates: Option<serde::de::IgnoredAny>,
        pub utility_refutation: Option<Refutation>,
    }

    #[derive(Deserialize)]
    pub(crate) struct Refutation {
        #[serde(flatten)]
        pub extra: Extra,
        pub claim_gid: String,
        pub result_gid: String,
        pub claim_source_path: String,
        pub claim_source_sha256: String,
        pub is_closed_negation: bool,
    }

    #[derive(Deserialize)]
    pub(crate) struct ReportDeclaration {
        #[serde(flatten)]
        extra: Extra,
        pub name: String,
        pub kind: String,
        pub include_in_statement: bool,
        pub name_key: String,
        pub type_sha256: String,
        pub statement_id: String,
        pub axioms: Vec<String>,
    }

    fn before(left: &str, right: &str) -> bool {
        left.encode_utf16().cmp(right.encode_utf16()).is_lt()
    }

    fn sorted(names: &[String]) -> bool {
        names.windows(2).all(|pair| before(&pair[0], &pair[1]))
    }

    pub(crate) fn parse(bytes: &[u8]) -> Result<Report, String> {
        if !crate::canonical::check(bytes) {
            return Err("Raw Lean report bytes are not canonical JSON.".into());
        }
        let report: Report = serde_json::from_slice(bytes).map_err(|e| e.to_string())?;
        if !report.extra.is_empty()
            || !matches!(
                report.schema.as_str(),
                "stratalint-scoped-lean-report-v2" | "stratalint-scoped-lean-report-facts-v1"
            )
        {
            return Err("Lean report schema must be stratalint-scoped-lean-report-v2.".into());
        }
        let mut previous = None;
        for row in &report.modules {
            let decls = &row.declarations;
            let valid = decls
                .windows(2)
                .all(|d| before(&d[0].name_key, &d[1].name_key))
                && decls.iter().all(|d| {
                    d.extra.is_empty()
                        && address(&d.statement_id)
                        && address(&d.type_sha256)
                        && sorted(&d.axioms)
                });
            if !row.extra.is_empty()
                || !super::ordered(
                    previous.is_none_or(|name| before(name, &row.module)),
                    sorted(&row.imports),
                    sorted(&row.information_registration_errors),
                    valid,
                )
            {
                return Err(format!(
                    "invalid addresses or unordered scoped report entries for {}",
                    row.module
                ));
            }
            previous = Some(row.module.as_str());
        }
        Ok(report)
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Declaration {
        name: String,
        name_key: String,
        kind: String,
        type_sha256: String,
        statement_id: Option<String>,
        axioms: Vec<String>,
    }

    // A full publication iterates source paths, including ones with no report row.
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Publication {
        path: String,
        present: bool,
        read: bool,
        report: Option<PublicationReport>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct PublicationReport {
        imports: Vec<String>,
        declarations: Vec<Declaration>,
    }

    impl ReportModule {
        pub(crate) fn validate_closure(&self) -> Result<(), String> {
            let valid = self.declarations.iter().all(|d| {
                populated(&d.name)
                    && populated(&d.name_key)
                    && populated(&d.kind)
                    && d.axioms.iter().all(|name| populated(name))
            });
            if classify(
                true,
                true,
                true,
                self.imports.iter().all(|name| populated(name)),
                valid,
            ) != Verdict::Accepted
            {
                return Err(format!(
                    "Lean environment report is malformed for {}.",
                    self.source_path
                ));
            }
            Ok(())
        }
    }

    fn populated(value: &str) -> bool {
        !value.trim().is_empty()
    }

    fn valid(row: &Declaration) -> bool {
        populated(&row.name)
            && populated(&row.name_key)
            && populated(&row.kind)
            && address(&row.type_sha256)
            && row.statement_id.as_deref().is_none_or(address)
            && row.axioms.iter().all(|name| populated(name))
    }

    pub fn check(reader: impl BufRead) -> Result<usize, String> {
        let mut count = 0;
        for line in reader.lines() {
            let line = line.map_err(|e| e.to_string())?;
            let row: Publication = serde_json::from_str(&line).map_err(|e| e.to_string())?;
            let path = row.path;
            let report = row.report.as_ref();
            let verdict = classify(
                row.present,
                report.is_some(),
                row.read,
                report.is_some_and(|r| r.imports.iter().all(|name| populated(name))),
                report.is_some_and(|r| r.declarations.iter().all(valid)),
            );
            match verdict {
                Verdict::Missing => {
                    return Err(format!(
                        "Lean environment report source is missing for {path}."
                    ))
                }
                Verdict::MissingReport => {
                    return Err(format!("Lean environment report is missing for {path}."))
                }
                Verdict::Unread => {
                    return Err(format!("Lean source bytes are unavailable for {path}."))
                }
                Verdict::Malformed => {
                    return Err(format!("Lean environment report is malformed for {path}."))
                }
                Verdict::Accepted => count += 1,
            }
        }
        Ok(count)
    }

    #[test]
    fn scoped_reports_require_exact_fields_valid_addresses_and_ordinal_order() {
        let hash = format!("sha256:{}", "a".repeat(64));
        let declaration = format!(
            r#"{{"axioms": ["a", "z"], "include_in_statement": true, "kind": "theorem", "name": "x", "name_key": "\uD800\uDC00", "statement_id": "{hash}", "type_sha256": "{hash}"}}"#
        );
        let later = declaration.replace(r"\uD800\uDC00", r"\uE000");
        let first = format!(
            r#"{{"declarations": [{declaration}, {later}], "imports": ["Init"], "module": "D5.A", "source_path": "D5/A.lean", "source_sha256": "{hash}"}}"#
        );
        let last = format!(
            r#"{{"declarations": [], "imports": ["Init"], "information_registration_errors": ["a"], "information_templates": {{}}, "module": "D5.B", "source_path": "D5/B.lean", "source_sha256": "{hash}"}}"#
        );
        let doc = format!("{{\"modules\": [{first}, {last}], \"schema\": \"stratalint-scoped-lean-report-v2\"}}\n");
        for schema in [
            "stratalint-scoped-lean-report-v2",
            "stratalint-scoped-lean-report-facts-v1",
        ] {
            let input = doc.replace("stratalint-scoped-lean-report-v2", schema);
            let report = parse(input.as_bytes()).unwrap();
            assert_eq!(report.modules.len(), 2);
            for row in report.modules {
                row.validate_closure().unwrap();
            }
        }
        for invalid in [
            doc.replace(
                "stratalint-scoped-lean-report-v2",
                "stratalint-raw-lean-report-v4",
            ),
            doc.replace(&last, &first),
            doc.replace(&format!("{first}, {last}"), &format!("{last}, {first}")),
            doc.replace(r#"["Init"]"#, r#"["z", "a"]"#),
            doc.replace(r#"["a"]"#, r#"["a", "a"]"#),
            doc.replace(
                &first,
                &format!("{}, \"unknown\": null}}", first.trim_end_matches('}')),
            ),
            doc.replace(
                &format!("{declaration}, {later}"),
                &format!("{later}, {declaration}"),
            ),
            doc.replace(&later, &declaration),
            doc.replace(r#""include_in_statement": true, "#, ""),
            doc.replace(&format!("\"statement_id\": \"{hash}\", "), ""),
            doc.replace(
                &declaration,
                &format!(r#"["x", "theorem", true, "key", "{hash}", "{hash}", []]"#),
            ),
            doc.replace(r#""theorem""#, "1"),
            doc.replace(
                &declaration,
                &format!("{}, \"unknown\": null}}", declaration.trim_end_matches('}')),
            ),
            doc.replace(
                &format!("\"type_sha256\": \"{hash}\""),
                &format!("\"type_sha256\": \"{}\"", hash.to_uppercase()),
            ),
            doc.replace(
                &format!("\"statement_id\": \"{hash}\""),
                &format!("\"statement_id\": \"{}\"", &hash[..70]),
            ),
            doc.replace(r#"["a", "z"]"#, r#"["z", "a"]"#),
            doc.replace(r#"["a", "z"]"#, r#"["a", "a"]"#),
        ] {
            assert!(crate::canonical::check(invalid.as_bytes()), "{invalid}");
            assert!(parse(invalid.as_bytes()).is_err(), "{invalid}");
        }
        for (key, value) in [
            ("imports", serde_json::json!(["\u{a0}"])),
            ("name", serde_json::json!("")),
            ("kind", serde_json::json!(" ")),
            ("name_key", serde_json::json!("\t")),
            ("axioms", serde_json::json!(["\u{2003}"])),
        ] {
            let mut row: serde_json::Value = serde_json::from_str(&first).unwrap();
            if key == "imports" {
                row[key] = value;
            } else {
                row["declarations"][0][key] = value;
            }
            assert!(serde_json::from_value::<ReportModule>(row)
                .unwrap()
                .validate_closure()
                .is_err());
        }
    }
}
