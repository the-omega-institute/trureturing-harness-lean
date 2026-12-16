//! Project selected Golden records from the already validated report.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, serde::Serialize))]
enum Truth {
    Open,
    Tail,
    Closed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Truth::Open => frontier || task || sorry,
    Truth::Tail => !frontier && !task && !sorry && (assumption || axiom || nonstandard),
    Truth::Closed => !frontier && !task && !sorry && !assumption && !axiom && !nonstandard,
}))]
fn classify(
    frontier: bool,
    task: bool,
    sorry: bool,
    assumption: bool,
    axiom: bool,
    nonstandard: bool,
) -> Truth {
    if frontier || task || sorry {
        Truth::Open
    } else if assumption || axiom || nonstandard {
        Truth::Tail
    } else {
        Truth::Closed
    }
}

#[cfg(not(verus_keep_ghost))]
pub use stream::project;
#[cfg(not(verus_keep_ghost))]
pub(crate) use stream::{Declaration, Module};

#[cfg(not(verus_keep_ghost))]
mod stream {
    use super::{classify, Truth};
    use crate::material::{append, digest};
    use serde::{Deserialize, Serialize};
    use sha2::{Digest, Sha256};
    use std::io::{BufRead, Write};

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Module {
        pub path: String,
        pub source: String,
        #[serde(default)]
        pub imports: Vec<String>,
        pub declarations: Vec<Declaration>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Declaration {
        pub name_key: String,
        pub kind: String,
        pub statement_id: String,
        pub include_in_statement: bool,
        pub axioms: Vec<String>,
        #[serde(default)]
        pub type_sha256: String,
    }

    #[derive(Serialize)]
    struct Entry {
        declaration_name_key: String,
        kind: String,
    }

    #[derive(Serialize)]
    struct Projection {
        path: String,
        state: Truth,
        statement_id: String,
        declarations: Vec<Entry>,
    }

    fn word(byte: u8) -> bool {
        byte.is_ascii_alphanumeric() || byte == b'_'
    }

    // Match the ledger's ASCII identifier boundaries and Unicode whitespace.
    fn task(source: &str) -> bool {
        source.match_indices("TASK").any(|(i, _)| {
            if i != 0 && word(source.as_bytes()[i - 1]) {
                return false;
            }
            let rest = &source[i + 4..];
            let trimmed = rest.trim_start();
            if rest.len() == trimmed.len() {
                return false;
            }
            let Some(index) = trimmed.strip_prefix('D') else {
                return false;
            };
            let suffix = index.trim_start_matches(|c: char| c.is_ascii_digit());
            if suffix.len() == index.len() {
                return false;
            }
            let Some(digits) = suffix.strip_prefix("-T") else {
                return false;
            };
            let bytes = digits.as_bytes();
            bytes.len() >= 4
                && bytes[..4].iter().all(u8::is_ascii_digit)
                && !bytes.get(4).is_some_and(|b| word(*b))
        })
    }

    impl Module {
        pub(crate) fn closed_statement(&self) -> Result<String, String> {
            let projected = projection(self)?;
            match projected.state {
                Truth::Closed => Ok(projected.statement_id),
                Truth::Open => Err(format!(
                    "module {} has TruthState=Open, expected Closed",
                    self.path
                )),
                Truth::Tail => Err(format!(
                    "module {} has TruthState=Tail, expected Closed",
                    self.path
                )),
            }
        }
    }

    fn projection(row: &Module) -> Result<Projection, String> {
        let path = row.path.clone();
        if path != "Trureturing.lean" && !(path.starts_with("D5/") && path.ends_with(".lean")) {
            return Err(format!("not a managed Lean module: {path}"));
        }
        let declarations = &row.declarations;
        let state = classify(
            path.contains("/X_Frontier/"),
            task(&row.source),
            declarations
                .iter()
                .any(|d| d.axioms.iter().any(|a| a == "sorryAx")),
            path.contains("/X_Assumptions/"),
            declarations.iter().any(|d| d.kind == "axiom"),
            declarations
                .iter()
                .any(|d| d.axioms.iter().any(|a| !crate::state::standard_axiom(a))),
        );
        let mut declarations: Vec<_> = declarations
            .iter()
            .filter(|d| d.include_in_statement)
            .collect();
        declarations.sort_by(|a, b| {
            a.name_key
                .encode_utf16()
                .cmp(b.name_key.encode_utf16())
                .then_with(|| a.kind.encode_utf16().cmp(b.kind.encode_utf16()))
                .then_with(|| a.statement_id.cmp(&b.statement_id))
        });
        let mut hash = Sha256::new_with_prefix(b"trureturing:statement:v1\0");
        hash.update(br#"{"declarations": ["#);
        let mut entries = Vec::with_capacity(declarations.len());
        for d in declarations.drain(..) {
            if !crate::state::address(&d.statement_id) {
                return Err("invalid declaration statement address".into());
            }
            if !entries.is_empty() {
                hash.update(b", ");
            }
            hash.update(br#"{"kind": ""#);
            append(&mut hash, &d.kind);
            hash.update(br#"", "name_key": ""#);
            append(&mut hash, &d.name_key);
            hash.update(br#"", "statement_id": ""#);
            hash.update(&d.statement_id);
            hash.update(br#""}"#);
            entries.push(Entry {
                declaration_name_key: d.name_key.clone(),
                kind: d.kind.clone(),
            });
        }
        hash.update(br#"], "module_path": ""#);
        append(&mut hash, &path);
        hash.update(b"\", \"schema\": \"module-statement-v1\"}\n");
        Ok(Projection {
            path,
            state,
            statement_id: digest(hash),
            declarations: entries,
        })
    }

    pub fn project(reader: impl BufRead, writer: impl Write) -> Result<(), String> {
        let mut records = Vec::new();
        for line in reader.lines() {
            let line = line.map_err(|e| e.to_string())?;
            let row = serde_json::from_str(&line).map_err(|e| e.to_string())?;
            records.push(projection(&row)?);
        }
        serde_json::to_writer(writer, &records).map_err(|e| e.to_string())
    }

    #[test]
    fn task_boundaries() {
        for text in [
            "TASK D1-T1234",
            "/- TASK\u{2003}D10-T0001 -/",
            "xTASK TASK\nD0-T0000!",
        ] {
            assert!(task(text), "{text}");
        }
        for text in [
            "TASKD0-T0000",
            "_TASK D1-T0000",
            "TASK D-T1234",
            "TASK D2-T9999_",
            "TASK D2-T00000",
        ] {
            assert!(!task(text), "{text}");
        }
    }
}
