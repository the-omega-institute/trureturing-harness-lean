//! Validate the scoped report before the ledger consumes its declarations.
//! Axiom allowlisting belongs to admission, not to this structural check.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
enum Verdict {
    Missing,
    Unread,
    Malformed,
    Accepted,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Verdict::Missing => !present,
    Verdict::Unread => present && !read,
    Verdict::Malformed => present && read && (!imports || !declarations),
    Verdict::Accepted => present && read && imports && declarations,
}))]
fn classify(present: bool, read: bool, imports: bool, declarations: bool) -> Verdict {
    if !present {
        Verdict::Missing
    } else if !read {
        Verdict::Unread
    } else if !imports || !declarations {
        Verdict::Malformed
    } else {
        Verdict::Accepted
    }
}

#[cfg(not(verus_keep_ghost))]
pub use stream::check;

#[cfg(not(verus_keep_ghost))]
mod stream {
    use super::{classify, Verdict};
    use crate::state::address;
    use serde::Deserialize;
    use std::io::BufRead;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Declaration {
        name: String,
        name_key: String,
        kind: String,
        type_sha256: String,
        statement_id: String,
        axioms: Vec<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Module {
        path: String,
        present: bool,
        read: bool,
        imports: Vec<String>,
        declarations: Vec<Declaration>,
    }

    fn populated(value: &str) -> bool {
        !value.trim().is_empty()
    }

    fn valid(row: &Declaration) -> bool {
        populated(&row.name)
            && populated(&row.name_key)
            && populated(&row.kind)
            && address(&row.type_sha256)
            && address(&row.statement_id)
            && row.axioms.iter().all(|name| populated(name))
    }

    pub fn check(reader: impl BufRead) -> Result<usize, String> {
        let mut count = 0;
        for line in reader.lines() {
            let line = line.map_err(|e| e.to_string())?;
            let row: Module = serde_json::from_str(&line).map_err(|e| e.to_string())?;
            let path = row.path;
            let verdict = classify(
                row.present,
                row.read,
                row.imports.iter().all(|name| populated(name)),
                row.declarations.iter().all(valid),
            );
            match verdict {
                Verdict::Missing => {
                    return Err(format!(
                        "Lean environment report source is missing for {path}."
                    ))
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
}
