//! Read-only frozen state shared by the public writer and the private reader.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub enum Membership {
    Present,
    Absent,
    Failed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Membership::Present => readable && found && valid,
    Membership::Absent => readable && !found && !valid,
    Membership::Failed => !readable || found != valid,
}))]
pub fn state_membership(readable: bool, found: bool, valid: bool) -> Membership {
    match (readable, found, valid) {
        (true, true, true) => Membership::Present,
        (true, false, false) => Membership::Absent,
        _ => Membership::Failed,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures match answer {
    Membership::Present => code == 0,
    Membership::Absent => code == 1,
    Membership::Failed => code == 2,
}))]
pub fn status(answer: Membership) -> i32 {
    match answer {
        Membership::Present => 0,
        Membership::Absent => 1,
        Membership::Failed => 2,
    }
}

// Only a successful miss may bypass record validation and report absence.
#[cfg_attr(verus_keep_ghost, verus_spec(answer =>
    requires read.requires(()),
    ensures match visible {
        Err(_) => answer == Membership::Failed,
        Ok(false) => answer == Membership::Absent,
        Ok(true) => read.ensures((), answer),
    },
))]
fn selected<E>(visible: Result<bool, E>, read: impl Fn() -> Membership) -> Membership {
    match visible {
        Err(_) => Membership::Failed,
        Ok(false) => Membership::Absent,
        Ok(true) => read(),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod record {
    use super::{state_membership, Membership};
    use serde::{Deserialize, Serialize};
    use std::fs;
    use std::io::{self, Write};
    use std::path::Path;

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Record {
        pub(crate) statement_id: String,
        pub(crate) declarations: Vec<Declaration>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Declaration {
        pub(crate) declaration_name_key: String,
        pub(crate) kind: String,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(crate) libraries: Option<Vec<String>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(crate) axioms: Option<Vec<String>>,
        #[serde(skip_serializing_if = "Option::is_none")]
        pub(crate) strict_omega: Option<Measurement>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Measurement {
        declaration_name_key: String,
        kind: String,
        statement_type_address: String,
        pub(crate) official_statement_type_address: String,
        libraries: Vec<String>,
        axioms: Vec<String>,
    }

    pub(crate) fn address(s: &str) -> bool {
        s.strip_prefix("sha256:").is_some_and(|hex| {
            hex.len() == 64
                && hex
                    .bytes()
                    .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
        })
    }

    // Lean names nest from the last component inward. String lengths count UTF-8 bytes.
    fn name(key: &str) -> bool {
        let mut rest = key;
        let mut tags = Vec::new();
        while rest.starts_with("ns(") || rest.starts_with("nn(") {
            if tags.len() == 256 {
                return false;
            }
            tags.push(rest.starts_with("ns("));
            rest = &rest[3..];
        }
        if tags.is_empty() || !rest.starts_with("n0") {
            return false;
        }
        rest = &rest[2..];
        for string in tags.into_iter().rev() {
            let Some(part) = rest.strip_prefix(',') else {
                return false;
            };
            let digits = part.bytes().take_while(u8::is_ascii_digit).count();
            if digits == 0 || digits > 1 && part.starts_with('0') {
                return false;
            }
            rest = &part[digits..];
            if string {
                let Ok(length) = part[..digits].parse::<usize>() else {
                    return false;
                };
                let Some(suffix) = rest.strip_prefix(':').and_then(|s| s.get(length..)) else {
                    return false;
                };
                rest = suffix;
            }
            let Some(next) = rest.strip_prefix(')') else {
                return false;
            };
            rest = next;
        }
        rest.is_empty()
    }

    fn ordered(values: &[String]) -> bool {
        values
            .iter()
            .all(|s| !s.trim().is_empty() && !s.chars().any(char::is_control))
            && values
                .windows(2)
                .all(|pair| pair[0].encode_utf16().cmp(pair[1].encode_utf16()).is_lt())
    }

    pub(crate) fn standard_axiom(name: &str) -> bool {
        matches!(name, "Classical.choice" | "Quot.sound" | "propext")
    }

    fn admitted(axioms: &[String]) -> bool {
        ordered(axioms) && axioms.iter().all(|s| standard_axiom(s))
    }

    impl Declaration {
        pub(crate) fn valid(&self) -> bool {
            name(&self.declaration_name_key)
                && matches!(
                    self.kind.as_str(),
                    "axiom"
                        | "constructor"
                        | "def"
                        | "inductive"
                        | "opaque"
                        | "quotient"
                        | "recursor"
                        | "theorem"
                )
                && self.libraries.as_deref().is_none_or(ordered)
                && self
                    .axioms
                    .as_deref()
                    .is_none_or(|a| admitted(a) && (a.len() < 3 || self.libraries.is_some()))
                && self.strict_omega.as_ref().is_none_or(|m| {
                    self.libraries.is_some()
                        && self.axioms.is_some()
                        && m.declaration_name_key == self.declaration_name_key
                        && m.kind == self.kind
                        && address(&m.statement_type_address)
                        && address(&m.official_statement_type_address)
                        && ordered(&m.libraries)
                        && admitted(&m.axioms)
                })
        }
    }

    // FrozenStateRecord.Encode uses the default System.Text.Json encoder.
    struct GoldenJson;

    impl serde_json::ser::Formatter for GoldenJson {
        fn write_string_fragment<W: ?Sized + Write>(
            &mut self,
            w: &mut W,
            s: &str,
        ) -> io::Result<()> {
            for unit in s.encode_utf16() {
                if (0x20..=0x7e).contains(&unit) && !b"&'<>+\x60".contains(&(unit as u8)) {
                    w.write_all(&[unit as u8])?;
                } else {
                    write!(w, "\\u{unit:04X}")?;
                }
            }
            Ok(())
        }

        fn write_char_escape<W: ?Sized + Write>(
            &mut self,
            w: &mut W,
            escape: serde_json::ser::CharEscape,
        ) -> io::Result<()> {
            if matches!(escape, serde_json::ser::CharEscape::Quote) {
                w.write_all(br"\u0022")
            } else {
                serde_json::ser::CompactFormatter.write_char_escape(w, escape)
            }
        }
    }

    pub(crate) fn decode(bytes: &[u8]) -> Option<Record> {
        let record = serde_json::from_slice::<Record>(bytes).ok()?;
        if !address(&record.statement_id)
            || !record.declarations.iter().all(Declaration::valid)
            || !record.declarations.windows(2).all(|pair| {
                let [a, b] = pair else { return false };
                a.declaration_name_key
                    .encode_utf16()
                    .cmp(b.declaration_name_key.encode_utf16())
                    .then_with(|| a.kind.cmp(&b.kind))
                    .is_lt()
            })
        {
            return None;
        }
        (encode(&record).ok()? == bytes).then_some(record)
    }

    pub(crate) fn encode(record: &Record) -> Result<Vec<u8>, serde_json::Error> {
        let mut encoded = Vec::new();
        record.serialize(&mut serde_json::Serializer::with_formatter(
            &mut encoded,
            GoldenJson,
        ))?;
        encoded.push(b'\n');
        Ok(encoded)
    }

    pub(crate) fn valid(bytes: &[u8]) -> bool {
        decode(bytes).is_some()
    }

    pub(crate) fn relative_path(module: &str) -> io::Result<String> {
        let Some(stem) = module.strip_suffix(".lean") else {
            return Err(io::Error::other("expected Lean module"));
        };
        if !stem
            .split('/')
            .all(|s| crate::frozen_path::module_segment(s.as_bytes()))
        {
            return Err(io::Error::other("invalid module path"));
        }
        Ok(format!("Golden/Frozen/state/{module}.json"))
    }

    pub(crate) fn read(root: &Path, module: &str) -> io::Result<Option<Vec<u8>>> {
        let relative = relative_path(module)?;
        let mut path = root.to_path_buf();
        for part in Path::new(&relative).components() {
            path.push(part);
            let metadata = match fs::symlink_metadata(&path) {
                Ok(m) => m,
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
                Err(e) => return Err(e),
            };
            if path == root.join(&relative) {
                if !metadata.is_file() {
                    return Err(io::Error::other("expected a regular state file"));
                }
            } else if !metadata.is_dir() {
                return Err(io::Error::other("expected a plain directory"));
            }
        }
        fs::read(path).map(Some)
    }

    pub fn membership(root: &Path, module: &str) -> Membership {
        let outcome = match read(root, module) {
            Ok(Some(bytes)) => state_membership(true, true, valid(&bytes)),
            Ok(None) => state_membership(true, false, false),
            Err(error) => {
                eprintln!("LEDGER_FROZEN_INVALID {module}: {error}");
                return state_membership(false, false, false);
            }
        };
        if matches!(outcome, Membership::Failed) {
            eprintln!("LEDGER_FROZEN_INVALID malformed Golden state for {module}");
        }
        outcome
    }

    // The command queries Git-visible records. The writer also uses membership
    // directly to check an on-disk record before and after its own writes.
    pub fn query(module: &std::ffi::OsStr) -> Membership {
        let Some((module, path)) = module
            .to_str()
            .and_then(|m| relative_path(m).ok().map(|path| (m, path)))
        else {
            eprintln!("USAGE: StrataLint ledger-frozen --target D5/.../*.lean");
            return Membership::Failed;
        };
        let literal = format!(":(literal){path}");
        let visible = crate::git_inventory::inventory(&[&literal], false)
            .map(|entries| entries.contains_key(&path))
            .inspect_err(|e| eprintln!("LEDGER_FROZEN_INVALID {e}"));
        super::selected(visible, || membership(Path::new("."), module))
    }
}
