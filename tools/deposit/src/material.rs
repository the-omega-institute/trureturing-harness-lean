//! Verify each statement in bounded chunks, from a ZIP member or a framed stream.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
enum Verdict {
    Address,
    Declaration,
    Accept,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    Verdict::Address => !address,
    Verdict::Declaration => address && !declaration,
    Verdict::Accept => address && declaration,
}))]
fn classify(address: bool, declaration: bool) -> Verdict {
    if !address {
        Verdict::Address
    } else if !declaration {
        Verdict::Declaration
    } else {
        Verdict::Accept
    }
}

#[cfg(not(verus_keep_ghost))]
pub use stream::check;
#[cfg(not(verus_keep_ghost))]
pub(crate) use stream::{append, digest, encode, verify, Header};

#[cfg(not(verus_keep_ghost))]
mod stream {
    use super::{classify, Verdict};
    use serde::Deserialize;
    use sha2::{Digest, Sha256};
    use std::io::{BufRead, Read};
    use unicode_general_category::{get_general_category, GeneralCategory::*};

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Header {
        pub path: String,
        pub kind: String,
        pub name_key: String,
        pub address: String,
        pub statement_id: String,
        pub length: u32,
    }

    // Match StructuredCanonicalWriter's relaxed UTF-8 JSON, including
    // uppercase UTF-16 escapes for supplementary and blocked scalars.
    pub(crate) fn encode(text: &str, mut emit: impl FnMut(&[u8])) {
        let mut start = 0;
        for (i, c) in text.char_indices() {
            let escaped = match c {
                '"' => r#"\""#,
                '\\' => r"\\",
                '\n' => r"\n",
                '\r' => r"\r",
                '\t' => r"\t",
                '\u{8}' => r"\b",
                '\u{c}' => r"\f",
                ' '..='~' => continue,
                _ if c.len_utf16() == 2
                    || c == '\u{feff}'
                    || matches!(
                        get_general_category(c),
                        Control
                            | SpaceSeparator
                            | LineSeparator
                            | ParagraphSeparator
                            | PrivateUse
                            | Unassigned
                    ) =>
                {
                    ""
                }
                _ => continue,
            };
            emit(&text.as_bytes()[start..i]);
            if escaped.is_empty() {
                for unit in c.encode_utf16(&mut [0; 2]) {
                    emit(format!("\\u{unit:04X}").as_bytes());
                }
            } else {
                emit(escaped.as_bytes());
            }
            start = i + c.len_utf8();
        }
        emit(&text.as_bytes()[start..]);
    }

    pub(crate) fn append(hash: &mut Sha256, text: &str) {
        encode(text, |piece| hash.update(piece));
    }

    pub(crate) fn digest(hash: Sha256) -> String {
        format!("sha256:{:x}", hash.finalize())
    }

    pub(crate) fn verify(
        reader: &mut impl Read,
        row: Header,
        buffer: &mut [u8],
    ) -> Result<(), String> {
        if row.length > i32::MAX as u32 {
            return Err("Lean statement material is too large".into());
        }
        let mut raw = Sha256::new_with_prefix(b"trureturing:statement:v1\0");
        let mut declaration = raw.clone();
        declaration.update(br#"{"declaration_name_key": ""#);
        append(&mut declaration, &row.name_key);
        declaration.update(br#"", "kind": ""#);
        append(&mut declaration, &row.kind);
        declaration.update(br#"", "module_path": ""#);
        append(&mut declaration, &row.path);
        declaration.update(br#"", "schema": "declaration-statement-v1", "statement_material": ""#);
        let mut remaining = row.length as usize;
        let mut carry = 0;
        while remaining != 0 {
            let len = remaining.min(buffer.len() - carry);
            let end = carry + len;
            reader
                .read_exact(&mut buffer[carry..end])
                .map_err(|e| e.to_string())?;
            raw.update(&buffer[carry..end]);
            remaining -= len;
            match std::str::from_utf8(&buffer[..end]) {
                Ok(text) => {
                    append(&mut declaration, text);
                    carry = 0;
                }
                Err(e) if e.error_len().is_none() && remaining != 0 => {
                    let valid = e.valid_up_to();
                    append(
                        &mut declaration,
                        std::str::from_utf8(&buffer[..valid]).unwrap(),
                    );
                    buffer.copy_within(valid..end, 0);
                    carry = end - valid;
                }
                Err(_) => {
                    return Err(format!(
                        "Lean statement material is not strict UTF-8 for {}.",
                        row.address
                    ))
                }
            }
        }
        declaration.update(b"\"}\n");
        match classify(
            digest(raw) == row.address,
            digest(declaration) == row.statement_id,
        ) {
            Verdict::Address => Err(format!(
                "Lean statement material hash mismatch for {}.",
                row.address
            )),
            Verdict::Declaration => Err(format!(
                "Scoped Lean report statement identity does not match material: {}:{}.",
                row.path, row.name_key
            )),
            Verdict::Accept => Ok(()),
        }
    }

    pub fn check(mut reader: impl BufRead) -> Result<usize, String> {
        let mut count = 0;
        let mut buffer = vec![0; 64 * 1024];
        let mut line = Vec::new();
        loop {
            line.clear();
            reader
                .read_until(b'\n', &mut line)
                .map_err(|e| e.to_string())?;
            if line.is_empty() {
                return Ok(count);
            }
            if line.pop() != Some(b'\n') {
                return Err("incomplete material header".into());
            }
            let row = serde_json::from_slice(&line).map_err(|e| e.to_string())?;
            verify(&mut reader, row, &mut buffer)?;
            count += 1;
        }
    }
}
