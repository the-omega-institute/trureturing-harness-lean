//! Compact JSON encoding for compiler publication and checkpoints.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use serde_json::Value;

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg_attr(verus_keep_ghost, verus_spec(escape => ensures escape == (codepoint >= 0x7f)))]
fn needs_ascii_escape(codepoint: u32) -> bool {
    codepoint >= 0x7f
}

#[cfg(not(verus_keep_ghost))]
// Python's compact JSON encodes non-ASCII scalars as UTF-16 escape sequences.
pub(crate) fn wire_json(value: &Value) -> Result<String> {
    let serialized = serde_json::to_string(value)?;
    let mut encoded = String::with_capacity(serialized.len());
    for character in serialized.chars() {
        if needs_ascii_escape(character as u32) {
            use std::fmt::Write;
            for word in character.encode_utf16(&mut [0; 2]) {
                write!(encoded, "\\u{word:04x}")?;
            }
        } else {
            encoded.push(character);
        }
    }
    Ok(encoded)
}
