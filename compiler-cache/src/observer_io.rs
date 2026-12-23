//! Shared JSON encoding and observation protocol for the cache and publication commands.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::io::{BufRead, Write};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg_attr(verus_keep_ghost, verus_spec(escape => ensures escape == (codepoint >= 0x7f)))]
fn needs_ascii_escape(codepoint: u32) -> bool {
    codepoint >= 0x7f
}

#[cfg(not(verus_keep_ghost))]
// Python's compact JSON encodes non-ASCII scalars as UTF-16 escape sequences.
pub(crate) fn wire_json(value: &Value) -> Result<String> {
    Ok(ascii_json(&serde_json::to_string(value)?))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn ascii_json(serialized: &str) -> String {
    let mut encoded = String::with_capacity(serialized.len());
    for character in serialized.chars() {
        if needs_ascii_escape(character as u32) {
            use std::fmt::Write;
            for word in character.encode_utf16(&mut [0; 2]) {
                write!(encoded, "\\u{word:04x}").expect("writing to a String");
            }
        } else {
            encoded.push(character);
        }
    }
    encoded
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn receive(reader: &mut impl BufRead) -> Result<Value> {
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line)? == 0 {
            return Err("cache observation stream closed".into());
        }
        let value: Value = serde_json::from_str(&line)?;
        if let Some(log) = value.get("log").and_then(Value::as_str) {
            print!("{log}");
            std::io::stdout().flush()?;
        } else {
            return Ok(value);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn send(writer: &mut impl Write, value: &Value) -> Result<()> {
    serde_json::to_writer(&mut *writer, value)?;
    writeln!(writer)?;
    writer.flush()?;
    Ok(())
}
