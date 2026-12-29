//! Canonical JSON shared by Inspector records and the input table.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(escape => ensures
    escape == (codepoint >= 0x10000),
))]
fn surrogate_pair(codepoint: u32) -> bool {
    codepoint > 0xffff
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::*;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use serde::Serialize;
    use serde_json::Value;
    use std::io::{self, Write};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // Python's canonical_json escapes supplementary scalars as uppercase UTF-16 pairs.
    pub(crate) struct Canonical;

    impl serde_json::ser::Formatter for Canonical {
        fn write_string_fragment<W: ?Sized + Write>(
            &mut self,
            w: &mut W,
            s: &str,
        ) -> io::Result<()> {
            let mut start = 0;
            for (offset, ch) in s.char_indices() {
                if super::surrogate_pair(ch as u32) {
                    w.write_all(&s.as_bytes()[start..offset])?;
                    for unit in ch.encode_utf16(&mut [0; 2]) {
                        write!(w, "\\u{unit:04X}")?;
                    }
                    start = offset + ch.len_utf8();
                }
            }
            w.write_all(&s.as_bytes()[start..])
        }

        // Only the opaque template lists can contain floating-point values.
        fn write_f64<W: ?Sized + Write>(&mut self, w: &mut W, number: f64) -> io::Result<()> {
            let text = format!("{number:?}");
            if let Some((mantissa, exp)) = text.split_once('e') {
                let power = exp.parse::<i32>().map_err(io::Error::other)?;
                write!(w, "{mantissa}e{power:+03}")
            } else {
                w.write_all(text.as_bytes())
            }
        }
    }

    // The original bytes are already valid JSON. For opaque template numbers,
    // recover the exact token at the canonical offset instead of rounding it
    // through serde_json's default float parser before comparing the report.
    // The offset can be wrong for a rejected input. Never write the token
    // back into the decoded row used for module diagnostics.
    pub(crate) fn encode(value: &Value, raw: &[u8], out: &mut Vec<u8>) -> Result<()> {
        match value {
            Value::Array(items) => {
                out.push(b'[');
                for (i, item) in items.iter().enumerate() {
                    if i != 0 {
                        out.extend_from_slice(b", ");
                    }
                    encode(item, raw, out)?;
                }
                out.push(b']');
            }
            Value::Object(fields) => {
                out.push(b'{');
                for (i, (key, item)) in fields.iter().enumerate() {
                    if i != 0 {
                        out.extend_from_slice(b", ");
                    }
                    key.serialize(&mut serde_json::Serializer::with_formatter(
                        &mut *out, Canonical,
                    ))?;
                    out.extend_from_slice(b": ");
                    encode(item, raw, out)?;
                }
                out.push(b'}');
            }
            Value::Number(_) if !raw.is_empty() => {
                let tail = raw.get(out.len()..).ok_or("noncanonical report number")?;
                let len = tail
                    .iter()
                    .take_while(|c| matches!(**c, b'0'..=b'9' | b'-' | b'+' | b'e' | b'E' | b'.'))
                    .count();
                let text = std::str::from_utf8(&tail[..len])?;
                if !text.contains(['e', 'E', '.']) {
                    if text == "-0" || text.is_empty() {
                        return Err("noncanonical report number".into());
                    }
                    out.extend_from_slice(text.as_bytes());
                } else {
                    let number = text.parse::<f64>()?;
                    if !number.is_finite() {
                        return Err("nonfinite report number".into());
                    }
                    serde_json::ser::Formatter::write_f64(&mut Canonical, out, number)?;
                }
            }
            Value::Number(n) if n.is_f64() => {
                serde_json::ser::Formatter::write_f64(
                    &mut Canonical,
                    out,
                    n.as_f64().ok_or("nonfinite report number")?,
                )?;
            }
            _ => value.serialize(&mut serde_json::Serializer::with_formatter(
                &mut *out, Canonical,
            ))?,
        }
        Ok(())
    }

    pub(crate) fn canonical_bytes(report: &mut Value, raw: &[u8]) -> Result<Vec<u8>> {
        let mut output = Vec::new();
        report.sort_all_objects();
        encode(report, raw, &mut output)?;
        output.push(b'\n');
        Ok(output)
    }

    #[test]
    fn supplementary_scalars_escape_but_bmp_stays_literal() {
        let mut text = Value::String("\u{ffff}\u{10000}一\u{10ffff}".into());
        assert_eq!(
            canonical_bytes(&mut text, &[]).unwrap(),
            "\"\u{ffff}\\uD800\\uDC00一\\uDBFF\\uDFFF\"\n".as_bytes()
        );
    }
}
