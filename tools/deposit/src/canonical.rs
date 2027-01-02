//! Validate the original JSON bytes before consuming the scoped report.
//! serde_json handles JSON syntax and UTF-8. Decimal tokens stay unrounded.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (digits <= 29 && scale <= 28 && coefficient < 79228162514264337593543950336)
))]
fn fits_decimal(digits: usize, scale: usize, coefficient: u128) -> bool {
    digits <= 29 && scale <= 28 && coefficient < 79228162514264337593543950336u128
}

#[cfg(not(verus_keep_ghost))]
pub use json::check;

#[cfg(not(verus_keep_ghost))]
mod json {
    use super::fits_decimal;
    use serde_json::value::RawValue;
    use std::collections::BTreeMap;

    // A syntactically valid decimal in invariant G29 has no trailing
    // fractional zeroes. Only magnitudes below 1e-4 need an exponent.
    fn decimal(token: &str) -> bool {
        if token == "0" {
            return true;
        }
        let unsigned = token.strip_prefix('-').unwrap_or(token);
        let (mantissa, shift) = match unsigned.split_once("e-") {
            None => (unsigned, 0),
            Some((m, exp)) => {
                let Ok(shift @ 5..=28) = exp.parse::<usize>() else {
                    return false;
                };
                if exp.starts_with('0') || m.starts_with('0') {
                    return false;
                }
                (m, shift)
            }
        };
        let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
        if fraction.ends_with('0')
            || fraction.starts_with("0000") && whole == "0"
            || shift != 0 && whole.len() != 1
        {
            return false;
        }
        let digits = whole.len() + fraction.len();
        if digits > 29 {
            return false;
        }
        let mut coefficient = 0u128;
        for byte in whole.bytes().chain(fraction.bytes()) {
            if !byte.is_ascii_digit() {
                return false;
            }
            coefficient = coefficient * 10 + u128::from(byte - b'0');
        }
        coefficient != 0 && fits_decimal(digits, fraction.len() + shift, coefficient)
    }

    fn quoted(input: &mut &[u8], text: &str) -> Option<()> {
        let mut rest = Some(input.strip_prefix(b"\"")?);
        crate::material::encode(text, |piece| {
            rest = rest.and_then(|bytes| bytes.strip_prefix(piece));
        });
        *input = rest?.strip_prefix(b"\"")?;
        Some(())
    }

    // Each slice refers to the original report. Reconstruct punctuation
    // and ordered keys, then validate each child without copying its payload.
    fn valid(raw: &RawValue, depth: usize) -> Option<()> {
        let token = raw.get();
        let bytes = token.as_bytes();
        match bytes.first()? {
            b'{' if depth < 64 => {
                let fields: BTreeMap<String, &RawValue> = serde_json::from_str(token).ok()?;
                let mut fields: Vec<_> = fields.into_iter().collect();
                fields.sort_by(|a, b| a.0.encode_utf16().cmp(b.0.encode_utf16()));
                let mut input = &bytes[1..];
                for (i, (key, value)) in fields.into_iter().enumerate() {
                    if i != 0 {
                        input = input.strip_prefix(b", ")?;
                    }
                    quoted(&mut input, &key)?;
                    input = input
                        .strip_prefix(b": ")?
                        .strip_prefix(value.get().as_bytes())?;
                    valid(value, depth + 1)?;
                }
                (input == b"}").then_some(())
            }
            b'[' if depth < 64 => {
                let values: Vec<&RawValue> = serde_json::from_str(token).ok()?;
                let mut input = &bytes[1..];
                for (i, value) in values.into_iter().enumerate() {
                    if i != 0 {
                        input = input.strip_prefix(b", ")?;
                    }
                    input = input.strip_prefix(value.get().as_bytes())?;
                    valid(value, depth + 1)?;
                }
                (input == b"]").then_some(())
            }
            b'"' => {
                let mut input = bytes;
                quoted(&mut input, &serde_json::from_str::<String>(token).ok()?)?;
                input.is_empty().then_some(())
            }
            b't' | b'f' | b'n' => Some(()),
            b'-' | b'0'..=b'9' if decimal(token) => Some(()),
            _ => None,
        }
    }

    pub fn check(input: &[u8]) -> bool {
        let Some(body) = input.strip_suffix(b"\n") else {
            return false;
        };
        let Ok(raw) = serde_json::from_slice::<&RawValue>(body) else {
            return false;
        };
        raw.get().as_bytes() == body && valid(raw, 0).is_some()
    }

    #[test]
    fn report_tokens_require_exact_encoding_and_one_final_newline() {
        for token in [
            "0",
            "-1",
            "1.23",
            "0.0001",
            "1e-5",
            "-1.2e-27",
            "1e-28",
            "79228162514264337593543950335",
            r#"{"a": [true, false, null], "z": "<&+"}"#,
            r#"{"\uD800\uDC00": "\uD83D\uDE00", "\uE000": "\u00A0"}"#,
            r#""中文""#,
        ] {
            assert!(check(format!("{token}\n").as_bytes()), "{token}");
        }
        for token in [
            "-0",
            "0.0",
            "1.230",
            "0.00001",
            "1e-4",
            "1e-05",
            "1E-5",
            "1e-29",
            "1.2e-28",
            "79228162514264337593543950336",
            r#"{"a": 1, "a": 1}"#,
            r#"{"z": 0, "a": 0}"#,
            r#"{"x":1}"#,
            r#""\ud83d\ude00""#,
            r#""\u0061""#,
            r#""\u000A""#,
            r#""\uD800""#,
        ] {
            assert!(!check(format!("{token}\n").as_bytes()), "{token}");
        }
        for input in [b"\xff\n".as_slice(), b"{}", b"{}\n\n", b" {}\n", b"[1,2]\n"] {
            assert!(!check(input));
        }
    }
}
