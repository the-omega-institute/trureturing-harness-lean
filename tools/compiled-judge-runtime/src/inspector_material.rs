//! Check a decompressed Inspector material against its two statement identities.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept == (address && declaration)
))]
fn identities_match(address: bool, declaration: bool) -> bool {
    address && declaration
}

#[cfg_attr(verus_keep_ghost, verus_spec(literal => ensures
    literal == (32 <= scalar && scalar <= 65535 && scalar != 34 && scalar != 92)
))]
fn literal_scalar(scalar: u32) -> bool {
    if scalar > 0xffff {
        return false;
    }
    scalar >= 0x20 && scalar != 0x22 && scalar != 0x5c
}

// The decoder supplies the longest valid prefix and distinguishes an
// incomplete scalar from a malformed one. Only the former can cross reads.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result is Some <==> incomplete && !eof && valid < end && end - valid <= 3,
    result is Some ==> valid + result->Some_0 == end && 1 <= result->Some_0 <= 3,
))]
fn pending_bytes(end: usize, valid: usize, incomplete: bool, eof: bool) -> Option<usize> {
    if incomplete && !eof && valid < end && end - valid <= 3 {
        Some(end - valid)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{identities, validate};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{identities_match, literal_scalar, pending_bytes};
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::io::{ErrorKind, Read};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const BLOCK: usize = 64 * 1024;

    fn escape(hash: &mut Sha256, unit: u16, digits: &[u8; 16]) {
        let mut bytes = *br"\u0000";
        for (digit, shift) in bytes[2..].iter_mut().zip([12, 8, 4, 0]) {
            *digit = digits[usize::from((unit >> shift) & 15)];
        }
        hash.update(bytes);
    }

    // Inspector uses Python's UTF-8 JSON strings, then rewrites supplementary
    // scalars as uppercase surrogate pairs. Other BMP characters stay literal.
    fn append(hash: &mut Sha256, text: &str) {
        let mut start = 0;
        for (i, c) in text.char_indices() {
            if literal_scalar(c as u32) {
                continue;
            }
            hash.update(&text.as_bytes()[start..i]);
            match c {
                '"' => hash.update(br#"\""#),
                '\\' => hash.update(br"\\"),
                '\u{8}' => hash.update(br"\b"),
                '\u{c}' => hash.update(br"\f"),
                '\n' => hash.update(br"\n"),
                '\r' => hash.update(br"\r"),
                '\t' => hash.update(br"\t"),
                '\0'..='\u{1f}' => escape(hash, c as u16, b"0123456789abcdef"),
                _ => {
                    for unit in c.encode_utf16(&mut [0; 2]) {
                        escape(hash, *unit, b"0123456789ABCDEF");
                    }
                }
            }
            start = i + c.len_utf8();
        }
        hash.update(&text.as_bytes()[start..]);
    }

    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row.get(key)
            .and_then(Value::as_str)
            .ok_or_else(|| "invalid or duplicate declaration".into())
    }

    /// Read one material through EOF. The declaration binds the report's
    /// source_path, including its extension, to the kind, name key and text.
    pub(crate) fn validate(
        reader: &mut impl Read,
        module_path: &str,
        declaration: &Value,
    ) -> Result<()> {
        let address = field(declaration, "type_sha256")?;
        let statement = field(declaration, "statement_id")?;
        let (raw, canonical, _) = identities(reader, module_path, declaration)?;
        if !identities_match(raw == address, canonical == statement) {
            return Err("material or declaration identity mismatch".into());
        }
        Ok(())
    }

    pub(crate) fn identities(
        reader: &mut impl Read,
        module_path: &str,
        declaration: &Value,
    ) -> Result<(String, String, u64)> {
        let mut length = 0u64;
        let mut raw = Sha256::new_with_prefix(b"trureturing:statement:v1\0");
        let mut canonical = raw.clone();
        canonical.update(br#"{"declaration_name_key": ""#);
        append(&mut canonical, field(declaration, "name_key")?);
        canonical.update(br#"", "kind": ""#);
        append(&mut canonical, field(declaration, "kind")?);
        canonical.update(br#"", "module_path": ""#);
        append(&mut canonical, module_path);
        canonical.update(br#"", "schema": "declaration-statement-v1", "statement_material": ""#);

        // The raw hash already includes the incomplete scalar carried forward.
        let mut buffer = vec![0; BLOCK];
        let mut carry = 0;
        loop {
            let count = match reader.read(&mut buffer[carry..]) {
                Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                other => other?,
            };
            length = length
                .checked_add(count as u64)
                .ok_or("statement size overflow")?;
            let end = carry + count;
            raw.update(&buffer[carry..end]);
            match std::str::from_utf8(&buffer[..end]) {
                Ok(text) => {
                    append(&mut canonical, text);
                    carry = 0;
                }
                Err(e) => {
                    let valid = e.valid_up_to();
                    carry =
                        pending_bytes(end, valid, e.error_len().is_none(), count == 0).ok_or(e)?;
                    append(&mut canonical, std::str::from_utf8(&buffer[..valid])?);
                    buffer.copy_within(valid..end, 0);
                }
            }
            if count == 0 {
                break;
            }
        }
        canonical.update(b"\"}\n");
        Ok((
            format!("sha256:{:x}", raw.finalize()),
            format!("sha256:{:x}", canonical.finalize()),
            length,
        ))
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::validate;
    use serde_json::Value;
    use std::io::{self, Read};

    // Values from Inspector's material_identities and declaration_statement_id.
    fn row(key: &str, address: &str, statement: &str) -> Value {
        serde_json::json!({
            "kind": "def", "name_key": key, "name": "display", "include_in_statement": false,
            "type_sha256": format!("sha256:{address}"),
            "statement_id": format!("sha256:{statement}"),
        })
    }

    fn nat() -> Value {
        row(
            "k",
            "e55faed5b4486ab2dd4cab41cdc938f428d284ca381ece5737538605ac805b34",
            "7726aa0b538aedd8f0b9c6f3a3a5bec7ffaa9efecd979fe92faf7c31db3b55b3",
        )
    }

    #[test]
    fn both_digests_bind_source_path_kind_and_key() {
        let check = |path: &str, row: &Value| validate(&mut &b"Nat"[..], path, row);
        assert!(check("A/B.lean", &nat()).is_ok());
        assert!(check("A.B", &nat()).is_err());
        for key in ["type_sha256", "statement_id", "kind", "name_key"] {
            let mut changed = nat();
            changed[key] = serde_json::json!(format!("sha256:{}", "0".repeat(64)));
            assert_eq!(
                check("A/B.lean", &changed).unwrap_err().to_string(),
                "material or declaration identity mismatch"
            );
            changed[key] = Value::Null;
            assert!(check("A/B.lean", &changed).is_err());
        }
    }

    #[test]
    fn declaration_fields_are_checked_before_reading_material() {
        struct Unread;
        impl Read for Unread {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                panic!("read material before validating declaration fields")
            }
        }
        for key in ["type_sha256", "statement_id", "name_key", "kind"] {
            let mut missing = nat();
            missing.as_object_mut().unwrap().remove(key);
            let error = validate(&mut Unread, "A/B.lean", &missing).unwrap_err();
            assert_eq!(error.to_string(), "invalid or duplicate declaration");
        }
    }

    #[test]
    fn shared_material_binds_each_declaration_and_checks_the_gzip_trailer() {
        use flate2::read::{GzDecoder, GzEncoder};
        let mut bytes = Vec::new();
        GzEncoder::new(b"Nat".as_slice(), flate2::Compression::fast())
            .read_to_end(&mut bytes)
            .unwrap();
        let check = |buf: &[u8], declaration: &Value| {
            validate(&mut GzDecoder::new(buf), "A/B.lean", declaration)
        };
        check(&bytes, &nat()).unwrap();
        let mut other = nat();
        other["name_key"] = serde_json::json!("second");
        assert_eq!(
            check(&bytes, &other).unwrap_err().to_string(),
            "material or declaration identity mismatch"
        );
        let mut corrupt = bytes.clone();
        let crc = corrupt.len() - 8;
        corrupt[crc] ^= 1;
        assert!(check(&corrupt, &other).unwrap_err().is::<io::Error>());
        other["statement_id"] = serde_json::json!(
            "sha256:9b5a061bc5b3160914b63fb29f1665ad79e1c48881328d881b2c3698fd8664ed"
        );
        check(&bytes, &other).unwrap();
    }

    #[test]
    fn empty_material_is_hashed() {
        let declaration = row(
            "k",
            "0585cd9af50587936f99c3add01d6936a1fefaf5c7660b9e1e883ed2d07b6322",
            "5128466395164a237966ecb2c7d63f04b71f08c303d6d7c23e606399ff3f237b",
        );
        validate(&mut io::empty(), "A/B.lean", &declaration).unwrap();
    }

    #[test]
    fn inspector_escapes_in_source_key_and_streamed_text() {
        let text = concat!(
            "\0\u{8}\t\n\u{b}\u{c}\r\u{1a}\u{1f}\"\\/\u{7f}\u{85}\u{a0}",
            "\u{2028}\u{2029}\u{e000}\u{feff}\u{378}\u{4e2d}\u{1f600}\u{10ffff}"
        );
        let declaration = row(
            &format!("K{text}"),
            "9a2e69d9e544e87ad45043a414e707a4a71963122f9eca104a5975a9b6bc546d",
            "7fc5b980d3deea95d4c35d116a7e29409a0a42f9ad439e61cd29c6c6f74d9cdc",
        );
        struct Bytes<'a>(&'a [u8], bool);
        impl Read for Bytes<'_> {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                self.1 = !self.1;
                if self.1 {
                    return Err(io::ErrorKind::Interrupted.into());
                }
                self.0.read(&mut buf[..1])
            }
        }
        let source = format!("P{text}.lean");
        validate(&mut Bytes(text.as_bytes(), false), &source, &declaration).unwrap();
        validate(&mut text.as_bytes(), &source, &declaration).unwrap();
    }

    #[test]
    fn split_scalar_is_counted_once_at_64_kib() {
        let declaration = row(
            "k",
            "8ccff7673a8d450c3703288f4b856ea48e6dc74e8fca0bf6f2dc1b3e973d4923",
            "b8a0335be391e97efa1be2be7df1e869266c44b63675dd0f22bb111fe53456c2",
        );
        let text = "X".repeat(65535) + "\u{1f600}";
        validate(&mut text.as_bytes(), "A/B.lean", &declaration).unwrap();
    }

    #[test]
    fn invalid_or_unfinished_utf8_fails_before_digest_comparison() {
        for bytes in [
            b"\xff".as_slice(),
            b"\xed\xa0\x80",
            b"\xf0\x9f\x98",
            b"\xc0\x80",
        ] {
            let error = validate(&mut &bytes[..], "A/B.lean", &nat()).unwrap_err();
            assert!(error.is::<std::str::Utf8Error>());
        }
    }

    #[test]
    fn the_first_stream_failure_precedes_digest_comparison() {
        struct Broken;
        impl Read for Broken {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::Error::other("bad member CRC"))
            }
        }
        let mut split = b"\xf0\x9f".as_slice().chain(b"!".as_slice()).chain(Broken);
        let error = validate(&mut split, "A/B.lean", &nat()).unwrap_err();
        let utf8 = error.downcast_ref::<std::str::Utf8Error>().unwrap();
        assert_eq!(utf8.valid_up_to(), 0);
        assert_eq!(utf8.error_len(), Some(2));

        let mut reader = b"Nat".as_slice().chain(Broken);
        let error = validate(&mut reader, "A/B.lean", &nat()).unwrap_err();
        assert_eq!(error.to_string(), "bad member CRC");
    }
}
