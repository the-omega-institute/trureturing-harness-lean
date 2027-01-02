//! Release observations for one protected coordinator. Checkpoints are live,
//! while the published base is stable throughout one source phase.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (source@ == prior@ && mathlib@ == previous@),
))]
fn reuse(source: &[u8], prior: &[u8], mathlib: &[u8], previous: &[u8]) -> bool {
    equal_bytes(source, prior) && equal_bytes(mathlib, previous)
}

// A compiler label can stand on its own. A Report label cannot override a
// conflicting publication record. A marker is consulted only as a last resort.
#[cfg_attr(verus_keep_ghost, verus_spec(verdict => ensures
    match verdict {
        None => !label && promotion.is_none(),
        Some(false) => !(compiler && label) && promotion == Some(false),
        Some(true) => (compiler && label) || promotion == Some(true) || (label && promotion.is_none()),
    },
))]
pub(super) fn acceptance(compiler: bool, label: bool, promotion: Option<bool>) -> Option<bool> {
    if compiler && label {
        return Some(true);
    }
    if promotion.is_some() {
        return promotion;
    }
    if label {
        Some(true)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (uploaded && size == expected && digest@ == required@),
))]
pub(super) fn confirmed(
    uploaded: bool,
    size: u64,
    expected: u64,
    digest: &[u8],
    required: &[u8],
) -> bool {
    uploaded && size == expected && equal_bytes(digest, required)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::{Catalog, Reader},
        evidence_base::baseline,
        evidence_current::current,
        listing_session::remaining,
        request::publisher,
        transport::Failure,
    };
    use crate::{poll, unique_json};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        io::{self, BufRead, Write},
        time::{Duration, Instant},
    };

    pub(crate) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    pub(crate) type Header = (String, String, u64, String);
    pub(crate) trait History {
        fn latest(&mut self, compiler: bool) -> Result<Option<Value>>;
        fn published(&mut self, version: &str) -> Result<Option<Value>>;
        fn confirmed(&mut self, compiler: bool, group: &str, row: &Value) -> Result<bool>;
    }
    pub(crate) trait Checkpoints {
        fn layout(&mut self, version: &str) -> Result<Option<Value>>;
        fn assigned_layout(&mut self, version: &str) -> Result<Option<Value>> {
            self.layout(version)
        }
        fn check_tag(&mut self, tag: &str, source: &str) -> Result<()>;
        fn parts(&mut self, version: &str) -> Result<Vec<String>>;
        fn assets(&mut self, tag: &str) -> Result<Option<Catalog>>;
        fn matches(
            &self,
            tag: &str,
            asset: &str,
            row: &Value,
            sha256: &str,
            fingerprint: &str,
        ) -> Result<bool>;
    }

    // The historical reader passed groups in the writer's insertion order.
    pub(crate) fn layout(data: &[u8]) -> Result<Value> {
        unique_json::decode_with_order(data, Some("groups"))
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        source: String,
        mathlib: String,
        keys: BTreeMap<String, String>,
        physical: BTreeMap<String, Value>,
        deadline_ns: u64,
    }

    struct Phase {
        source: String,
        mathlib: String,
        previous: BTreeSet<String>,
        headers: BTreeSet<Header>,
    }

    fn observe(
        phase: &mut Option<Phase>,
        remote: &mut (impl History + Checkpoints),
        q: Query,
    ) -> Result<Value> {
        if !phase.as_ref().is_some_and(|old| {
            super::reuse(
                q.source.as_bytes(),
                old.source.as_bytes(),
                q.mathlib.as_bytes(),
                old.mathlib.as_bytes(),
            )
        }) {
            let (previous, headers) = baseline(remote, &q.mathlib, &q.keys)?;
            *phase = Some(Phase {
                source: q.source,
                mathlib: q.mathlib,
                previous,
                headers,
            });
        }
        let active = phase.as_mut().ok_or("missing Report base")?;
        let (legacy, published) = current(
            remote,
            &active.source,
            &active.mathlib,
            &q.keys,
            &q.physical,
            &mut active.headers,
        )?;
        Ok(json!({"previous":active.previous,"legacy":legacy,"published":published}))
    }

    pub(crate) fn run() -> Result<()> {
        let get = |k: &str| env::var(k).unwrap_or_default();
        let source = get("SOURCE");
        if !poll::authorized(
            publisher(&get, &get("GITHUB_EVENT_NAME")),
            source.as_bytes(),
        ) || get("INPUT_OPERATION") != "coordinate"
        {
            return Err(
                "Report evidence requires the protected coordinator and a valid SOURCE".into(),
            );
        }
        let raw = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let cap =
            crate::operation_budget::operation_timeout(raw.as_ref().map(|s| s.as_encoded_bytes()))
                .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let mut out = io::stdout().lock();
        let mut phase = None;
        let mut reader: Option<Reader> = None;
        for line in io::stdin().lock().lines() {
            let line = line?;
            let value = unique_json::decode(line.as_bytes())?;
            if !value.is_object() {
                return Err("expected Report evidence object".into());
            }
            let q: Query = serde_json::from_value(value)?;
            if q.source != source
                || !crate::publication_policy::commit_id(q.mathlib.as_bytes())
                || !q
                    .keys
                    .values()
                    .all(|key| crate::policy::report_digest(key.as_bytes()))
            {
                return Err("invalid Report wave source or inputs".into());
            }
            let start = Instant::now();
            let ns = remaining(
                poll::monotonic_ns()?,
                q.deadline_ns,
                u64::from(cap) * 1_000_000_000,
            )
            .ok_or("Release operation deadline exhausted")?;
            let until = start + Duration::from_nanos(ns);
            let remote = Reader::for_wave(&mut reader, until)?;
            let reply = match observe(&mut phase, remote, q) {
                Ok(value) => value,
                Err(e) => match e.downcast_ref::<Failure>() {
                    Some(error) => json!(["read-error", error.observation_error()]),
                    None => return Err(e),
                },
            };
            writeln!(out, "{reply}")?;
            out.flush()?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn only_a_verified_compiler_label_can_precede_a_promotion() {
        assert_eq!(acceptance(true, true, Some(false)), Some(true));
        assert_eq!(acceptance(false, true, Some(false)), Some(false));
        for compiler in [false, true] {
            assert_eq!(acceptance(compiler, false, None), None);
            assert_eq!(acceptance(compiler, true, None), Some(true));
            assert_eq!(acceptance(compiler, false, Some(false)), Some(false));
            assert_eq!(acceptance(compiler, false, Some(true)), Some(true));
        }
    }
    #[test]
    fn layout_preserves_order_and_recovers_after_invalid_input_in_each_encoding() {
        type Encode = fn(&str) -> Vec<u8>;
        let encodings: [(&str, &[u8], Encode); 5] = [
            ("UTF-8", b"\xef\xbb\xbf", |s| s.as_bytes().to_vec()),
            ("UTF-16 LE", b"\xff\xfe", |s| {
                s.encode_utf16().flat_map(u16::to_le_bytes).collect()
            }),
            ("UTF-16 BE", b"\xfe\xff", |s| {
                s.encode_utf16().flat_map(u16::to_be_bytes).collect()
            }),
            ("UTF-32 LE", b"\xff\xfe\x00\x00", |s| {
                s.chars().flat_map(|c| (c as u32).to_le_bytes()).collect()
            }),
            ("UTF-32 BE", b"\x00\x00\xfe\xff", |s| {
                s.chars().flat_map(|c| (c as u32).to_be_bytes()).collect()
            }),
        ];
        let valid = r#" {"groups":{"z🚀":{},"a":{"key":"é"}},"extra":[{"name":"Ω"}]}"#;
        let expected = serde_json::json!({
            "groups": [["z🚀",{}],["a",{"key":"é"}]],
            "extra": [{"name":"Ω"}],
        });
        let duplicates = [
            r#"{"groups":{},"\u0067roups":{}}"#,
            r#"{"groups":{"a":{},"\u0061":{}}}"#,
            r#"{"groups":{"a":{"key":0,"key":1}}}"#,
            r#"{"groups":{},"extra":[{"key":0,"key":1}]}"#,
        ];
        let invalid = [
            r#"[{"groups":{}}]"#,
            r#"{"extra":{}}"#,
            r#"{"groups":[["a",{}]]}"#,
            r#"{"groups":null}"#,
            r#"{"groups":{}"#,
            r#"{"groups":{}} {}"#,
        ];
        for (name, bom, encode) in encodings {
            for prefix in [b"".as_slice(), bom] {
                let label = format!("{name}, BOM={}", !prefix.is_empty());
                let wire = |json| [prefix, encode(json).as_slice()].concat();
                let bytes = wire(valid);
                assert_eq!(layout(&bytes).unwrap(), expected, "{label}");
                for json in duplicates {
                    let error = layout(&wire(json)).unwrap_err();
                    assert!(
                        error.to_string().contains("duplicate JSON field"),
                        "{label}: {json}: {error}"
                    );
                }
                for json in invalid {
                    assert!(layout(&wire(json)).is_err(), "{label}: {json}");
                }
                assert!(layout(&bytes[..bytes.len() - 1]).is_err(), "{label}");
                assert_eq!(layout(&bytes).unwrap(), expected, "{label}: recovery");
            }
        }
    }
    #[test]
    fn confirmed_publications_bind_state_length_and_full_digest() {
        assert!(confirmed(true, 81, 81, b"sha256:a", b"sha256:a"));
        assert!(!confirmed(false, 81, 81, b"sha256:a", b"sha256:a"));
        assert!(!confirmed(true, 81, 80, b"sha256:a", b"sha256:a"));
        assert!(!confirmed(true, 81, 81, b"a", b"sha256:a"));
        assert!(reuse(b"x", b"x", b"y", b"y"));
        assert!(!reuse(b"x", b"x", b"y", b"z"));
        assert!(!reuse(b"x", b"y", b"y", b"y"));
    }
}
