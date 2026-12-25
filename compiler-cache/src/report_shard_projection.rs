//! Optional classification evidence for a report shard, after report verification.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (fields == 5 && has_digest && same_bytes),
))]
fn direct_receipt(fields: usize, has_digest: bool, same_bytes: bool) -> bool {
    fields == 5 && has_digest && same_bytes
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (!synthetic && same_hash && known_inputs && logged_zero),
))]
fn historical_trace(
    synthetic: bool,
    same_hash: bool,
    known_inputs: bool,
    logged_zero: bool,
) -> bool {
    !synthetic && same_hash && known_inputs && logged_zero
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (same_module && same_projection),
))]
fn agrees(same_module: bool, same_projection: bool) -> bool {
    same_module && same_projection
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{agrees, direct_receipt, historical_trace};
    use crate::inspector_rows::runtime::projection;
    use crate::report_shard_verify::runtime::provenance;
    use crate::sparse_manifest::runtime::decode;
    use serde::de::{MapAccess, SeqAccess, Visitor};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::fs;
    use std::path::Path;

    #[cfg(test)]
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const ALGORITHM: &str = "stratalint-judge-input-types-v2";

    // A shard hashes the compact JSON in insertion order. All leaves of a
    // classification or its receipt are strings, including the hashes.
    pub(crate) struct Evidence(Vec<(String, Field)>);

    #[derive(Serialize)]
    #[serde(untagged)]
    enum Field {
        Text(String),
        Array(Vec<Field>),
        Object(Evidence),
    }

    impl Serialize for Evidence {
        fn serialize<S: Serializer>(&self, serializer: S) -> std::result::Result<S::Ok, S::Error> {
            serializer.collect_map(self.0.iter().map(|(k, v)| (k, v)))
        }
    }

    struct Ordered;

    impl<'de> Deserialize<'de> for Field {
        fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
            d.deserialize_any(Ordered)
        }
    }

    impl<'de> Visitor<'de> for Ordered {
        type Value = Field;

        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a projection object, array or string")
        }

        fn visit_str<E>(self, value: &str) -> std::result::Result<Field, E> {
            Ok(Field::Text(value.to_owned()))
        }

        fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> std::result::Result<Field, S::Error> {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element()? {
                items.push(item);
            }
            Ok(Field::Array(items))
        }

        fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<Field, M::Error> {
            let mut fields = Vec::new();
            let mut seen = std::collections::BTreeSet::new();
            while let Some(key) = map.next_key::<String>()? {
                if !seen.insert(key.clone()) {
                    return Err(serde::de::Error::custom("duplicate projection key"));
                }
                fields.push((key, map.next_value()?));
            }
            Ok(Field::Object(Evidence(fields)))
        }
    }

    // As in json.loads(bytes), detect UTF-16/32 before decoding the ordered
    // object. The direct receipt always authenticates the original byte slice.
    fn ordered(bytes: &[u8]) -> Option<Evidence> {
        let (width, little, data) = match bytes {
            [0, 0, 0xfe, 0xff, rest @ ..] => (4, false, rest),
            [0xff, 0xfe, 0, 0, rest @ ..] => (4, true, rest),
            [0xfe, 0xff, rest @ ..] => (2, false, rest),
            [0xff, 0xfe, rest @ ..] => (2, true, rest),
            [0, 0, _, _, ..] => (4, false, bytes),
            [_, 0, 0, 0, ..] => (4, true, bytes),
            [0, _, ..] => (2, false, bytes),
            [_, 0, ..] => (2, true, bytes),
            _ => (
                1,
                false,
                bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(bytes),
            ),
        };
        if !data.len().is_multiple_of(width) {
            return None;
        }
        let text;
        let utf8 = match width {
            2 => {
                let units = data.chunks_exact(2).map(|b| {
                    if little {
                        u16::from_le_bytes([b[0], b[1]])
                    } else {
                        u16::from_be_bytes([b[0], b[1]])
                    }
                });
                text = char::decode_utf16(units)
                    .collect::<std::result::Result<String, _>>()
                    .ok()?;
                text.as_bytes()
            }
            4 => {
                text = data
                    .chunks_exact(4)
                    .map(|b| {
                        let word = b.try_into().ok()?;
                        char::from_u32(if little {
                            u32::from_le_bytes(word)
                        } else {
                            u32::from_be_bytes(word)
                        })
                    })
                    .collect::<Option<String>>()?;
                text.as_bytes()
            }
            _ => data,
        };
        let Field::Object(value) = serde_json::from_slice(utf8).ok()? else {
            return None;
        };
        Some(value)
    }

    fn hex(value: &Value, width: usize) -> Option<&str> {
        value.as_str().filter(|s| {
            s.len() == width
                && s.bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        })
    }

    fn valid(proof: &Value, name: &str) -> bool {
        let discovery = proof.get("discovery_sha256");
        proof
            .as_object()
            .is_some_and(|obj| obj.len() == 4 + usize::from(discovery.is_some()))
            && proof["algorithm"] == ALGORITHM
            && proof["module"] == name
            && hex(&proof["compiler_inputs"], 16).is_some()
            && discovery.is_none_or(|v| hex(v, 64).is_some())
            && projection(&proof["projection"], &json!(name))
    }

    fn direct(live: &Path, receipt: &Path, name: &str) -> Option<Evidence> {
        let contents = fs::read(live).ok()?;
        let value = ordered(&contents)?;
        if !projection(&serde_json::to_value(&value).ok()?, &json!(name)) {
            return None;
        }
        let digest = format!("{:x}", Sha256::digest(&contents));
        let Evidence(mut fields) = ordered(&fs::read(receipt).ok()?)?;
        if !direct_receipt(
            fields.len(),
            fields.iter().any(|(k, _)| k == "discovery_sha256"),
            fields.iter().any(|(k, v)| {
                k == "projection_sha256" && matches!(v, Field::Text(s) if s == &digest)
            }),
        ) {
            return None;
        }
        fields.retain(|(k, _)| k != "projection_sha256");
        fields.push(("projection".into(), Field::Object(value)));
        Some(Evidence(fields))
    }

    // Lake folds the child hashes in order, including repeated and nested inputs.
    fn input_hash(tree: &Value) -> Option<u64> {
        const M: u64 = 0xc6a4a7935bd1e995;
        let mut hash = 0x6bb_u64;
        for pair in tree.as_array()? {
            let [label, child] = pair.as_array()?.as_slice() else {
                return None;
            };
            label.as_str()?;
            let part = if child.is_array() {
                input_hash(child)?
            } else {
                u64::from_str_radix(hex(child, 16)?, 16).ok()?
            };
            let k = part.wrapping_mul(M);
            hash = (hash ^ k ^ (k >> 47) ^ M).wrapping_mul(M);
        }
        Some(hash)
    }

    fn historical(live: &Path, name: &str) -> Option<Evidence> {
        let trace = decode(&fs::read(live.with_extension("json.trace")).ok()?).ok()?;
        if trace.as_object()?.len() != 6 || trace["schemaVersion"] != "2025-09-10" {
            return None;
        }
        trace.get("outputs")?;
        let inputs = &trace["inputs"];
        let [nil, arts, version] = inputs.as_array()?.as_slice() else {
            return None;
        };
        let expected = format!("stdout:\nLEAN_INSPECTOR_DISCOVER module={name} inputs=0");
        let mut zero = false;
        for row in trace["log"].as_array()? {
            if row
                .as_object()?
                .get("message")
                .is_some_and(|m| m == &expected)
            {
                zero = true;
                break;
            }
        }
        if !historical_trace(
            trace["synthetic"].as_bool()?,
            trace["depHash"] == format!("{:016x}", input_hash(inputs)?),
            nil == &json!(["<nil>", "00000000000006bb"])
                && arts[0] == format!("{name}:importAllArts")
                && version == &json!(["<hash>", "0112be96d6a7b8d4"]),
            zero,
        ) {
            return None;
        }
        let value = ordered(&fs::read(live).ok()?)?;
        if !value
            .0
            .iter()
            .any(|(k, v)| k == "inputs" && matches!(v, Field::Array(a) if a.is_empty()))
        {
            return None;
        }
        Some(Evidence(vec![
            ("algorithm".into(), Field::Text(ALGORITHM.into())),
            ("module".into(), Field::Text(name.into())),
            (
                "compiler_inputs".into(),
                Field::Text(trace["depHash"].as_str()?.into()),
            ),
            ("projection".into(), Field::Object(value)),
        ]))
    }

    pub(crate) fn publication_evidence(
        build: &Path,
        name: &str,
        archive: &Path,
        paired: bool,
    ) -> Option<Evidence> {
        let live = build
            .join("lean-inspector/judge-inputs")
            .join(format!("{name}.json"));
        let receipt = live.with_extension("projection-receipt.json");
        let classification = live.with_extension("json.classification.json");
        let proof = if receipt.is_file() {
            direct(&live, &receipt, name)?
        } else if classification.is_file() {
            ordered(&fs::read(classification).ok()?)?
        } else {
            historical(&live, name)?
        };
        let checked = serde_json::to_value(&proof).ok()?;
        if !valid(&checked, name) {
            return None;
        }
        // Reopen only after checking the selected sidecar. The authenticated
        // report and materials are not read again at this publication boundary.
        let record = provenance(archive, name, paired).ok()?;
        agrees(
            record["module"] == name,
            record["input_projection"] == checked["projection"],
        )
        .then_some(proof)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::inspector_module::runtime::{MATERIALS, ORIGIN, RAW};
        use crate::inspector_zip::Writer;
        use std::path::PathBuf;

        const NAME: &str = "D5.A";

        struct Fixture {
            build: PathBuf,
            live: PathBuf,
            archive: PathBuf,
        }

        impl Fixture {
            fn new() -> Result<Self> {
                let build = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
                let dir = build.join("lean-inspector/judge-inputs");
                fs::create_dir_all(&dir)?;
                let live = dir.join("D5.A.json");
                let archive = build.join("row.zip");
                Ok(Self {
                    build,
                    live,
                    archive,
                })
            }

            fn bundle(&self, value: &Value) -> Result<()> {
                let mut zip = Writer::new(&self.archive)?;
                let origin = json!({"module": NAME, "input_projection": value});
                for (name, bytes) in [
                    (ORIGIN, serde_json::to_vec(&origin)?),
                    (RAW, vec![0xff]),
                    (MATERIALS, vec![]),
                ] {
                    zip.deflate(name, bytes.len() as u64, &mut bytes.as_slice())?;
                }
                zip.finish()
            }

            fn read(&self) -> Option<Value> {
                serde_json::to_value(publication_evidence(
                    &self.build,
                    NAME,
                    &self.archive,
                    false,
                )?)
                .ok()
            }

            fn wire(&self) -> Result<String> {
                let proof = publication_evidence(&self.build, NAME, &self.archive, false)
                    .ok_or("missing classification")?;
                Ok(serde_json::to_string(&proof)?)
            }
        }

        impl Drop for Fixture {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.build);
            }
        }

        fn proof() -> Value {
            json!({"algorithm":ALGORITHM, "module":NAME, "compiler_inputs":"4e1046c2f34f107c",
                "projection":{"schema":"stratalint-judge-input-projection-v1","module":NAME,"inputs":[]}})
        }

        #[test]
        fn classification_reopens_with_the_same_directory_policy_as_validation() -> Result<()> {
            let f = Fixture::new()?;
            let expected = proof();
            f.bundle(&expected["projection"])?;
            let bytes = serde_json::to_vec(&expected)?;
            fs::write(f.live.with_extension("json.classification.json"), &bytes)?;
            let original = fs::read(&f.archive)?;
            for count in [2u16, 4] {
                let mut archive = original.clone();
                let at = archive.len() - 14;
                archive[at..at + 4].copy_from_slice(&count.to_le_bytes().repeat(2));
                fs::write(&f.archive, &archive)?;
                assert!(f.read().is_none());
                let record = publication_evidence(&f.build, NAME, &f.archive, true)
                    .ok_or("lost classification")?;
                assert_eq!(serde_json::to_vec(&record)?, bytes);
                assert_eq!(fs::read(&f.archive)?, archive);
            }
            fs::write(&f.archive, original)?;
            assert_eq!(f.read(), Some(expected));
            Ok(())
        }

        #[test]
        fn preserves_authored_keys_in_classification_receipt_and_nested_records() -> Result<()> {
            let f = Fixture::new()?;
            let live = concat!(
                r#"{"module":"D5.A","schema":"stratalint-judge-input-projection-v1","inputs":["#,
                r#"{"type":"LeanInformationAudit.Contract.Seal","name":"Z","owner":"D5.A"},"#,
                r#"{"owner":"D5.A","name":"A","type":"LeanInformationAudit.Contract.Registration"}]}"#,
            );
            f.bundle(&serde_json::from_str(live)?)?;
            let fields = format!(
                r#""module":"D5.A","compiler_inputs":"4e1046c2f34f107c","algorithm":"{ALGORITHM}""#
            );
            let lake = format!(r#"{{"projection":{live},{fields}}}"#);
            fs::write(f.live.with_extension("json.classification.json"), &lake)?;
            assert_eq!(f.wire()?, lake);

            let bytes: Vec<u8> = live.encode_utf16().flat_map(u16::to_le_bytes).collect();
            fs::write(&f.live, &bytes)?;
            let sha = format!("{:x}", Sha256::digest(&bytes));
            let discovery = "f".repeat(64);
            let receipt = format!(
                r#"{{"discovery_sha256":"{discovery}","projection_sha256":"{sha}",{fields}}}"#
            );
            fs::write(f.live.with_extension("projection-receipt.json"), receipt)?;
            assert_eq!(
                f.wire()?,
                format!(r#"{{"discovery_sha256":"{discovery}",{fields},"projection":{live}}}"#)
            );
            Ok(())
        }

        #[test]
        fn direct_hash_binds_exact_bytes_and_blocks_fallback() -> Result<()> {
            let f = Fixture::new()?;
            let mut expected = proof();
            expected["discovery_sha256"] = json!("a".repeat(64));
            expected["projection"]["inputs"] = json!([{
                "type":"LeanInformationAudit.Contract.Seal","owner":NAME,"name":"x"
            }]);
            f.bundle(&expected["projection"])?;
            let bytes = serde_json::to_vec_pretty(&expected["projection"])?;
            fs::write(&f.live, &bytes)?;
            fs::write(
                f.live.with_extension("json.classification.json"),
                serde_json::to_vec(&expected)?,
            )?;
            let mut receipt = expected.clone();
            receipt.as_object_mut().unwrap().remove("projection");
            receipt["projection_sha256"] = json!(format!("{:x}", Sha256::digest(&bytes)));
            let path = f.live.with_extension("projection-receipt.json");
            fs::write(&path, serde_json::to_vec(&receipt)?)?;
            assert_eq!(f.read(), Some(expected));
            fs::write(&f.live, [bytes.as_slice(), b"\n"].concat())?;
            assert_eq!(f.read(), None);
            fs::write(&f.live, &bytes)?;
            receipt.as_object_mut().unwrap().remove("discovery_sha256");
            fs::write(path, serde_json::to_vec(&receipt)?)?;
            assert_eq!(f.read(), None);
            Ok(())
        }

        #[test]
        fn lake_proof_needs_no_live_file_and_rechecks_current_origin() -> Result<()> {
            let f = Fixture::new()?;
            let mut p = proof();
            let lake = f.live.with_extension("json.classification.json");
            fs::write(&lake, serde_json::to_vec(&p)?)?;
            assert_eq!(f.read(), None);
            f.bundle(&p["projection"])?;
            assert_eq!(f.read(), Some(p.clone()));
            f.bundle(&Value::Null)?;
            assert_eq!(f.read(), None);
            f.bundle(&p["projection"])?;
            p["discovery_sha256"] = json!("A".repeat(64));
            fs::write(&lake, serde_json::to_vec(&p)?)?;
            assert_eq!(f.read(), None);
            fs::write(
                &lake,
                proof().to_string().replacen('{', r#"{"module":"D5.A","#, 1),
            )?;
            assert_eq!(f.read(), None);
            Ok(())
        }

        #[test]
        fn legacy_zero_requires_the_ordered_tree_and_first_matching_log() -> Result<()> {
            let f = Fixture::new()?;
            let p = proof();
            f.bundle(&p["projection"])?;
            fs::write(&f.live, serde_json::to_vec(&p["projection"])?)?;
            let path = f.live.with_extension("json.trace");
            let mut trace = json!({
                "schemaVersion":"2025-09-10", "depHash":p["compiler_inputs"], "synthetic":false,
                "outputs":"ignored", "log":[{"message":"stdout:\nLEAN_INSPECTOR_DISCOVER module=D5.A inputs=0"},null],
                "inputs":[["<nil>","00000000000006bb"],
                    ["D5.A:importAllArts",[["M","fedcba9876543210"],["M","0000000000000123"]]],
                    ["<hash>","0112be96d6a7b8d4"]]
            });
            fs::write(&path, serde_json::to_vec(&trace)?)?;
            assert_eq!(f.read(), Some(p));
            let live =
                r#"{"schema":"stratalint-judge-input-projection-v1","inputs":[],"module":"D5.A"}"#;
            fs::write(&f.live, live)?;
            assert_eq!(
                f.wire()?,
                format!(
                    r#"{{"algorithm":"{ALGORITHM}","module":"D5.A","compiler_inputs":"4e1046c2f34f107c","projection":{live}}}"#
                )
            );
            trace["inputs"][1][1].as_array_mut().unwrap().reverse();
            fs::write(&path, serde_json::to_vec(&trace)?)?;
            assert_eq!(f.read(), None);
            trace["inputs"][1][1].as_array_mut().unwrap().reverse();
            trace["log"].as_array_mut().unwrap().reverse();
            fs::write(&path, serde_json::to_vec(&trace)?)?;
            assert_eq!(f.read(), None);
            trace["log"].as_array_mut().unwrap().reverse();
            fs::write(&path, serde_json::to_vec(&trace)?)?;
            fs::write(f.live.with_extension("json.classification.json"), b"{}")?;
            assert_eq!(f.read(), None);
            Ok(())
        }

        #[test]
        fn stored_provenance_requires_exact_members_and_unique_keys() -> Result<()> {
            let f = Fixture::new()?;
            let p = proof();
            fs::write(
                f.live.with_extension("json.classification.json"),
                serde_json::to_vec(&p)?,
            )?;
            let origin = json!({"module":NAME,"input_projection":p["projection"]}).to_string();
            for (members, text, ok) in [
                (vec![RAW, MATERIALS, ORIGIN], origin.clone(), true),
                (vec![RAW, ORIGIN], origin.clone(), false),
                (vec![RAW, RAW, ORIGIN], origin.clone(), false),
                (vec![RAW, MATERIALS, ORIGIN, "extra"], origin.clone(), false),
                (
                    vec![RAW, MATERIALS, ORIGIN],
                    origin.replacen('{', r#"{"module":"D5.A","#, 1),
                    false,
                ),
            ] {
                fs::write(&f.live, text)?;
                let mut zip = Writer::new(&f.archive)?;
                for member in members {
                    zip.store(member, &f.live)?;
                }
                zip.finish()?;
                assert_eq!(f.read().is_some(), ok);
            }
            Ok(())
        }
    }
}
