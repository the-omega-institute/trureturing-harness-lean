//! Optional classification evidence for a report shard, after report verification.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Ignore non-files, but never follow a link or fall back past one.
#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is None) <==> link,
    (choice == Some(true)) <==> (!link && regular),
    (choice == Some(false)) <==> (!link && !regular),
))]
fn candidate(regular: bool, link: bool) -> Option<bool> {
    if link { None } else { Some(regular) }
}

enum Source {
    Receipt,
    Classification,
    Trace,
}

#[cfg_attr(verus_keep_ghost, verus_spec(source => ensures
    (source is Receipt) <==> receipt_present,
    (source is Classification) <==> (!receipt_present && classification_present),
    (source is Trace) <==> (!receipt_present && !classification_present),
))]
fn select_source(receipt_present: bool, classification_present: bool) -> Source {
    if receipt_present {
        Source::Receipt
    } else if classification_present {
        Source::Classification
    } else {
        Source::Trace
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (fields == 5 && has_discovery && same_bytes && !has_projection),
))]
fn direct_receipt(
    fields: usize,
    has_discovery: bool,
    same_bytes: bool,
    has_projection: bool,
) -> bool {
    fields == 5 && has_discovery && same_bytes && !has_projection
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (fields == 6 && schema && outputs),
))]
fn trace_header(fields: usize, schema: bool, outputs: bool) -> bool {
    fields == 6 && schema && outputs
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (!synthetic && same_hash && known_inputs && logged_zero && empty_projection),
))]
fn historical_trace(
    synthetic: bool,
    same_hash: bool,
    known_inputs: bool,
    logged_zero: bool,
    empty_projection: bool,
) -> bool {
    !synthetic && same_hash && known_inputs && logged_zero && empty_projection
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (
        ((fields == 4 && discovery is None) || (fields == 5 && discovery == Some(true)))
        && algorithm && module && hash && projection
    ),
))]
fn admissible(
    fields: usize,
    algorithm: bool,
    module: bool,
    hash: bool,
    discovery: Option<bool>,
    projection: bool,
) -> bool {
    let field_count = match discovery {
        None => fields == 4,
        Some(valid) => fields == 5 && valid,
    };
    field_count && algorithm && module && hash && projection
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{
        Source, admissible, candidate, direct_receipt, historical_trace, select_source,
        trace_header,
    };
    use crate::publication_bytes::{lake_input_hash, lowercase_hex, valid_name};
    use crate::publication_files::{directory, optional_file, stat};
    use crate::unique_json::decode;
    use rustix::fs::{self, FileType, Mode, OFlags};
    use rustix::io::Errno;
    use serde::de::{MapAccess, SeqAccess, Visitor};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::fs::File;
    use std::path::Path;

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
        value
            .as_str()
            .filter(|s| lowercase_hex(s.as_bytes(), width))
    }

    fn direct(dir: &File, name: &str, receipt: &[u8]) -> Option<Evidence> {
        let live = optional_file(dir, &format!("{name}.json"))?;
        let value = ordered(&live)?;
        let digest = format!("{:x}", Sha256::digest(&live));
        let Evidence(mut fields) = ordered(receipt)?;
        if !direct_receipt(
            fields.len(),
            fields.iter().any(|(key, _)| key == "discovery_sha256"),
            fields.iter().any(|(key, field)| {
                key == "projection_sha256" && matches!(field, Field::Text(s) if s == &digest)
            }),
            fields.iter().any(|(key, _)| key == "projection"),
        ) {
            return None;
        }
        fields.retain(|(key, _)| key != "projection_sha256");
        fields.push(("projection".into(), Field::Object(value)));
        Some(Evidence(fields))
    }

    // Lake folds the child hashes in order, including repeated and nested inputs.
    fn input_hash(tree: &Value) -> Option<u64> {
        let entries = tree.as_array()?;
        let mut parts = Vec::with_capacity(entries.len());
        for pair in entries {
            let [label, child] = pair.as_array()?.as_slice() else {
                return None;
            };
            label.as_str()?;
            let part = if child.is_array() {
                input_hash(child)?
            } else {
                u64::from_str_radix(hex(child, 16)?, 16).ok()?
            };
            parts.push(part);
        }
        Some(lake_input_hash(parts))
    }

    fn historical(dir: &File, name: &str, verified: &Value) -> Option<Evidence> {
        let trace = decode(&optional_file(dir, &format!("{name}.json.trace"))?).ok()?;
        if !trace_header(
            trace.as_object()?.len(),
            trace["schemaVersion"] == "2025-09-10",
            trace.get("outputs").is_some(),
        ) {
            return None;
        }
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
        let dependency = trace["depHash"].as_str()?;
        if !historical_trace(
            trace["synthetic"].as_bool()?,
            dependency == format!("{:016x}", input_hash(inputs)?),
            nil == &json!(["<nil>", "00000000000006bb"])
                && arts[0] == format!("{name}:importAllArts")
                && version == &json!(["<hash>", "0112be96d6a7b8d4"]),
            zero,
            verified["inputs"].as_array().is_some_and(Vec::is_empty),
        ) {
            return None;
        }
        let value = ordered(&optional_file(dir, &format!("{name}.json"))?)?;
        Some(Evidence(vec![
            ("algorithm".into(), Field::Text(ALGORITHM.into())),
            ("module".into(), Field::Text(name.into())),
            ("compiler_inputs".into(), Field::Text(dependency.into())),
            ("projection".into(), Field::Object(value)),
        ]))
    }

    fn selectable(dir: &File, file: &str) -> Option<bool> {
        // A long module name may still leave room for the shorter trace suffix.
        let kind = match stat(dir, file) {
            Ok(Some(info)) => FileType::from_raw_mode(info.st_mode),
            Ok(None) => return Some(false),
            Err(e) if e.downcast_ref::<Errno>() == Some(&Errno::NAMETOOLONG) => return Some(false),
            Err(_) => return None,
        };
        candidate(kind == FileType::RegularFile, kind == FileType::Symlink)
    }

    // A selected sidecar that cannot be read or validated supplies no evidence.
    // The report itself has already been verified and can still be published.
    pub(crate) fn publication_evidence(
        build: &Path,
        name: &str,
        verified: &Value,
    ) -> Option<Evidence> {
        if !valid_name(name) {
            return None;
        }
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let root = File::from(fs::open(build, flags, Mode::empty()).ok()?);
        let dir = directory(&root, Path::new("lean-inspector/judge-inputs")).ok()??;
        let receipt_name = format!("{name}.projection-receipt.json");
        let receipt = selectable(&dir, &receipt_name)?;
        let classification_name = format!("{name}.json.classification.json");
        let classification = !receipt && selectable(&dir, &classification_name)?;
        let proof = match select_source(receipt, classification) {
            Source::Receipt => direct(&dir, name, &optional_file(&dir, &receipt_name)?)?,
            Source::Classification => ordered(&optional_file(&dir, &classification_name)?)?,
            Source::Trace => historical(&dir, name, verified)?,
        };
        let fields = serde_json::to_value(&proof).ok()?;
        admissible(
            proof.0.len(),
            fields["algorithm"] == ALGORITHM,
            fields["module"] == name,
            hex(&fields["compiler_inputs"], 16).is_some(),
            fields
                .get("discovery_sha256")
                .map(|value| hex(value, 64).is_some()),
            fields.get("projection") == Some(verified),
        )
        .then_some(proof)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::observer_io::Scratch;
        use serde_json::json;
        use std::fs;

        #[test]
        fn links_and_special_files_cannot_supply_classification() {
            use std::os::unix::fs::symlink;
            let dir =
                Scratch::named(&std::env::temp_dir(), &uuid::Uuid::new_v4().to_string()).unwrap();
            let base = dir.0.join("lean-inspector/judge-inputs");
            fs::create_dir_all(&base).unwrap();
            let path = base.join("A.json.classification.json");
            let proof = json!({"projection":{},"module":"A","compiler_inputs":"4e1046c2f34f107c",
                "algorithm":ALGORITHM})
            .to_string();
            let read = || publication_evidence(&dir.0, "A", &json!({})).is_some();
            let other = dir.0.join("proof");
            fs::write(&other, &proof).unwrap();
            symlink(&other, &path).unwrap();
            assert!(!read());
            fs::remove_file(&path).unwrap();
            fs::create_dir(&path).unwrap();
            assert!(!read());
            fs::remove_dir(&path).unwrap();
            let fifo = std::ffi::CString::new(path.as_os_str().as_encoded_bytes()).unwrap();
            // SAFETY: the NUL-terminated path stays live for the entire call.
            assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
            assert!(!read());
            fs::remove_file(&path).unwrap();
            fs::write(&path, &proof).unwrap();
            assert!(read());
            let real = dir.0.join("original");
            fs::rename(&base, &real).unwrap();
            symlink(&real, &base).unwrap();
            assert!(!read());
            fs::remove_file(&base).unwrap();
            fs::rename(real, base).unwrap();
            assert!(read());
        }

        #[test]
        fn classification_binds_only_the_verified_projection_and_preserves_wire_order() {
            let dir =
                Scratch::named(&std::env::temp_dir(), &uuid::Uuid::new_v4().to_string()).unwrap();
            let base = dir.0.join("lean-inspector/judge-inputs");
            fs::create_dir_all(&base).unwrap();
            let path = base.join("D5.A.json.classification.json");
            let live = concat!(
                r#"{"module":"D5.A","schema":"stratalint-judge-input-projection-v1","inputs":["#,
                r#"{"type":"LeanInformationAudit.Contract.Seal","name":"Z","owner":"D5.A"},"#,
                r#"{"owner":"D5.A","name":"A","type":"LeanInformationAudit.Contract.Registration"}]}"#,
            );

            let verified: Value = serde_json::from_str(live).unwrap();
            let proof = format!(
                r#"{{"projection":{live},"module":"D5.A","compiler_inputs":"4e1046c2f34f107c","algorithm":"{ALGORITHM}"}}"#
            );
            let read = || {
                publication_evidence(&dir.0, "D5.A", &verified)
                    .map(|e| serde_json::to_string(&e).unwrap())
            };
            assert!(read().is_none());
            for invalid in [
                proof.replacen("4e1046c2f34f107c", "4E1046c2f34f107c", 1),
                proof.replace(ALGORITHM, "unknown"),
                proof.replace("D5.A", "D5.B"),
                proof.replacen('{', r#"{"module":"D5.A","#, 1),
                proof.replacen('{', r#"{"extra":"x","#, 1),
                proof.replacen("Seal", "Registration", 1),
            ] {
                fs::write(&path, invalid).unwrap();
                assert!(read().is_none());
            }
            fs::write(&path, &proof).unwrap();
            assert!(publication_evidence(&dir.0, "D5.A", &json!({})).is_none());
            assert_eq!(read().as_deref(), Some(proof.as_str()));
        }

        const HISTORICAL_MODULE: &str = "D5.A";
        const HISTORICAL_PROJECTION: &str =
            r#"{"schema":"stratalint-judge-input-projection-v1","inputs":[],"module":"D5.A"}"#;
        const HISTORICAL_INPUTS_HASH: &str = "4e1046c2f34f107c";

        struct ProjectionFiles {
            build: Scratch,
            live: std::path::PathBuf,
            verified: Value,
        }

        impl ProjectionFiles {
            fn new() -> Self {
                let build =
                    Scratch::named(&std::env::temp_dir(), &uuid::Uuid::new_v4().to_string())
                        .unwrap();
                let base = build.0.join("lean-inspector/judge-inputs");
                fs::create_dir_all(&base).unwrap();
                let live = base.join("D5.A.json");
                fs::write(&live, HISTORICAL_PROJECTION).unwrap();
                let verified = serde_json::from_str(HISTORICAL_PROJECTION).unwrap();
                Self {
                    build,
                    live,
                    verified,
                }
            }

            fn wire(&self) -> Option<String> {
                publication_evidence(&self.build.0, HISTORICAL_MODULE, &self.verified)
                    .map(|e| serde_json::to_string(&e).unwrap())
            }
        }

        fn trace_fixture() -> Value {
            json!({
                "schemaVersion": "2025-09-10", "depHash": HISTORICAL_INPUTS_HASH,
                "synthetic": false, "outputs": "ignored",
                "log": [{"message": "stdout:\nLEAN_INSPECTOR_DISCOVER module=D5.A inputs=0"}, null],
                "inputs": [
                    ["<nil>", "00000000000006bb"],
                    ["D5.A:importAllArts", [["M", "fedcba9876543210"], ["M", "0000000000000123"]]],
                    ["<hash>", "0112be96d6a7b8d4"]
                ]
            })
        }

        fn receipt_fixture(bytes: &[u8]) -> String {
            use sha2::{Digest, Sha256};
            let digest = format!("{:x}", Sha256::digest(bytes));
            let discovery = "f".repeat(64);
            format!(
                r#"{{"module":"{HISTORICAL_MODULE}","projection_sha256":"{digest}","discovery_sha256":"{discovery}","algorithm":"{ALGORITHM}","compiler_inputs":"{HISTORICAL_INPUTS_HASH}"}}"#
            )
        }

        #[test]
        fn selects_sidecars_in_precedence_order_and_rejects_invalid_winners() {
            let f = ProjectionFiles::new();
            let trace = f.live.with_extension("json.trace");
            let classification = f.live.with_extension("json.classification.json");
            let receipt = f.live.with_extension("projection-receipt.json");
            fs::write(&trace, trace_fixture().to_string()).unwrap();
            let historical = format!(
                r#"{{"algorithm":"{ALGORITHM}","module":"{HISTORICAL_MODULE}","compiler_inputs":"{HISTORICAL_INPUTS_HASH}","projection":{HISTORICAL_PROJECTION}}}"#
            );
            assert_eq!(f.wire().as_deref(), Some(historical.as_str()));

            let discovery = "a".repeat(64);
            let legacy = format!(
                r#"{{"projection":{HISTORICAL_PROJECTION},"discovery_sha256":"{discovery}","algorithm":"{ALGORITHM}","module":"{HISTORICAL_MODULE}","compiler_inputs":"{HISTORICAL_INPUTS_HASH}"}}"#
            );
            fs::write(
                &classification,
                legacy.replace(discovery.as_str(), &discovery.to_uppercase()),
            )
            .unwrap();
            assert!(
                f.wire().is_none(),
                "invalid classification fell back to trace"
            );
            fs::write(&classification, &legacy).unwrap();
            assert_eq!(f.wire().as_deref(), Some(legacy.as_str()));

            let live: Vec<u8> = format!("{HISTORICAL_PROJECTION}\n")
                .encode_utf16()
                .flat_map(u16::to_le_bytes)
                .collect();
            fs::write(&f.live, &live).unwrap();
            let direct = receipt_fixture(&live);
            fs::write(&receipt, &direct).unwrap();
            let discovery = "f".repeat(64);
            let expected = format!(
                r#"{{"module":"{HISTORICAL_MODULE}","discovery_sha256":"{discovery}","algorithm":"{ALGORITHM}","compiler_inputs":"{HISTORICAL_INPUTS_HASH}","projection":{HISTORICAL_PROJECTION}}}"#
            );
            assert_eq!(f.wire().as_deref(), Some(expected.as_str()));

            fs::write(&f.live, HISTORICAL_PROJECTION).unwrap();
            assert!(
                f.wire().is_none(),
                "changed projection bytes fell back to classification"
            );
            fs::write(&f.live, &live).unwrap();
            let mut incomplete: Value = serde_json::from_str(&direct).unwrap();
            incomplete
                .as_object_mut()
                .unwrap()
                .remove("discovery_sha256");
            fs::write(&receipt, incomplete.to_string()).unwrap();
            assert!(
                f.wire().is_none(),
                "receipt without discovery digest was accepted"
            );

            fs::write(&receipt, &direct).unwrap();
            let mut other = f.verified.clone();
            other["inputs"] = json!([{
                "type": "LeanInformationAudit.Contract.Seal", "owner": HISTORICAL_MODULE, "name": "Z"
            }]);
            fs::write(
                &classification,
                legacy.replace(HISTORICAL_PROJECTION, &other.to_string()),
            )
            .unwrap();
            assert!(
                publication_evidence(&f.build.0, HISTORICAL_MODULE, &other).is_none(),
                "receipt with a different projection bypassed verified equality"
            );
            fs::remove_file(&receipt).unwrap();
            assert!(publication_evidence(&f.build.0, HISTORICAL_MODULE, &other).is_some());
        }

        #[test]
        fn skip_non_files_without_discarding_the_next_regular_sidecar() {
            let f = ProjectionFiles::new();
            let receipt = f.live.with_extension("projection-receipt.json");
            let classification = f.live.with_extension("json.classification.json");
            fs::create_dir(&receipt).unwrap();
            fs::create_dir(&classification).unwrap();
            fs::write(
                f.live.with_extension("json.trace"),
                trace_fixture().to_string(),
            )
            .unwrap();
            let historical = f.wire().expect("directory hid the trace");
            fs::remove_dir(&classification).unwrap();
            let legacy = historical.replace(HISTORICAL_INPUTS_HASH, "123456789abcdef0");
            fs::write(classification, &legacy).unwrap();
            assert_eq!(f.wire().as_deref(), Some(legacy.as_str()));
        }

        #[test]
        fn long_module_names_can_still_publish_shorter_trace_paths() {
            let f = ProjectionFiles::new();
            // For NAME_MAX 255 the trace fits, but both higher-priority names exceed the limit.
            let name = "A".repeat(232);
            let live = f.live.with_file_name(format!("{name}.json"));
            let projection = HISTORICAL_PROJECTION.replace(HISTORICAL_MODULE, &name);
            fs::write(&live, &projection).unwrap();
            fs::write(
                live.with_extension("json.trace"),
                trace_fixture()
                    .to_string()
                    .replace(HISTORICAL_MODULE, &name),
            )
            .unwrap();
            let verified = serde_json::from_str(&projection).unwrap();
            let proof = publication_evidence(&f.build.0, &name, &verified).unwrap();
            assert_eq!(
                serde_json::to_value(proof).unwrap()["compiler_inputs"],
                HISTORICAL_INPUTS_HASH
            );
        }

        #[test]
        fn direct_receipt_preserves_nonempty_inputs_and_wire_order() {
            let f = ProjectionFiles::new();
            let live = HISTORICAL_PROJECTION.replace(
                "[]",
                r#"[{"type":"LeanInformationAudit.Contract.Seal","owner":"D5.A","name":"Z"}]"#,
            );
            fs::write(&f.live, &live).unwrap();
            let receipt = receipt_fixture(live.as_bytes());
            fs::write(f.live.with_extension("projection-receipt.json"), receipt).unwrap();
            let verified = serde_json::from_str(&live).unwrap();
            let evidence = publication_evidence(&f.build.0, HISTORICAL_MODULE, &verified).unwrap();
            let discovery = "f".repeat(64);
            let expected = format!(
                r#"{{"module":"{HISTORICAL_MODULE}","discovery_sha256":"{discovery}","algorithm":"{ALGORITHM}","compiler_inputs":"{HISTORICAL_INPUTS_HASH}","projection":{live}}}"#
            );
            assert_eq!(serde_json::to_vec(&evidence).unwrap(), expected.as_bytes());
        }

        #[test]
        fn historical_trace_requires_ordered_inputs_and_the_zero_discovery_log() {
            let f = ProjectionFiles::new();
            let path = f.live.with_extension("json.trace");
            let mut trace = trace_fixture();
            let write = |trace: &Value| fs::write(&path, trace.to_string()).unwrap();
            write(&trace);
            assert!(f.wire().is_some());

            trace["inputs"][1][1].as_array_mut().unwrap().reverse();
            write(&trace);
            assert!(
                f.wire().is_none(),
                "trace accepted with stale dependency hash"
            );
            trace["inputs"][1][1].as_array_mut().unwrap().reverse();
            trace["log"].as_array_mut().unwrap().reverse();
            write(&trace);
            assert!(
                f.wire().is_none(),
                "trace accepted with malformed leading log row"
            );
            trace["log"].as_array_mut().unwrap().reverse();
            trace["synthetic"] = json!(true);
            write(&trace);
            assert!(f.wire().is_none(), "synthetic trace accepted");
            trace["synthetic"] = json!(false);
            write(&trace);
            let mut nonempty = f.verified.clone();
            nonempty["inputs"] = json!([{
                "type": "LeanInformationAudit.Contract.Seal", "owner": HISTORICAL_MODULE, "name": "Z"
            }]);
            fs::write(&f.live, nonempty.to_string()).unwrap();
            assert!(publication_evidence(&f.build.0, HISTORICAL_MODULE, &nonempty).is_none());
        }

        #[test]
        fn receipts_and_historical_traces_reject_linked_files() {
            use std::os::unix::fs::symlink;
            let f = ProjectionFiles::new();
            let target = f.build.0.join("outside-judge-inputs");
            let check_links = |paths: &[&Path]| {
                assert!(f.wire().is_some());
                for path in paths {
                    fs::rename(path, &target).unwrap();
                    symlink(&target, path).unwrap();
                    assert!(f.wire().is_none(), "followed symlink at {}", path.display());
                    fs::remove_file(path).unwrap();
                    fs::rename(&target, path).unwrap();
                }
            };

            let trace = f.live.with_extension("json.trace");
            fs::write(&trace, trace_fixture().to_string()).unwrap();
            let classification = f.live.with_extension("json.classification.json");
            fs::write(
                &classification,
                json!({
                    "projection": f.verified, "algorithm": ALGORITHM,
                    "module": HISTORICAL_MODULE, "compiler_inputs": HISTORICAL_INPUTS_HASH
                })
                .to_string(),
            )
            .unwrap();
            let receipt = f.live.with_extension("projection-receipt.json");
            fs::write(&receipt, receipt_fixture(HISTORICAL_PROJECTION.as_bytes())).unwrap();
            check_links(&[&receipt, &f.live]);
            fs::remove_file(&receipt).unwrap();
            check_links(&[&classification]);
            fs::remove_file(&classification).unwrap();
            check_links(&[&trace, &f.live]);
        }
    }
}
