//! Optional classification attached by the current Lake judgeInputs facet.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (fields == 4 && algorithm && module && hash && projection),
))]
fn admissible(fields: usize, algorithm: bool, module: bool, hash: bool, projection: bool) -> bool {
    fields == 4 && algorithm && module && hash && projection
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use serde::de::{MapAccess, SeqAccess, Visitor};
    use serde::{Deserialize, Deserializer, Serialize, Serializer};
    use serde_json::Value;
    use std::path::Path;

    const ALGORITHM: &str = "stratalint-judge-input-types-v2";

    // A shard hashes the compact JSON in insertion order. All leaves of a
    // Lake classification are strings, including the hashes.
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

    // The worker writes compact UTF-8 JSON with four fields. Require equality
    // with the projection from the very ZIP whose materials we just checked.
    // A missing or unusable classification never prevents publishing the report.
    pub(crate) fn publication_evidence(
        build: &Path,
        name: &str,
        verified: &Value,
    ) -> Option<Evidence> {
        let bytes = crate::progress_scan::runtime::optional_file(
            build,
            Path::new("lean-inspector/judge-inputs"),
            &format!("{name}.json.classification.json"),
        )?;
        let Field::Object(proof) = serde_json::from_slice(&bytes).ok()? else {
            return None;
        };
        let fields = serde_json::to_value(&proof).ok()?;
        super::admissible(
            proof.0.len(),
            fields["algorithm"] == ALGORITHM,
            fields["module"] == name,
            fields["compiler_inputs"]
                .as_str()
                .is_some_and(|s| crate::policy::lowercase_hex(s.as_bytes(), 16)),
            fields["projection"] == *verified,
        )
        .then_some(proof)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::module_promotion::runtime::Scratch;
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
    }
}
