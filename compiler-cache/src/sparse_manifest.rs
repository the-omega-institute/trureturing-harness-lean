//! Bind the downloaded manifest to one published Release before inspecting its producer.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (partition@ == requested@ && tag@ == expected@ && same_key && valid_commit && valid_id)
))]
fn attributed(
    partition: &[u8],
    requested: &[u8],
    tag: &[u8],
    expected: &[u8],
    same_key: bool,
    valid_commit: bool,
    valid_id: bool,
) -> bool {
    equal_bytes(partition, requested)
        && equal_bytes(tag, expected)
        && same_key
        && valid_commit
        && valid_id
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (verification && ci && valid_name && integration)
))]
fn named_scope(verification: bool, ci: bool, valid_name: bool, integration: bool) -> bool {
    verification && ci && valid_name && integration
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (!present || text)))]
fn candidate_scope(present: bool, text: bool) -> bool {
    !present || text
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.is_some() == (prior <= 99 * 1_610_612_736 && 0 < size && size <= 1_610_612_736),
    next.is_some() ==> next.unwrap() == prior + size && next.unwrap() <= 100 * 1_610_612_736
))]
fn add_part(prior: u64, size: u64) -> Option<u64> {
    // At most 99 earlier chunks of 1.5 GiB each.
    if prior <= 99 * 1_610_612_736 && size > 0 && size <= 1_610_612_736 {
        Some(prior + size)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (claimed@ == computed@ && !has_parts && 0 < size && size <= 100 * 1_610_612_736)
))]
fn physical_volume(claimed: &[u8], computed: &[u8], has_parts: bool, size: u64) -> bool {
    equal_bytes(claimed, computed) && !has_parts && size > 0 && size <= 100 * 1_610_612_736
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (0 < size && size <= 32 * 1024 * 1024)
))]
fn index_size(size: u64) -> bool {
    size > 0 && size <= 32 * 1024 * 1024
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::publication_policy::{commit_id, lowercase_hex};
    use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
    use serde_json::{Map, Value};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::fmt;
    use time::{Date, Month, Time};

    pub(super) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const MANIFEST: &str = "manifest.json";
    const ATTRIBUTION: &str = "snapshot partition or source attribution mismatch";
    const INVENTORY: &str = "snapshot asset set is incomplete";
    const PARTS: &str = "invalid archive parts inventory";
    const SCOPE: &str = "test volume scope requires a named protected integration publication";
    const DIGEST: &str = "transferred asset digest mismatch";

    pub(crate) fn prefix(
        partition: &str,
        key: &Value,
        verification: bool,
        layout: u8,
    ) -> Result<String> {
        let stem = match (verification, layout) {
            (false, 4) => "lean-cache-v2-",
            (false, 5) => "lean-cache-v3-",
            (false, 6) => "lean-cache-v4-",
            (true, 4) => "lean-cache-verify-v1-",
            (true, 5) => "lean-cache-verify-v2-",
            (true, 6) => "lean-cache-verify-v3-",
            _ => return Err("unsupported snapshot layout".into()),
        };
        let format = key["report_format"]
            .as_str()
            .ok_or("missing report format")?;
        let execution = key["execution_sha256"]
            .as_str()
            .ok_or("missing execution digest")?;
        let partition = partition.replace('/', "-");
        Ok(format!(
            "{stem}{partition}-report-{format}-env-{execution:.12}-"
        ))
    }

    fn name_byte(b: u8) -> bool {
        b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-')
    }

    pub(crate) fn namespace(
        partition: &str,
        key: &Value,
        verification: bool,
        identity: &str,
        test_id: Option<&str>,
        source_ref: Option<&str>,
    ) -> Result<String> {
        let mut address = prefix(partition, key, verification, 6)?;
        // The selector asks for the CI namespace using the sentinel "ci-publisher".
        let ci = identity.starts_with("ci-");
        address.push_str(if ci { "ci-" } else { "local-" });
        if let Some(test) = test_id {
            let branch = source_ref.ok_or(SCOPE)?;
            let valid_name = test.len() <= 80
                && test
                    .as_bytes()
                    .first()
                    .is_some_and(u8::is_ascii_alphanumeric)
                && test.bytes().all(name_byte);
            let integration = branch
                .strip_prefix("refs/heads/integration-")
                .is_some_and(|tail| {
                    !tail.is_empty() && tail.bytes().all(|b| name_byte(b) || b == b'/')
                });
            if !named_scope(verification, ci, valid_name, integration) {
                return Err(SCOPE.into());
            }
            let digest = Sha256::digest(serde_json::to_vec(&[branch, test])?);
            address.push_str(&format!("test-{digest:x}"));
        }
        Ok(address)
    }

    fn positive(value: &str) -> bool {
        !value.is_empty() && !value.starts_with('0') && value.bytes().all(|b| b.is_ascii_digit())
    }

    pub(crate) fn valid_publication_id(id: &str) -> bool {
        if let Some(ci) = id.strip_prefix("ci-") {
            return ci
                .split_once('-')
                .is_some_and(|(run, attempt)| positive(run) && positive(attempt));
        }
        let Some((sha, stamp)) = id.strip_prefix("local-").and_then(|s| s.split_once('-')) else {
            return false;
        };
        lowercase_hex(sha.as_bytes(), 12)
            && stamp.len() == 22
            && stamp.bytes().enumerate().all(|(i, b)| match i {
                8 => b == b'T',
                21 => b == b'Z',
                _ => b.is_ascii_digit(),
            })
    }

    // Tag enumeration checks only the shape. The manifest also binds the actual date.
    fn check_identity(manifest: &Value, id: &str, commit: &str) -> Result<()> {
        if let Some(ci) = id.strip_prefix("ci-") {
            let (run, attempt) = ci.split_once('-').ok_or(ATTRIBUTION)?;
            if manifest["workflow_run_id"] != run || manifest["workflow_run_attempt"] != attempt {
                return Err(ATTRIBUTION.into());
            }
        } else {
            let (sha, stamp) = id
                .strip_prefix("local-")
                .and_then(|s| s.split_once('-'))
                .ok_or(ATTRIBUTION)?;
            if !commit.starts_with(sha) {
                return Err(ATTRIBUTION.into());
            }
            // valid_publication_id has checked the ASCII widths, including six fractional digits.
            let year: i32 = stamp[..4].parse()?;
            let month = Month::try_from(stamp[4..6].parse::<u8>()?)?;
            if year == 0 {
                return Err("invalid local publication year".into());
            }
            Date::from_calendar_date(year, month, stamp[6..8].parse()?)?;
            Time::from_hms(
                stamp[9..11].parse()?,
                stamp[11..13].parse()?,
                stamp[13..15].parse()?,
            )?;
        }
        Ok(())
    }

    // Require unique decoded names at every depth, including unconsumed extensions.
    struct Unique(Value);

    impl<'de> Deserialize<'de> for Unique {
        fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
            decoder.deserialize_any(Reader).map(Self)
        }
    }

    struct Reader;

    impl<'de> Visitor<'de> for Reader {
        type Value = Value;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a JSON value with unique object keys")
        }

        fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<Value, M::Error> {
            let mut object = Map::new();
            while let Some(key) = map.next_key::<String>()? {
                if object.contains_key(&key) {
                    return Err(de::Error::custom(format!("{key}: duplicate JSON field")));
                }
                object.insert(key, map.next_value::<Unique>()?.0);
            }
            Ok(Value::Object(object))
        }

        fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> std::result::Result<Value, S::Error> {
            let mut array = Vec::new();
            while let Some(item) = seq.next_element::<Unique>()? {
                array.push(item.0);
            }
            Ok(Value::Array(array))
        }

        fn visit_str<E>(self, s: &str) -> std::result::Result<Value, E> {
            Ok(s.into())
        }
        fn visit_u64<E>(self, n: u64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        fn visit_i64<E>(self, n: i64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        fn visit_f64<E>(self, n: f64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        fn visit_bool<E>(self, b: bool) -> std::result::Result<Value, E> {
            Ok(b.into())
        }
        fn visit_unit<E>(self) -> std::result::Result<Value, E> {
            Ok(Value::Null)
        }
    }

    // json.loads(bytes) also recognizes UTF-16/32 from a BOM or the first JSON
    // character. The caller hashes and measures the wire bytes before decoding.
    // Both decoders retain serde_json's default recursion guard. Including the
    // root, the 128th nested object or array is rejected even in unused fields.
    pub(crate) fn decode(bytes: &[u8]) -> Result<Value> {
        let (width, little, data) = match bytes {
            [0, 0, 0xfe, 0xff, rest @ ..] => (4, false, rest),
            [0xff, 0xfe, 0, 0, rest @ ..] => (4, true, rest),
            [0xfe, 0xff, rest @ ..] => (2, false, rest),
            [0xff, 0xfe, rest @ ..] => (2, true, rest),
            [0, 0, _, _, ..] => (4, false, bytes),
            [_, 0, 0, 0, ..] => (4, true, bytes),
            [0, _, ..] => (2, false, bytes),
            [_, 0, ..] => (2, true, bytes),
            _ => {
                let utf8 = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(bytes);
                return Ok(serde_json::from_slice::<Unique>(utf8)?.0);
            }
        };
        if !data.len().is_multiple_of(width) {
            return Err("truncated manifest code unit".into());
        }
        let mut text = String::new();
        if width == 2 {
            let units = data.chunks_exact(2).map(|pair| {
                let word = [pair[0], pair[1]];
                if little {
                    u16::from_le_bytes(word)
                } else {
                    u16::from_be_bytes(word)
                }
            });
            for character in char::decode_utf16(units) {
                text.push(character?);
            }
        } else {
            for chunk in data.chunks_exact(4) {
                let word = chunk.try_into()?;
                let scalar = if little {
                    u32::from_le_bytes(word)
                } else {
                    u32::from_be_bytes(word)
                };
                text.push(char::try_from(scalar)?);
            }
        }
        Ok(serde_json::from_str::<Unique>(&text)?.0)
    }

    fn digest(value: &Value) -> bool {
        value
            .as_str()
            .is_some_and(|s| lowercase_hex(s.as_bytes(), 64))
    }

    fn entry_size(entry: &Value, name: &str) -> Option<u64> {
        if entry.as_object()?.len() != 3 || entry["name"] != name || !digest(&entry["sha256"]) {
            return None;
        }
        entry["bytes"].as_u64()
    }

    fn declared_parts(manifest: &Value, layout: u8) -> Result<&[Value]> {
        let asset = if layout == 5 {
            "lean-members"
        } else {
            "lean-build.tgz"
        };
        let parts = manifest["parts"]
            .as_array()
            .filter(|parts| (1..=100).contains(&parts.len()))
            .ok_or(PARTS)?;
        let mut total = 0;
        for (i, part) in parts.iter().enumerate() {
            let name = if parts.len() == 1 {
                asset.to_owned()
            } else {
                format!("{asset}.part-{i:02}")
            };
            total = add_part(total, entry_size(part, &name).ok_or(PARTS)?).ok_or(PARTS)?;
        }
        if manifest["archive_bytes"].as_u64() != Some(total) {
            return Err("archive byte count does not match its parts".into());
        }
        Ok(parts)
    }

    fn check_volume(
        partition: &str,
        key: &Value,
        verification: bool,
        id: &str,
        manifest: &Value,
    ) -> Result<()> {
        let test = match &manifest["volume_test_id"] {
            Value::Null => None,
            value => Some(value.as_str().ok_or(SCOPE)?),
        };
        let scope = namespace(
            partition,
            key,
            verification,
            id,
            test,
            manifest["source_ref"].as_str(),
        )?;
        if !physical_volume(
            manifest["volume_scope"]
                .as_str()
                .unwrap_or_default()
                .as_bytes(),
            scope.as_bytes(),
            manifest.get("parts").is_some(),
            manifest["archive_bytes"].as_u64().unwrap_or_default(),
        ) {
            return Err("invalid physical volume namespace or snapshot size".into());
        }
        Ok(())
    }

    fn declared_entries<'a>(
        manifest: &'a Value,
        layout: u8,
        partition: &str,
        key: &Value,
        verification: bool,
        id: &str,
    ) -> Result<Vec<&'a Value>> {
        let mut entries = Vec::new();
        if layout == 6 {
            check_volume(partition, key, verification, id, manifest)?;
        } else {
            entries.extend(declared_parts(manifest, layout)?);
        }
        if layout >= 5 {
            if !digest(&manifest["archive_sha256"]) || !digest(&manifest["lake_inputs_sha256"]) {
                return Err("invalid indexed archive or workspace digest".into());
            }
            let index = &manifest["index"];
            if !entry_size(index, "index.json.gz").is_some_and(index_size) {
                return Err("invalid Release index asset".into());
            }
            entries.push(index);
        }
        Ok(entries)
    }

    fn inventory(metadata: &Value) -> Result<BTreeMap<&str, &Value>> {
        let mut assets = BTreeMap::new();
        if let Some(items) = metadata.as_object().ok_or(INVENTORY)?.get("assets") {
            for item in items.as_array().ok_or(INVENTORY)? {
                let name = item["name"].as_str().ok_or(INVENTORY)?;
                if assets.insert(name, item).is_some() {
                    return Err(INVENTORY.into());
                }
            }
        }
        Ok(assets)
    }

    /// Check asset list structure and unique names before downloading manifest.json.
    pub(crate) fn validate_assets(metadata: &Value) -> Result<()> {
        inventory(metadata).map(|_| ())
    }

    fn check_assets(
        assets: &BTreeMap<&str, &Value>,
        entries: &[&Value],
        indexed: bool,
        length: usize,
    ) -> Result<()> {
        // Declared names are distinct by construction, including the index and manifest.
        if assets.len() != entries.len() + 1
            || entries.iter().any(|e| {
                e["name"]
                    .as_str()
                    .is_none_or(|name| !assets.contains_key(name))
            })
        {
            return Err(INVENTORY.into());
        }
        if indexed {
            if assets[MANIFEST]["size"].as_u64() != Some(length as u64) {
                return Err("transferred manifest size mismatch".into());
            }
            let mut ids = BTreeSet::new();
            for asset in assets.values() {
                if !asset["id"]
                    .as_u64()
                    .is_some_and(|id| id > 0 && ids.insert(id))
                {
                    return Err("invalid indexed Release asset identities".into());
                }
            }
        }
        for entry in entries {
            let asset = assets[entry["name"].as_str().ok_or(INVENTORY)?];
            let sha = entry["sha256"].as_str().ok_or(DIGEST)?;
            if asset["digest"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                != Some(sha)
            {
                return Err(DIGEST.into());
            }
            if asset["size"].as_u64() != entry["bytes"].as_u64() {
                return Err("transferred asset size mismatch".into());
            }
        }
        Ok(())
    }

    /// Authenticate the manifest and its declared inventory without fetching archive or index bytes.
    pub(crate) fn snapshot(
        partition: &str,
        tag: &str,
        key: &Value,
        verification: bool,
        metadata: &Value,
        bytes: &[u8],
    ) -> Result<Value> {
        if metadata["draft"] != false || metadata["tag_name"] != tag {
            return Err("snapshot is not published".into());
        }
        let assets = inventory(metadata)?;
        let manifest_asset = assets.get(MANIFEST).ok_or(DIGEST)?;
        if manifest_asset["digest"] != format!("sha256:{:x}", Sha256::digest(bytes)) {
            return Err(DIGEST.into());
        }
        let manifest = decode(bytes)?;
        if !manifest.is_object() {
            return Err("snapshot manifest must be an object".into());
        }
        let layout = match manifest["schema"].as_str() {
            Some("lean-release-seed-v4") => 4,
            Some("lean-release-seed-v5") => 5,
            Some("lean-release-seed-v6") => 6,
            _ => return Err(ATTRIBUTION.into()),
        };
        let commit = manifest["producer_commit_sha"]
            .as_str()
            .ok_or(ATTRIBUTION)?;
        let id = manifest["publication_id"].as_str().ok_or(ATTRIBUTION)?;
        let expected = prefix(partition, key, verification, layout)? + id;
        if !attributed(
            manifest["partition"]
                .as_str()
                .ok_or(ATTRIBUTION)?
                .as_bytes(),
            partition.as_bytes(),
            tag.as_bytes(),
            expected.as_bytes(),
            &manifest["cache_key"] == key,
            commit_id(commit.as_bytes()),
            valid_publication_id(id),
        ) {
            return Err(ATTRIBUTION.into());
        }
        check_identity(&manifest, id, commit)?;
        let entries = declared_entries(&manifest, layout, partition, key, verification, id)?;
        check_assets(&assets, &entries, layout >= 5, bytes.len())?;
        // The observer sends a string for every candidate, defaulting only absent scopes.
        let scope = manifest.get("volume_scope");
        if !candidate_scope(scope.is_some(), scope.is_some_and(Value::is_string)) {
            return Err("candidate volume_scope must be a string".into());
        }
        Ok(manifest)
    }
}

#[cfg(test)]
mod tests {
    use super::runtime::*;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};

    const PARTITION: &str = "rev/linux-x64";
    const REF: &str = "refs/heads/integration-ci-a-tests";
    const TEST: &str = "packaged-fixture";
    const SCOPE: &str = concat!(
        "lean-cache-verify-v3-rev-linux-x64-report-raw-env-aaaaaaaaaaaa-ci-test-",
        "44b7f2d428a75bf7b5219ce5e0f82c0b187d55287797036c8bfdf8d256a1f492"
    );

    fn key() -> Value {
        json!({"report_format": "raw", "execution_sha256": "a".repeat(64)})
    }

    fn entry(name: &str, bytes: u64) -> Value {
        json!({"name": name, "sha256": "b".repeat(64), "bytes": bytes})
    }

    fn fixture(layout: u8) -> (String, Value) {
        let tag = prefix(PARTITION, &key(), true, layout).unwrap() + "ci-1-2";
        let mut manifest = json!({
            "schema": format!("lean-release-seed-v{layout}"), "partition": PARTITION,
            "cache_key": key(), "producer_commit_sha": "d".repeat(40), "publication_id": "ci-1-2",
            "workflow_run_id": "1", "workflow_run_attempt": "2", "archive_bytes": 3
        });
        if layout >= 5 {
            manifest["index"] = entry("index.json.gz", 32 * 1024 * 1024);
            manifest["archive_sha256"] = json!("a".repeat(64));
            manifest["lake_inputs_sha256"] = json!("c".repeat(64));
        }
        match layout {
            4 => manifest["parts"] = json!([entry("lean-build.tgz", 3)]),
            5 => {
                manifest["parts"] = json!([
                    entry("lean-members.part-00", 1),
                    entry("lean-members.part-01", 2)
                ])
            }
            _ => {
                manifest["source_ref"] = json!(REF);
                manifest["volume_test_id"] = json!(TEST);
                manifest["volume_scope"] = json!(SCOPE);
            }
        }
        (tag, manifest)
    }

    fn metadata(tag: &str, manifest: &Value, bytes: &[u8]) -> Value {
        let mut assets = vec![json!({
            "name": "manifest.json", "digest": format!("sha256:{:x}", Sha256::digest(bytes)),
            "size": bytes.len(), "id": 1
        })];
        let parts = manifest["parts"].as_array().into_iter().flatten();
        for part in parts.chain(manifest.get("index")) {
            assets.push(json!({
                "name": part["name"], "size": part["bytes"], "id": assets.len() + 1,
                "digest": format!("sha256:{}", part["sha256"].as_str().unwrap())
            }));
        }
        json!({"tag_name": tag, "draft": false, "assets": assets})
    }

    fn check(tag: &str, manifest: &Value) -> Result<Value> {
        let bytes = serde_json::to_vec(manifest)?;
        snapshot(
            PARTITION,
            tag,
            &key(),
            true,
            &metadata(tag, manifest, &bytes),
            &bytes,
        )
    }

    #[test]
    fn layouts_and_named_scope() {
        for layout in 4..=6 {
            let (tag, manifest) = fixture(layout);
            assert!(tag.starts_with(&format!("lean-cache-verify-v{}-", layout - 3)));
            assert!(
                prefix(PARTITION, &key(), false, layout)
                    .unwrap()
                    .starts_with(&format!("lean-cache-v{}-", layout - 2))
            );
            assert_eq!(check(&tag, &manifest).unwrap(), manifest);
        }
        assert_eq!(
            namespace(
                PARTITION,
                &key(),
                true,
                "ci-publisher",
                Some(TEST),
                Some(REF)
            )
            .unwrap(),
            SCOPE
        );
        for (verify, identity, test, branch) in [
            (false, "ci-1-1", TEST, REF),
            (true, "local-x", TEST, REF),
            (true, "ci-1-1", ".bad", REF),
            (true, "ci-1-1", TEST, "refs/heads/dev"),
        ] {
            assert!(
                namespace(
                    PARTITION,
                    &key(),
                    verify,
                    identity,
                    Some(test),
                    Some(branch)
                )
                .is_err()
            );
        }
    }

    #[test]
    fn asset_preflight_checks_names_before_manifest_download() {
        // Missing assets default to an empty list. The digest check needs the download.
        for meta in [
            json!({}),
            json!({"assets": []}),
            json!({"assets": [{"name": "manifest.json"}, {"name": "index.json.gz"}]}),
        ] {
            validate_assets(&meta).unwrap();
        }
        for assets in [
            Value::Null,
            json!({}),
            json!([null]),
            json!([{}]),
            json!([{"name": 1}]),
            json!([{"name": "manifest.json"}, {"name": "manifest.json"}]),
            json!([{"name": "other"}, {"name": "other"}]),
        ] {
            let meta = json!({"tag_name": "tag", "draft": false, "assets": assets});
            let reason = "snapshot asset set is incomplete";
            assert_eq!(validate_assets(&meta).unwrap_err().to_string(), reason);
            let result = snapshot(PARTITION, "tag", &key(), true, &meta, b"");
            assert_eq!(result.unwrap_err().to_string(), reason);
        }
    }

    #[test]
    fn compatible_candidate_scope_defaults_only_when_absent() {
        for layout in [4, 5] {
            let (tag, mut manifest) = fixture(layout);
            assert!(check(&tag, &manifest).is_ok());
            for scope in ["", "other"] {
                manifest["volume_scope"] = json!(scope);
                assert!(check(&tag, &manifest).is_ok());
            }
            for scope in [Value::Null, json!(false), json!(1), json!({}), json!([])] {
                manifest["volume_scope"] = scope;
                let error = check(&tag, &manifest).unwrap_err();
                assert!(error.to_string().contains("volume_scope"));
            }
        }
    }

    #[test]
    fn nested_extensions_keep_the_json_recursion_limit() {
        let (tag, manifest) = fixture(6);
        let text = manifest.to_string();
        // The root object consumes one level of serde_json's depth budget of 128.
        for depth in [126, 127] {
            let wire = format!(
                r#"{{"extension":{}0{},{}"#,
                "[".repeat(depth),
                "]".repeat(depth),
                &text[1..]
            );
            let bytes = wire.as_bytes();
            let meta = metadata(&tag, &manifest, bytes);
            let result = snapshot(PARTITION, &tag, &key(), true, &meta, bytes);
            if depth == 126 {
                result.unwrap();
            } else {
                assert!(result.unwrap_err().to_string().contains("recursion limit"));
            }
        }
    }

    #[test]
    fn rejects_nested_duplicate_even_with_matching_digest() {
        let (tag, manifest) = fixture(6);
        let text = format!(
            r#"{{"extension":[{{"x":1,"\u0078":2}}],{}"#,
            &manifest.to_string()[1..]
        );
        let bytes = text.as_bytes();
        let meta = metadata(&tag, &manifest, bytes);
        assert!(
            snapshot(PARTITION, &tag, &key(), true, &meta, bytes)
                .unwrap_err()
                .to_string()
                .contains("duplicate JSON field")
        );
    }

    #[test]
    fn original_bytes_determine_manifest_digest_and_size() {
        let (tag, manifest) = fixture(6);
        let text = manifest.to_string();
        let mut bom = vec![0xef, 0xbb, 0xbf];
        bom.extend_from_slice(text.as_bytes());
        let utf16 = text.encode_utf16().flat_map(u16::to_le_bytes).collect();
        let utf32 = text
            .chars()
            .flat_map(|c| (c as u32).to_be_bytes())
            .collect();
        for bytes in [bom, utf16, utf32] {
            let meta = metadata(&tag, &manifest, &bytes);
            assert_eq!(
                snapshot(PARTITION, &tag, &key(), true, &meta, &bytes).unwrap(),
                manifest
            );
            assert!(snapshot(PARTITION, &tag, &key(), true, &meta, text.as_bytes()).is_err());
        }
    }

    #[test]
    fn publication_shape_precedes_manifest_attribution() {
        for bad in [
            "ci-01-1",
            "ci-1-0",
            "ci-1-1-extra",
            "ci-1-1\n",
            "local-xxxxxxxxxxxx-20240229T235959123456Z",
        ] {
            assert!(!valid_publication_id(bad));
        }
        let (tag, mut manifest) = fixture(4);
        manifest["workflow_run_attempt"] = json!(2);
        assert!(check(&tag, &manifest).is_err());
        manifest["workflow_run_attempt"] = json!("3");
        assert!(check(&tag, &manifest).is_err());
        for (suffix, accepted) in [
            ("dddddddddddd-20240229T235959123456Z", true),
            ("dddddddddddd-20230229T235959123456Z", false),
            ("dddddddddddd-20240229T240000000000Z", false),
            ("aaaaaaaaaaaa-20240229T235959123456Z", false),
        ] {
            let id = format!("local-{suffix}");
            assert!(valid_publication_id(&id));
            manifest["publication_id"] = json!(id);
            let tag = prefix(PARTITION, &key(), true, 4).unwrap() + &id;
            assert_eq!(check(&tag, &manifest).is_ok(), accepted);
        }
    }

    #[test]
    fn parts_have_exact_numbers_fields_and_total() {
        let (tag, mut manifest) = fixture(4);
        let mut parts: Vec<_> = (0..100)
            .map(|i| entry(&format!("lean-build.tgz.part-{i:02}"), 1_610_612_736))
            .collect();
        manifest["archive_bytes"] = json!(161_061_273_600_u64);
        manifest["parts"] = json!(parts);
        assert!(check(&tag, &manifest).is_ok());
        parts.push(entry("lean-build.tgz.part-100", 1));
        manifest["parts"] = json!(parts);
        manifest["archive_bytes"] = json!(161_061_273_601_u64);
        assert!(check(&tag, &manifest).is_err());

        let (tag, good) = fixture(5);
        for (pointer, bad) in [
            ("/parts/0/name", json!("lean-members.part-02")),
            ("/parts/0/bytes", json!(true)),
            ("/parts/0/bytes", json!(1.0)),
            ("/archive_bytes", json!(4)),
            ("/index/bytes", json!(33_554_433)),
            ("/index/name", json!("other")),
            ("/archive_sha256", json!("A".repeat(64))),
            ("/lake_inputs_sha256", json!("a".repeat(63))),
        ] {
            let mut changed = good.clone();
            *changed.pointer_mut(pointer).unwrap() = bad;
            assert!(check(&tag, &changed).is_err(), "{pointer}");
        }
        for pointer in ["/parts/1", "/index"] {
            let mut changed = good.clone();
            changed.pointer_mut(pointer).unwrap()["extra"] = json!(0);
            assert!(check(&tag, &changed).is_err());
        }
    }

    #[test]
    fn volume_binds_scope_and_prohibits_parts_even_when_null() {
        let (tag, good) = fixture(6);
        for (name, bad) in [
            ("source_ref", json!("refs/heads/integration-other")),
            ("volume_test_id", json!(false)),
            ("volume_scope", json!("local-")),
            ("parts", Value::Null),
            ("archive_bytes", json!(0)),
            ("archive_bytes", json!(161_061_273_601_u64)),
            ("partition", json!("rev/darwin-arm64")),
            ("producer_commit_sha", json!("A".repeat(40))),
            (
                "cache_key",
                json!({"report_format":"raw", "execution_sha256":"a".repeat(12)}),
            ),
        ] {
            let mut changed = good.clone();
            changed[name] = bad;
            assert!(check(&tag, &changed).is_err(), "{name}");
        }
        let mut production = good;
        production["volume_test_id"] = Value::Null;
        production["source_ref"] = Value::Null;
        production["volume_scope"] =
            json!("lean-cache-v4-rev-linux-x64-report-raw-env-aaaaaaaaaaaa-ci-");
        let tag = prefix(PARTITION, &key(), false, 6).unwrap() + "ci-1-2";
        let bytes = serde_json::to_vec(&production).unwrap();
        let meta = metadata(&tag, &production, &bytes);
        assert_eq!(
            snapshot(PARTITION, &tag, &key(), false, &meta, &bytes).unwrap(),
            production
        );
    }

    #[test]
    fn exact_release_and_asset_metadata() {
        for layout in 4..=6 {
            let (tag, manifest) = fixture(layout);
            let bytes = serde_json::to_vec(&manifest).unwrap();
            let good = metadata(&tag, &manifest, &bytes);
            let read = |meta: &Value| snapshot(PARTITION, &tag, &key(), true, meta, &bytes);
            for (pointer, bad) in [
                ("/draft", json!(true)),
                ("/tag_name", json!("other")),
                ("/assets/0/digest", Value::Null),
                ("/assets/1/digest", json!("sha256:wrong")),
                ("/assets/1/size", json!(false)),
                ("/assets/1/name", json!("manifest.json")),
            ] {
                let mut meta = good.clone();
                *meta.pointer_mut(pointer).unwrap() = bad;
                assert!(read(&meta).is_err(), "{pointer}");
            }
            let mut extra = good.clone();
            extra["assets"]
                .as_array_mut()
                .unwrap()
                .push(json!({"name":"extra"}));
            assert!(read(&extra).is_err());
            let mut missing = good.clone();
            missing["assets"].as_array_mut().unwrap().pop();
            assert!(read(&missing).is_err());
            for (pointer, bad) in [
                ("/assets/0/size", json!(0)),
                ("/assets/0/id", json!(0)),
                ("/assets/1/id", json!(1)),
            ] {
                let mut meta = good.clone();
                *meta.pointer_mut(pointer).unwrap() = bad;
                assert_eq!(read(&meta).is_ok(), layout == 4, "{pointer}");
            }
        }
    }
}
