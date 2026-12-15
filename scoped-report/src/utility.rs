use crate::policy;
use serde::Deserialize;
use std::collections::BTreeMap;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Obligation {
    module_path: String,
    claim_gid: String,
    claim_source_path: String,
    claim_source_sha256: String,
    result_gid: String,
}

#[derive(Deserialize)]
pub struct Evidence {
    claim_gid: String,
    claim_source_path: String,
    claim_source_sha256: String,
    result_gid: String,
}

pub struct Utilities(BTreeMap<String, Vec<u8>>);

impl Utilities {
    pub fn new(entries: Vec<Obligation>) -> Result<Self, String> {
        let mut by_path = BTreeMap::new();
        for entry in entries {
            let binding = Evidence {
                claim_gid: entry.claim_gid,
                claim_source_path: entry.claim_source_path,
                claim_source_sha256: entry.claim_source_sha256,
                result_gid: entry.result_gid,
            };
            if by_path
                .insert(entry.module_path, binding.encode())
                .is_some()
            {
                return Err("duplicate scoped utility obligation".into());
            }
        }
        Ok(Self(by_path))
    }

    pub fn check(&self, path: &str, evidence: Option<&Evidence>) -> Result<(), String> {
        let expected = self.0.get(path).map(Vec::as_slice);
        let observed = evidence.map(Evidence::encode);
        if !policy::utility_matches(expected, observed.as_deref()) {
            return Err(format!("scoped utility evidence mismatch: {path}"));
        }
        Ok(())
    }
}

impl Evidence {
    fn encode(&self) -> Vec<u8> {
        serde_json::to_vec(&[
            &self.claim_gid,
            &self.claim_source_path,
            &self.claim_source_sha256,
            &self.result_gid,
        ])
        .expect("string tuples serialize to JSON")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    fn obligation() -> Obligation {
        serde_json::from_value(json!({
            "modulePath": "Result.lean", "claimGid": "A", "claimSourcePath": "A.lean",
            "claimSourceSha256": "d".repeat(64), "resultGid": "R", "claimSelector": "a"
        }))
        .unwrap()
    }

    #[test]
    fn binds_all_four_fields_to_the_requested_source() {
        let utilities = Utilities::new(vec![obligation()]).unwrap();
        let valid = json!({
            "claim_gid": "A", "claim_source_path": "A.lean", "claim_source_sha256": "d".repeat(64),
            "result_gid": "R", "is_closed_negation": false
        });
        let good = serde_json::from_value(valid.clone()).unwrap();
        assert!(utilities.check("Result.lean", Some(&good)).is_ok());
        assert!(utilities.check("Result.lean", None).is_err());
        assert!(utilities.check("Other.lean", None).is_ok());
        assert!(utilities.check("Other.lean", Some(&good)).is_err());
        for key in [
            "claim_gid",
            "claim_source_path",
            "claim_source_sha256",
            "result_gid",
        ] {
            let mut value = valid.clone();
            value[key] = json!("altered");
            let bad = serde_json::from_value(value).unwrap();
            assert!(utilities.check("Result.lean", Some(&bad)).is_err());
        }
    }

    #[test]
    fn duplicate_obligations_do_not_replace_each_other() {
        assert!(Utilities::new(vec![obligation(), obligation()]).is_err());
    }
}
