use crate::policy;
use serde::Deserialize;
use std::collections::BTreeSet;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Origin {
    module: String,
    report_sha256: String,
    producer_sources_sha256: String,
    inspector_executable_sha256: String,
    input_projection: Projection,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Projection {
    schema: String,
    module: String,
    inputs: Vec<Binding>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Binding {
    r#type: String,
    owner: String,
    name: String,
}

impl Origin {
    pub fn check(&self, module: &str, digest: &str) -> Result<(), String> {
        let projection = &self.input_projection;
        if projection.schema != "stratalint-judge-input-projection-v1"
            || !policy::matches_origin(
                module.as_bytes(),
                self.module.as_bytes(),
                projection.module.as_bytes(),
                digest.as_bytes(),
                self.report_sha256.as_bytes(),
            )
            || ![
                &self.report_sha256,
                &self.producer_sources_sha256,
                &self.inspector_executable_sha256,
            ]
            .iter()
            .all(|value| policy::lower_hex(value.as_bytes(), 64))
        {
            return Err(format!(
                "invalid or incompatible module production origin: {module}"
            ));
        }
        let mut names = BTreeSet::new();
        for input in &projection.inputs {
            if !matches!(
                input.r#type.as_str(),
                "LeanInformationAudit.Contract.Registration"
                    | "LeanInformationAudit.Contract.TemplateEnrollment"
                    | "LeanInformationAudit.Contract.RootCatalog"
                    | "LeanInformationAudit.Contract.Seal"
            ) || !policy::valid_binding(
                module.as_bytes(),
                input.owner.as_bytes(),
                input.name.as_bytes(),
                names.insert(&input.name),
            ) {
                return Err(format!(
                    "contract.discovery:invalid_projection_entry:{module}"
                ));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn origin_checks_both_module_names_and_all_digests() {
        let digest = "b".repeat(64);
        let valid = json!({
            "module":"X", "report_sha256":digest, "producer_sources_sha256":"c".repeat(64),
            "inspector_executable_sha256":"a".repeat(64),
            "input_projection":{"schema":"stratalint-judge-input-projection-v1","module":"X","inputs":[]}
        });
        let check = |value| {
            serde_json::from_value::<Origin>(value)
                .unwrap()
                .check("X", &digest)
        };
        check(valid.clone()).unwrap();
        for (path, value) in [
            ("/module", "Y".to_string()),
            ("/input_projection/module", "Y".to_string()),
            ("/input_projection/schema", "v2".to_string()),
            ("/report_sha256", "d".repeat(64)),
            ("/inspector_executable_sha256", "C".repeat(64)),
            ("/producer_sources_sha256", "a".repeat(63)),
        ] {
            let mut changed = valid.clone();
            *changed.pointer_mut(path).unwrap() = json!(value);
            assert!(check(changed).is_err(), "{path}");
        }
    }

    #[test]
    fn projection_requires_unique_named_inputs_from_the_matching_owner() {
        let digest = "b".repeat(64);
        let check = |inputs| {
            let origin: Origin = serde_json::from_value(json!({
                "module":"X", "report_sha256":digest, "producer_sources_sha256":digest,
                "inspector_executable_sha256":digest,
                "input_projection":{"schema":"stratalint-judge-input-projection-v1","module":"X","inputs":inputs}
            })).unwrap();
            origin.check("X", &digest)
        };
        let inputs: Vec<_> = ["Registration","TemplateEnrollment","RootCatalog","Seal"].iter()
            .map(|kind| json!({"type":format!("LeanInformationAudit.Contract.{kind}"),"name":kind,"owner":"X"}))
            .collect();
        check(inputs.clone()).unwrap();
        for (key, value) in [
            ("type", "Other"),
            ("name", ""),
            ("name", "Seal"),
            ("owner", "Y"),
        ] {
            let mut modified = inputs.clone();
            modified[0][key] = json!(value);
            assert!(check(modified).is_err(), "{key}");
        }
    }
}
