use crate::{policy, Result};
use serde::de::{value::MapAccessDeserializer, MapAccess, Visitor};
use serde::{Deserialize, Deserializer};
use sha2::{Digest, Sha256};
use std::{env, fmt, fs, marker::PhantomData, path::Path};

// Serde's derived structs also accept positional arrays. Plan and accounting
// records require field names and the original map to detect duplicate fields.
pub(super) struct Named<T>(pub T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Named<T> {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
        struct Object<T>(PhantomData<T>);

        impl<'de, T: Deserialize<'de>> Visitor<'de> for Object<T> {
            type Value = Named<T>;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object")
            }

            fn visit_map<A: MapAccess<'de>>(
                self,
                map: A,
            ) -> std::result::Result<Named<T>, A::Error> {
                T::deserialize(MapAccessDeserializer::new(map)).map(Named)
            }
        }

        decoder.deserialize_map(Object(PhantomData))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Origin {
    pub(super) repository: String,
    pub(super) sha: String,
    pub(super) run: u64,
    pub(super) attempt: u64,
    pub(super) plan: String,
}

pub(super) fn read_origin(plan: &Path) -> Result<(Origin, u64)> {
    read_origin_for_bytes(plan, &fs::read(plan)?)
}

pub(super) fn read_origin_for_bytes(plan: &Path, bytes: &[u8]) -> Result<(Origin, u64)> {
    read_selected(plan, bytes, |key| env::var(key))
}

fn read_selected(
    plan: &Path,
    bytes: &[u8],
    var: impl Fn(&str) -> std::result::Result<String, env::VarError>,
) -> Result<(Origin, u64)> {
    let origin_file = plan.with_file_name("origin.json");
    let Named(origin): Named<Origin> = serde_json::from_slice(&fs::read(origin_file)?)?;
    let digest = format!("{:x}", Sha256::digest(bytes));
    let run = var("GITHUB_RUN_ID")?.parse::<u64>()?;
    let attempt = var("GITHUB_RUN_ATTEMPT")?.parse::<u64>()?;
    let artifact = format!("omega-consumer-plan-{}", origin.attempt);
    let matching_plan = origin.plan == digest
        && origin.sha == var("GITHUB_SHA")?
        && origin.repository == var("GITHUB_REPOSITORY")?
        && origin.run == run;
    if !policy::admit_charge_origin(
        matching_plan,
        artifact == var("OMEGA_PLAN_ARTIFACT")?,
        origin.attempt,
        attempt,
    ) {
        return Err("selected Omega plan differs from the artifact, run or commit".into());
    }
    Ok((origin, attempt))
}

#[cfg(test)]
mod tests {
    use super::*;

    const PLAN: &[u8] = b"{\"compiler_dag\":{\"units\":{}}}\n";
    const DIGEST: &str = "e80464737b916c9bd34b5d310d71f2c11a9102d205485105ff81725fd9eedfd9";
    const NAMED: &str = r#"{
        "repository":"owner/repo","sha":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "run":641,"attempt":2,
        "plan":"e80464737b916c9bd34b5d310d71f2c11a9102d205485105ff81725fd9eedfd9"
    }"#;
    const POSITIONAL: &str = r#"[
        "owner/repo","aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",641,2,
        "e80464737b916c9bd34b5d310d71f2c11a9102d205485105ff81725fd9eedfd9"
    ]"#;

    fn actions(key: &str) -> std::result::Result<String, env::VarError> {
        Ok(match key {
            "GITHUB_RUN_ID" => "641".into(),
            "GITHUB_RUN_ATTEMPT" => "3".into(),
            "GITHUB_REPOSITORY" => "owner/repo".into(),
            "GITHUB_SHA" => "a".repeat(40),
            "OMEGA_PLAN_ARTIFACT" => "omega-consumer-plan-2".into(),
            _ => return Err(env::VarError::NotPresent),
        })
    }

    fn changed(
        key: &'static str,
        value: &'static str,
    ) -> impl Fn(&str) -> std::result::Result<String, env::VarError> {
        move |name| {
            if name == key {
                Ok(value.into())
            } else {
                actions(name)
            }
        }
    }

    #[test]
    fn named_origins_preserve_the_plan_attempt_and_bind_the_supplied_bytes() -> Result<()> {
        let root = tempfile::tempdir()?;
        let plan = root.path().join("plan.json");
        // The caller already loaded PLAN. Reopening the plan would hash different bytes.
        fs::write(&plan, "{}")?;
        let reordered = format!(
            r#"{{"plan":"{DIGEST}","attempt":2,"run":641,"sha":"{}","repository":"owner/repo"}}"#,
            "a".repeat(40)
        );
        for (raw, attempt) in [(NAMED, "2"), (reordered.as_str(), "3")] {
            fs::write(root.path().join("origin.json"), raw)?;
            let (origin, current) =
                read_selected(&plan, PLAN, changed("GITHUB_RUN_ATTEMPT", attempt))?;
            assert_eq!(origin.repository, "owner/repo");
            assert_eq!(origin.sha, "a".repeat(40));
            assert_eq!(origin.run, 641);
            assert_eq!(origin.plan, DIGEST);
            assert_eq!(origin.attempt, 2);
            assert_eq!(current.to_string(), attempt);
        }
        Ok(())
    }

    #[test]
    fn invalid_origin_stops_charge_before_chrono_or_receipt_publication() -> Result<()> {
        let root = tempfile::tempdir()?;
        let plan = root.path().join("plan.json");
        let receipt = root.path().join("usage.json");
        fs::write(&plan, PLAN)?;
        fs::write(&receipt, "previous\n")?;
        let args = [
            plan.into_os_string(),
            "0-0".into(),
            "timer".into(),
            "limit".into(),
            receipt.clone().into_os_string(),
        ];
        for (raw, expected) in [
            (POSITIONAL.to_owned(), "expected a JSON object"),
            ("null".to_owned(), "expected a JSON object"),
            (NAMED.replace(r#""run":641,"#, ""), "missing field `run`"),
            (
                NAMED.replace('{', r#"{"extra":1,"#),
                "unknown field `extra`",
            ),
            (NAMED.replace('{', r#"{"run":7,"#), "duplicate field `run`"),
            (
                NAMED.replace('{', r#"{"r\u0075n":641,"#),
                "duplicate field `run`",
            ),
            (format!("{NAMED}{{}}"), "trailing characters"),
        ] {
            fs::write(root.path().join("origin.json"), raw)?;
            let error =
                crate::charge::run_with(&args, |_| panic!("charged an invalid plan")).unwrap_err();
            assert!(error.is::<serde_json::Error>(), "{error}");
            assert!(error.to_string().contains(expected), "{error}");
            assert_eq!(fs::read_to_string(&receipt)?, "previous\n");
        }
        Ok(())
    }

    #[test]
    fn mismatched_identity_and_attempt_keep_the_selection_error() -> Result<()> {
        let root = tempfile::tempdir()?;
        let plan = root.path().join("plan.json");
        let file = root.path().join("origin.json");
        let mismatch = |result: Result<(Origin, u64)>, field: &str| {
            let error = result.err().expect("admitted a mismatched origin");
            assert_eq!(
                error.to_string(),
                "selected Omega plan differs from the artifact, run or commit",
                "{field}"
            );
        };
        fs::write(&file, NAMED)?;
        for (key, value) in [
            ("GITHUB_RUN_ID", "642"),
            ("GITHUB_SHA", "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb"),
            ("GITHUB_REPOSITORY", "other/repo"),
            ("GITHUB_RUN_ATTEMPT", "1"),
            ("OMEGA_PLAN_ARTIFACT", "omega-consumer-plan-3"),
        ] {
            mismatch(read_selected(&plan, PLAN, changed(key, value)), key);
        }
        mismatch(
            read_selected(&plan, PLAN.trim_ascii_end(), actions),
            "digest",
        );
        fs::write(&file, NAMED.replace(r#""attempt":2"#, r#""attempt":0"#))?;
        mismatch(
            read_selected(
                &plan,
                PLAN,
                changed("OMEGA_PLAN_ARTIFACT", "omega-consumer-plan-0"),
            ),
            "zero attempt with matching artifact",
        );
        Ok(())
    }

    #[test]
    fn missing_origin_and_invalid_actions_inputs_keep_their_original_errors() -> Result<()> {
        let root = tempfile::tempdir()?;
        let plan = root.path().join("plan.json");
        let missing = read_selected(&plan, PLAN, actions).err().unwrap();
        assert_eq!(
            missing.downcast_ref::<std::io::Error>().unwrap().kind(),
            std::io::ErrorKind::NotFound
        );
        fs::write(root.path().join("origin.json"), NAMED)?;
        let absent = read_selected(&plan, PLAN, |_| Err(env::VarError::NotPresent))
            .err()
            .unwrap();
        assert_eq!(
            absent.downcast_ref::<env::VarError>(),
            Some(&env::VarError::NotPresent)
        );
        let malformed = read_selected(&plan, PLAN, changed("GITHUB_RUN_ATTEMPT", "3.0"))
            .err()
            .unwrap();
        assert!(malformed.is::<std::num::ParseIntError>());
        Ok(())
    }

    #[test]
    fn positional_origin_cannot_replace_a_sealed_receipt() -> Result<()> {
        let root = tempfile::tempdir()?;
        let plan = root.path().join("plan.json");
        let result = root.path().join("result.json");
        let receipt = root.path().join("receipt.json");
        fs::write(&plan, PLAN)?;
        fs::write(root.path().join("origin.json"), POSITIONAL)?;
        fs::write(root.path().join("workers.json"), r#"{"0-0":{"keys":[]}}"#)?;
        fs::write(&result, "{}")?;
        fs::write(&receipt, "previous\n")?;

        let sealed = crate::seal::run(&plan, "0-0".as_ref(), &result);
        assert_eq!(fs::read_to_string(receipt)?, "previous\n");
        let error = sealed.unwrap_err();
        assert!(
            error.to_string().contains("expected a JSON object"),
            "{error}"
        );
        Ok(())
    }
}
