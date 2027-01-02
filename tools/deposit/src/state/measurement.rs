#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (if derived {
        eligible && included && !strict
    } else {
        strict == (eligible && included)
    })
))]
pub fn eligible_measurement(eligible: bool, included: bool, derived: bool, strict: bool) -> bool {
    if derived {
        eligible && included && !strict
    } else {
        strict == (eligible && included)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (1 <= modules && modules <= 16 && unique)
))]
fn valid_request(modules: usize, unique: bool) -> bool {
    (modules > 0 && modules <= 16) && unique
}

// On Unix a slash makes the command a path. A bare name would search PATH
// and could select a different driver from the one the host intended.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (exists|i: int| 0 <= i < path.len() && #[trigger] path@[i] == 47)
))]
fn explicit_measurer(path: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= path.len(), forall|j: int| 0 <= j < i ==> #[trigger] path@[j] != 47,
        decreases path.len() - i))]
    while i < path.len() {
        if path[i] == 47 {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{check_batch, measure};
#[cfg(not(verus_keep_ghost))]
pub(super) use runtime::{run, Official, Report};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::super::reader::{Declaration, Measurement};
    use serde::{Deserialize, Deserializer, Serialize};
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs;
    use std::io::{Read, Write};
    use std::path::Path;
    use std::process::{Command, Stdio};

    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase", deny_unknown_fields)]
    pub(crate) struct Report {
        pub module: String,
        pub imports: Vec<String>,
        pub declarations: Vec<Official>,
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase", deny_unknown_fields)]
    pub(crate) struct Official {
        pub name_key: String,
        pub kind: String,
        pub include_in_statement: bool,
        pub statement_type_address: String,
        pub axioms: Vec<String>,
    }

    // Missing fields are distinct from explicitly supplied nulls in the compiled response.
    fn present<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
        input: D,
    ) -> Result<Option<T>, D::Error> {
        T::deserialize(input).map(Some)
    }

    fn selection<'de, D: Deserializer<'de>>(input: D) -> Result<Option<Vec<String>>, D::Error> {
        Vec::<String>::deserialize(input)
            .map(Some)
            .map_err(|_| serde::de::Error::custom("invalid compiled mathlibOnly path"))
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase", deny_unknown_fields)]
    struct Response {
        module: String,
        strict_eligible: bool,
        #[serde(default, deserialize_with = "selection")]
        mathlib_only: Option<Vec<String>>,
        declarations: Vec<Row>,
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "camelCase", deny_unknown_fields)]
    struct Row {
        name_key: String,
        kind: String,
        include_in_statement: bool,
        statement_type_address: String,
        axioms: Vec<String>,
        #[serde(default, deserialize_with = "present")]
        libraries: Option<Vec<String>>,
        #[serde(default, deserialize_with = "present")]
        official_derived_only: Option<bool>,
        #[serde(rename = "strict_omega", default, deserialize_with = "present")]
        strict: Option<Measurement>,
    }

    #[derive(Serialize)]
    pub(in crate::state) struct Checked {
        pub module: String,
        pub mathlib_only: bool,
        pub declarations: Vec<Declaration>,
    }

    fn selection_path(report: &Report, path: &[String]) -> bool {
        let mut seen = BTreeSet::new();
        path.first() == Some(&report.module)
            && path.iter().all(|part| {
                !part.split('.').any(|s| s.trim().is_empty())
                    && !part.chars().any(char::is_control)
                    && seen.insert(part)
            })
            && path.get(1).is_none_or(|name| report.imports.contains(name))
    }

    fn sort(values: &mut [String]) {
        values.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
    }

    fn validate(report: Report, response: Response) -> Result<Checked, String> {
        let name = &report.module;
        if let Some(path) = &response.mathlib_only {
            if response.strict_eligible || !selection_path(&report, path) {
                return Err(format!("invalid compiled mathlibOnly path for {name}"));
            }
        }
        let mut expected = BTreeMap::new();
        for official in &report.declarations {
            if expected
                .insert((official.name_key.clone(), official.kind.clone()), official)
                .is_some()
            {
                return Err(format!("duplicate declaration in report: {name}"));
            }
        }
        let mut declarations = Vec::new();
        for mut row in response.declarations {
            let identity = (row.name_key, row.kind);
            let key = &identity.0;
            let mismatch =
                || format!("measured declaration does not match current report: {name}:{key}");
            let official = expected.remove(&identity).ok_or_else(mismatch)?;
            sort(&mut row.axioms);
            let mut axioms = official.axioms.clone();
            sort(&mut axioms);
            if row.include_in_statement != official.include_in_statement
                || row.statement_type_address != official.statement_type_address
                || row.axioms != axioms
            {
                return Err(mismatch());
            }
            if row.official_derived_only == Some(false)
                || !super::eligible_measurement(
                    response.strict_eligible,
                    row.include_in_statement,
                    row.official_derived_only.is_some(),
                    row.strict.is_some(),
                )
            {
                return Err(format!("invalid strict_omega eligibility: {name}:{key}"));
            }
            if !row.include_in_statement {
                continue;
            }
            if row.strict.as_ref().is_some_and(|m| {
                m.official_statement_type_address != official.statement_type_address
            }) {
                return Err(format!(
                    "strict_omega official statement address does not match current report: {key}"
                ));
            }
            let mut libraries = row
                .libraries
                .ok_or_else(|| format!("missing libraries: {name}:{key}"))?;
            sort(&mut libraries);
            let declaration = Declaration {
                declaration_name_key: identity.0,
                kind: identity.1,
                libraries: Some(libraries),
                axioms: Some(row.axioms),
                strict_omega: row.strict,
            };
            if !declaration.valid() {
                return Err(format!(
                    "invalid measurement: {name}:{}",
                    declaration.declaration_name_key
                ));
            }
            declarations.push(declaration);
        }
        if !expected.is_empty() {
            return Err(format!(
                "compiled declaration measurement is incomplete: {name}"
            ));
        }
        Ok(Checked {
            module: report.module,
            mathlib_only: response.mathlib_only.is_some(),
            declarations,
        })
    }

    fn batch(reports: Vec<Report>, responses: Vec<Response>) -> Result<Vec<Checked>, String> {
        let mut expected = BTreeMap::new();
        for report in reports {
            if expected.insert(report.module.clone(), report).is_some() {
                return Err("duplicate module in report".into());
            }
        }
        let mut output = Vec::new();
        for response in responses {
            let report = expected.remove(&response.module).ok_or_else(|| {
                format!(
                    "unexpected or duplicate measured module {}",
                    response.module
                )
            })?;
            output.push(validate(report, response)?);
        }
        if !expected.is_empty() {
            return Err(format!(
                "compiled declaration measurement is missing modules: {}",
                expected.into_keys().collect::<Vec<_>>().join(", ")
            ));
        }
        Ok(output)
    }

    pub fn measure(
        input: impl Read,
        output: impl Write,
        tool: &Path,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let reports: Vec<Report> = serde_json::from_reader(input)?;
        let checked = run(reports, tool)?;
        serde_json::to_writer(output, &checked)?;
        Ok(())
    }

    pub(in crate::state) fn run(
        reports: Vec<Report>,
        tool: &Path,
    ) -> Result<Vec<Checked>, Box<dyn std::error::Error>> {
        let modules: Vec<_> = reports.iter().map(|r| r.module.as_str()).collect();
        let unique = modules.iter().collect::<BTreeSet<_>>().len() == modules.len();
        if !super::valid_request(modules.len(), unique) {
            return Err("expected 1 to 16 distinct measurement modules".into());
        }
        if !super::explicit_measurer(tool.as_os_str().as_encoded_bytes()) {
            return Err(
                "expected an explicit measurement path (STRATALINT_FROZEN_REFRESH_MEASURER)".into(),
            );
        }
        let temp = tempfile::Builder::new()
            .prefix("frozen-dependencies-")
            .tempdir()?;
        let request = temp.path().join("request.json");
        let response = temp.path().join("response.json");
        fs::write(&request, serde_json::to_vec(&modules)?)?;
        // The caller bounds the entire process tree. Keep stdout for checked rows only.
        let status = Command::new(tool)
            .arg("measure-dependencies")
            .arg(request)
            .arg(&response)
            .stdin(Stdio::null())
            .stdout(std::io::stderr())
            .status()?;
        if !status.success() {
            return Err(format!(
                "compiled declaration measurement exited {}",
                status.code().unwrap_or(-1)
            )
            .into());
        }
        let responses = serde_json::from_slice(&fs::read(response)?)?;
        Ok(batch(reports, responses)?)
    }

    pub fn check_batch(directory: &Path) -> Result<(), Box<dyn std::error::Error>> {
        let reports = serde_json::from_slice(&fs::read(directory.join("official.json"))?)?;
        let responses = serde_json::from_slice(&fs::read(directory.join("response.json"))?)?;
        let checked = batch(reports, responses)?;
        fs::write(
            directory.join("checked.json"),
            serde_json::to_vec(&checked)?,
        )?;
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::{json, Value};

        fn sample() -> (Value, Value) {
            let official = json!({"nameKey":"ns(n0,1:A)","kind":"def","includeInStatement":true,
            "statementTypeAddress":format!("sha256:{}", "b".repeat(64)),"axioms":["propext"]});
            let report = json!({"module":"D5.A","imports":["D5.B"],"declarations":[official]});
            let mut row = official;
            row["libraries"] = json!(["OmegaMath", "Init"]);
            (
                report,
                json!({"module":"D5.A","strictEligible":false,
            "mathlibOnly":["D5.A","D5.B"],"declarations":[row]}),
            )
        }

        fn verify(reports: Value, responses: Value) -> Result<Vec<Checked>, String> {
            batch(
                serde_json::from_value(reports).unwrap(),
                serde_json::from_value(responses).map_err(|e| e.to_string())?,
            )
        }

        #[test]
        fn exact_coverage_and_sorted_libraries() {
            let (report, response) = sample();
            let reports = json!([report]);
            let good = verify(reports.clone(), json!([response])).unwrap();
            assert!(good[0].mathlib_only);
            assert_eq!(
                good[0].declarations[0].libraries.as_ref().unwrap(),
                &["Init", "OmegaMath"]
            );
            for invalid in [json!([]), json!([response, response])] {
                assert!(verify(reports.clone(), invalid).is_err());
            }
            let mut bad = response.clone();
            bad["declarations"] = json!([]);
            assert!(verify(reports.clone(), json!([bad])).is_err());
            for (field, value) in [
                ("axioms", json!([])),
                ("kind", json!("theorem")),
                ("statementTypeAddress", json!("stale")),
                ("includeInStatement", json!(false)),
                ("strict_omega", Value::Null),
                ("officialDerivedOnly", json!(true)),
            ] {
                let mut bad = response.clone();
                bad["declarations"][0][field] = value;
                assert!(verify(reports.clone(), json!([bad])).is_err(), "{field}");
            }
        }

        #[test]
        fn exception_requires_ineligible_module_and_import_path() {
            let (report, mut response) = sample();
            for invalid in [
                json!(false),
                json!([]),
                json!(["D5.A", "D5.C"]),
                json!(["D5.A", "D5.B", "D5.A"]),
                json!(["D5..A"]),
                Value::Null,
            ] {
                response["mathlibOnly"] = invalid;
                assert!(verify(json!([report]), json!([response])).is_err());
            }
            response["strictEligible"] = json!(true);
            response["mathlibOnly"] = json!(["D5.A"]);
            response["declarations"][0]["officialDerivedOnly"] = json!(true);
            assert!(verify(json!([report]), json!([response])).is_err());
            response.as_object_mut().unwrap().remove("mathlibOnly");
            assert!(verify(json!([report]), json!([response])).is_ok());
        }

        #[test]
        fn paired_measurement_requires_official_address_and_identity() {
            let (report, mut response) = sample();
            response.as_object_mut().unwrap().remove("mathlibOnly");
            response["strictEligible"] = json!(true);
            let strict = json!({"declaration_name_key":"ns(n0,1:A)","kind":"def","libraries":[],"axioms":[],
            "statement_type_address":format!("sha256:{}", "a".repeat(64)),
            "official_statement_type_address":report["declarations"][0]["statementTypeAddress"]});
            response["declarations"][0]["strict_omega"] = strict;
            assert!(verify(json!([report]), json!([response])).is_ok());
            for (key, bad) in [
                (
                    "official_statement_type_address",
                    json!(format!("sha256:{}", "c".repeat(64))),
                ),
                ("kind", json!("theorem")),
                ("axioms", json!(["sorryAx"])),
            ] {
                let mut invalid = response.clone();
                invalid["declarations"][0]["strict_omega"][key] = bad;
                assert!(verify(json!([report]), json!([invalid])).is_err(), "{key}");
            }
        }
    }
}
