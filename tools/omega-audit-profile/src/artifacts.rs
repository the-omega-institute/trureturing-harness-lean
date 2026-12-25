use crate::{policy, Result};
use serde::de::{value::MapAccessDeserializer, DeserializeSeed, MapAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use std::fmt;
use std::fs;
use std::io::{self, Write};
use std::path::Path;
use std::process::{Command, Stdio};

#[derive(Deserialize)]
struct Assignment {
    wave: u32,
    #[serde(default)]
    audit_stage: u32,
    #[serde(default)]
    deferred: bool,
    inputs: Vec<String>,
}

// Derived struct deserialization also accepts positional arrays. Workers are named objects.
struct NamedAssignment;

impl<'de> DeserializeSeed<'de> for NamedAssignment {
    type Value = Assignment;
    fn deserialize<D: Deserializer<'de>>(
        self,
        decoder: D,
    ) -> std::result::Result<Assignment, D::Error> {
        decoder.deserialize_map(self)
    }
}

impl<'de> Visitor<'de> for NamedAssignment {
    type Value = Assignment;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a worker assignment object")
    }
    fn visit_map<A: MapAccess<'de>>(self, map: A) -> std::result::Result<Assignment, A::Error> {
        Assignment::deserialize(MapAccessDeserializer::new(map))
    }
}

#[derive(Serialize)]
struct Batch {
    id: String,
    phase: [u32; 2],
    inputs: Vec<String>,
}

// Artifact patterns keep the declaration order from workers.json.
struct Schedule;
impl<'de> Visitor<'de> for Schedule {
    type Value = Vec<Batch>;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a worker assignment object")
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<Vec<Batch>, A::Error> {
        let mut batches = Vec::new();
        while let Some(id) = map.next_key::<String>()? {
            let worker = map.next_value_seed(NamedAssignment)?;
            batches.push(Batch {
                id,
                phase: [
                    worker.wave,
                    policy::worker_stage(worker.deferred, worker.audit_stage),
                ],
                inputs: worker.inputs,
            });
        }
        Ok(batches)
    }
}

#[derive(Deserialize)]
struct Dependencies {
    inputs: Vec<String>,
    prior: Vec<String>,
    has_later: bool,
    is_prerequisite: bool,
}

fn artifact_pattern(names: &[String]) -> String {
    match names {
        [] => String::new(),
        [name] => name.clone(),
        _ => format!("{{{}}}", names.join(",")),
    }
}

pub(super) fn inputs(plan: &Path, selected: &str) -> Result<()> {
    let file = fs::File::open(plan.with_file_name("workers.json"))?;
    let mut parser = serde_json::Deserializer::from_reader(io::BufReader::new(file));
    let batches = (&mut parser).deserialize_map(Schedule)?;
    parser.end()?;
    let mut child = Command::new("chrono-ci")
        .arg("batch-dependencies")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let sent = serde_json::to_writer(
        child.stdin.take().ok_or("missing chrono-ci stdin")?,
        &serde_json::json!({"selected":selected, "batches":batches}),
    );
    let result = child.wait_with_output()?;
    sent?;
    if !result.status.success() {
        return Err(format!("chrono-ci batch-dependencies returned {}", result.status).into());
    }
    let deps: Dependencies = serde_json::from_slice(&result.stdout)?;
    let mut output = io::stdout().lock();
    writeln!(output, "suffix={}", artifact_pattern(&deps.inputs))?;
    writeln!(output, "usage-suffix={}", artifact_pattern(&deps.prior))?;
    writeln!(output, "usage-needed={}", deps.has_later)?;
    writeln!(output, "receipts-needed={}", deps.is_prerequisite)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn schedule(input: &str) -> serde_json::Result<Vec<Batch>> {
        serde_json::Deserializer::from_str(input).deserialize_map(Schedule)
    }

    #[test]
    fn rejects_positional_assignments_anywhere_in_the_schedule() {
        for input in [
            r#"{"0-0":[0,0,false,[]]}"#,
            r#"{"0-0":{"wave":0,"inputs":[]},"1-0":[1,0,false,["0-0"]]}"#,
        ] {
            let error = schedule(input).err().expect("accepted positional worker");
            assert!(
                error
                    .to_string()
                    .contains("expected a worker assignment object"),
                "{error}"
            );
        }
    }

    #[test]
    fn named_assignments_preserve_order_defaults_and_prerequisites() {
        let batches = schedule(
            r#"{
            "z":{"wave":0,"keys":[],"inputs":[]},
            "a":{"inputs":["z"],"wave":0,"audit_stage":2},
            "t":{"wave":0,"audit_stage":1,"deferred":true,"inputs":["z","a"]}
        }"#,
        )
        .unwrap();
        assert_eq!(
            serde_json::to_value(batches).unwrap(),
            serde_json::json!([
                {"id":"z","phase":[0,0],"inputs":[]},
                {"id":"a","phase":[0,2],"inputs":["z"]},
                {"id":"t","phase":[0,3],"inputs":["z","a"]}
            ])
        );
        assert!(schedule(r#"{"x":{"wave":0,"wave":1,"inputs":[]}}"#).is_err());
        assert!(schedule(r#"{"x":{"wave":1}}"#).is_err());
    }
}
