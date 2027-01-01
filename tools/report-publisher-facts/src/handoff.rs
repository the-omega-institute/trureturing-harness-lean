//! Reserve and dispatch the lanes of a single immutable Report assignment.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (publisher && owner > 0 && compiler > 0 && attempt > 0
        && source@ == selected@ && count > 0 && admitted),
))]
fn authorized(
    publisher: bool,
    owner: u64,
    compiler: u64,
    attempt: u64,
    source: &[u8],
    selected: &[u8],
    count: usize,
    admitted: bool,
) -> bool {
    publisher
        && owner > 0
        && compiler > 0
        && attempt > 0
        && crate::inspector_rows::equal_bytes(source, selected)
        && count > 0
        && admitted
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (id > 0 && !reserved),
))]
fn reserve(id: u64, reserved: bool) -> bool {
    id > 0 && !reserved
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{decode_execution, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{
        archives, assignment, compiler_transport::runtime::Api, report_cache::request,
        report_submit, stage,
    };
    use serde::{
        de::{Error as _, MapAccess, Visitor},
        Deserialize, Deserializer,
    };
    use serde_json::{json, value::RawValue, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        fmt,
        io::{self, Read, Write},
        thread,
        time::Duration,
    };

    const REPOSITORY: &str = "the-omega-institute/trureturing";
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Batch<'a> {
        free: usize,
        occupied: Vec<String>,
        active: Vec<u64>,
        batch: u64,
        #[serde(borrow)]
        execution: &'a RawValue,
    }

    /// Only the immutable owner layout may carry deep historical extensions.
    /// Other execution fields keep the normal JSON depth limit.
    pub(crate) fn decode_execution(raw: &RawValue) -> Result<(Value, Option<Box<RawValue>>)> {
        struct Execution;
        impl<'de> Visitor<'de> for Execution {
            type Value = (Value, Option<Box<RawValue>>);

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a Report assignment with unique fields")
            }

            fn visit_map<M: MapAccess<'de>>(
                self,
                mut fields: M,
            ) -> std::result::Result<Self::Value, M::Error> {
                let mut execution = serde_json::Map::new();
                let mut original = None;
                while let Some(name) = fields.next_key::<String>()? {
                    if execution.contains_key(&name) {
                        return Err(M::Error::custom(format!("{name}: duplicate JSON field")));
                    }
                    let bytes = fields.next_value::<&RawValue>()?.get().as_bytes();
                    let value = if name == "layout" {
                        let doc =
                            crate::owner_layout::decode_owners(bytes).map_err(M::Error::custom)?;
                        original = doc.original;
                        doc.layout
                    } else {
                        crate::unique_json::decode(bytes).map_err(M::Error::custom)?
                    };
                    execution.insert(name, value);
                }
                Ok((Value::Object(execution), original))
            }
        }

        let mut decoder = serde_json::Deserializer::from_str(raw.get());
        let execution = decoder.deserialize_map(Execution)?;
        decoder.end()?;
        Ok(execution)
    }

    fn run_number(name: &str) -> Result<u64> {
        let value = env::var(name)?;
        let id: u64 = value.parse()?;
        if id.to_string() != value {
            return Err(format!("invalid {name}").into());
        }
        Ok(id)
    }

    fn register(runs: &mut BTreeSet<u64>, id: u64) -> Result<()> {
        if !super::reserve(id, runs.contains(&id)) {
            return Err(format!("invalid or repeated Report run {id}").into());
        }
        runs.insert(id);
        Ok(())
    }

    pub(crate) fn run() -> Result<()> {
        let var = |name: &str| env::var(name).unwrap_or_default();
        let publisher = request::publisher(&var, &var("GITHUB_EVENT_NAME"));
        let owner = run_number("GITHUB_RUN_ID")?;
        let attempt = run_number("GITHUB_RUN_ATTEMPT")?;
        let source = env::var("SOURCE")?;
        let phase = env::var("PHASE")?;
        let mut bytes = Vec::new();
        io::stdin().lock().read_to_end(&mut bytes)?;
        let Batch {
            free,
            occupied,
            active,
            batch,
            execution,
        } = serde_json::from_slice(&bytes)?;
        let (execution, original) = decode_execution(execution)?;
        drop(bytes);

        let next = batch.checked_add(1).ok_or("Report batch overflow")?;
        let parent = &execution["parent"];
        let compiler = parent["run"].as_u64().ok_or("missing compiler run")?;
        let compiler_attempt = parent["attempt"]
            .as_u64()
            .ok_or("missing compiler attempt")?;
        let selected = execution["layout"]["source"]
            .as_str()
            .ok_or("missing Report source")?;
        let _: [u64; 4] = serde_json::from_value(execution["observation"].clone())?;
        let mut runs = BTreeSet::new();
        for id in active {
            register(&mut runs, id)?;
        }
        let mut lanes = Vec::new();
        for lane in execution["lanes"]
            .as_array()
            .ok_or("missing Report lanes")?
        {
            let names: Vec<String> = serde_json::from_value(lane["modules"].clone())?;
            let mut distinct = BTreeSet::new();
            if names
                .iter()
                .any(|name| name.is_empty() || !distinct.insert(name))
            {
                return Err("invalid or repeated Report module".into());
            }
            lanes.push(names);
        }
        let decision = archives::dispatch(json!([free, occupied, lanes]))?;
        if !assignment::valid_request(
            phase.as_bytes(),
            attempt,
            next,
            Some(source.as_bytes()),
            true,
        ) || !super::authorized(
            publisher,
            owner,
            compiler,
            compiler_attempt,
            source.as_bytes(),
            selected.as_bytes(),
            lanes.len(),
            decision == "admit",
        ) {
            return Err("unauthorized or conflicting Report assignment".into());
        }

        let (batch, artifact) =
            stage::upload(&phase, attempt, batch, (&execution, original.as_deref()))?;
        let start = report_submit::since();
        let mut api = Api::new(REPOSITORY);
        let mut confirmed = Vec::new();
        let mut pending = BTreeMap::new();
        for (lane, modules) in lanes.iter().enumerate() {
            let inputs = json!({
                "owner_run":owner.to_string(), "owner_attempt":attempt.to_string(),
                "phase":phase, "batch":batch.to_string(), "lane":lane.to_string(),
                "artifact":artifact.to_string(), "source":source,
                "compiler_run":compiler.to_string(), "compiler_attempt":compiler_attempt.to_string(),
            });
            let reservation = (modules, &start);
            match report_submit::dispatch(&mut api, &inputs, modules)? {
                Value::String(title) if !title.is_empty() => {
                    if pending.insert(title, reservation).is_some() {
                        return Err("repeated pending Report assignment".into());
                    }
                }
                Value::Number(number) => {
                    let id = number.as_u64().ok_or("invalid Report run")?;
                    register(&mut runs, id)?;
                    confirmed.push((id, reservation));
                    eprintln!("Dispatched {} Report modules including {} in batch {batch}, lane {lane} at https://github.com/{REPOSITORY}/actions/runs/{id}", modules.len(), modules[0]);
                }
                _ => return Err("invalid Report dispatch response".into()),
            }
            if lane + 1 < lanes.len() {
                thread::sleep(Duration::from_secs(1));
            }
        }
        let mut out = io::stdout().lock();
        serde_json::to_writer(
            &mut out,
            &json!({"batch":batch,"active":confirmed,"pending":pending}),
        )?;
        out.write_all(b"\n")?;
        out.flush()?;
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn decode(text: &str) -> Result<(Value, Option<Box<RawValue>>)> {
            decode_execution(serde_json::from_str(text)?)
        }

        #[test]
        fn execution_requires_unique_fields_even_in_extensions() -> Result<()> {
            let (empty, original) = decode("{}")?;
            assert_eq!(empty, json!({}));
            assert!(original.is_none());
            for text in [
                r#"{"layout":{},"\u006cayout":{}}"#,
                r#"{"reuse":null,"reuse":{}}"#,
                r#"{"lanes":[{"modules":[],"\u006dodules":[]}]}"#,
                r#"{"layout":{"extra":{"n":1,"\u006e":2}}}"#,
            ] {
                let error = decode(text).unwrap_err();
                assert!(
                    error.to_string().contains("duplicate JSON field"),
                    "{text}: {error}"
                );
            }
            Ok(())
        }

        #[test]
        fn only_owner_extensions_allow_deep_nesting_and_retain_wide_integers() -> Result<()> {
            let deep = format!("{}null{}", "[".repeat(130), "]".repeat(130));
            assert!(decode(&format!(r#"{{"reuse":{deep}}}"#)).is_err());
            assert!(decode(&format!(r#"{{"layout":{{"lanes":{deep}}}}}"#)).is_err());
            let duplicate = format!(r#"{{"layout":{{"extra":{deep},"n":1,"n":2}}}}"#);
            assert!(decode(&duplicate).is_err());
            for layout in [
                format!(r#"{{"extra":{deep}}}"#),
                r#"{"number":18446744073709551616}"#.into(),
                r#"{"number":18446744073709551617}"#.into(),
            ] {
                let (execution, original) =
                    decode(&format!(r#"{{"layout":{layout},"reuse":{{}}}}"#))?;
                assert_eq!(execution["reuse"], json!({}));
                let wire = original.ok_or("missing exact owner layout")?;
                assert_eq!(wire.get(), layout);
            }
            Ok(())
        }
    }
}
