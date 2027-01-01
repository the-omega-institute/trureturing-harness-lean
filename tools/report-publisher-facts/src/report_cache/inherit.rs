//! Inherit complete physical Report shards in caller order. Only a verified
//! download is handed back to the worker for mirroring and publication.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (authorized && (role@ == "publish".spec_bytes() || role@ == "reuse".spec_bytes())),
))]
pub(super) fn worker(authorized: bool, role: &[u8]) -> bool {
    authorized && (equal_bytes(role, "publish".as_bytes()) || equal_bytes(role, "reuse".as_bytes()))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Reader, evidence::Result, inheritance, inherited_read, listing_session::remaining,
        request::publisher,
    };
    use crate::{poll, unique_json};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        io::{self, BufRead, Write},
        path::Path,
        time::{Duration, Instant},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Baseline {
        mathlib: String,
        base: Value,
        keys: BTreeMap<String, String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Group {
        group: String,
        shard: Value,
        deadline_ns: u64,
    }

    const OUTPUT: &str = "report.tar.gz";

    fn read(
        baseline: &Baseline,
        query: Group,
        reader: &mut Option<Reader>,
        checked: &mut BTreeSet<String>,
        cap: u64,
    ) -> Result<Value> {
        let Some(row) = inheritance::previous(
            &baseline.mathlib,
            &baseline.base,
            &baseline.keys,
            &query.shard,
        )?
        else {
            return Ok(json!({}));
        };
        let version = baseline.base["version"]
            .as_str()
            .ok_or("missing promoted Report version")?;
        let start = Instant::now();
        // A previous group may already have confirmed both tags and the
        // catalog. Apply the deadline to the first operation that needs I/O.
        let ns = remaining(poll::monotonic_ns()?, query.deadline_ns, cap).unwrap_or(0);
        if ns == 0 && reader.is_none() {
            return Err("Release operation deadline exhausted".into());
        }
        let remote = Reader::for_worker(reader, start + Duration::from_nanos(ns))?;
        if inherited_read::copy(
            remote,
            checked,
            version,
            &query.group,
            row,
            Path::new(OUTPUT),
        )? {
            Ok(json!({"row":row}))
        } else {
            Ok(json!({}))
        }
    }

    pub(crate) fn run() -> Result<()> {
        let get = |k: &str| env::var(k).unwrap_or_default();
        let allowed = poll::authorized(
            publisher(&get, &get("GITHUB_EVENT_NAME")),
            get("SOURCE").as_bytes(),
        );
        if !super::worker(allowed, get("INPUT_OPERATION").as_bytes()) {
            return Err("Report inheritance requires a protected publish or reuse worker".into());
        }
        let raw = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds =
            crate::operation_budget::operation_timeout(raw.as_ref().map(|s| s.as_encoded_bytes()))
                .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let mut reader = None;
        let mut checked = BTreeSet::new();
        let mut baseline = None;
        let mut out = io::stdout().lock();
        for line in io::stdin().lock().lines() {
            let mut value = unique_json::decode(line?.as_bytes())?;
            let fields = value
                .as_object_mut()
                .ok_or("expected a Report inheritance request")?;
            // Keep one exact baseline per publication batch. A later line
            // cannot replace the index while reusing previously checked tags.
            if baseline.is_none() {
                let mut init = serde_json::Map::new();
                for name in ["mathlib", "base", "keys"] {
                    init.insert(
                        name.into(),
                        fields
                            .remove(name)
                            .ok_or("missing Report inheritance baseline")?,
                    );
                }
                baseline = Some(serde_json::from_value(Value::Object(init))?);
            }
            let query: Group = serde_json::from_value(value)?;
            let result = read(
                baseline
                    .as_ref()
                    .ok_or("missing Report inheritance baseline")?,
                query,
                &mut reader,
                &mut checked,
                u64::from(seconds) * 1_000_000_000,
            )?;
            writeln!(out, "{result}")?;
            out.flush()?;
        }
        Ok(())
    }
}
