//! Plan a compiler dispatch wave, route its payload and reconcile failed children.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n <= requested, n <= cap, requested <= cap ==> n == requested,
    requested > cap ==> n == cap
))]
fn bounded(requested: usize, cap: usize) -> usize {
    if requested <= cap { requested } else { cap }
}

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    active >= maximum ==> n == 0,
    active < maximum ==> n + active == maximum
))]
fn free_slots(maximum: usize, active: usize) -> usize {
    if active < maximum {
        maximum - active
    } else {
        0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(again => ensures
    again == (slots > count && (if matrix { count == 256 } else { count == 1 && sent < 19 }))
))]
fn continue_wave(matrix: bool, sent: usize, count: usize, slots: usize) -> bool {
    count < slots
        && if matrix {
            count == 256
        } else {
            count == 1 && sent < 19
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (fresh || (matrix && previous && !affected))
))]
fn keep_receipt(matrix: bool, previous: bool, affected: bool, fresh: bool) -> bool {
    fresh || (previous && matrix && !affected)
}

#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    retry == (!received && !running)
))]
fn needs_unit(received: bool, running: bool) -> bool {
    !received && !running
}

#[cfg_attr(verus_keep_ghost, verus_spec(stop => ensures stop == (attempts >= 3)))]
fn exhausted(attempts: usize) -> bool {
    attempts >= 3
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (bytes + spaces <= limit && bytes + spaces <= 65535)
))]
fn fits(bytes: usize, spaces: usize, limit: usize) -> bool {
    let ceiling = bounded(limit, 65_535);
    bytes <= ceiling && spaces <= ceiling - bytes
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> kind && version && source@.len() == 40,
    ok ==> forall|i:int| 0 <= i < 40 ==>
        (('0' as u8) <= (#[trigger] source@[i]) <= ('9' as u8) || ('a' as u8) <= source@[i] <= ('f' as u8))
))]
fn release(kind: bool, version: bool, source: &[u8]) -> bool {
    kind && version && crate::publication_policy::lowercase_hex(source, 40)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use base64::{Engine, engine::general_purpose::STANDARD};
    use flate2::{Compression, write::GzEncoder};
    use serde::{Deserialize, Serialize};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::{OsStr, OsString},
        fs::{self, File},
        io,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Keys = BTreeSet<String>;
    type Lanes = BTreeSet<usize>;

    pub(crate) fn check(data: &Value) -> Result<Value> {
        let source = data["source"].as_str().ok_or("missing compiler source")?;
        if !release(
            data["kind"] == "compiler",
            data["version"] == format!("lean-modules-{source}"),
            source.as_bytes(),
        ) {
            return Err("invalid pinned compiler release".into());
        }
        Ok(json!(source))
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Wave {
        pub(crate) matrix: bool,
        pub(crate) active: usize,
        pub(crate) maximum: Option<usize>,
        pub(crate) unit_size: usize,
        pub(crate) shard_size: usize,
        pub(crate) sent: usize,
        pub(crate) serial: usize,
        pub(crate) graph: Value,
    }

    pub(crate) fn plan(w: Wave) -> Result<Value> {
        let slots = free_slots(w.maximum.unwrap_or(usize::MAX), w.active);
        if w.sent > w.serial || (!w.matrix && w.sent >= 20) || !w.graph.is_object() {
            return Err("invalid dispatch wave".into());
        }
        let mut graph = w.graph;
        graph["mode"] = json!("dispatch");
        graph["unit_size"] = json!(bounded(w.unit_size, 940));
        graph["shard_size"] = json!(bounded(w.shard_size, 4000));
        graph["slots"] = json!(slots);
        graph["limit"] = json!(if w.matrix { 256 } else { 1 });
        let groups = if slots == 0 {
            Vec::new()
        } else {
            crate::compiler_ready::runtime::dispatch(graph)?
        };
        if groups.is_empty() && w.active == 0 {
            return Err("compiler dependencies do not admit a ready batch".into());
        }
        let serial = w
            .serial
            .checked_add(groups.len())
            .ok_or("batch id overflow")?;
        let sent = w.sent + groups.len();
        Ok(
            json!({"groups": groups, "serial":serial, "sent":sent, "wait":w.matrix || sent < 20,
            "again":continue_wave(w.matrix,w.sent,groups.len(),slots)}),
        )
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Dispatch {
        pub(crate) parent_run: String,
        pub(crate) parent_attempt: String,
        pub(crate) source: String,
        pub(crate) batch: u64,
        pub(crate) phase: String,
        pub(crate) assignment: Vec<Value>,
        #[serde(default)]
        pub(crate) dispatch_limit: Option<usize>,
        #[serde(default)]
        pub(crate) inline_limit: Option<usize>,
    }

    fn envelope_fits(payload: &Value, limit: usize) -> Result<bool> {
        // The HTTP client uses json.dumps defaults. Both objects have ASCII scalar
        // fields, so add one space for each colon and comma outside the strings.
        let n = payload["inputs"]
            .as_object()
            .ok_or("missing dispatch inputs")?
            .len();
        Ok(fits(
            serde_json::to_vec(payload)?.len(),
            5 + 2 * n - 1,
            limit,
        ))
    }

    pub(crate) fn encode(request: Dispatch, path: &OsStr) -> Result<Value> {
        let Dispatch {
            parent_run,
            parent_attempt,
            source,
            batch,
            phase,
            assignment,
            dispatch_limit,
            inline_limit,
        } = request;
        let matrix = phase == "matrix";
        if !crate::publication_policy::lowercase_hex(source.as_bytes(), 40)
            || parent_run.parse::<u64>()? == 0
            || parent_attempt.parse::<u64>()? == 0
        {
            return Err("invalid compiler dispatch identity".into());
        }
        crate::compiler_matrix::runtime::validate_dispatch(batch, &phase, &assignment)?;
        let assignment = serde_json::to_string(&assignment)?;
        if !assignment.is_ascii() {
            return Err("invalid dispatch encoding".into());
        }
        let mut payload = json!({"ref":"dev","return_run_details":true,
            "inputs":{"parent_run":parent_run,"parent_attempt":parent_attempt,"source":source,
            "batch":batch.to_string(),"phase":phase,"assignment":assignment}});
        let limit = dispatch_limit.unwrap_or(65_535);
        let mut file = File::open(path)?;
        let inline = bounded(inline_limit.unwrap_or(usize::MAX), 64 * 1024 * 1024);
        let key = if matrix { "bundle" } else { "receipts" };
        if file.metadata()?.len() <= inline as u64 {
            let mut gzip = GzEncoder::new(
                Vec::new(),
                if matrix {
                    Compression::fast()
                } else {
                    Compression::default()
                },
            );
            io::copy(&mut file, &mut gzip)?;
            let packed = gzip.finish()?;
            if packed.len() <= 65_535 {
                payload["inputs"][key] = json!(STANDARD.encode(packed));
                if envelope_fits(&payload, limit)? {
                    return Ok(json!({"payload":payload,"digest":null}));
                }
                payload["inputs"].as_object_mut().unwrap().remove(key);
            }
            io::Seek::rewind(&mut file)?;
        }
        let mut sha = Sha256::new();
        io::copy(&mut file, &mut sha)?;
        let digest = format!("{:x}", sha.finalize());
        if matrix {
            payload["inputs"]["bundle"] = json!(format!("sha256:{digest}"));
        } else {
            payload["inputs"]["receipt_digest"] = json!(digest);
        }
        if !envelope_fits(&payload, limit)? {
            return Err(if matrix {
                "compiler matrix exceeds the workflow dispatch limit"
            } else {
                "compiler assignment exceeds the workflow dispatch limit"
            }
            .into());
        }
        Ok(json!({"payload":payload,"digest":digest}))
    }

    #[derive(Deserialize, Serialize, PartialEq, Eq, PartialOrd, Ord)]
    #[serde(untagged)]
    pub(crate) enum Input {
        Unit(String),
        Lane(usize),
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Recovery {
        pub(crate) matrix: bool,
        pub(crate) required: Keys,
        pub(crate) received: Keys,
        pub(crate) running: Keys,
        pub(crate) waiting: Keys,
        pub(crate) lanes: Lanes,
        pub(crate) finished: Lanes,
        pub(crate) affected: Keys,
        pub(crate) fresh: Option<Keys>,
        pub(crate) pending: Option<Lanes>,
        pub(crate) attempts: BTreeMap<String, Vec<u64>>,
        pub(crate) failed: Vec<(u64, u64, String, Vec<Input>, String)>,
    }

    pub(crate) fn recover(mut r: Recovery) -> Result<Value> {
        if r.failed.is_empty()
            || !r.running.is_disjoint(&r.waiting)
            || !r.finished.is_disjoint(&r.lanes)
        {
            return Err("invalid compiler recovery state".into());
        }
        if let Some(fresh) = r.fresh {
            // A listing can lag successful siblings. Only invalidate stale prerequisites
            // inside the failed matrix assignments' publisher-selected receipt scopes.
            r.received = r
                .received
                .union(&fresh)
                .filter(|key| {
                    keep_receipt(
                        r.matrix,
                        r.received.contains(*key),
                        r.affected.contains(*key),
                        fresh.contains(*key),
                    )
                })
                .cloned()
                .collect();
            r.waiting = r
                .required
                .into_iter()
                .filter(|key| needs_unit(r.received.contains(key), r.running.contains(key)))
                .collect();
        }
        let mut counts = Vec::new();
        let mut error = None;
        let mut batches = BTreeSet::new();
        for (run, batch, phase, inputs, conclusion) in r.failed {
            if run == 0 || batch == 0 || !batches.insert(batch) || inputs.is_empty() {
                return Err("invalid failed compiler child".into());
            }
            let mut remaining = BTreeSet::new();
            for input in inputs {
                match (&input, phase.as_str()) {
                    (Input::Unit(key), "units") => {
                        if needs_unit(r.received.contains(key), r.running.contains(key)) {
                            r.waiting.insert(key.clone());
                            remaining.insert(input);
                        }
                    }
                    (Input::Lane(lane), "shards") => {
                        if r.pending
                            .as_ref()
                            .is_none_or(|pending| pending.contains(lane))
                        {
                            r.lanes.insert(*lane);
                            remaining.insert(input);
                        } else {
                            r.finished.insert(*lane);
                        }
                    }
                    _ => return Err("invalid failed compiler assignment".into()),
                }
            }
            counts.push(remaining.len());
            for item in &remaining {
                let key = match item {
                    Input::Unit(key) => format!("units/{key}"),
                    Input::Lane(lane) => format!("shards/{lane}"),
                };
                let attempts = r.attempts.entry(key).or_default();
                attempts.push(run);
                if exhausted(attempts.len()) && error.is_none() {
                    error = Some(format!(
                        "compiler {phase} batch {batch} ended {conclusion}; child runs {attempts:?}; remaining inputs {}",
                        json!(remaining)
                    ));
                }
            }
        }
        Ok(
            json!({"received":r.received,"waiting":r.waiting,"lanes":r.lanes,"finished":r.finished,
            "attempts":r.attempts,"counts":counts,"error":error}),
        )
    }

    fn execute(args: &[OsString]) -> Result<Value> {
        let input = fs::read(&args[1])?;
        match args[0].to_str() {
            Some("check-compiler-release") => check(&serde_json::from_slice(&input)?),
            Some("plan-compiler-dispatch") => plan(serde_json::from_slice(&input)?),
            Some("encode-compiler-dispatch") => encode(serde_json::from_slice(&input)?, &args[2]),
            Some("recover-compiler-dispatch") => recover(serde_json::from_slice(&input)?),
            _ => Err("unknown compiler dispatch operation".into()),
        }
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match execute(args) {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
}
