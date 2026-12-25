//! Project the ordered Omega waves into chrono-ci's batch allocation request.
use super::{policy, profile, Dag, Profile, Result};
use serde::de::{Error, MapAccess, Visitor};
use serde::ser::{SerializeMap, Serializer};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::process::{Command, Stdio};
use std::{fmt, io};

const MINIMUM_BATCH_SIZE: usize = 8;
const AUDIT_WAVE: usize = 2;
const DISPLACED_STAGE: u8 = 2;

#[derive(Serialize)]
struct Request {
    seconds: u32,
    minimum_batch_size: usize,
    displaced_stage: u8,
    waves: Vec<Vec<Batch>>,
}

#[derive(Serialize)]
struct Batch {
    id: String,
    size: usize,
    load: usize,
    stage: u8,
    tail_weight: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Share {
    seconds: u32,
    stage: u8,
    deferred: bool,
}

struct ShareMap;

impl<'de> Visitor<'de> for ShareMap {
    type Value = BTreeMap<String, Share>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a worker allocation object keyed by batch ID")
    }

    fn visit_map<A: MapAccess<'de>>(
        self,
        mut rows: A,
    ) -> std::result::Result<Self::Value, A::Error> {
        let mut shares = BTreeMap::new();
        while let Some((id, share)) = rows.next_entry::<String, Share>()? {
            match shares.entry(id) {
                std::collections::btree_map::Entry::Vacant(entry) => {
                    entry.insert(share);
                }
                std::collections::btree_map::Entry::Occupied(entry) => {
                    return Err(A::Error::custom(format!(
                        "duplicate allocation for {}",
                        entry.key()
                    )))
                }
            }
        }
        Ok(shares)
    }
}

#[derive(Serialize)]
struct Assignment {
    wave: usize,
    keys: Vec<String>,
    seconds: u32,
    #[serde(skip_serializing_if = "Option::is_none")]
    audit_stage: Option<u8>,
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    deferred: bool,
}

fn schedule(request: &Request) -> Result<BTreeMap<String, Share>> {
    let mut child = Command::new("chrono-ci")
        .arg("allocate-batches")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let sent = serde_json::to_writer(
        child.stdin.take().ok_or("missing allocator stdin")?,
        request,
    );
    let result = child.wait_with_output()?;
    if !result.status.success() {
        return Err(format!("compute allowance allocation failed ({})", result.status).into());
    }
    sent?;
    let mut decoder = serde_json::Deserializer::from_slice(&result.stdout);
    let shares = serde::Deserializer::deserialize_map(&mut decoder, ShareMap)?;
    decoder.end()?;
    Ok(shares)
}

pub(super) fn run(dag: Dag, remaining: &str) -> Result<()> {
    let remaining = remaining.parse::<f64>()?;
    if !policy::admitted_allowance(remaining.to_bits()) {
        return Err("no valid Omega compute allowance remaining".into());
    }
    let waves: Vec<Vec<Vec<String>>> = serde_json::from_reader(io::stdin().lock())?;
    let assignments = allocate(dag, remaining, waves, schedule)?;
    write_assignments(&assignments)
}

fn allocate(
    dag: Dag,
    remaining: f64,
    waves: Vec<Vec<Vec<String>>>,
    schedule: impl FnOnce(&Request) -> Result<BTreeMap<String, Share>>,
) -> Result<Vec<(String, Assignment)>> {
    let mut assignments = Vec::new();
    if waves.iter().all(Vec::is_empty) {
        return Ok(assignments);
    }
    let mut request = Request {
        seconds: remaining.floor() as u32,
        minimum_batch_size: MINIMUM_BATCH_SIZE,
        displaced_stage: DISPLACED_STAGE,
        waves: Vec::new(),
    };
    for (wave, groups) in waves.iter().enumerate() {
        let mut batches = Vec::with_capacity(groups.len());
        for (slot, keys) in groups.iter().enumerate() {
            let Profile {
                load,
                audit_stage,
                tail_weight,
            } = if wave == AUDIT_WAVE {
                profile(keys, &dag.units)?
            } else {
                Profile {
                    load: 0,
                    audit_stage: 0,
                    tail_weight: 0,
                }
            };
            batches.push(Batch {
                id: format!("{wave}-{slot}"),
                size: keys.len(),
                load,
                stage: audit_stage,
                tail_weight,
            });
        }
        request.waves.push(batches);
    }
    let mut shares = schedule(&request)?;
    let mut unassigned = request.seconds;
    for (wave, (groups, batches)) in waves.into_iter().zip(request.waves).enumerate() {
        let mut has_deferred = false;
        for (keys, batch) in groups.into_iter().zip(batches) {
            let share = shares
                .remove(&batch.id)
                .ok_or_else(|| format!("missing allocation for {}", batch.id))?;
            unassigned = policy::accept_share(
                unassigned,
                share.seconds,
                share.stage,
                share.deferred,
                has_deferred,
                wave == AUDIT_WAVE,
            )
            .ok_or_else(|| format!("invalid allowance or stage for {}", batch.id))?;
            has_deferred |= share.deferred;
            assignments.push((
                batch.id,
                Assignment {
                    wave,
                    keys,
                    seconds: share.seconds,
                    audit_stage: (share.stage != 0).then_some(share.stage),
                    deferred: share.deferred,
                },
            ));
        }
    }
    if !shares.is_empty() {
        return Err("unexpected allocation for an unrequested batch".into());
    }
    if unassigned != 0 {
        return Err(format!("allocator left {unassigned} seconds unassigned").into());
    }
    Ok(assignments)
}

fn write_assignments(assignments: &[(String, Assignment)]) -> Result<()> {
    let mut serializer = serde_json::Serializer::new(io::stdout().lock());
    let mut object = serializer.serialize_map(Some(assignments.len()))?;
    for (id, assignment) in assignments {
        object.serialize_entry(id, assignment)?;
    }
    object.end()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    fn key(slot: usize) -> String {
        format!("{slot:064x}")
    }

    fn plan(rows: Vec<Value>) -> Dag {
        let units: BTreeMap<_, _> = rows
            .into_iter()
            .enumerate()
            .map(|(slot, row)| (key(slot), row))
            .collect();
        let bytes = serde_json::to_vec(&json!({"compiler_dag":{"units":units}})).unwrap();
        serde_json::from_slice::<crate::Plan>(&bytes)
            .unwrap()
            .compiler_dag
    }

    fn compile(slot: usize) -> Value {
        json!({"kind":"compile","module":format!("D5.Example{slot}"),"backend":"product","deps":[]})
    }

    fn audit(slot: usize, count: usize) -> Value {
        let owners: Vec<_> = (0..count).map(|i| format!("D5.Owner{i}")).collect();
        json!({"kind":"audit","module":format!("D5.Example{slot}"),"backend":"product","deps":[],
               "basis":[],"owners":owners,"comparisons":["strict","hosted"]})
    }

    fn share(seconds: u32, stage: u8) -> Share {
        Share {
            seconds,
            stage,
            deferred: false,
        }
    }

    #[test]
    fn final_wave_deduplicates_overlapping_imports_before_allocation() {
        let mut rows = vec![compile(0), compile(1), audit(2, 0), audit(3, 0)];
        for row in &mut rows[2..] {
            row["owners"] = json!(["D5.A", "D5.B"]);
            row["basis"] = json!(["OmegaInit.Core"]);
        }
        let groups = vec![vec![key(0), key(1)], vec![key(2), key(3)]];
        let assigned = allocate(
            plan(rows),
            1200.0,
            vec![vec![], vec![], groups.clone()],
            |request| {
                // Each backend imports one basis and the same two distinct owners. Load is 3 + 3 + 3.
                assert_eq!(
                    serde_json::to_value(request)?,
                    json!({
                        "seconds":1200,"minimum_batch_size":8,"displaced_stage":2,
                        "waves":[[],[],[
                            {"id":"2-0","size":2,"load":0,"stage":0,"tail_weight":0},
                            {"id":"2-1","size":2,"load":9,"stage":0,"tail_weight":0}
                        ]]
                    })
                );
                Ok(BTreeMap::from([
                    ("2-0".into(), share(282, 0)),
                    ("2-1".into(), share(918, 0)),
                ]))
            },
        )
        .unwrap();
        assert_eq!(assigned.len(), 2);
        for (i, (id, row)) in assigned.iter().enumerate() {
            assert_eq!(id, &format!("2-{i}"));
            assert_eq!(row.wave, 2);
            assert_eq!(row.keys, groups[i]);
            assert_eq!(row.seconds, [282, 918][i]);
            assert_eq!(row.audit_stage, None);
            assert!(!row.deferred);
        }
    }

    #[test]
    fn hosted_audits_select_stages_before_the_scheduler_replies() {
        let dag = plan(vec![compile(0), audit(1, 39), compile(2), audit(3, 70)]);
        let groups = (0..4).map(|slot| vec![key(slot)]).collect();
        let assigned = allocate(dag, 7200.0, vec![vec![], vec![], groups], |request| {
            assert_eq!(request.seconds, 7200);
            assert_eq!(
                serde_json::to_value(&request.waves)?,
                json!([[],[],[
                    {"id":"2-0","size":1,"load":0,"stage":0,"tail_weight":0},
                    {"id":"2-1","size":1,"load":117,"stage":1,"tail_weight":0},
                    {"id":"2-2","size":1,"load":0,"stage":0,"tail_weight":0},
                    {"id":"2-3","size":1,"load":210,"stage":2,"tail_weight":0}
                ]])
            );
            Ok(BTreeMap::from([
                ("2-0".into(), share(42, 0)),
                ("2-1".into(), share(2558, 1)),
                ("2-2".into(), share(43, 0)),
                ("2-3".into(), share(4557, 2)),
            ]))
        })
        .unwrap();
        assert_eq!(assigned.len(), 4);
        for (slot, (id, row)) in assigned.iter().enumerate() {
            assert_eq!(id, &format!("2-{slot}"));
            assert_eq!(row.keys, [key(slot)]);
            assert_eq!(row.wave, 2);
            assert_eq!(row.seconds, [42, 2558, 43, 4557][slot]);
            assert_eq!(row.audit_stage, [None, Some(1), None, Some(2)][slot]);
            assert!(!row.deferred);
        }
    }

    #[test]
    fn distinct_ordered_bases_and_comparisons_keep_separate_owner_sets() {
        let mut first = audit(0, 2);
        first["basis"] = json!(["A", "B"]);
        let mut second = audit(1, 2);
        second["basis"] = json!(["B", "A"]);
        second["comparisons"] = json!(["hosted"]);
        let mut overlap = first.clone();
        overlap["comparisons"] = json!(["hosted"]);
        overlap["owners"] = json!(["D5.Owner1", "D5.Owner2", "D5.Owner2"]);
        let dag = plan(vec![first, second, overlap]);
        let row = profile(&[key(0), key(1), key(2)], &dag.units).unwrap();
        // Hosted [A,B] has three distinct owners. Strict [A,B] and hosted [B,A]
        // each have two. Adding both basis entries gives 5 + 4 + 4 + max(5,4,4).
        assert_eq!((row.load, row.audit_stage, row.tail_weight), (18, 0, 0));
    }

    #[test]
    fn heavy_audits_need_distinct_workspaces_for_tail_weight() {
        let mut first = audit(0, 65);
        first["backend"] = json!("both");
        let mut second = audit(1, 65);
        second["owners"] = json!((0..65).map(|i| format!("Reg.Owner{i}")).collect::<Vec<_>>());
        for (module, backend, tail) in [
            ("Reg.Example1", "both", 392),
            ("D5.Example1", "both", 0),
            ("D5.Example1", "reference", 392),
        ] {
            second["module"] = json!(module);
            second["backend"] = json!(backend);
            let dag = plan(vec![first.clone(), second.clone()]);
            let row = profile(&[key(0), key(1)], &dag.units).unwrap();
            // Two separate heavy workspaces contribute 195 each plus two keys.
            assert_eq!(
                (row.load, row.audit_stage, row.tail_weight),
                (390, 2, tail),
                "{module} {backend}"
            );
        }
    }

    #[test]
    fn empty_groups_are_legal_but_a_comparison_requires_owners() {
        let empty = json!({"kind":"audit","module":"D5.Link","backend":"product"});
        let mut missing = empty.clone();
        missing["comparisons"] = json!(["hosted"]);
        let dag = plan(vec![empty, audit(1, 0), missing]);
        for keys in [vec![], vec![key(0)], vec![key(1)]] {
            let row = profile(&keys, &dag.units).unwrap();
            assert_eq!((row.load, row.audit_stage, row.tail_weight), (0, 0, 0));
        }
        let waves = vec![vec![], vec![], vec![vec![key(0)], vec![key(2)]]];
        let err = allocate(dag, 1200.0, waves, |_| {
            panic!("invalid plan reached the scheduler")
        })
        .err()
        .unwrap();
        assert_eq!(err.to_string(), "missing owners for audit comparison");
        let workers = allocate(plan(vec![]), 0.5, vec![vec![], vec![], vec![]], |_| {
            panic!("empty waves reached the scheduler")
        })
        .unwrap();
        assert!(workers.is_empty());
    }
}
