//! Select Report members from compiler plans without inspecting skipped receipts.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Name, Report input membership, target key, optional fact digest.
type Member = (String, bool, Option<String>, Option<String>);

enum Selection {
    Skip,
    Unit(Vec<usize>, Option<Vec<usize>>),
}

#[cfg(verus_keep_ghost)]
verus! {
    // Both projections preserve plan order and multiplicity.
    spec fn positions(plan: Seq<Member>, with_fact: bool, end: nat) -> Seq<usize>
        decreases end,
    {
        if end == 0 {
            Seq::empty()
        } else {
            let i = end - 1;
            let before = positions(plan, with_fact, i as nat);
            if plan[i].1 && (!with_fact || plan[i].3.is_some()) {
                before.push(i as usize)
            } else {
                before
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    ensures ({
        let reports = positions(plan@, false, plan@.len());
        let inputs = positions(plan@, true, plan@.len());
        match result {
            Selection::Skip => reports.len() == 0 && inputs.len() == 0,
            Selection::Unit(members, subset) => reports.len() > 0 && members@ == reports
                && match subset {
                    None => inputs.len() == 0,
                    Some(indices) => inputs.len() > 0 && indices@ == inputs,
                },
        }
    }),
))]
fn select(plan: &[Member]) -> Selection {
    let mut members = Vec::with_capacity(plan.len());
    let mut subset = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= plan.len(), subset.len() <= members.len(),
            members@ == positions(plan@, false, i as nat),
            subset@ == positions(plan@, true, i as nat),
        decreases plan.len() - i,
    ))]
    while i < plan.len() {
        if plan[i].1 {
            members.push(i);
            if plan[i].3.is_some() {
                subset.push(i);
            }
        }
        i += 1;
    }
    if members.is_empty() {
        Selection::Skip
    } else if subset.is_empty() {
        Selection::Unit(members, None)
    } else {
        Selection::Unit(members, Some(subset))
    }
}

// An explicit null cache ID must reach the receipt checker unchanged.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == match (sha, bytes) {
        (Some(digest), Some(size)) =>
            Some((match cache { Some(id) => id, None => compiler }, digest, size)),
        _ => None,
    },
))]
fn origin<T>(compiler: T, cache: Option<T>, sha: Option<T>, bytes: Option<T>) -> Option<(T, T, T)> {
    let id = match cache {
        Some(id) => id,
        None => compiler,
    };
    Some((id, sha?, bytes?))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) type Row = (String, Vec<Member>, serde_json::Value);

#[cfg(not(verus_keep_ghost))]
pub(crate) fn project(
    bound: bool,
    mathlib: &str,
    mut rows: Vec<Row>,
) -> Result<Vec<serde_json::Value>, Box<dyn std::error::Error>> {
    use crate::inputs;
    use serde_json::{json, Value};
    use std::collections::BTreeSet;

    let mut seen = BTreeSet::new();
    let mut output = Vec::with_capacity(rows.len());
    for (key, plan, receipt) in &mut rows {
        if !seen.insert(key.as_str()) {
            return Err("duplicate compiler unit".into());
        }
        let Selection::Unit(members, subset) = select(plan) else {
            continue;
        };
        // Move the selected strings directly into the row or standalone reply.
        let selected = subset.map_or(Value::Null, |indices| {
            Value::Object(
                indices
                    .into_iter()
                    .map(|i| {
                        let (name, _, _, fact) = &mut plan[i];
                        (name.clone(), fact.take().map_or(Value::Null, Value::String))
                    })
                    .collect(),
            )
        });
        let members = Value::Array(
            members
                .into_iter()
                .map(|i| {
                    let (name, _, target, _) = &mut plan[i];
                    let name = Value::String(std::mem::take(name));
                    if bound {
                        Value::Array(vec![name, target.take().map_or(Value::Null, Value::String)])
                    } else {
                        name
                    }
                })
                .collect(),
        );
        let compiler = Value::String(key.clone());
        if bound {
            let receipt = origin(
                &compiler,
                receipt.get("cache_id"),
                receipt.get("sha256"),
                receipt.get("bytes"),
            )
            .ok_or("missing compiler receipt fields")?;
            let row = inputs::unit_row(Value::Array(vec![
                compiler.clone(),
                json!(receipt),
                Value::String(mathlib.to_owned()),
                members,
                selected,
            ]))?;
            output.push(Value::Array(vec![compiler, row]));
        } else {
            // The standalone reader retains the original, potentially wider integer.
            if !receipt.is_null() {
                return Err("unexpected standalone compiler receipt".into());
            }
            output.push(Value::Array(vec![compiler, members, selected]));
        }
    }
    Ok(output)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run() -> Result<(), Box<dyn std::error::Error>> {
    use std::io::{self, Read, Write};
    let mut input = Vec::new();
    io::stdin().lock().read_to_end(&mut input)?;
    let (bound, mathlib, rows): (bool, String, Vec<Row>) = serde_json::from_slice(&input)?;
    drop(input);
    let output = project(bound, &mathlib, rows)?;
    let mut stdout = io::BufWriter::new(io::stdout().lock());
    serde_json::to_writer(&mut stdout, &output)?;
    Ok(stdout.flush()?)
}
