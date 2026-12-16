//! Build a batch without writing. The commit phase re-reads every old state under the lock.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (!registered || (changed && (strict || (repin && shared))))
))]
fn needs_measurement(
    registered: bool,
    changed: bool,
    strict: bool,
    repin: bool,
    shared: bool,
) -> bool {
    if !registered {
        true
    } else if !changed {
        false
    } else {
        strict || (repin && shared)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!refresh || (registered && same_statement && same_inventory))
))]
fn accepts_pin(
    refresh: bool,
    registered: bool,
    same_statement: bool,
    same_inventory: bool,
) -> bool {
    !refresh || (registered && same_statement && same_inventory)
}

#[cfg_attr(verus_keep_ghost, verus_spec(measure => ensures measure == (refresh || needed)))]
fn measure_selected(refresh: bool, needed: bool) -> bool {
    refresh || needed
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Add,
    Repin,
    Refresh,
}

#[cfg(test)]
#[test]
fn measurement_modes() {
    for mask in 0..32 {
        let [registered, changed, strict, repin, shared] =
            [1, 2, 4, 8, 16].map(|bit| mask & bit != 0);
        let expected = if repin {
            !registered || changed && (strict || shared)
        } else {
            !registered || changed && strict
        };
        assert_eq!(
            needs_measurement(registered, changed, strict, repin, shared),
            expected
        );
    }
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::{plans, prepare};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::Mode;
    use crate::state::measurement::{run, Official, Report};
    use crate::state::reader::{decode, encode, read, Declaration, Plan, Record};
    use crate::truth::Module;
    use std::collections::{BTreeMap, BTreeSet};
    use std::io::{Read, Write};
    use std::path::Path;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    struct Pending {
        module: String,
        previous: Option<String>,
        candidate: Record,
        mathlib_only: bool,
    }

    fn name(path: &str) -> String {
        path.trim_end_matches(".lean").replace('/', ".")
    }

    fn stage(row: Module, mode: Mode) -> Result<(Pending, Option<Report>)> {
        let previous = read(Path::new("."), &row.path)?;
        let repin = mode != Mode::Add;
        let refresh = mode == Mode::Refresh;
        if repin && previous.is_none() {
            return Err(format!(
                "selector {} is not a registered frozen-state member",
                row.path
            )
            .into());
        }
        let statement_id = row.closed_statement()?;
        let mut changed = false;
        let mut prior = BTreeMap::new();
        if let Some(bytes) = &previous {
            let old =
                decode(bytes).ok_or_else(|| format!("invalid frozen state for {}", row.path))?;
            changed = old.statement_id != statement_id;
            if refresh {
                let existing = old
                    .declarations
                    .iter()
                    .map(|d| (&d.declaration_name_key, &d.kind));
                let projected = row
                    .declarations
                    .iter()
                    .filter(|d| d.include_in_statement)
                    .map(|d| (&d.name_key, &d.kind));
                if !super::accepts_pin(
                    refresh,
                    previous.is_some(),
                    !changed,
                    existing.eq(projected),
                ) {
                    return Err(format!("selector {} pin or declaration inventory does not match the current report", row.path).into());
                }
            }
            for d in old.declarations {
                prior.insert((d.declaration_name_key.clone(), d.kind.clone()), d);
            }
        }
        let strict = prior.values().any(|d| d.strict_omega.is_some());
        let mut shared = false;
        let mut declarations = Vec::new();
        for item in &row.declarations {
            if !crate::state::address(&item.type_sha256) {
                return Err("invalid official statement address".into());
            }
            if !item.include_in_statement {
                continue;
            }
            let key = (item.name_key.clone(), item.kind.clone());
            if let Some(old) = prior.remove(&key) {
                if !changed {
                    if old
                        .strict_omega
                        .as_ref()
                        .is_some_and(|m| m.official_statement_type_address != item.type_sha256)
                    {
                        return Err(format!(
                        "strict_omega official statement address does not match current report: {}",
                        item.name_key
                    )
                        .into());
                    }
                    declarations.push(old);
                    continue;
                }
                shared |= old.libraries.is_some() || old.axioms.is_some();
            }
            declarations.push(Declaration {
                declaration_name_key: key.0,
                kind: key.1,
                libraries: None,
                axioms: None,
                strict_omega: None,
            });
        }
        let needs = super::needs_measurement(previous.is_some(), changed, strict, repin, shared);
        let report = super::measure_selected(refresh, needs).then(|| Report {
            module: name(&row.path),
            imports: row.imports,
            declarations: row
                .declarations
                .into_iter()
                .map(|d| Official {
                    name_key: d.name_key,
                    kind: d.kind,
                    include_in_statement: d.include_in_statement,
                    statement_type_address: d.type_sha256,
                    axioms: d.axioms,
                })
                .collect(),
        });
        let pending = Pending {
            module: row.path,
            previous: previous.map(String::from_utf8).transpose()?,
            candidate: Record {
                statement_id,
                declarations,
            },
            mathlib_only: false,
        };
        Ok((pending, report))
    }

    pub fn prepare(input: impl Read, output: impl Write, repin: bool) -> Result<()> {
        let rows: Vec<Module> = serde_json::from_reader(input)?;
        let mode = if repin { Mode::Repin } else { Mode::Add };
        write(output, &batch(rows, mode)?, repin)
    }

    pub fn plans(rows: Vec<Module>, mode: Mode) -> Result<Vec<u8>> {
        let repin = mode != Mode::Add;
        let mut all = Vec::new();
        let mut input = rows.into_iter();
        while input.len() != 0 {
            all.extend(batch(input.by_ref().take(16).collect(), mode)?);
        }
        if all.is_empty() || !repin && all.len() != 1 {
            return Err("invalid frozen plan size".into());
        }
        let mut output = Vec::new();
        write(&mut output, &all, repin)?;
        Ok(output)
    }

    fn write(output: impl Write, plans: &[Plan], repin: bool) -> Result<()> {
        if repin {
            serde_json::to_writer(output, plans)?;
        } else {
            serde_json::to_writer(output, &plans[0])?;
        }
        Ok(())
    }

    fn batch(rows: Vec<Module>, mode: Mode) -> Result<Vec<Plan>> {
        let repin = mode != Mode::Add;
        if rows.is_empty() || rows.len() > 16 || !repin && rows.len() != 1 {
            return Err("invalid frozen plan batch size".into());
        }
        let mut modules = BTreeSet::new();
        let mut pending = Vec::new();
        let mut reports = Vec::new();
        for row in rows {
            if !modules.insert(row.path.clone()) {
                return Err("duplicate or conflicting module selector".into());
            }
            let (entry, report) = stage(row, mode)?;
            pending.push(entry);
            reports.extend(report);
        }
        let mut checked = BTreeMap::new();
        if !reports.is_empty() {
            let pinned = std::env::var_os("STRATALINT_FROZEN_REFRESH_MEASURER");
            let fallback = if repin {
                std::env::var_os("TRURETURING_AGENT_SCRIPTS_ROOT")
                    .filter(|s| !s.is_empty())
                    .unwrap_or_else(|| "build/agent-scripts".into())
            } else {
                ".".into()
            };
            let tool = pinned.as_ref().unwrap_or(&fallback);
            for item in run(reports, Path::new(tool), pinned.is_some())? {
                checked.insert(item.module, (item.mathlib_only, item.declarations));
            }
        }
        let mut plans = Vec::new();
        for mut item in pending {
            if let Some((mathlib, measured)) = checked.remove(&name(&item.module)) {
                item.mathlib_only = mathlib;
                item.candidate.declarations = measured;
            }
            item.candidate.declarations.sort_by(|l, r| {
                l.declaration_name_key
                    .encode_utf16()
                    .cmp(r.declaration_name_key.encode_utf16())
                    .then_with(|| l.kind.cmp(&r.kind))
            });
            let bytes = encode(&item.candidate)?;
            if decode(&bytes).is_none() {
                return Err(format!("invalid prepared declarations for {}", item.module).into());
            }
            plans.push(Plan {
                module: item.module,
                previous: item.previous,
                mathlib_only: item.mathlib_only,
                candidate: String::from_utf8(bytes)?,
            });
        }
        if !checked.is_empty() {
            return Err("unexpected measurement result".into());
        }
        plans.sort_by(|a, b| a.module.cmp(&b.module));
        Ok(plans)
    }
}
