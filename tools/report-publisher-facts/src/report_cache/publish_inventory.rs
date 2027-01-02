//! The ordinary Report worker consumes its assigned compiler snapshot. It
//! never opens a fresh coordinator scan or publishes a compiler checkpoint.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Route {
    Partials,
    Physical,
    WithUnits,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route is Partials) == !coherent,
    (route is Physical) == (coherent && !snapshot),
    (route is WithUnits) == (coherent && snapshot),
))]
fn route(coherent: bool, snapshot: bool) -> Route {
    if !coherent {
        Route::Partials
    } else if snapshot {
        Route::WithUnits
    } else {
        Route::Physical
    }
}

// A compact per-member address indexes the original full row. Retaining
// that row once also preserves every member and origin for the installer.
#[cfg_attr(verus_keep_ghost, verus_spec(index =>
    requires old(rows).len() < usize::MAX,
    ensures index == old(rows).len(), rows@ == old(rows)@.push(row),
        index < rows.len() && rows@[index as int] == row,
        forall|i: int| 0 <= i < index ==> #[trigger] rows@[i] == old(rows)@[i],
))]
fn retain<T>(rows: &mut Vec<T>, row: T) -> usize {
    let index = rows.len();
    rows.push(row);
    index
}

// The installer checks all six fields against the retained archive row.
#[cfg(not(verus_keep_ghost))]
pub(super) const ADDRESS_FIELDS: [&str; 6] = [
    "version",
    "asset",
    "sha256",
    "bytes",
    "cache_id",
    "artifact_kind",
];

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{prepare, Inventory};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Reader,
        evidence::History,
        inventory::Assigned,
        physical::Physical,
        reuse::Result,
        warm::{select, truthy},
    };
    use super::{retain, route, Route};
    use crate::coordinator_inputs::Selection;
    use serde_json::{json, Map, Value};
    use std::time::Instant;

    type Pairs = Vec<(String, Value)>;

    pub(in crate::report_cache) struct Inventory {
        pub available: Value,
        pub rows: Vec<Value>,
        pub physical: Pairs,
        pub receipts: Pairs,
    }

    pub(in crate::report_cache) struct Prepared {
        assigned: Option<Assigned>,
        origins: Map<String, Value>,
        deadline: Instant,
    }

    // As in the original reader, a malformed handshake fails before the
    // first parent check. Unknown cached origins stay opaque until selected.
    pub(in crate::report_cache) fn prepare(
        execution: &Value,
        deadline: Instant,
    ) -> Result<Prepared> {
        let snapshot = &execution["unit_inventory"];
        let assigned = if truthy(snapshot) {
            if !snapshot["entries"].is_object() {
                return Err("missing compiler inventory entries".into());
            }
            Some(Assigned::new(snapshot, deadline)?)
        } else {
            None
        };
        let origins = execution["compiler_origins"]
            .as_object()
            .ok_or("missing compiler origins")?
            .clone();
        Ok(Prepared {
            assigned,
            origins,
            deadline,
        })
    }

    fn address(rows: &mut Vec<Value>, full: &Value, receipt: bool) -> Value {
        // A verified unit may have a large physical cover. Do not copy
        // that cover into the independently readable cache row.
        let row = if let (true, Some(fields)) = (receipt, full.as_object()) {
            Value::Object(
                fields
                    .iter()
                    .filter(|(k, _)| k.as_str() != "physical")
                    .map(|(k, v)| (k.clone(), v.clone()))
                    .collect(),
            )
        } else {
            full.clone()
        };
        let mut small = Map::new();
        for field in super::ADDRESS_FIELDS {
            if let Some(value) = row.get(field) {
                small.insert(field.to_owned(), value.clone());
            }
        }
        small.insert("_index".to_owned(), json!(retain(rows, row)));
        Value::Object(small)
    }

    pub(super) fn inherited(
        plan: &Value,
        mut confirm: impl FnMut(&str, &Value) -> Result<bool>,
    ) -> Result<Value> {
        let inherited: Pairs = plan["inherited"]
            .as_object()
            .ok_or("missing inherited compiler shards")?
            .iter()
            .map(|(key, row)| (key.clone(), row.clone()))
            .collect();
        let empty = json!({});
        let dag = plan.get("compiler_dag").unwrap_or(&empty);
        if !dag.is_object() || inherited.iter().any(|(name, _)| name.is_empty()) {
            return Err("invalid inherited compiler input".into());
        }
        select(&plan["shards"], &inherited, dag, false, &mut confirm)
    }

    impl Prepared {
        pub(in crate::report_cache) fn snapshot(&self) -> bool {
            self.assigned.is_some()
        }

        pub(in crate::report_cache) fn inventory(
            self,
            compiler: &Value,
            reader: &mut Reader,
        ) -> Result<Inventory> {
            // The inherited session has a separate historical catalog. Its
            // repeated checks may reuse it, while current parts always refresh.
            let source = compiler["source"]
                .as_str()
                .ok_or("missing compiler source")?;
            let mut catalogs = None;
            let reply = inherited(compiler, |group, row| {
                if catalogs.is_none() {
                    Reader::for_catalogs(&mut catalogs, self.deadline, source)?;
                }
                catalogs
                    .as_mut()
                    .ok_or("missing compiler catalog reader")?
                    .confirmed(true, group, row)
            })?;
            self.current(compiler, reader, reply)
        }

        pub(super) fn current(
            self,
            compiler: &Value,
            reader: &mut Reader,
            inherited: Value,
        ) -> Result<Inventory> {
            let mut rows = Vec::new();
            let mut selected = Selection::inherit(compiler, inherited, |row, receipt| {
                address(&mut rows, row, receipt)
            })?;
            let source = compiler["source"]
                .as_str()
                .ok_or("missing compiler source")?;
            let mut remote = Physical::assigned(reader, source, self.origins)?;
            let mut plan = compiler.clone();
            plan["source_only"] = json!(true);
            let receipts = match route(
                truthy(&plan["compiler_dag"]["coherent"]),
                self.assigned.is_some(),
            ) {
                Route::Partials => {
                    selected.historical(remote.noncoherent(&plan)?)?;
                    Vec::new()
                }
                Route::Physical => {
                    // Without a snapshot there is no alternative on a 5xx.
                    let parts = remote.scan(&plan)?;
                    selected.current(&mut plan, None, parts, |ready| remote.splits(ready))?
                }
                Route::WithUnits => {
                    let parts = remote.checkpoints(&plan)?;
                    let entries = self.assigned.ok_or("missing compiler assignment")?.poll()?;
                    selected.current(&mut plan, Some(&entries), parts, |ready| {
                        remote.splits(ready)
                    })?
                }
            };
            Ok(Inventory {
                available: Value::Object(selected.addresses.into_iter().collect()),
                physical: selected.groups,
                rows,
                receipts,
            })
        }
    }
}

#[cfg(any(test, verus_keep_ghost))]
mod tests;
