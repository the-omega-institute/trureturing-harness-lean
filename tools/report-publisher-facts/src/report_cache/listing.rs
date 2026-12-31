//! Read-only Report address listing for one family across coordinator waves.
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(since => ensures
    since == (if started >= deadline { None } else { saved }),
))]
fn cursor<T>(started: u64, deadline: u128, saved: Option<T>) -> Option<T> {
    if started as u128 >= deadline {
        None
    } else {
        saved
    }
}

// Measure a complete walk through its last page, then start the reuse interval.
#[cfg_attr(verus_keep_ghost, verus_spec(deadline => ensures
    match deadline {
        None => finished < started,
        Some(at) => finished >= started && at == finished as int + (
            if (finished as int - started as int) < 300000000000 { 300000000000int }
            else if (finished as int - started as int) > 900000000000 { 900000000000int }
            else { finished as int - started as int }
        ),
    },
))]
fn refresh_at(started: u64, finished: u64) -> Option<u128> {
    if finished < started {
        return None;
    }
    let elapsed = finished - started;
    let delay = if elapsed < 300_000_000_000 {
        300_000_000_000
    } else if elapsed > 900_000_000_000 {
        900_000_000_000
    } else {
        elapsed
    };
    Some(finished as u128 + delay as u128)
}

// During a walk the first address wins. On commit a fresh address supersedes a saved one.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
    ensures entries@ == (if commit || !old(entries)@.dom().contains(id) {
        old(entries)@.insert(id, key)
    } else { old(entries)@ }),
))]
fn record<K: Ord, V>(entries: &mut BTreeMap<K, V>, id: K, key: V, commit: bool) {
    if commit || !entries.contains_key(&id) {
        entries.insert(id, key);
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::decode_page;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::Listing;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{cursor, record, refresh_at, BTreeMap};
    use crate::report_inventory::addresses;
    use serde_json::Value;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Default)]
    pub(crate) struct Listing {
        deadline: u128,
        newest: Value,
        present: BTreeMap<String, String>,
    }

    // Decode the size from its wire token. A JSON integer can exceed u64.
    // Quoted digits never count, even if the key embeds the same text.
    fn size(raw: &str) -> Value {
        match raw {
            "true" => Value::String("1".into()),
            "false" => Value::String("0".into()),
            s if s.as_bytes().first().is_some_and(u8::is_ascii_digit)
                && s.bytes().all(|c| c.is_ascii_digit()) =>
            {
                Value::String(s.into())
            }
            s => match s.parse::<f64>() {
                Ok(0.0) => Value::String("0".into()),
                Ok(n) if n.is_finite() && n.fract() == 0.0 => Value::String(format!("{n:.0}")),
                _ => Value::Null,
            },
        }
    }

    pub(crate) fn decode_page(bytes: &[u8]) -> super::super::transport::Result<Value> {
        use serde_json::value::RawValue;
        let invalid =
            |_| super::super::transport::Failure::invalid("invalid Report inventory page");
        // Struct deserialization also accepts positional arrays. A malformed
        // page must not masquerade as an empty reconciliation and evict entries.
        let object: BTreeMap<String, &RawValue> = serde_json::from_slice(bytes).map_err(invalid)?;
        let body = object.get("actions_caches").ok_or_else(|| {
            super::super::transport::Failure::invalid("missing Report inventory rows")
        })?;
        let raw_rows: Vec<BTreeMap<String, &RawValue>> =
            serde_json::from_str(body.get()).map_err(invalid)?;
        let mut rows = Vec::with_capacity(raw_rows.len());
        for raw in raw_rows {
            let mut row = serde_json::Map::new();
            for field in ["key", "ref", "version", "created_at"] {
                if let Some(value) = raw.get(field) {
                    row.insert(
                        field.into(),
                        serde_json::from_str(value.get()).map_err(invalid)?,
                    );
                }
            }
            if let Some(value) = raw.get("size_in_bytes") {
                row.insert("size_in_bytes".into(), size(value.get()));
            }
            rows.push(Value::Object(row));
        }
        Ok(Value::Object(serde_json::Map::from_iter([(
            "actions_caches".into(),
            Value::Array(rows),
        )])))
    }

    // The host sends a null cursor for every falsey first timestamp.
    fn saved_cursor(value: &Value) -> Option<&Value> {
        let active = match value {
            Value::Null => false,
            Value::Bool(b) => *b,
            Value::Number(n) => n.as_f64() != Some(0.0),
            Value::String(s) => !s.is_empty(),
            Value::Array(a) => !a.is_empty(),
            Value::Object(o) => !o.is_empty(),
        };
        active.then_some(value)
    }

    impl Listing {
        pub(crate) fn refresh(
            &mut self,
            units: bool,
            mut page: impl FnMut(u64) -> Result<Value>,
            mut now: impl FnMut() -> Result<u64>,
        ) -> Result<&BTreeMap<String, String>> {
            let started = now()?;
            let since = cursor(started, self.deadline, saved_cursor(&self.newest));
            let mut newest = Value::Null;
            let mut updates = BTreeMap::new();
            let mut number = 1u64;
            loop {
                let mut response = page(number)?;
                let rows = response
                    .get_mut("actions_caches")
                    .and_then(Value::as_array_mut)
                    .ok_or("Invalid Report cache listing")?;
                if number == 1 {
                    newest = match rows.first() {
                        Some(row) => row.get("created_at").ok_or("Missing created_at")?.clone(),
                        None => Value::String(String::new()),
                    };
                }
                // Keep the original cursor for every page, including the last one.
                let request = Value::Array(vec![
                    units.into(),
                    since.cloned().unwrap_or_default(),
                    Value::Array(std::mem::take(rows)),
                ]);
                let decision = addresses(request).ok_or("Invalid Report address page")?;
                if let Some(action @ ("missing" | "invalid")) = decision[0].as_str() {
                    return Err(format!("{action} Report address field: {}", decision[1]).into());
                }
                let (action, entries): (String, Vec<(String, String)>) =
                    serde_json::from_value(decision)?;
                for (id, key) in entries {
                    record(&mut updates, id, key, false);
                }
                match action.as_str() {
                    "next" => {
                        number = number.checked_add(1).ok_or("Report page overflow")?;
                        continue;
                    }
                    "replace" => {
                        let finished = now()?;
                        self.deadline =
                            refresh_at(started, finished).ok_or("Report clock moved backwards")?;
                        self.present = updates;
                    }
                    "merge" => {
                        for (id, key) in updates {
                            record(&mut self.present, id, key, true);
                        }
                    }
                    _ => return Err("Invalid Report address decision".into()),
                }
                self.newest = newest;
                return Ok(&self.present);
            }
        }
    }
}
