#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;

verus! {
fn valid_revision(bytes: &[u8]) -> (valid: bool)
    ensures valid == (bytes.len() == 40 && forall|i: int| 0 <= i < bytes.len() ==>
        (48 <= #[trigger] bytes@[i] <= 57 || 97 <= bytes@[i] <= 102)),
{
    if bytes.len() != 40 {
        return false;
    }
    let mut i = 0;
    while i < bytes.len()
        invariant
            0 <= i <= bytes.len(),
            forall|j: int| 0 <= j < i ==>
                (48 <= #[trigger] bytes@[j] <= 57 || 97 <= bytes@[j] <= 102),
        decreases bytes.len() - i,
    {
        let b = bytes[i];
        if !((48 <= b && b <= 57) || (97 <= b && b <= 102)) {
            return false;
        }
        i += 1;
    }
    true
}
}

#[cfg(not(verus_keep_ghost))]
use serde::Serialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeSet;

#[cfg(not(verus_keep_ghost))]
#[derive(Serialize)]
pub struct Domain {
    pub modules: Vec<String>,
    pub complete: bool,
}

#[cfg(not(verus_keep_ghost))]
pub struct Request {
    pub revision: String,
    pub domain: Domain,
    pub targets: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
fn has_fields(value: &Value, fields: &[&str]) -> bool {
    value.as_object().is_some_and(|object| {
        object.len() == fields.len() && fields.iter().all(|key| object.contains_key(*key))
    })
}

#[cfg(not(verus_keep_ghost))]
fn names(value: &Value, label: &str) -> Result<Vec<String>, String> {
    let list: Vec<String> = serde_json::from_value(value.clone())
        .ok()
        .filter(|names: &Vec<String>| !names.is_empty())
        .ok_or_else(|| format!("{label}: expected a nonempty name list"))?;
    if list.iter().collect::<BTreeSet<_>>().len() != list.len() {
        return Err(format!("{label}: duplicate name"));
    }
    for name in &list {
        if !name.split('.').all(|part| {
            !part.is_empty()
                && part
                    .chars()
                    .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
        }) {
            return Err(format!("{label}: invalid name"));
        }
    }
    Ok(list)
}

#[cfg(not(verus_keep_ghost))]
impl Request {
    pub fn parse(value: Value) -> Result<Self, String> {
        if !has_fields(&value, &["revision", "domain", "targets"]) {
            return Err("REQUEST_FIELDS: revision, domain and targets are required".into());
        }
        let revision = value["revision"]
            .as_str()
            .filter(|s| valid_revision(s.as_bytes()))
            .ok_or("REVISION: expected a full commit SHA")?
            .to_owned();
        let domain = &value["domain"];
        if !has_fields(domain, &["modules", "complete"]) {
            return Err("DOMAIN: explicit modules and complete are required".into());
        }
        let complete = domain["complete"]
            .as_bool()
            .ok_or("DOMAIN_COMPLETE: expected boolean")?;
        Ok(Self {
            revision,
            domain: Domain {
                modules: names(&domain["modules"], "MODULES")?,
                complete,
            },
            targets: names(&value["targets"], "TARGETS")?,
        })
    }
}
