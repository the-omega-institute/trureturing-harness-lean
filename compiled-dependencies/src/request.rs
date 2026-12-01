use serde::Serialize;
use serde_json::Value;
use std::collections::BTreeSet;

#[derive(Serialize)]
pub struct Domain {
    pub modules: Vec<String>,
    pub complete: bool,
}

pub struct Request {
    pub revision: String,
    pub domain: Domain,
    pub targets: Vec<String>,
}

fn has_fields(value: &Value, fields: &[&str]) -> bool {
    value.as_object().is_some_and(|object| {
        object.len() == fields.len() && fields.iter().all(|key| object.contains_key(*key))
    })
}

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

impl Request {
    pub fn parse(value: Value) -> Result<Self, String> {
        if !has_fields(&value, &["revision", "domain", "targets"]) {
            return Err("REQUEST_FIELDS: revision, domain and targets are required".into());
        }
        let revision = value["revision"]
            .as_str()
            .filter(|s| {
                s.len() == 40
                    && s.bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            })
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
