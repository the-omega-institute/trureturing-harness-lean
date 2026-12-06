//! Validate immutable snapshot data before admission or Lake cache materialization.
#![cfg(not(verus_keep_ghost))]

use crate::policy;
use serde::{Deserialize, Deserializer, Serialize};
use serde_json::Value;
use std::collections::BTreeMap;
use std::error::Error;
use std::path::Path;

pub const INTERFACE: &str = "leanInspectorInterface";
const HOST: &str = "trureturing";
const PRODUCER: &str = "https://github.com/the-omega-institute/trureturing-harness-lean";
const LEGACY: &str = "../tools/lean-inspector-interface";
const GIT_ERROR: &str =
    "REG-MANIFEST-GIT-AGREEMENT: git package multisets differ from lake-manifest.json";
const PATH_ERROR: &str = "REG-MANIFEST-PATH-AGREEMENT: path requires differ from package ownership";
pub type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Manifest {
    #[serde(alias = "schemaVersion")]
    pub version: Option<String>,
    pub packages_dir: Option<String>,
    pub packages: Vec<Package>,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(
    tag = "type",
    rename_all = "lowercase",
    rename_all_fields = "camelCase"
)]
pub enum Source {
    Path {
        dir: String,
        #[serde(default, deserialize_with = "path_copy")]
        copy: bool,
    },
    Git {
        url: String,
        rev: String,
        #[serde(deserialize_with = "nullable")]
        input_rev: Option<String>,
        #[serde(deserialize_with = "nullable")]
        sub_dir: Option<String>,
    },
}

fn path_copy<'de, D: Deserializer<'de>>(d: D) -> std::result::Result<bool, D::Error> {
    // Lake's getD defaults a null copy field to false, just like an omitted field.
    Ok(Option::<bool>::deserialize(d)?.unwrap_or_default())
}

fn nullable<'de, D: Deserializer<'de>>(d: D) -> std::result::Result<Option<String>, D::Error> {
    Option::deserialize(d)
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
pub struct Package {
    pub name: String,
    #[serde(default)]
    scope: String,
    config_file: String,
    #[serde(deserialize_with = "nullable")]
    manifest_file: Option<String>,
    pub inherited: bool,
    #[serde(flatten)]
    pub source: Source,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Declaration {
    name: String,
    packages_dir: String,
    require: Vec<Requirement>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Requirement {
    name: String,
    path: Option<String>,
    git: Option<String>,
    rev: Option<String>,
    sub_dir: Option<String>,
}

fn direct(name: &str, source: Source, config: &str) -> Package {
    Package {
        name: name.to_owned(),
        scope: String::new(),
        config_file: config.to_owned(),
        manifest_file: Some("lake-manifest.json".to_owned()),
        inherited: false,
        source,
    }
}

fn direct_packages(declaration: Declaration) -> Result<BTreeMap<String, Package>> {
    let mut required = BTreeMap::new();
    if declaration.name != "reg" || declaration.packages_dir != "../.lake/packages" {
        return Err("REG-MANIFEST-PACKAGES-DIR: expected reg in ../.lake/packages".into());
    }
    for req in declaration.require {
        let package = match (req.name.as_str(), req.path, req.git, req.rev, req.sub_dir) {
            (name, Some(dir), None, None, None)
                if (name == HOST && dir == "..") || (name == INTERFACE && dir == LEGACY) =>
            {
                direct(name, Source::Path { dir, copy: false }, "lakefile.toml")
            }
            (INTERFACE, None, Some(url), Some(rev), Some(subdir))
                if url == PRODUCER
                    && subdir == "reg-interface"
                    && policy::exact_oid(rev.as_bytes()) =>
            {
                direct(
                    INTERFACE,
                    Source::Git {
                        url,
                        input_rev: Some(rev.clone()),
                        rev,
                        sub_dir: Some(subdir),
                    },
                    "lakefile.lean",
                )
            }
            _ => return Err("REG-MANIFEST-DECLARATION: invalid direct requirement".into()),
        };
        if required.insert(package.name.clone(), package).is_some() {
            return Err("REG-MANIFEST-DECLARATION: duplicate requirement".into());
        }
    }
    if required.len() != 2 {
        return Err("REG-MANIFEST-DECLARATION: missing direct requirement".into());
    }
    Ok(required)
}

fn valid_fields(package: &Package) -> bool {
    let valid_source = match &package.source {
        Source::Path { dir, .. } => !dir.is_empty(),
        Source::Git {
            url,
            rev,
            input_rev,
            sub_dir,
        } => {
            !url.is_empty()
                && !rev.is_empty()
                && [input_rev, sub_dir]
                    .iter()
                    .all(|s| s.as_deref() != Some(""))
        }
    };
    valid_source
        && !package.name.is_empty()
        && !package.config_file.is_empty()
        && package.manifest_file.as_deref() != Some("")
}

pub fn indexed(packages: Vec<Package>) -> Result<BTreeMap<String, Package>> {
    let mut rows = BTreeMap::new();
    for package in packages {
        if !valid_fields(&package) {
            return Err("REG-MANIFEST-INVALID: invalid package fields".into());
        }
        let duplicate = match package.source {
            Source::Git { .. } => GIT_ERROR,
            Source::Path { .. } => PATH_ERROR,
        };
        if rows.insert(package.name.clone(), package).is_some() {
            return Err(duplicate.into());
        }
    }
    Ok(rows)
}

pub fn encode<'a>(rows: impl IntoIterator<Item = &'a Package>) -> Result<Vec<Vec<u8>>> {
    Ok(rows
        .into_iter()
        .map(serde_json::to_vec)
        .collect::<serde_json::Result<_>>()?)
}

pub fn registered_interface(
    root: &BTreeMap<String, Package>,
    reg: Manifest,
    lakefile: &str,
) -> Result<Package> {
    let mut expected = direct_packages(toml::from_str(lakefile)?)?;
    if reg.packages_dir.as_deref() != Some("../.lake/packages") {
        return Err("REG-MANIFEST-PACKAGES-DIR: expected ../.lake/packages".into());
    }
    let observed = indexed(reg.packages)?;
    for (name, package) in root {
        let mut package = package.clone();
        match &mut package.source {
            Source::Path { dir, copy } => {
                // Lake may omit unused inherited path packages and override them with direct ones.
                if expected.contains_key(name) || !observed.contains_key(name) {
                    continue;
                }
                // PackageEntry.inDirectory joins only in-place paths to the parent package.
                if !*copy && !Path::new(dir).is_absolute() {
                    *dir = format!("../{dir}");
                }
                package.manifest_file = Some("lake-manifest.json".into());
            }
            Source::Git { .. } if expected.contains_key(name) => return Err(GIT_ERROR.into()),
            Source::Git { .. } => {}
        }
        package.inherited = true;
        expected.insert(name.clone(), package);
    }
    if policy::complete_scope(&encode(expected.values())?, &encode(observed.values())?) {
        return Ok(expected.remove(INTERFACE).expect("required interface"));
    }

    // Keep the existing caller diagnostics for the first disagreed package.
    for (name, row) in expected.iter().chain(&observed) {
        let matching = match (expected.get(name), observed.get(name)) {
            (Some(a), Some(b)) => {
                if a.inherited && !b.inherited && matches!(b.source, Source::Git { .. }) {
                    return Err(
                        "REG-MANIFEST-INHERITED: root git packages must be inherited".into(),
                    );
                }
                serde_json::to_vec(a)? == serde_json::to_vec(b)?
            }
            _ => false,
        };
        if !matching {
            return Err(match row.source {
                Source::Path { .. } => PATH_ERROR,
                Source::Git { .. } => GIT_ERROR,
            }
            .into());
        }
    }
    Err("REG-MANIFEST-INVALID: empty package inventory".into())
}

// Check duplicate keys before decoding typed rows, including keys Lake ignores.
pub fn parse(bytes: &[u8]) -> Result<Manifest> {
    let Unique(value) = serde_json::from_slice(bytes)?;
    if !value.is_object() {
        return Err("expected a JSON object for the Lake manifest".into());
    }
    Ok(serde_json::from_value(value)?)
}

struct Unique(Value);

impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
        use serde::de::{Error, MapAccess, SeqAccess, Visitor};

        struct JsonVisitor;
        impl<'de> Visitor<'de> for JsonVisitor {
            type Value = Unique;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("JSON with unique object keys")
            }

            fn visit_map<A: MapAccess<'de>>(
                self,
                mut entries: A,
            ) -> std::result::Result<Unique, A::Error> {
                let mut object = serde_json::Map::new();
                while let Some((key, Unique(value))) = entries.next_entry::<String, Unique>()? {
                    if object.insert(key.clone(), value).is_some() {
                        return Err(A::Error::custom(format!("duplicate JSON field {key}")));
                    }
                }
                Ok(Unique(Value::Object(object)))
            }

            fn visit_seq<A: SeqAccess<'de>>(
                self,
                mut entries: A,
            ) -> std::result::Result<Unique, A::Error> {
                let mut array = Vec::new();
                while let Some(Unique(value)) = entries.next_element()? {
                    array.push(value);
                }
                Ok(Unique(Value::Array(array)))
            }

            fn visit_str<E: Error>(self, value: &str) -> std::result::Result<Unique, E> {
                Ok(Unique(Value::from(value)))
            }

            fn visit_bool<E: Error>(self, value: bool) -> std::result::Result<Unique, E> {
                Ok(Unique(Value::from(value)))
            }

            fn visit_i64<E: Error>(self, value: i64) -> std::result::Result<Unique, E> {
                Ok(Unique(Value::from(value)))
            }

            fn visit_u64<E: Error>(self, value: u64) -> std::result::Result<Unique, E> {
                Ok(Unique(Value::from(value)))
            }

            fn visit_f64<E: Error>(self, value: f64) -> std::result::Result<Unique, E> {
                Ok(Unique(Value::from(value)))
            }

            fn visit_unit<E: Error>(self) -> std::result::Result<Unique, E> {
                Ok(Unique(Value::Null))
            }
        }
        decoder.deserialize_any(JsonVisitor)
    }
}

/// Compare the selected Inspector distribution with the checkout's direct Git inputs.
/// The host owns Omega separately. The published Inspector workspaces inherit the remaining pins.
pub fn inspector_inputs(root: &Manifest, workspace: &Manifest) -> Result<()> {
    if workspace.packages_dir.as_deref() != Some("../../.lake/packages") {
        return Err("unexpected Inspector package directory".into());
    }
    let rows = |manifest: &Manifest, inspector: bool| -> Result<Vec<Vec<u8>>> {
        let mut rows = Vec::new();
        for p in &manifest.packages {
            if let Source::Git {
                url,
                rev,
                input_rev,
                sub_dir,
            } = &p.source
            {
                if !inspector && p.name == "omegamath" {
                    continue;
                }
                if inspector && !p.inherited {
                    return Err("Inspector Git dependency is not inherited".into());
                }
                rows.push(serde_json::to_vec(&(
                    &p.name,
                    url,
                    rev,
                    input_rev,
                    sub_dir,
                    &p.config_file,
                    &p.manifest_file,
                ))?);
            }
        }
        rows.sort();
        Ok(rows)
    };
    if !policy::complete_scope(&rows(root, false)?, &rows(workspace, true)?) {
        return Err(GIT_ERROR.into());
    }
    Ok(())
}
