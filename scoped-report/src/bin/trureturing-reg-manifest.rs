//! Validate immutable snapshot data before admission or Lake cache materialization.
#[path = "../policy.rs"]
mod policy;

use serde::{Deserialize, Deserializer, Serialize};
use std::collections::BTreeMap;
use std::error::Error;
use std::io;
use std::process::ExitCode;

const INTERFACE: &str = "leanInspectorInterface";
const HOST: &str = "trureturing";
const PRODUCER: &str = "https://github.com/the-omega-institute/trureturing-harness-lean";
const LEGACY: &str = "../tools/lean-inspector-interface";
const GIT_ERROR: &str =
    "REG-MANIFEST-GIT-AGREEMENT: git package multisets differ from lake-manifest.json";
const PATH_ERROR: &str = "REG-MANIFEST-PATH-AGREEMENT: path requires differ from package ownership";
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(Deserialize)]
struct Snapshot {
    root_manifest: String,
    reg_manifest: String,
    reg_lakefile: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Manifest {
    packages_dir: Option<String>,
    packages: Vec<Package>,
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(
    tag = "type",
    rename_all = "lowercase",
    rename_all_fields = "camelCase"
)]
enum Source {
    Path {
        dir: String,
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

fn nullable<'de, D: Deserializer<'de>>(d: D) -> std::result::Result<Option<String>, D::Error> {
    Option::deserialize(d)
}

#[derive(Clone, Deserialize, Serialize)]
#[serde(rename_all = "camelCase")]
struct Package {
    name: String,
    #[serde(default)]
    scope: String,
    config_file: String,
    #[serde(deserialize_with = "nullable")]
    manifest_file: Option<String>,
    inherited: bool,
    #[serde(flatten)]
    source: Source,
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
                direct(name, Source::Path { dir }, "lakefile.toml")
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
        Source::Path { dir } => !dir.is_empty(),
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

fn indexed(packages: Vec<Package>) -> Result<BTreeMap<String, Package>> {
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

fn validate(snapshot: Snapshot) -> Result<()> {
    let declaration = toml::from_str(&snapshot.reg_lakefile)?;
    let mut expected = direct_packages(declaration)?;
    let root: Manifest = serde_json::from_str(&snapshot.root_manifest)?;
    let reg: Manifest = serde_json::from_str(&snapshot.reg_manifest)?;
    if reg.packages_dir.as_deref() != Some("../.lake/packages") {
        return Err("REG-MANIFEST-PACKAGES-DIR: expected ../.lake/packages".into());
    }
    let observed = indexed(reg.packages)?;
    for (name, mut package) in indexed(root.packages)? {
        match &mut package.source {
            Source::Path { dir } => {
                // Lake may omit unused inherited path packages and override them with direct ones.
                if expected.contains_key(&name) || !observed.contains_key(&name) {
                    continue;
                }
                *dir = format!("../{dir}");
                package.manifest_file = Some("lake-manifest.json".into());
            }
            Source::Git { .. } if expected.contains_key(&name) => return Err(GIT_ERROR.into()),
            Source::Git { .. } => {}
        }
        package.inherited = true;
        expected.insert(name, package);
    }
    // The same ordered row comparison is compiled into the CLI and verified by Verus.
    let encode = |rows: &BTreeMap<String, Package>| {
        rows.values()
            .map(serde_json::to_vec)
            .collect::<serde_json::Result<Vec<_>>>()
    };
    let want = encode(&expected)?;
    let got = encode(&observed)?;
    if policy::complete_scope(&want, &got) {
        return Ok(());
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

fn main() -> ExitCode {
    if std::env::args_os().len() != 1 {
        eprintln!("usage: trureturing-reg-manifest < snapshot.json");
        return ExitCode::from(2);
    }
    match serde_json::from_reader(io::stdin().lock())
        .map_err(Into::into)
        .and_then(validate)
    {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}
