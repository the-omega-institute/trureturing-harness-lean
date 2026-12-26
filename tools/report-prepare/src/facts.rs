//! Select the direct producer's cached inputs after the first checked capture.
//! This is the protected-facts reader from #248 adapted to the frozen graph.
#![cfg(not(verus_keep_ghost))]

use crate::receipt::{Result, Snapshot};
use crate::{aggregate, inventory, lake, policy, report, scope, writer};
use flate2::read::MultiGzDecoder;
use rustix::fs::{open, Mode, OFlags};
use serde::{Deserialize, Serialize};
use serde_json::value::{to_raw_value, RawValue};
use serde_json::{json, Map, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsStr;
use std::fs::File;
use std::io::{self, Read, Write};
use std::os::fd::AsFd;
use std::path::Path;

// Preserve opaque header values. In particular, template integers can exceed
// u64 and a round trip through Value would change the originating row.
#[derive(Serialize)]
struct Module {
    row: BTreeMap<String, Box<RawValue>>,
    origin: Value,
}

#[derive(Serialize)]
pub(super) struct Plan {
    selected: bool,
    roots: BTreeSet<String>,
    hits: BTreeSet<String>,
    missing: BTreeSet<String>,
    modules: BTreeMap<String, Module>,
}

fn regular(path: &Path) -> io::Result<File> {
    let flags = OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC;
    let file = File::from(open(path, flags, Mode::empty())?);
    if !file.metadata()?.is_file() {
        return Err(io::Error::other("expected regular report fact input"));
    }
    Ok(file)
}

fn keys(observed: &mut Snapshot) -> Result<BTreeMap<String, String>> {
    let Some(path) = std::env::var_os("STRATALINT_REPORT_FACT_SELECTION").filter(|v| !v.is_empty())
    else {
        return Ok(BTreeMap::new());
    };
    let path = Path::new(&path);
    observed.track(path)?;
    let mut data = Vec::new();
    regular(path)?.read_to_end(&mut data)?;
    let value = lake::parse(&data)?;
    if value["schema"] != "lean-report-fact-selection-v1" || !value["keys"].is_object() {
        return Err("invalid restored report fact selection".into());
    }
    // 'rows' is a separate authority for the final protected row verifier.
    let error = "invalid restored report fact address";
    value["keys"]
        .as_object()
        .ok_or(error)?
        .iter()
        .map(|(name, raw)| {
            let key = raw.as_str().ok_or(error)?;
            if !scope::module_name(name) || !policy::report_digest(key.as_bytes()) {
                return Err(error.into());
            }
            Ok((name.clone(), key.to_owned()))
        })
        .collect()
}

// Read raw object fields as in the deposit reader. Decoding a complete
// compressed row through Value first can reject a valid 310-digit integer.
struct Object<'a>(BTreeMap<String, &'a RawValue>);

impl<'de> Deserialize<'de> for Object<'de> {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct Fields;
        impl<'de> serde::de::Visitor<'de> for Fields {
            type Value = Object<'de>;

            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                f.write_str("a report fact object")
            }

            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut input: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let mut fields = BTreeMap::new();
                while let Some((key, value)) = input.next_entry()? {
                    if fields.insert(key, value).is_some() {
                        return Err(serde::de::Error::custom("duplicate JSON field"));
                    }
                }
                Ok(Object(fields))
            }
        }
        d.deserialize_map(Fields)
    }
}

// The gzip reader requires unique decoded keys even in unused facts.
// Keep the raw JSON for transport and avoid recursively allocating a Value
// for each declaration or converting opaque template numbers to floats.
fn unique(data: &[u8]) -> Result<Object<'_>> {
    let object: Object = serde_json::from_slice(data)?;
    let mut pending: Vec<_> = object.0.values().copied().collect();
    while let Some(value) = pending.pop() {
        let token = value.get();
        match token.as_bytes()[0] {
            b'{' => pending.extend(serde_json::from_str::<Object>(token)?.0.into_values()),
            b'[' => pending.extend(serde_json::from_str::<Vec<&RawValue>>(token)?),
            b'"' => {
                serde_json::from_str::<String>(token)?;
            }
            b'-' | b'0'..=b'9' => {
                // The Inspector's decimal integer limit excludes the sign.
                let digits = token.strip_prefix('-').unwrap_or(token);
                if digits.len() > 4300 && digits.bytes().all(|b| b.is_ascii_digit()) {
                    return Err("invalid fact integer".into());
                }
            }
            _ => (),
        }
    }
    Ok(object)
}

struct Fact {
    digest: String,
    compact: Box<RawValue>,
}

// Account for every origin before filtering by membership. A hit terminates
// this branch even when none of its rows belong to the current report.
fn merge_hit(
    name: &str,
    key: &str,
    facts: &mut BTreeMap<String, Fact>,
    observed: &mut Snapshot,
) -> Result<bool> {
    let path = Path::new(".lake/build/lean-inspector/report-facts").join(format!("{name}.json.gz"));
    observed.track_optional(&path)?;
    let file = match regular(&path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
        Err(e) => return Err(e.into()),
    };
    let mut data = Vec::new();
    MultiGzDecoder::new(file).read_to_end(&mut data)?;
    // Require unique keys throughout, including rows outside the final scope.
    let decoded = unique(&data)?.0;
    let read = |k: &str| {
        decoded
            .get(k)
            .map(|v| serde_json::from_str::<String>(v.get()).unwrap_or_default())
    };
    let schema = read("schema");
    let input = read("input");
    let module = read("module");
    match policy::fact_address(
        schema.as_deref().map(|s| s == "lean-report-root-facts-v1"),
        input.as_deref().map(str::as_bytes),
        key.as_bytes(),
        module.as_deref().map(str::as_bytes),
        name.as_bytes(),
    ) {
        policy::Address::Incomplete => return Err("missing report fact address".into()),
        policy::Address::Miss => return Ok(false),
        policy::Address::Hit => (),
    }
    let raw_facts = decoded.get("facts").ok_or("missing report facts")?;
    let rows = serde_json::from_str::<Object>(raw_facts.get())?.0;
    if !rows.contains_key(name) {
        return Err(format!("missing report root facts: {name}").into());
    }
    for (module, raw) in rows {
        let item = serde_json::from_str::<Object>(raw.get())?.0;
        let origin = item.get("origin").ok_or("missing report origin digest")?;
        let origin = lake::parse(origin.get().as_bytes())?;
        let digest = origin["report_sha256"]
            .as_str()
            .ok_or("missing report origin digest")?;
        if let Some(prior) = facts.get(&module) {
            if !policy::same_fact_bytes(prior.digest.as_bytes(), digest.as_bytes()) {
                return Err(format!("cached report inputs disagree on {module}").into());
            }
        } else {
            facts.insert(
                module,
                Fact {
                    digest: digest.into(),
                    compact: raw.to_owned(),
                },
            );
        }
    }
    Ok(true)
}

const FIELDS: [&str; 7] = [
    "name",
    "name_key",
    "kind",
    "include_in_statement",
    "axioms",
    "statement_id",
    "type_sha256",
];

#[derive(Deserialize)]
struct Compact {
    header: BTreeMap<String, Box<RawValue>>,
    axioms: Vec<Value>,
    declarations: Vec<Vec<Value>>,
    origin: Value,
}

fn expand(name: &str, fact: Fact) -> Result<Module> {
    let Compact {
        mut header,
        axioms,
        declarations,
        origin,
    } = serde_json::from_str(fact.compact.get())?;
    aggregate::origin(&origin, name)?;
    let module = header.get("module").ok_or("missing fact header module")?;
    if serde_json::from_str::<String>(module.get())? != name {
        return Err("mismatched fact header".into());
    }
    let mut expanded = Vec::with_capacity(declarations.len());
    for mut values in declarations {
        if values.len() != FIELDS.len() {
            return Err("invalid compact declaration".into());
        }
        let index = values[4]
            .as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .ok_or("invalid axiom index")?;
        values[4] = axioms
            .get(index)
            .filter(|v| v.is_array())
            .ok_or("invalid axiom index")?
            .clone();
        expanded.push(
            FIELDS
                .into_iter()
                .map(str::to_owned)
                .zip(values)
                .collect::<Map<String, Value>>(),
        );
    }
    header.insert("declarations".into(), to_raw_value(&expanded)?);
    Ok(Module {
        row: header,
        origin,
    })
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Utility {
    module_path: String,
    input_modules: Vec<String>,
}

fn seeds(
    path: &Path,
    owners: &BTreeMap<&str, &str>,
    roots: &mut BTreeSet<String>,
) -> Result<Vec<String>> {
    let mut data = Vec::new();
    writer::read_scope(path)?.read_to_end(&mut data)?;
    let edges = lake::parse(&data)?;
    writer::validate_utilities(&json!([]), &edges)?;
    let edges: Vec<Utility> = serde_json::from_value(edges)?;
    // Each pass reads a fixed input set, never the set it is extending.
    let extend = |traversal: bool, first: &BTreeSet<String>| {
        edges
            .iter()
            .filter(|row| {
                owners.get(row.module_path.as_str()).is_some_and(|name| {
                    policy::utility_owner(roots.contains(*name), first.contains(*name), traversal)
                })
            })
            .flat_map(|row| row.input_modules.iter().cloned())
            .collect::<BTreeSet<_>>()
    };
    let first = extend(false, &BTreeSet::new());
    let mut pending = extend(true, &first);
    roots.extend(first);
    pending.extend(roots.iter().cloned());
    Ok(pending.into_iter().collect())
}

// The capture has already matched an independently registered scope. Retain
// the same snapshot until the caller has finished consuming the selected data.
pub(super) fn select(scope: &Value, utility_path: &Path, observed: &mut Snapshot) -> Result<Plan> {
    let mut owners = BTreeMap::new();
    for row in scope["modules"]
        .as_array()
        .ok_or("missing report members")?
    {
        owners.insert(
            row["source_path"].as_str().ok_or("missing path")?,
            row["module"].as_str().ok_or("missing module")?,
        );
    }
    let keys = keys(observed)?;
    let mut plan = Plan {
        selected: !keys.is_empty(),
        roots: serde_json::from_value(scope["roots"].clone())?,
        hits: BTreeSet::new(),
        missing: owners.values().map(|s| s.to_string()).collect(),
        modules: BTreeMap::new(),
    };
    if !plan.selected {
        return Ok(plan);
    }
    let mut graph = BTreeMap::new();
    for row in scope["dependencies"]
        .as_array()
        .ok_or("missing dependency graph")?
    {
        graph.insert(
            row["module"].as_str().ok_or("missing dependency")?,
            row["imports"].as_array().ok_or("missing imports")?,
        );
    }
    let mut pending = seeds(utility_path, &owners, &mut plan.roots)?;
    let mut visited = BTreeSet::new();
    let mut facts = BTreeMap::new();
    while let Some(name) = pending.pop() {
        let Some(imports) = graph.get(name.as_str()) else {
            continue;
        };
        if !visited.insert(name.clone()) {
            continue;
        }
        if let Some(key) = keys.get(&name) {
            if merge_hit(&name, key, &mut facts, observed)? {
                plan.hits.insert(name);
                continue;
            }
        }
        for dep in *imports {
            pending.push(dep.as_str().ok_or("invalid dependency")?.to_owned());
        }
    }
    for (name, fact) in facts {
        if plan.missing.remove(&name) {
            plan.modules.insert(name.clone(), expand(&name, fact)?);
        }
    }
    Ok(plan)
}

pub(super) fn capture(
    roots: &str,
    dir: &Path,
    prepare_inputs: bool,
    observed: &mut Snapshot,
) -> Result<(Plan, Vec<crate::module_inputs::Input>)> {
    observed.track(Path::new(inventory::DECLARATION))?;
    let inputs = report::Inputs::load(dir, observed)?;
    let utility_path = dir.join("logs/utility-scope.stdout.log");
    observed.track_optional(&utility_path)?;
    let (before, utilities) = inputs.capture_with_utilities(roots)?;
    observed.unchanged()?;
    let plan = select(&before["scope"], &utility_path, observed)?;
    observed.unchanged()?;
    let modules = if prepare_inputs {
        let mut prepare =
            |wanted| crate::module_inputs::prepare(&before["scope"], &utilities, wanted, observed);
        match policy::input_pass(plan.missing.len(), plan.modules.len()) {
            policy::InputPass::Skip => Vec::new(),
            policy::InputPass::All => prepare(None)?,
            policy::InputPass::Missing => prepare(Some(&plan.missing))?,
        }
    } else {
        Vec::new()
    };
    Ok((plan, modules))
}

pub(super) fn run(raw: &OsStr, dir: &Path, prepare_inputs: bool) -> Result<i32> {
    let roots = raw.to_str().ok_or("invalid scope roots")?;
    let mut observed = Snapshot::default();
    let (plan, _) = capture(roots, dir, prepare_inputs, &mut observed)?;
    // Match scope selection. Stdout's standard wrapper suppresses EBADF.
    let fd = io::stdout().as_fd().try_clone_to_owned()?;
    let mut output = io::BufWriter::new(File::from(fd));
    serde_json::to_writer(&mut output, &plan)?;
    output.write_all(b"\n")?;
    output.flush()?;
    Ok(0)
}
