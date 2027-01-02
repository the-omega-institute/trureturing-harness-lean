#![cfg(not(verus_keep_ghost))]
use super::{super::activation::Workspace, choose, portable, report_hits, seed_job, Choice};
use crate::{
    compiler_install::runtime::{check_space, field, Module, RestoreRequest, Shard},
    final_report,
    report_cache::{
        base::Reader,
        catalog_reader::commit,
        evidence::History,
        reuse::{self, Names, Result},
    },
    report_shard, report_trace, unique_json,
};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::{collections::BTreeMap, env, fs, path::Path, time::Instant};

#[derive(Default, Serialize)]
struct Stats {
    #[serde(skip_serializing_if = "Option::is_none")]
    requested: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    source: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    compiler_seeded: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    supporting_compilers_requested: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    supporting_compilers_restored: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    supporting_compilers_seeded: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    compiler_restored: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    report_error: Option<String>,
}

#[derive(Debug)]
struct Scope {
    wanted: Names,
    supporting: Names,
    reports: Names,
}

fn closure(targets: &Value, mut pending: Vec<String>) -> Result<Names> {
    let mut found = Names::new();
    while let Some(name) = pending.pop() {
        if let Some(row) = targets.get(&name) {
            if found.insert(name) {
                pending.extend(Vec::<String>::deserialize(&row["deps"])?);
            }
        }
    }
    Ok(found)
}

impl Scope {
    fn resolve(inventory: &Value, mut roots: Vec<String>) -> Result<Self> {
        let targets = &inventory["targets"];
        if !targets.is_object() {
            return Err("missing compiler targets".into());
        }
        if !inventory["scope_roots"].is_null() {
            roots.extend(Vec::<String>::deserialize(&inventory["scope_roots"])?);
        }
        let wanted = closure(targets, roots)?;
        let mut reports = Names::new();
        let mut inputs = Vec::new();
        for name in &wanted {
            if inventory["reported"].get(name).is_some() {
                reports.insert(name.clone());
                inputs.extend(Vec::<String>::deserialize(&targets[name]["report_inputs"])?);
            }
        }
        let mut supporting = closure(targets, inputs)?;
        supporting.retain(|name| !wanted.contains(name));
        Ok(Self {
            wanted,
            supporting,
            reports,
        })
    }

    fn stats(
        &self,
        index: &Value,
        seeds: bool,
        hits: &Hits,
        error: Option<String>,
    ) -> Result<Stats> {
        let support = !self.supporting.is_empty();
        Ok(Stats {
            requested: Some(self.wanted.len()),
            source: Some(field(index, "source")?.to_owned()),
            compiler_seeded: seeds.then(|| self.wanted.intersection(&hits.seeded).count()),
            supporting_compilers_requested: support.then_some(self.supporting.len()),
            supporting_compilers_restored: support
                .then(|| self.supporting.intersection(&hits.exact).count()),
            supporting_compilers_seeded: (support && seeds)
                .then(|| self.supporting.intersection(&hits.seeded).count()),
            compiler_restored: report_hits(seeds, !self.reports.is_empty(), error.is_some())
                .then(|| self.wanted.intersection(&hits.exact).count()),
            report_error: error,
        })
    }
}

fn environment(root: &Path, index: &Value, plan: &Value) -> Result<bool> {
    if ["schema", "kind", "source", "version", "mathlib"]
        .iter()
        .any(|&k| plan[k] != index[k])
    {
        return Err("compiler restore plan differs from publication".into());
    }
    if plan["compiler_dag"]["environment"].is_null() {
        return Ok(false);
    }
    if ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]
        .iter()
        .any(|k| env::var_os(k).is_some_and(|v| !v.is_empty()))
    {
        return Err("compiler paths or options overridden outside the Lake project".into());
    }
    let manifest = unique_json::decode(&fs::read(root.join("lake-manifest.json"))?)?;
    let packages = manifest["packages"].as_array().ok_or("missing packages")?;
    let mut mathlib = packages.iter().filter(|p| p["name"] == "mathlib");
    let rev = commit(field(mathlib.next().ok_or("missing mathlib")?, "rev")?)?;
    if mathlib.next().is_some()
        || packages.iter().any(|p| !p.is_object())
        || index["mathlib"] != rev
    {
        return Ok(false);
    }
    let platforms = match (env::consts::OS, env::consts::ARCH) {
        ("linux", "x86_64") => vec![format!("{rev}/linux-x64")],
        ("linux" | "macos", "aarch64") => {
            vec![format!("{rev}/darwin-arm64"), format!("{rev}/linux-arm64")]
        }
        _ => return Ok(false),
    };
    let lean = fs::read_to_string(root.join("lean-toolchain"))?;
    Ok(plan["compiler_dag"]["environment"]
        == json!([
            lean.trim(),
            platforms,
            env::var("ELAN_TOOLCHAIN").unwrap_or_default()
        ]))
}

fn compatible(
    root: &Path,
    index: &Value,
    mut fetch: impl FnMut(&str, &str) -> Result<Option<Value>>,
) -> Result<bool> {
    let tag = field(index, "version")?;
    let mut plan = fetch(tag, "compiler-plan-v2.json")?;
    if plan.is_none() && index["compiler_imports_verified"] != true {
        plan = fetch(tag, "compiler-plan-v1.json")?;
    }
    match plan {
        Some(plan) => environment(root, index, &plan),
        None => Ok(false),
    }
}

struct Batch {
    name: String,
    request: RestoreRequest,
    modules: Value,
}

fn observed() -> bool {
    env::var("LEAN_CACHE_OBSERVE").map_or_else(
        |_| {
            env::var("GITHUB_ACTIONS").as_deref() == Ok("true")
                && env::var("GITHUB_JOB").as_deref() == Ok("current")
        },
        |value| value == "1",
    )
}

fn observe(kind: &str, name: &str, reason: &str) {
    if observed() {
        eprintln!(
            "LEAN_CACHE_OBSERVATION {}",
            json!({"kind":kind,"module":name,"reason":reason})
        );
    }
}

fn batches(
    scope: &Scope,
    inventory: &Value,
    index: &Value,
    compatible: bool,
) -> Result<Vec<Batch>> {
    let targets = index["targets"]
        .as_object()
        .ok_or("missing published targets")?;
    let mut positions = BTreeMap::new();
    let mut groups = Vec::new();
    for name in scope.wanted.union(&scope.supporting) {
        if !targets.contains_key(name) {
            observe("compiler", name, "published-target-unavailable");
        }
    }
    for name in scope.wanted.union(&scope.supporting) {
        let Some(row) = targets.get(name) else {
            continue;
        };
        let current = &inventory["targets"][name];
        let key = current.get("compiler_input").unwrap_or(&current["key"]);
        // The published key is mandatory even for combined Report rows.
        // Missing producer metadata must never authorize a Lake seed.
        let published = row.get("key").ok_or("missing published compiler key")?;
        let previous = row.get("compiler_input").unwrap_or(published);
        let keyed = key.as_str().is_some_and(|k| !k.is_empty());
        if !keyed {
            observe("compiler", name, "missing-key");
        } else if key != previous {
            observe("compiler", name, "compiler-key-mismatch");
        }
        let module = Module::deserialize(&inventory["modules"][name])?;
        module.check()?;
        let eligible = portable(
            matches!(module.package.as_str(), "trureturing" | "reg"),
            module.plugin_input,
            !module.extra_builds.is_empty(),
            module.conditional_backends,
            !module.shared_builds.is_empty(),
        );
        let choice = choose(keyed, key == previous, compatible, eligible);
        if choice == Choice::Skip {
            continue;
        }
        // Preserve first occurrence in sorted module order, not shard name order.
        let shard = field(row, "shard")?;
        let position = positions.entry(shard).or_insert_with(|| {
            groups.push(Batch {
                name: shard.to_owned(),
                request: RestoreRequest {
                    members: Vec::new(),
                    candidates: false,
                    lake_seeds: Names::new(),
                },
                modules: json!({}),
            });
            groups.len() - 1
        });
        let batch = &mut groups[*position];
        batch.request.members.push(name.clone());
        if choice == Choice::Seed {
            batch.request.lake_seeds.insert(name.clone());
        }
        batch.modules[name] = json!(module);
    }
    Ok(groups)
}

#[derive(Default)]
struct Hits {
    exact: Names,
    seeded: Names,
}

impl Batch {
    fn observe(&self, reason: &str) {
        for name in &self.request.members {
            observe("compiler", name, reason);
        }
    }
    fn transfer(
        &self,
        transport: Option<&str>,
        size: Option<u64>,
        download: u128,
        restore: Option<u128>,
        ok: bool,
    ) {
        if observed() {
            eprintln!(
                "LEAN_CACHE_TRANSFER {}",
                json!({"kind":"compiler","shard":self.name,"selected":self.request.members.len(),
                "transport":transport,"archive_bytes":size,"download_ns":download,"restore_ns":restore,
                "status":if ok{"completed"}else{"failed"}})
            );
        }
    }
    fn recover(
        &self,
        root: &Path,
        index: &Value,
        hits: &mut Hits,
        hashes: &mut Option<report_trace::Reader>,
        fetch: impl FnOnce(&Value, &fs::File) -> Result<bool>,
    ) -> Result<()> {
        let lake = root.join(".lake");
        if lake.is_symlink() {
            return Err("unsafe restore destination".into());
        }
        fs::create_dir_all(&lake)?;
        let row = &index["shards"][&self.name];
        let start = Instant::now();
        let download = || -> Result<_> {
            let members = Names::deserialize(&row["members"])?;
            if index["kind"] != row["artifact_kind"]
                || !self.request.members.iter().all(|n| members.contains(n))
            {
                return Err("shard content differs from publication index".into());
            }
            let size = row["bytes"].as_u64().ok_or("missing archive size")?;
            check_space(&lake, size)?;
            let file = tempfile::tempfile_in(&lake)?;
            let hit = fetch(row, &file)?;
            Ok((
                file,
                if hit {
                    "actions-cache"
                } else {
                    "github-release"
                },
                size,
            ))
        };
        let (file, transport, size) = download().inspect_err(|_| {
            self.observe("download-failed");
            self.transfer(None, None, start.elapsed().as_nanos(), None, false);
        })?;
        let download = start.elapsed().as_nanos();
        self.observe("fetched");
        let start = Instant::now();
        let install = || -> Result<_> {
            let mask = report_shard::InstallMask::block()?;
            let scratch = tempfile::tempdir_in(&lake)?;
            let result = Shard {
                row,
                modules: &self.modules,
                request: &self.request,
                dest: &lake.join("build"),
                scratch: scratch.path(),
            }
            .install_scoped(
                file,
                |files, traces| {
                    report_trace::artifact_readings(
                        hashes,
                        root.to_owned(),
                        json!({"files":files,"localTraces":traces,"traces":[]}),
                        Some(&mask),
                    )
                },
                || mask.check(),
            )?;
            scratch.close()?;
            mask.check()?;
            Ok(result.restored)
        };
        let result = install().inspect_err(|_| self.observe("restore-failed"));
        self.transfer(
            Some(transport),
            Some(size),
            download,
            Some(start.elapsed().as_nanos()),
            result.is_ok(),
        );
        let added = result?;
        for name in &self.request.members {
            let reason = if !added.contains(name) {
                "conflict"
            } else if self.request.lake_seeds.contains(name) {
                hits.seeded.insert(name.clone());
                "seeded"
            } else {
                hits.exact.insert(name.clone());
                "installed"
            };
            observe("compiler", name, reason);
        }
        Ok(())
    }
}

fn restore(
    root: &Path,
    workspace: &Workspace,
    requested: Vec<String>,
    seeds: bool,
) -> Result<Stats> {
    let empty = Stats {
        compiler_restored: Some(0),
        ..Stats::default()
    };
    if requested.is_empty() {
        return Ok(Stats {
            requested: Some(0),
            ..empty
        });
    }
    let mut reader = Reader::for_scoped_compilers()?;
    let Some(index) = reader.latest(true)? else {
        return Ok(empty);
    };
    let (inventory, error) = if seeds && root.join("lean-report-inputs.json").is_file() {
        match workspace.restore(root, &requested, false) {
            Ok(inventory) => (inventory, None),
            Err(err) if !final_report::interrupted(err.as_ref()) => {
                (workspace.compilers(root)?, Some(err.to_string()))
            }
            Err(err) => return Err(err),
        }
    } else {
        (workspace.compilers(root)?, None)
    };
    let scope = Scope::resolve(&inventory, requested)?;
    let allow = seeds
        && match compatible(root, &index, |tag, name| reader.document(tag, name)) {
            Ok(enabled) => enabled,
            Err(err) if !final_report::interrupted(err.as_ref()) => {
                eprintln!("Lake seed environment unavailable: {err}");
                false
            }
            Err(err) => return Err(err),
        };
    let mut hits = Hits::default();
    let mut hashes = None;
    for batch in batches(&scope, &inventory, &index, allow)? {
        batch.recover(root, &index, &mut hits, &mut hashes, |row, file| {
            reader.read_shard(
                true,
                field(row, "version")?,
                field(row, "asset")?,
                field(row, "key")?,
                field(row, "sha256")?,
                row["bytes"].as_u64().ok_or("missing archive size")?,
                file,
            )
        })?;
    }
    // The historical combined publication exposes compiler facets only.
    for name in &scope.reports {
        observe("report", name, "publication-unavailable");
    }
    if index["kind"].is_null() {
        for name in &scope.reports {
            observe(
                "report",
                name,
                if index["targets"].get(name).is_some() {
                    "missing-key"
                } else {
                    "published-target-unavailable"
                },
            );
        }
    }
    if let Some(message) = &error {
        eprintln!("Module report restore failed: {message}");
    }
    scope.stats(&index, seeds, &hits, error)
}

fn command() -> Result<()> {
    if env::var("STRATALINT_CACHE_WRITES").as_deref() != Ok("false") {
        return Err("compiler restore requires read-only cache access".into());
    }
    let root = env::current_dir()?.canonicalize()?;
    let workspace = Workspace::open(&root)?;
    let path = env::args_os().nth(2).ok_or("missing compiler targets")?;
    let input = fs::read_to_string(path)?;
    let seeds = seed_job(
        env::var("GITHUB_EVENT_NAME").as_deref() == Ok("pull_request"),
        env::var("GITHUB_JOB").as_deref() == Ok("current"),
    );
    let stats = restore(
        &root,
        &workspace,
        input.split_whitespace().map(str::to_owned).collect(),
        seeds,
    )?;
    println!("{}", serde_json::to_string(&stats)?);
    Ok(())
}

pub(crate) fn run() -> Result<()> {
    const VERB: &str = "report-restore-compilers";
    reuse::supervised_in("TRURETURING_REPORT_RESTORE_PARENT", VERB, command, |cmd| {
        cmd.arg(VERB)
            .arg(env::args_os().nth(2).ok_or("missing compiler targets")?);
        Ok((
            Workspace::scratch(&env::current_dir()?.canonicalize()?)?,
            || Ok(()),
        ))
    })
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
