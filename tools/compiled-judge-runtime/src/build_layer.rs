#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
pub const STAGES: [&str; 5] = ["common", "0", "1", "2", "3"];

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (required_present && trace_complete && hashes_present)
))]
fn admit_frame(required_present: bool, trace_complete: bool, hashes_present: bool) -> bool {
    required_present && trace_complete && hashes_present
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (encoded && !interrupted)
))]
fn publish_layer(encoded: bool, interrupted: bool) -> bool {
    encoded && !interrupted
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (nonempty && (count >= 512 || bytes as int + next as int > 49152))
))]
fn split_batch(nonempty: bool, count: usize, bytes: usize, next: usize) -> bool {
    nonempty && (count >= 512 || bytes > 48 * 1024 || next > (48 * 1024usize).saturating_sub(bytes))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (selected == None::<usize> || selected == Some(index))
))]
fn verify_stage(selected: Option<usize>, index: usize) -> bool {
    selected.is_none() || selected == Some(index)
}

// The worker loop visits workers in index order, so exact ties retain the first.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (union < best_union || (union == best_union && added < best_added))
))]
fn prefer_worker(union: u32, added: u32, best_union: u32, best_added: u32) -> bool {
    union < best_union || (union == best_union && added < best_added)
}

// Each module belongs to its sole worker, or to the common layer if shared.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|i: int| 0 <= i < 4 ==> index / 64 < #[trigger] workers[i]@.len(),
    ensures ({
        let word = (index / 64) as int;
        let mask = 1u64 << (index % 64);
        let a = workers[0]@[word] & mask != 0;
        let b = workers[1]@[word] & mask != 0;
        let c = workers[2]@[word] & mask != 0;
        let d = workers[3]@[word] & mask != 0;
        &&& (result.is_some() ==> result.unwrap() < 5)
        &&& (result == None::<usize> <==> !a && !b && !c && !d)
        &&& (result == Some(0usize) <==> (a && (b || c || d)) || (b && (c || d)) || (c && d))
        &&& (result == Some(1usize) <==> a && !b && !c && !d)
        &&& (result == Some(2usize) <==> !a && b && !c && !d)
        &&& (result == Some(3usize) <==> !a && !b && c && !d)
        &&& (result == Some(4usize) <==> !a && !b && !c && d)
    })))]
fn owner_layer(workers: &[Vec<u64>; 4], index: usize) -> Option<usize> {
    let word = index / 64;
    let mask = 1u64 << (index % 64);
    match (
        workers[0][word] & mask != 0,
        workers[1][word] & mask != 0,
        workers[2][word] & mask != 0,
        workers[3][word] & mask != 0,
    ) {
        (false, false, false, false) => None,
        (true, false, false, false) => Some(1),
        (false, true, false, false) => Some(2),
        (false, false, true, false) => Some(3),
        (false, false, false, true) => Some(4),
        _ => Some(0),
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::{parse, verify, verify_args, worker};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        admit_frame, owner_layer, prefer_worker, publish_layer, split_batch, verify_stage, STAGES,
    };
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File};
    use std::io::{self, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Component, Path};
    use std::process::{Command, ExitStatus};
    use std::sync::atomic::{AtomicBool, Ordering};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    pub fn parse(args: &[OsString]) -> Result<(usize, &Path, &[OsString])> {
        let [stage_flag, stage, artifacts_flag, artifacts, rest @ ..] = args else {
            return Err("expected --stage STAGE --artifacts DIR [--target MODULE ...]".into());
        };
        if stage_flag != "--stage" || artifacts_flag != "--artifacts" || artifacts.is_empty() {
            return Err("expected --stage STAGE --artifacts DIR [--target MODULE ...]".into());
        }
        let stage = STAGES
            .iter()
            .position(|s| stage == s)
            .ok_or("unknown compiler stage")?;
        let targets = match rest {
            [] => rest,
            [flag, targets @ ..]
                if flag == "--target"
                    && !targets.is_empty()
                    && targets
                        .iter()
                        .all(|t| t.to_str().is_some_and(|s| !s.starts_with('-'))) =>
            {
                targets
            }
            _ => return Err("--target requires at least one module name".into()),
        };
        Ok((stage, Path::new(artifacts), targets))
    }

    fn strings(value: &Value) -> Result<Vec<&str>> {
        value
            .as_array()
            .ok_or("expected a list")?
            .iter()
            .map(|item| item.as_str().ok_or_else(|| "expected a string".into()))
            .collect()
    }

    #[derive(Default)]
    struct Layer {
        roots: Vec<usize>,
        owned: Vec<usize>,
    }

    fn partition(rows: &BTreeMap<String, Value>) -> Result<[Layer; 5]> {
        if rows.is_empty() {
            return Err("compile scope is empty".into());
        }
        let indices: BTreeMap<_, _> = rows
            .keys()
            .enumerate()
            .map(|(i, name)| (name.as_str(), i))
            .collect();
        let mut parents = vec![Vec::new(); rows.len()];
        let mut dependencies = vec![0; rows.len()];
        for (child, row) in rows.values().enumerate() {
            for name in strings(&row["imports"])? {
                let parent = *indices.get(name).ok_or("incomplete import observation")?;
                parents[parent].push(child);
                dependencies[child] += 1;
            }
        }
        let mut ready: VecDeque<_> = (0..rows.len()).filter(|&i| dependencies[i] == 0).collect();
        let words = rows.len().div_ceil(64);
        let mut closures = vec![vec![0u64; words]; rows.len()];
        let mut count = 0;
        while let Some(index) = ready.pop_front() {
            closures[index][index / 64] |= 1 << (index % 64);
            count += 1;
            for &child in &parents[index] {
                for word in 0..words {
                    closures[child][word] |= closures[index][word];
                }
                dependencies[child] -= 1;
                if dependencies[child] == 0 {
                    ready.push_back(child);
                }
            }
        }
        if count != rows.len() {
            return Err("cycle in Lean compiler scope".into());
        }
        let mut layers: [Layer; 5] = std::array::from_fn(|_| Layer::default());
        let mut workers = std::array::from_fn(|_| vec![0u64; words]);
        let mut terminals: Vec<_> = (0..rows.len()).filter(|&i| parents[i].is_empty()).collect();
        terminals.sort_by_cached_key(|&i| {
            let size: u32 = closures[i].iter().map(|w| w.count_ones()).sum();
            (std::cmp::Reverse(size), i)
        });
        for index in terminals {
            let closure = &closures[index];
            let mut best = (u32::MAX, u32::MAX);
            let mut worker = 0;
            for (i, assignment) in workers.iter().enumerate() {
                let (mut union, mut added) = (0, 0);
                for (&assigned, &needed) in assignment.iter().zip(closure) {
                    union += (assigned | needed).count_ones();
                    added += (needed & !assigned).count_ones();
                }
                if prefer_worker(union, added, best.0, best.1) {
                    best = (union, added);
                    worker = i;
                }
            }
            for (assigned, &needed) in workers[worker].iter_mut().zip(closure) {
                *assigned |= needed;
            }
            layers[worker + 1].roots.push(index);
        }

        let mut common = vec![false; rows.len()];
        for (index, shared) in common.iter_mut().enumerate() {
            let layer = owner_layer(&workers, index).ok_or("incomplete compiler partition")?;
            *shared = layer == 0;
            layers[layer].owned.push(index);
        }
        for &index in &layers[0].owned {
            if !parents[index].iter().any(|&child| common[child]) {
                layers[0].roots.push(index);
            }
        }
        for layer in &mut layers {
            layer.roots.sort_unstable();
        }
        Ok(layers)
    }

    // The archive identity hashes Python's historical default JSON encoding.
    fn identity_name(name: &str) -> String {
        serde_json::to_string(name)
            .unwrap()
            .chars()
            .map(|character| {
                if character < '\u{7f}' {
                    character.to_string()
                } else {
                    let mut encoded = [0u16; 2];
                    character
                        .encode_utf16(&mut encoded)
                        .iter()
                        .map(|unit| format!("\\u{unit:04x}"))
                        .collect()
                }
            })
            .collect()
    }

    fn lake_command(no_build: bool) -> Command {
        let mut command = Command::new("lake");
        command.args(["--log-level=error", "-d", "tools/lean-inspector-reg"]);
        if no_build {
            command.arg("--no-build");
        }
        command.arg("build");
        command
    }

    fn compile(
        rows: &[(&String, &Value)],
        roots: &[usize],
        no_build: bool,
    ) -> Result<Option<ExitStatus>> {
        let mut batch = Vec::new();
        let mut bytes = 0;
        let build = |batch: &[String]| -> Result<Option<ExitStatus>> {
            let status = lake_command(no_build).args(batch).status()?;
            Ok((!status.success()).then_some(status))
        };
        for &index in roots {
            let (name, row) = rows[index];
            let package = row["package"].as_str().ok_or("expected a Lake package")?;
            let target = format!("@{package}/+{name}:olean");
            let next = target.len() + 1;
            if split_batch(!batch.is_empty(), batch.len(), bytes, next) {
                if let Some(status) = build(&batch)? {
                    return Ok(Some(status));
                }
                batch.clear();
                bytes = 0;
            }
            batch.push(target);
            bytes += next;
        }
        if !batch.is_empty() {
            return build(&batch);
        }
        Ok(None)
    }

    #[derive(Debug, PartialEq)]
    pub enum Verification {
        Help,
        Run(Option<usize>, Vec<OsString>),
    }

    fn verify_value(value: &str) -> bool {
        // Python 3.12 argparse accepts a lone dash, spaces and negative numbers.
        let Some(rest) = value.strip_prefix('-') else {
            return true;
        };
        if rest.is_empty() || value.contains(' ') {
            return true;
        }
        // argparse's \d uses Unicode 15.0 decimal digits on Python 3.12.
        // Each block starts at a character with decimal value zero.
        const ZEROES: &[u32] = &[
            0x30, 0x660, 0x6f0, 0x7c0, 0x966, 0x9e6, 0xa66, 0xae6, 0xb66, 0xbe6, 0xc66, 0xce6,
            0xd66, 0xde6, 0xe50, 0xed0, 0xf20, 0x1040, 0x1090, 0x17e0, 0x1810, 0x1946, 0x19d0,
            0x1a80, 0x1a90, 0x1b50, 0x1bb0, 0x1c40, 0x1c50, 0xa620, 0xa8d0, 0xa900, 0xa9d0, 0xa9f0,
            0xaa50, 0xabf0, 0xff10, 0x104a0, 0x10d30, 0x11066, 0x110f0, 0x11136, 0x111d0, 0x112f0,
            0x11450, 0x114d0, 0x11650, 0x116c0, 0x11730, 0x118e0, 0x11950, 0x11c50, 0x11d50,
            0x11da0, 0x11f50, 0x16a60, 0x16ac0, 0x16b50, 0x1d7ce, 0x1d7d8, 0x1d7e2, 0x1d7ec,
            0x1d7f6, 0x1e140, 0x1e2f0, 0x1e4f0, 0x1e950, 0x1fbf0,
        ];
        let digits = |s: &str| {
            s.chars().all(|ch| {
                ZEROES
                    .iter()
                    .any(|&zero| (ch as u32).wrapping_sub(zero) < 10)
            })
        };
        match rest.split_once('.') {
            Some((whole, fraction)) => digits(whole) && !fraction.is_empty() && digits(fraction),
            None => digits(rest),
        }
    }

    pub fn verify_args(args: &[OsString]) -> Result<Verification> {
        let mut stage = None;
        let mut targets = Vec::new();
        let mut artifacts = false;
        // The recovered artifacts directory is a required opaque argument.
        // Only option syntax and target names are inspected by the verifier.
        let mut tokens = args.iter().map(OsString::as_os_str).peekable();
        let mut unknown = None;
        while let Some(arg) = tokens.next() {
            if arg == "-h" || arg == "--help" {
                return Ok(Verification::Help);
            }
            if arg == "--" {
                return Err("unrecognized arguments: --".into());
            }
            let mut parts = arg.as_bytes().splitn(2, |&b| b == b'=');
            let key = std::str::from_utf8(parts.next().unwrap_or_default()).unwrap_or_default();
            let inline = parts.next().map(OsStr::from_bytes);
            if !matches!(key, "--artifacts" | "--stage" | "--target") {
                unknown.get_or_insert_with(|| arg.to_string_lossy());
                continue;
            }
            let missing = if key == "--target" {
                "argument --target: expected at least one argument"
            } else {
                "missing option value"
            };
            let value = if let Some(value) = inline {
                value
            } else {
                tokens.next().ok_or(missing)?
            };
            if inline.is_none() && !verify_value(&value.to_string_lossy()) {
                return Err(missing.into());
            }
            match key {
                "--artifacts" => artifacts = true,
                "--stage" => {
                    stage = Some(
                        STAGES
                            .iter()
                            .position(|s| *s == value)
                            .ok_or("unknown compiler stage")?,
                    )
                }
                "--target" => {
                    targets.push(value.to_owned());
                    if inline.is_none() {
                        while let Some(next) =
                            tokens.next_if(|v| verify_value(&v.to_string_lossy()))
                        {
                            targets.push(next.to_owned());
                        }
                    }
                }
                _ => return Err(format!("unknown verification option: {key}").into()),
            }
        }
        if !artifacts {
            return Err("expected --artifacts DIR".into());
        }
        if let Some(arg) = unknown {
            return Err(format!("unrecognized arguments: {arg}").into());
        }
        Ok(Verification::Run(stage, targets))
    }

    fn observe(
        package: &Path,
        targets: &[OsString],
        building: bool,
    ) -> Result<(String, BTreeMap<String, Value>)> {
        use crate::{layer_graph::runtime as graph, layer_workspace::runtime as workspace};
        let source = graph::checkout()?;
        let modules = workspace::modules(package, targets.is_empty())?;
        let mut rows = BTreeMap::new();
        for (name, imports) in graph::imports(&modules, targets)? {
            let module = modules.get(&name).ok_or("unregistered compiler module")?;
            let mut row = json!({"package": module["package"], "imports": imports});
            if building {
                row["variants"] = workspace::variants(&name, module)?;
            }
            rows.insert(name, row);
        }
        Ok((source, rows))
    }

    pub fn verify(package: &Path, request: Verification) -> Result<Option<ExitStatus>> {
        let Verification::Run(stage, targets) = request else {
            // The old worker decoded the observer's help text as JSON.
            return Err("expected value at line 1 column 1".into());
        };
        let (source, rows) = match observe(package, &targets, false) {
            Ok(data) => data,
            Err(error) => match error.downcast::<crate::layer_graph::runtime::ObserverExit>() {
                Ok(exit) => return Ok(Some(exit.0)),
                Err(error) => return Err(error),
            },
        };
        let layers = partition(&rows)?;
        let mut roots = Vec::new();
        for (index, layer) in layers.iter().enumerate() {
            if verify_stage(stage, index) {
                roots.extend_from_slice(&layer.roots);
            }
        }
        roots.sort_unstable();
        let rows: Vec<_> = rows.iter().collect();
        if let Some(status) = compile(&rows, &roots, true)? {
            return Ok(Some(status));
        }
        let label = stage.map_or("all", |i| STAGES[i]);
        println!(
            "LEAN_COMPILE_LAYER verified={label} source={source} roots={}",
            roots.len()
        );
        Ok(None)
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn ownership_depends_only_on_the_selected_bit_in_each_worker() {
            for owners in 0u8..16 {
                let expected = match owners.count_ones() {
                    0 => None,
                    1 => Some(owners.trailing_zeros() as usize + 1),
                    _ => Some(0),
                };
                for bit in 0..64 {
                    let mask = 1u64 << bit;
                    let workers = std::array::from_fn(|i| {
                        let word = if owners & (1 << i) != 0 { mask } else { !mask };
                        vec![!word, word]
                    });
                    assert_eq!(owner_layer(&workers, bit + 64), expected);
                }
            }
        }

        #[test]
        fn partition_rejects_invalid_scopes_and_retries_across_words() {
            let mut rows = BTreeMap::new();
            let failure =
                |rows: &BTreeMap<String, Value>| partition(rows).err().unwrap().to_string();
            assert_eq!(failure(&rows), "compile scope is empty");
            rows.insert("M01".into(), json!({"imports": ["M00"]}));
            assert_eq!(failure(&rows), "incomplete import observation");
            rows.insert("M00".into(), json!({"imports": ["M01"]}));
            assert_eq!(failure(&rows), "cycle in Lean compiler scope");

            // Two terminals share a chain spanning the bitset boundary.
            rows.insert("M00".into(), json!({"imports": []}));
            for i in 2..=64 {
                rows.insert(
                    format!("M{i:02}"),
                    json!({"imports": [format!("M{:02}", i-1)]}),
                );
            }
            for name in ["M65", "M66"] {
                rows.insert(name.into(), json!({"imports": ["M64"]}));
            }
            for name in ["M67", "M68"] {
                rows.insert(name.into(), json!({"imports": []}));
            }
            let [shared, a, b, c, d] = partition(&rows).unwrap();
            assert_eq!(shared.owned, (0..=64).collect::<Vec<_>>());
            assert_eq!(shared.roots, [64]);
            for (layer, terminal) in [a, b, c, d].iter().zip(65..=68) {
                assert_eq!(layer.owned, [terminal]);
                assert_eq!(layer.roots, [terminal]);
            }
        }

        #[test]
        fn verification_accepts_scoped_requests_and_rejects_missing_values() {
            let parse = |args: &str| {
                verify_args(
                    &args
                        .split_whitespace()
                        .map(OsString::from)
                        .collect::<Vec<_>>(),
                )
            };
            assert_eq!(
                parse("--artifacts a").unwrap(),
                Verification::Run(None, vec![])
            );
            assert_eq!(
                parse("--target A B --artifacts=a --stage 0 --target C").unwrap(),
                Verification::Run(Some(1), vec!["A".into(), "B".into(), "C".into()])
            );
            assert_eq!(
                parse("--artifacts a --target -1 - -.5").unwrap(),
                Verification::Run(None, vec!["-1".into(), "-".into(), "-.5".into()])
            );
            assert_eq!(parse("-h").unwrap(), Verification::Help);
            assert_eq!(parse("--artifacts a --help").unwrap(), Verification::Help);
            for invalid in [
                "--stage 0",
                "--artifacts a --stage 4",
                "--artifacts a --target",
                "--target --artifacts a",
                "--artifacts a --target --help",
                "--artifacts a --target -1abc",
                "--artifacts a --target -1.",
                "--art a",
            ] {
                assert!(parse(invalid).is_err());
            }
        }

        #[test]
        fn verification_keeps_errors_and_forbids_rebuilding() {
            let verify = lake_command(true);
            assert_eq!(verify.get_program(), "lake");
            assert!(verify.get_args().eq([
                "--log-level=error",
                "-d",
                "tools/lean-inspector-reg",
                "--no-build",
                "build"
            ]));
            let build = lake_command(false);
            assert!(build.get_args().eq([
                "--log-level=error",
                "-d",
                "tools/lean-inspector-reg",
                "build"
            ]));
        }

        #[test]
        fn verification_covers_selected_layers_and_preserves_batch_limits() {
            for index in 0..STAGES.len() {
                assert!(verify_stage(None, index));
                assert!(verify_stage(Some(index), index));
                assert!(!verify_stage(Some((index + 1) % STAGES.len()), index));
            }
            assert!(!split_batch(true, 511, 49151, 1));
            assert!(split_batch(true, 512, 1024, 1));
            assert!(split_batch(true, 511, 49151, 2));
        }
    }

    fn regular(build: &Path, path: &Path) -> Result<bool> {
        let mut resolved = build.to_owned();
        let mut parts = path.components().peekable();
        while let Some(part) = parts.next() {
            let Component::Normal(name) = part else {
                return Err(format!("invalid compiler artifact path: {}", path.display()).into());
            };
            resolved.push(name);
            match fs::symlink_metadata(&resolved) {
                Ok(meta) if meta.is_dir() && parts.peek().is_some() => {}
                Ok(meta) if meta.is_file() && parts.peek().is_none() => return Ok(true),
                Ok(_) => {
                    return Err(format!("unsupported Lake artifact: {}", resolved.display()).into())
                }
                Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(false),
                Err(error) => return Err(error.into()),
            }
        }
        Ok(false)
    }

    fn complete_trace(build: &Path, paths: &BTreeSet<&str>) -> Result<bool> {
        let mut traces = paths.iter().filter(|path| path.ends_with(".trace"));
        let Some(trace) = traces.next() else {
            return Ok(false);
        };
        if traces.next().is_some() {
            return Ok(false);
        }
        let trace = Path::new(trace);
        let frame: Value = serde_json::from_reader(File::open(build.join(trace))?)?;
        let outputs = &frame["outputs"];
        let modular = outputs["m"].as_bool() == Some(true);
        let oleans = strings(&outputs["o"]).unwrap_or_default();
        let requires = |suffix| {
            trace
                .with_extension(suffix)
                .to_str()
                .is_some_and(|name| paths.contains(name))
        };
        Ok(oleans.len() == if modular { 3 } else { 1 }
            && oleans.iter().all(|hash| !hash.is_empty())
            && ["i", "c"]
                .iter()
                .all(|key| outputs[key].as_str().is_some_and(|hash| !hash.is_empty()))
            && (!modular || (requires("olean.server") && requires("olean.private")))
            && (outputs.get("r").is_none() || requires("ir"))
            && (outputs.get("rs").is_none() || requires("ir.sig"))
            && (outputs.get("b").is_none()
                || paths.iter().any(|name| {
                    Path::new(name).file_name() == trace.with_extension("bc").file_name()
                })))
    }

    fn members<'a>(rows: &[(&String, &'a Value)], layer: &Layer) -> Result<Vec<&'a str>> {
        let build = Path::new(".lake/build");
        if !layer.owned.is_empty()
            && [Path::new(".lake"), build]
                .iter()
                .any(|dir| !fs::symlink_metadata(dir).is_ok_and(|meta| meta.is_dir()))
        {
            return Err("private Lake build directory is unavailable".into());
        }
        let mut members = Vec::new();
        for &index in &layer.owned {
            let (name, row) = rows[index];
            let variants = row["variants"]
                .as_array()
                .filter(|rows| !rows.is_empty())
                .ok_or("expected a compiler output variant")?;
            let mut owned = BTreeSet::new();
            for variant in variants {
                let mut paths = BTreeSet::new();
                for path in strings(&variant["allowed"])? {
                    if regular(build, Path::new(path))? {
                        paths.insert(path);
                    }
                }
                let required = strings(&variant["required"])?
                    .iter()
                    .all(|path| paths.contains(path));
                let trace = required && complete_trace(build, &paths)?;
                let hashes = paths.iter().all(|path| {
                    path.ends_with(".trace")
                        || path.ends_with(".hash")
                        || paths.contains(format!("{path}.hash").as_str())
                });
                if !admit_frame(required, trace, hashes) {
                    return Err(format!("incomplete compiler artifacts: {name}").into());
                }
                owned.extend(paths);
            }
            members.extend(owned);
        }
        Ok(members)
    }

    static INTERRUPTED: AtomicBool = AtomicBool::new(false);

    extern "C" fn interrupt(_: libc::c_int) {
        INTERRUPTED.store(true, Ordering::Relaxed);
    }

    fn archive(destination: &Path, plan: &Value) -> Result<()> {
        let parent = destination.parent().unwrap();
        fs::create_dir_all(parent)?;
        // Keep the file on the destination filesystem. While encoding, let TERM
        // cancel publication and allow this process to unlink its own temporary.
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = interrupt as *const () as libc::sighandler_t;
            libc::sigemptyset(&mut action.sa_mask);
            if libc::sigaction(libc::SIGTERM, &action, std::ptr::null_mut()) == -1 {
                return Err(io::Error::last_os_error().into());
            }
        }
        let candidate = tempfile::NamedTempFile::new_in(parent)?;
        let encoded =
            crate::layer_archive::runtime::encode(candidate.reopen()?, plan, &INTERRUPTED);
        // Match the historical regular output file's mode under the caller's umask.
        use std::os::unix::fs::PermissionsExt;
        let mask = unsafe { libc::umask(0) };
        unsafe { libc::umask(mask) };
        candidate
            .as_file()
            .set_permissions(fs::Permissions::from_mode(0o666 & !u32::from(mask)))?;
        if !publish_layer(encoded.is_ok(), INTERRUPTED.load(Ordering::Relaxed)) {
            encoded?;
            return Err("stage archive was interrupted".into());
        }
        candidate.persist(destination)?;
        Ok(())
    }

    pub fn worker(package: &Path, args: &[OsString]) -> Result<()> {
        let (stage, artifacts, targets) = parse(args)?;
        let (source, rows) = observe(package, targets, true).map_err(|error| {
            // The build observer reported its own failure after child diagnostics.
            eprintln!("{error}");
            "compiler workspace observation exited exit status: 1"
        })?;
        let observed = crate::layer_workspace::runtime::config()?;
        let layers = partition(&rows)?;
        let rows: Vec<_> = rows.iter().collect();
        let layer = &layers[stage];
        let stage = STAGES[stage];
        let scope: Vec<_> = STAGES
            .iter()
            .zip(&layers)
            .map(|(key, layer)| {
                let names: Vec<_> = layer
                    .owned
                    .iter()
                    .map(|&i| identity_name(rows[i].0))
                    .collect();
                format!("[\"{key}\", [{}]]", names.join(", "))
            })
            .collect();
        let partition = format!("{:x}", Sha256::digest(format!("[{}]", scope.join(", "))));
        println!(
            "LEAN_COMPILE_LAYER stage={stage} source={source} modules={} roots={}",
            layer.owned.len(),
            layer.roots.len()
        );
        io::stdout().flush()?;
        if let Some(status) = compile(&rows, &layer.roots, false)? {
            return Err(format!("Lake stage build exited {status}").into());
        }
        let paths = members(&rows, layer)?;
        let identity = json!({
            "schema": 1, "source": source, "config": observed["config"], "platform": observed["platform"],
            "stage": stage, "partition": partition,
        });
        archive(
            &artifacts.join(format!("{stage}.tar.gz")),
            &json!({"identity": identity, "paths": paths}),
        )
    }
}
