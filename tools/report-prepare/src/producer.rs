//! Ordinary scoped production under the installed prebuilt supervisor.
#![cfg(not(verus_keep_ghost))]

use crate::receipt::Result;
use crate::{aggregate, discovery, lake, policy, publication, report, writer};
use regex::Regex;
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::fs;
use std::io::{self, BufRead, BufReader, Write};
use std::path::Path;

// Project outputs establish target membership. Never follow directory
// symlinks into an unrelated package or mistake an artifact for fresh work.
fn output_names(build: &Path) -> BTreeSet<String> {
    let mut names = BTreeSet::new();
    let mut pending = vec![build.to_path_buf()];
    while let Some(dir) = pending.pop() {
        // A disappearing or inaccessible unrelated cache subtree supplies
        // no observed names, as in the original output inventory walk.
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(ty) = entry.file_type() else { continue };
            let path = entry.path();
            if ty.is_dir() {
                pending.push(path);
                continue;
            }
            if ty.is_symlink() && path.is_dir() {
                continue;
            }
            let Some(name) = path.file_name().and_then(OsStr::to_str) else {
                continue;
            };
            if let Some(module) = name.strip_suffix(".olean") {
                let parent = format!("{}/", dir.display());
                if let Some((_, tail)) = parent.split_once("/lib/lean/") {
                    names.insert(format!("{tail}{module}").replace('/', "."));
                }
            } else if dir.ends_with("bin") && !name.contains('.') {
                names.insert(name.to_owned());
            }
        }
    }
    names
}

// Match Python's splitlines boundaries for the original UTF-8 process logs.
// In particular, CRLF is one boundary and a final LF adds no record.
fn lines(path: &Path, mut visit: impl FnMut(&str) -> Result<()>) -> Result<()> {
    let mut data = BufReader::new(writer::read_scope(path)?);
    let mut text = String::new();
    while data.read_line(&mut text)? != 0 {
        // Preserve empty lines (invalid activity rows), including CRLF.
        if text.ends_with("\r\n") {
            text.remove(text.len() - 2);
        }
        for line in text.split_terminator([
            '\n', '\r', '\x0b', '\x0c', '\x1c', '\x1d', '\x1e', '\u{85}', '\u{2028}', '\u{2029}',
        ]) {
            visit(line)?;
        }
        text.clear();
    }
    Ok(())
}

fn observation(host: &Path, logs: &Path, selected: usize) -> Result<Value> {
    use policy::WorkEvent;
    let explicit_lake =
        std::env::var_os("STRATALINT_SCOPED_REPORT_DRIVER").as_deref() == Some(OsStr::new("lake"));
    let mut extracted = BTreeSet::new();
    let mut classified = BTreeSet::new();
    lines(&logs.join("module-work.jsonl"), |line| {
        let row = lake::parse(line.as_bytes())?;
        let operation = row["operation"].as_str().ok_or("missing work operation")?;
        let (names, missing) = match policy::work_event(
            explicit_lake,
            operation == "extract",
            operation == "discover",
        ) {
            WorkEvent::Extract => (&mut extracted, "missing extracted module"),
            WorkEvent::Classify => (&mut classified, "missing discovered module"),
            WorkEvent::Ignore => return Ok(()),
        };
        names.insert(
            row["module"]
                .as_str()
                .filter(|s| !s.is_empty())
                .ok_or(missing)?
                .to_owned(),
        );
        Ok(())
    })?;
    let names = output_names(&host.join(".lake/build"));
    let mut compiled = BTreeSet::new();
    let caption = Regex::new(
        r"^[^\s\x1c-\x1f]+ \[[0-9]+/[0-9]+\](?: \(Optional\))? Built ([^\s()\x1c-\x1f]+)(?: \([^()]*\))?$",
    )?;
    for stream in ["stdout", "stderr"] {
        lines(&logs.join(format!("report.{stream}.log")), |line| {
            if let Some(hit) = caption.captures(line) {
                let (target, facet) = hit[1].split_once(':').unwrap_or((&hit[1], ""));
                let name = target.rsplit('/').next().unwrap();
                if policy::count_compiled(names.contains(name), facet.is_empty(), facet == "lean") {
                    compiled.insert(name.to_owned());
                }
            }
            Ok(())
        })?;
    }
    let mut summary = json!({"selected_modules":selected,"extracted_modules":extracted.len(),
        "compiled_modules":compiled.len(),"extracted_module_names":extracted,"compiled_module_names":compiled});
    if explicit_lake {
        summary["classified_modules"] = json!(classified.len());
        summary["classified_module_names"] = json!(classified);
        summary["compile_observation"] = json!("lake-build-captions");
    }
    Ok(summary)
}

const STARTUP: [&str; 6] = [
    "utility-workspace.stdout.log",
    "utility-workspace.stderr.log",
    "utility-workspace.exit.log",
    "scope.stdout.log",
    "scope.stderr.log",
    "scope.exit.log",
];
const BUILD: [&str; 7] = [
    "selected-modules.json",
    "module-work.jsonl",
    "native-work.jsonl",
    "native-phases.jsonl",
    "report.stdout.log",
    "report.stderr.log",
    "report.exit.log",
];

// Explicit log directories may be on another volume. Publish copies
// there without following old log links or exposing partial writes.
fn retain(host: &Path, src: &Path, logs: &Path, names: &[&str], complete: bool) -> Result<()> {
    publication::check_logs(host, logs, names)?;
    for name in names {
        let input = src.join(name);
        if !complete && !input.try_exists()? {
            continue;
        }
        let mut file = writer::read_scope(&input)?;
        let mut saved = tempfile::NamedTempFile::new_in(logs)?;
        io::copy(&mut file, &mut saved)?;
        saved.persist(logs.join(name)).map_err(|e| e.error)?;
    }
    Ok(())
}

// This request can never enter production, even if an intervening
// launcher changes the environment. Check the same inputs in the same
// order as the scoped reader, without withdrawing its previous seal.
pub(super) fn check_driver(raw: &OsStr, batch: &Path) -> Result<i32> {
    let host = std::env::current_dir()?.canonicalize()?;
    let roots = discovery::parse_roots(raw)?;
    publication::check_destination(&host, batch)?;
    discovery::registered(&host, &roots)?;
    let value = std::env::var_os("STRATALINT_SCOPED_REPORT_DRIVER");
    if !policy::valid_driver(
        value.is_some(),
        value.as_deref() == Some(OsStr::new("lake")),
        value.as_deref() == Some(OsStr::new("direct")),
    ) {
        return Err("STRATALINT_SCOPED_REPORT_DRIVER must be lake or direct".into());
    }
    Ok(0)
}

pub(super) fn run(raw: &OsStr, batch: &Path) -> Result<i32> {
    let host = std::env::current_dir()?.canonicalize()?;
    let (roots, inventory) = discovery::admission(&host, raw)?;
    publication::invalidate(&host, batch)?;
    let temp = tempfile::Builder::new()
        .prefix(".produce-")
        .tempdir_in(batch)?;
    let scope = temp.path().join("scope");
    let work = temp.path().join("work");
    let lake = discovery::ordinary_lake()?;
    let code = discovery::discover(&host, roots, inventory, &scope, Some(&lake))?;
    if !policy::advance_report(code) {
        return Ok(code);
    }
    let requested = std::env::var_os("STRATALINT_LEAN_REPORT_LOG_DIR")
        .filter(|p| !p.is_empty())
        .map(|p| host.join(p))
        .unwrap_or_else(|| batch.join("report.json.logs"));
    let logs = publication::log_directory(&host, batch, &requested)?;
    // The build has a private activity log. Only aggregation appends
    // to the optional path supplied by the parent process.
    let activity = aggregate::activity_path().map(|p| host.join(p));
    if let Some(path) = &activity {
        publication::check_activity(
            &host,
            path,
            batch,
            &logs,
            STARTUP.into_iter().chain(BUILD).chain(["work.json"]),
        )?;
    }
    retain(&host, &scope.join("logs"), &logs, &STARTUP, true)?;
    let result = report::build(raw, &scope, &work, Some(&lake), || {
        publication::check_logs(&host, &logs, &BUILD)
    });
    let ok = result
        .as_ref()
        .is_ok_and(|code| policy::advance_report(*code));
    if !ok && !work.exists() {
        return result;
    }
    let retained = retain(&host, &work, &logs, &BUILD, ok);
    if !ok {
        if let Err(e) = retained {
            let _ = writeln!(io::stderr(), "could not retain report logs: {e}");
        }
        return result;
    }
    retained?;
    let selected =
        aggregate::assemble(&work, &work.join("scoped-report.zip"), activity.as_deref())?;
    let digest = publication::publish(raw, &scope, &work, batch)?;
    publication::check_logs(&host, &logs, &["work.json"])?;
    let data = observation(&host, &logs, selected)?;
    let mut saved = tempfile::NamedTempFile::new_in(&logs)?;
    discovery::line(&mut saved, &data)?;
    // PersistError owns the temporary file. Drop it here before main
    // reports the error and terminates the process with process::exit.
    saved.persist(logs.join("work.json")).map_err(|e| e.error)?;
    let mut out = io::stdout().lock();
    write!(out, "LEAN_INSPECTOR_SCOPED_WORK ")?;
    discovery::line(&mut out, &data)?;
    writeln!(
        out,
        "SCOPED_LEAN_REPORT path={} sha256={digest}",
        batch.join("report.json").display()
    )?;
    out.flush()?;
    Ok(0)
}
