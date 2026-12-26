//! Report-side discovery under the prebuilt guard. Never acquire the build writer here.
#![cfg(not(verus_keep_ghost))]

use crate::receipt::{Result, Snapshot};
use crate::{inventory, lake, policy, scope, writer};
use rustix::fs::{access, renameat_with, Access, RenameFlags, CWD};
use serde::Serialize;
use serde_json::{json, ser::Formatter, Value};
use std::env;
use std::ffi::OsStr;
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

// The Inspector transport has sorted object keys, spaced separators and
// uppercase surrogate pairs. Its validated inputs here contain no numbers.
struct Canonical;
impl Formatter for Canonical {
    fn write_string_fragment<W: ?Sized + Write>(&mut self, w: &mut W, s: &str) -> io::Result<()> {
        let mut start = 0;
        for (at, ch) in s.char_indices() {
            if ch.len_utf16() == 2 {
                w.write_all(&s.as_bytes()[start..at])?;
                for unit in ch.encode_utf16(&mut [0; 2]) {
                    write!(w, "\\u{unit:04X}")?;
                }
                start = at + ch.len_utf8();
            }
        }
        w.write_all(&s.as_bytes()[start..])
    }
    fn begin_array_value<W: ?Sized + Write>(&mut self, w: &mut W, first: bool) -> io::Result<()> {
        if first {
            Ok(())
        } else {
            w.write_all(b", ")
        }
    }
    fn begin_object_key<W: ?Sized + Write>(&mut self, w: &mut W, first: bool) -> io::Result<()> {
        self.begin_array_value(w, first)
    }
    fn begin_object_value<W: ?Sized + Write>(&mut self, w: &mut W) -> io::Result<()> {
        w.write_all(b": ")
    }
}
pub(super) fn line(output: impl Write, value: &Value) -> Result<()> {
    let mut file = io::BufWriter::new(output);
    value.serialize(&mut serde_json::Serializer::with_formatter(
        &mut file, Canonical,
    ))?;
    file.write_all(b"\n")?;
    file.flush()?;
    Ok(())
}

pub(super) fn save(path: &Path, value: &Value) -> Result<()> {
    line(File::create_new(path)?, value)
}

// The publication command returns one workspace document. This is distinct
// from the two lines consumed during preparation under a writer.
fn request(data: &[u8], roots: &[&str], modules: Vec<&String>) -> Result<Value> {
    let workspace = lake::parse(data)?;
    if workspace.as_object().is_none_or(|map| map.len() != 3) {
        return Err("invalid utility workspace".into());
    }
    let names: Vec<String> = serde_json::from_value(workspace["modules"].clone())?;
    if !scope::ordered(&names)
        || roots
            .iter()
            .any(|name| names.binary_search_by(|s| s.as_str().cmp(name)).is_err())
    {
        return Err("invalid utility workspace membership".into());
    }
    let utilities = workspace["utilities"]
        .as_object()
        .ok_or("expected utility map")?;
    let inputs = workspace["scope_inputs"]
        .as_object()
        .ok_or("expected scope input map")?;
    let mut rows = Vec::with_capacity(utilities.len());
    for (path, row) in utilities {
        if row["modulePath"].as_str() != Some(path) {
            return Err("utility workspace declaration path mismatch".into());
        }
        rows.push(row);
    }
    let rows = json!(rows);
    let inputs = Value::Array(
        inputs
            .iter()
            .map(|(path, names)| json!({"modulePath":path,"inputModules":names}))
            .collect(),
    );
    writer::validate_utilities(&rows, &inputs)?;
    Ok(json!({"roots":roots,"modules":modules,"utilities":rows,"utility_inputs":inputs}))
}

pub(super) fn tool(key: &str) -> Result<PathBuf> {
    let path = env::var_os(key)
        .map(PathBuf::from)
        .ok_or_else(|| format!("expected an absolute {key}"))?;
    if !path.is_absolute() || !path.is_file() || access(&path, Access::EXEC_OK).is_err() {
        return Err(format!("expected an absolute executable {key}").into());
    }
    Ok(path)
}

pub(super) fn selector() -> Result<PathBuf> {
    let path = tool("STRATALINT_LEAN_SCOPE_SELECTOR")?;
    if !path.ends_with("trureturing-scoped-report") || path.canonicalize()? != path {
        return Err("expected the pinned Inspector".into());
    }
    Ok(path)
}

// Resolve after profile and slot activation, preserving a toolchain
// shim's spelling. Reject a relative first hit instead of passing over
// it for another executable further down PATH.
pub(super) fn ordinary_lake() -> Result<PathBuf> {
    let configured = env::var_os("LAKE_BIN").unwrap_or_default();
    if !policy::search_lake(configured.len()) {
        return tool("LAKE_BIN");
    }
    let path = env::var_os("PATH").unwrap_or_else(|| "/bin:/usr/bin".into());
    env::split_paths(&path)
        .map(|dir| dir.join("lake"))
        .find(|p| p.is_file() && access(p, Access::EXEC_OK).is_ok())
        .filter(|p| p.is_absolute())
        .ok_or_else(|| "an installed Lake toolchain is required (LAKE_BIN)".into())
}

// Independent subcommands retain their strict, explicit LAKE_BIN contract.
pub(super) fn prebuilt(host: &Path, lake: Option<&Path>) -> Result<Command> {
    let mut command = Command::new(tool("TRURETURING_FROZEN_RUNTIME")?);
    command
        .arg("--host-root")
        .arg(host)
        .args(["prebuilt", "--"]);
    if let Some(path) = lake {
        command.env("LAKE_BIN", path).arg(path);
    } else {
        command.arg(tool("LAKE_BIN")?);
    }
    command.arg("-d").arg(host.join("tools/lean-inspector-reg"));
    Ok(command)
}

pub(super) fn phase(name: &str, logs: &Path, cmd: &mut Command) -> Result<i32> {
    let stdout = logs.join(format!("{name}.stdout.log"));
    let stderr = logs.join(format!("{name}.stderr.log"));
    writeln!(
        io::stderr(),
        "LEAN_INSPECTOR_PHASE phase={name} status=started"
    )?;
    let status = cmd
        .env("FULL_BUILD", "0")
        .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
        .stdin(Stdio::null())
        .stdout(File::create_new(&stdout)?)
        .stderr(File::create_new(&stderr)?)
        .status()?;
    let observed = status
        .code()
        .unwrap_or_else(|| -status.signal().unwrap_or(1));
    writeln!(
        File::create_new(logs.join(format!("{name}.exit.log")))?,
        "{observed}"
    )?;
    let code = policy::report_exit(observed);
    if code != 0 {
        let mut err = io::stderr().lock();
        for file in [&stdout, &stderr] {
            if writer::diagnostic(File::open(file)?, &mut err).is_err() {
                return Ok(code);
            }
        }
        let _ = writeln!(
            err,
            "lean-report-scoped: command failed with exit {observed}"
        );
    } else {
        writeln!(
            io::stderr(),
            "LEAN_INSPECTOR_PHASE phase={name} status=completed exit=0"
        )?;
    }
    Ok(code)
}

pub(super) fn parse_roots(raw: &OsStr) -> Result<Vec<&str>> {
    let raw = raw.to_str().ok_or("invalid roots")?;
    Ok(scope::roots(raw)?.into_iter().collect())
}

pub(super) fn registered(host: &Path, roots: &[&str]) -> Result<inventory::Inventory> {
    let registered = inventory::load(host)?;
    if !roots
        .iter()
        .all(|name| registered.modules.contains_key(*name))
    {
        return Err("scoped roots must be registered report modules".into());
    }
    Ok(registered)
}

pub(super) fn admission<'a>(
    host: &Path,
    raw: &'a OsStr,
) -> Result<(Vec<&'a str>, inventory::Inventory)> {
    let roots = parse_roots(raw)?;
    let registered = registered(host, &roots)?;
    Ok((roots, registered))
}

pub(crate) fn run(raw: &OsStr, destination: &Path) -> Result<i32> {
    let host = env::current_dir()?.canonicalize()?;
    let (roots, registered) = admission(&host, raw)?;
    discover(&host, roots, registered, destination, None)
}

pub(super) fn check_destination(destination: &Path) -> Result<()> {
    if !destination.is_absolute() || destination.try_exists()? || destination.is_symlink() {
        return Err("expected a new absolute private discovery directory".into());
    }
    Ok(())
}

pub(super) fn in_private_dir(
    destination: &Path,
    operation: impl FnOnce(&Path) -> Result<i32>,
) -> Result<i32> {
    let tmp = tempfile::Builder::new()
        .prefix(".discovery-")
        .tempdir_in(destination.parent().ok_or("missing parent")?)?;
    let dir = tmp.path().canonicalize()?;
    let logs = dir.join("logs");
    fs::create_dir(&logs)?;
    let code = operation(&dir)?;
    if code != 0 {
        return Ok(code);
    }
    renameat_with(CWD, &dir, CWD, destination, RenameFlags::NOREPLACE)?;
    let _ = tmp.keep();
    Ok(0)
}

pub(super) fn discover(
    host: &Path,
    roots: Vec<&str>,
    registered: inventory::Inventory,
    destination: &Path,
    lake: Option<&Path>,
) -> Result<i32> {
    check_destination(destination)?;
    let mut supervisor = prebuilt(host, lake)?;
    let reader = selector()?.with_file_name("trureturing-compiler-publication");
    if !reader.is_file()
        || reader.canonicalize()? != reader
        || access(&reader, Access::EXEC_OK).is_err()
    {
        return Err("expected the pinned Inspector and publication reader".into());
    }
    in_private_dir(destination, |dir| {
        let logs = dir.join("logs");
        let mut publication = Command::new(reader);
        if let Some(path) = lake {
            publication.env("LAKE_BIN", path);
        }
        for command in [&mut supervisor, &mut publication] {
            command
                .env_remove("STRATALINT_INSPECTOR_SCOPE_FILE")
                .env_remove("STRATALINT_INSPECTOR_UTILITY_INPUT");
        }
        let code = phase(
            "utility-workspace",
            &logs,
            publication.args(["report-utility-workspace", "--targets", &roots.join(" ")]),
        )?;
        if code != 0 {
            return Ok(code);
        }
        let data = fs::read(logs.join("utility-workspace.stdout.log"))?;
        let manifest = request(&data, &roots, registered.modules.keys().collect())?;
        let input = dir.join("scope-request.json");
        let output = dir.join("selected-modules.json");
        save(&input, &manifest)?;
        let mut snapshot = Snapshot::default();
        snapshot.track(&input)?;
        let code = phase(
            "scope",
            &logs,
            supervisor
                .args(["script", "run", "leanInspector/reportScope"])
                .arg(&input)
                .arg(&output),
        )?;
        if code != 0 {
            return Ok(code);
        }
        snapshot.track(&output)?;
        scope::validated(host, &roots.join(" "), &writer::read_scope(&output)?)?;
        save(&dir.join("utility-input.json"), &manifest["utilities"])?;
        snapshot.unchanged()?;
        Ok(0)
    })
}
