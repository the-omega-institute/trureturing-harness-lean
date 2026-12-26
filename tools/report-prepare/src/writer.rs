//! Inner scoped build. The parent owns its installation and both locks until exit.
#![cfg(not(verus_keep_ghost))]

use crate::policy::{after, Phase};
use crate::receipt::{self, Result, Snapshot};
use crate::{inventory, lake, prepare, scope};
use rustix::fs::{open, Mode, OFlags};
use serde_json::{json, Value};
use std::ffi::OsStr;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Seek, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const SCOPE: &str = "STRATALINT_INSPECTOR_SCOPE_FILE";
const UTILITY: &str = "STRATALINT_INSPECTOR_UTILITY_INPUT";

fn tool(key: &str) -> Result<Command> {
    let path = std::env::var_os(key)
        .map(PathBuf::from)
        .filter(|path| path.is_absolute())
        .ok_or_else(|| format!("expected an absolute {key}"))?;
    let mut cmd = Command::new(path);
    cmd.env("FULL_BUILD", "0")
        .env_remove(SCOPE)
        .env_remove(UTILITY)
        .stdin(Stdio::null());
    Ok(cmd)
}

// Both streams can exceed pipe capacity. On failure the scope phase replays
// stdout before stderr. On success only the publication phase consumes stdout.
pub(super) fn capture(cmd: &mut Command, stdout: &mut File) -> io::Result<i32> {
    let mut stderr = tempfile::tempfile()?;
    let status = cmd
        .stdout(stdout.try_clone()?)
        .stderr(stderr.try_clone()?)
        .status()?;
    stdout.rewind()?;
    if !status.success() {
        stderr.rewind()?;
        let mut err = io::stderr().lock();
        // The outer cache owner reads text. Preserve the failed child's
        // status even if its diagnostics contain invalid UTF-8 or CRLF.
        for stream in [stdout, &mut stderr] {
            // The child has already failed. A closed diagnostic pipe must
            // not replace its status with a second failure or a panic.
            if diagnostic(stream, &mut err).is_err() {
                return Ok(prepare::code(status));
            }
        }
    }
    Ok(prepare::code(status))
}

pub(super) fn diagnostic(stream: impl io::Read, err: &mut impl Write) -> io::Result<()> {
    let mut input = BufReader::new(stream);
    let mut line = Vec::new();
    while input.read_until(b'\n', &mut line)? != 0 {
        let text = String::from_utf8_lossy(&line);
        if text.contains('\r') {
            err.write_all(text.replace("\r\n", "\n").replace('\r', "\n").as_bytes())
        } else {
            err.write_all(text.as_bytes())
        }?;
        line.clear();
    }
    Ok(())
}

pub(super) fn validate_utilities(utilities: &Value, inputs: &Value) -> Result<()> {
    const FIELDS: [&str; 9] = [
        "modulePath",
        "claimGid",
        "claimModule",
        "claimSelector",
        "claimSourcePath",
        "claimSourceSha256",
        "resultGid",
        "resultModule",
        "resultSelector",
    ];
    let present = |field: &Value| field.as_str().is_some_and(|s| !s.is_empty());
    for row in utilities.as_array().ok_or("expected a utility array")? {
        if !row.as_object().is_some_and(|o| o.len() == FIELDS.len())
            || !FIELDS.iter().all(|key| present(&row[*key]))
        {
            return Err("incomplete authoritative utility input".into());
        }
    }
    for row in inputs.as_array().ok_or("expected a utility scope array")? {
        let modules: Vec<String> = serde_json::from_value(row["inputModules"].clone())?;
        if !row.as_object().is_some_and(|o| o.len() == 2)
            || !present(&row["modulePath"])
            || !scope::ordered(&modules)
            || !modules.iter().all(|name| scope::module_name(name))
        {
            return Err("invalid authoritative utility scope input".into());
        }
    }
    Ok(())
}

pub(super) fn utility_input(
    file: &File,
    saved: &Path,
    scope: Option<&Path>,
) -> Result<(Value, Value)> {
    let mut reader = BufReader::new(file);
    let mut first = Vec::new();
    let mut second = Vec::new();
    reader.read_until(b'\n', &mut first)?;
    reader.read_until(b'\n', &mut second)?;
    if !first.ends_with(b"\n") || second.is_empty() || !reader.fill_buf()?.is_empty() {
        return Err("expected exactly two utility documents".into());
    }
    let utilities = lake::parse(&first)?;
    let inputs = lake::parse(&second)?;
    validate_utilities(&utilities, &inputs)?;
    File::create_new(saved)?.write_all(&first)?;
    if let Some(path) = scope {
        File::create_new(path)?.write_all(&second)?;
    }
    Ok((utilities, inputs))
}

pub(super) fn read_scope(path: &Path) -> Result<File> {
    let file = File::from(open(
        path,
        OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    )?);
    if !file.metadata()?.is_file() {
        return Err("expected a regular scope file".into());
    }
    Ok(file)
}

pub(crate) fn run(request: &OsStr) -> Result<i32> {
    let host = std::env::current_dir()?.canonicalize()?;
    let request = request.to_str().ok_or("invalid scope roots")?;
    let roots: Vec<_> = scope::roots(request)?.into_iter().collect();
    let inventory = inventory::load(&host)?;
    if !roots
        .iter()
        .all(|root| inventory.modules.contains_key(*root))
    {
        return Err("scoped roots must be registered report modules".into());
    }
    let mut publication = tool("TRURETURING_COMPILER_PUBLICATION")?;
    let workspace = host.join("tools/lean-inspector-reg");
    let mut lake = tool("LAKE_BIN")?;
    let path = Path::new(lake.get_program());
    if !path.is_file() || rustix::fs::access(path, rustix::fs::Access::EXEC_OK).is_err() {
        return Err(format!("expected an executable LAKE_BIN: {}", path.display()).into());
    }
    lake.arg("-d").arg(&workspace);
    let mut selector = tool("STRATALINT_LEAN_SCOPE_SELECTOR")?;

    let temporary = tempfile::Builder::new()
        .prefix("lean-scope-prepare.")
        .tempdir()?;
    let dir = temporary.path().canonicalize()?;
    let manifest = dir.join("scope-request.json");
    let output = dir.join("selected-modules.json");
    let utility = dir.join("utility.stdout.log");
    let inputs = [(SCOPE, output.as_path()), (UTILITY, utility.as_path())];
    let mut snapshot = Snapshot::default();
    let mut targets = Vec::new();
    let mut phase = Phase::Utility;
    loop {
        let code = match phase {
            Phase::Utility => {
                let mut stream = tempfile::tempfile()?;
                let code = capture(
                    publication.args([
                        "lean-utility-input",
                        "--with-scope",
                        "--targets",
                        &roots.join(" "),
                    ]),
                    &mut stream,
                )?;
                if code == 0 {
                    let (utilities, utility_inputs) = utility_input(&stream, &utility, None)?;
                    snapshot.track(&utility)?;
                    let modules: Vec<_> = inventory.modules.keys().collect();
                    serde_json::to_writer(
                        File::create_new(&manifest)?,
                        &json!({
                            "roots":roots, "modules":modules, "utilities":utilities, "utility_inputs":utility_inputs
                        }),
                    )?;
                }
                code
            }
            Phase::Discovery => {
                let mut log = tempfile::tempfile()?;
                capture(
                    lake.args(["script", "run", "leanInspector/reportScope"])
                        .arg(&manifest)
                        .arg(&output),
                    &mut log,
                )?
            }
            Phase::Selector => {
                snapshot.track(&output)?;
                let (result, selected) =
                    scope::select(&host, request, &mut selector, read_scope(&output)?)?;
                targets = selected;
                prepare::code(result.status)
            }
            Phase::Build => {
                snapshot.unchanged()?;
                let status = tool("LAKE_BIN")?
                    .arg("-d")
                    .arg(&workspace)
                    .args([
                        "--log-level=error",
                        "build",
                        "leanInspector/inputDiscovery",
                        "leanInspector/reportInspector",
                        "leanInspector/reportWorkspace",
                    ])
                    .args(&targets)
                    .envs(inputs)
                    .status()?;
                prepare::code(status)
            }
            Phase::Record => {
                snapshot.unchanged()?;
                receipt::record(&inputs, snapshot)?;
                return Ok(0);
            }
            Phase::Failed(code) => return Ok(code),
        };
        phase = after(phase, code);
    }
}
