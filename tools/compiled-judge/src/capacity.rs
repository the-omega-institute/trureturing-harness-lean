//! The parent owns the scratch directory, process group and both locks.
#![cfg(not(verus_keep_ghost))]
use crate::policy::{self, Side};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Cursor, Read};
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};
use std::{env, fmt, fs};
use trureturing_compiler_cache::typed;
use zip::ZipArchive;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const PREFIX: &str = "LeanInformationAuditRegTests.NativeCapacity";
const BUILD: &str = ".lake/build/lean-inspector";

#[derive(Debug)]
pub(crate) struct ChildFailure(pub u8, String);
impl fmt::Display for ChildFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (exit {})", self.1, self.0)
    }
}
impl std::error::Error for ChildFailure {}

// Keep Lake and discovery in the driver's process group. A regular file
// avoids blocking on inherited pipes. The launcher settles the entire group.
fn execute(cmd: &mut Command, scratch: &Path) -> Result<String> {
    let program = cmd.get_program().to_string_lossy().into_owned();
    let stdout = scratch.join("stdout");
    let start = Instant::now();
    let mut child = cmd
        .stdout(fs::File::create(&stdout)?)
        .spawn()
        .map_err(|e| {
            ChildFailure(
                policy::launch_failure(e.kind() == io::ErrorKind::NotFound),
                format!("{program}: {e}"),
            )
        })?;
    loop {
        if start.elapsed() >= Duration::from_secs(120) {
            let _ = child.kill();
            child.wait()?;
            return Err(ChildFailure(124, format!("{program} timed out")).into());
        }
        if let Some(status) = child.try_wait()? {
            let code = policy::child_status(
                status.code().map(|n| n as u8),
                status.signal().map(|n| n as u8),
            );
            if code != 0 {
                return Err(ChildFailure(code, program).into());
            }
            return Ok(fs::read_to_string(stdout)?);
        }
        std::thread::sleep(Duration::from_millis(10));
    }
}

fn utf8(path: &Path) -> Result<String> {
    Ok(path
        .to_str()
        .ok_or("invalid UTF-8 in Inspector path")?
        .to_owned())
}

struct Fixture {
    root: PathBuf,
    sources: BTreeSet<String>,
    rows: BTreeMap<Side, [String; 6]>,
}

impl Fixture {
    fn prepare(host: &Path, root: PathBuf) -> Result<Self> {
        fs::create_dir(&root)?;
        // BSD printenv accepts a single name. Do not dump the full environment.
        let query = |name: &str| {
            execute(
                Command::new("lake")
                    .current_dir(host)
                    .env("PWD", host)
                    .args(["-d", "tools/lean-inspector-reg", "env", "printenv", name]),
                &root,
            )
        };
        let search = query("LEAN_PATH")?;
        let search = search.strip_suffix('\n').unwrap_or(&search);
        if !policy::lean_value(!search.is_empty(), !search.contains(['\n', '\r'])) {
            return Err("invalid Reg LEAN_PATH".into());
        }
        let paths = env::join_paths(env::split_paths(search).map(|p| host.join(p)))?;
        let sysroot = query("LEAN_SYSROOT")?;
        let sysroot = sysroot.strip_suffix('\n').unwrap_or(&sysroot);
        if !policy::lean_value(
            Path::new(sysroot).is_absolute(),
            !sysroot.contains(['\n', '\r']),
        ) {
            return Err("invalid Reg LEAN_SYSROOT".into());
        }
        // Lean.findSysroot otherwise invokes lean through the private PATH.
        env::set_var("LEAN_SYSROOT", sysroot);
        env::set_var("LEAN_PATH", paths);
        // The launcher binds the selected executable in a private sibling.
        // Discovery and Inspector have absolute paths and need no other bins.
        let writer = root
            .parent()
            .ok_or("invalid runtime scratch")?
            .join("writer");
        env::set_var("PATH", env::join_paths([writer])?);
        env::set_var("PWD", &root);
        env::set_var("TMPDIR", &root);
        let bin = host.join(BUILD).join("producer/bin");
        let discovery = bin.join("inputDiscovery");
        let inspector = bin.join("reportInspector");
        let inputs = root.join(BUILD).join("judge-inputs");
        fs::create_dir_all(&inputs)?;
        let mut sources = BTreeSet::new();
        let mut copy = |path: &str| -> Result<()> {
            let dest = root.join(path);
            fs::create_dir_all(dest.parent().unwrap())?;
            fs::copy(host.join(path), dest)?;
            sources.insert(path.to_owned());
            Ok(())
        };
        let dir = format!("tools/lean-inspector/{}", PREFIX.replace('.', "/"));
        copy("tools/lean-inspector/Inspector.lean")?;
        copy(&format!("{dir}/Source.lean"))?;
        let mut rows = BTreeMap::new();
        for side in [
            Side::Left,
            Side::Right,
            Side::ConflictRight,
            Side::SharedRight,
        ] {
            let label = policy::label(side);
            let module = format!("{PREFIX}.{label}");
            let source = format!("{dir}/{label}.lean");
            copy(&source)?;
            let olean = host
                .join(BUILD)
                .join("reg/lib/lean")
                .join(format!("{}.olean", module.replace('.', "/")));
            if !fs::symlink_metadata(&olean).is_ok_and(|m| m.is_file()) {
                return Err(format!("missing regular {}", olean.display()).into());
            }
            execute(
                Command::new(&discovery)
                    .current_dir(&root)
                    .arg(&module)
                    .arg(&olean)
                    .arg(inputs.join(format!("{module}.json"))),
                &root,
            )?;
            typed::projection(&root, &module)?;
            let utility = root.join(format!("{label}.json"));
            fs::write(
                &utility,
                serde_json::to_vec(&json!({"source_path":source, "utilities":[]}))?,
            )?;
            fs::write(root.join(format!("{label}.json.sources.json")), b"[]")?;
            rows.insert(
                side,
                [
                    utf8(&root)?,
                    module,
                    utf8(&root.join(source))?,
                    utf8(&utility)?,
                    utf8(&inspector)?,
                    utf8(&root.join(format!("{label}.zip")))?,
                ],
            );
        }
        Ok(Self {
            root,
            sources,
            rows,
        })
    }

    fn check(&self) -> Result<()> {
        policy::drive((None, None), |case, (mut distinct, mut shared)| {
            let start = Instant::now();
            let (first, second, split, collision) = policy::request(case);
            let rows: Vec<_> = [Some(first), second]
                .into_iter()
                .flatten()
                .map(|s| self.rows[&s].clone())
                .collect();
            if !collision {
                // A missing publication must never reuse an earlier success.
                for row in &rows {
                    match fs::remove_file(&row[5]) {
                        Ok(()) => (),
                        Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                        Err(e) => return Err(e.into()),
                    }
                }
            }
            let files = || {
                rows.iter()
                    .map(|r| fs::read(&r[5]))
                    .collect::<io::Result<Vec<_>>>()
            };
            let previous = collision.then(files).transpose()?;
            let stderr = self.root.join("inspector.stderr");
            fs::write(&stderr, b"")?;
            env::set_var("STRATALINT_INSPECTOR_CHILD_STDERR", &stderr);
            let mut trace = Trace::default();
            let result = typed::produce(
                &self.root,
                &self.sources,
                rows.clone(),
                split,
                |check, index, status| trace.observe(check, index, status, &stderr),
            );
            let exit_one = result
                .as_ref()
                .is_err_and(|e| e.to_string() == "raw.reader_failed:exit=1");
            if !collision || !exit_one {
                if let Err(e) = &result {
                    return Err(format!("{case:?}: {e}").into());
                }
            }
            let output = files()?;
            if !policy::outcome(
                collision,
                result.is_ok(),
                exit_one,
                trace.diagnostic,
                previous.as_ref() == Some(&output),
            ) || !trace.valid(split, collision)
            {
                return Err(
                    format!("invalid Inspector result, index or publication for {case:?}").into(),
                );
            }
            for entry in fs::read_dir(self.root.join(BUILD))? {
                let name = entry?.file_name();
                if name.as_encoded_bytes().starts_with(b".partition.")
                    || name.as_encoded_bytes().starts_with(b".inspection.")
                {
                    return Err(format!("leftover Inspector directory {name:?}").into());
                }
            }
            if !collision {
                let actual = rows
                    .iter()
                    .zip(output)
                    .map(|(row, bytes)| artifact(row, bytes))
                    .collect::<Result<Vec<_>>>()?;
                use policy::Compare::*;
                match policy::comparison(case) {
                    Single => (),
                    SaveDistinct => distinct = Some(actual),
                    SaveShared => shared = Some(actual),
                    CheckDistinct if distinct.as_ref() == Some(&actual) => (),
                    CheckShared if shared.as_ref() == Some(&actual) => (),
                    _ => {
                        return Err(
                            format!("capacity changed report or materials for {case:?}").into()
                        )
                    }
                }
            }
            eprintln!(
                "typed capacity {case:?} passed in {:.3}s",
                start.elapsed().as_secs_f64()
            );
            Ok((distinct, shared))
        })
    }
}

#[derive(Default)]
struct Trace {
    precheck: bool,
    index: Option<PathBuf>,
    before: Vec<Vec<u8>>,
    after: Vec<Vec<u8>>,
    statuses: Vec<bool>,
    diagnostic: bool,
}

impl Trace {
    fn observe(
        &mut self,
        check: bool,
        index: Option<&Path>,
        status: Option<bool>,
        log: &Path,
    ) -> Result<()> {
        if status.is_none() {
            fs::write(log, b"")?;
        }
        if check {
            if index.is_some() || self.precheck || !self.statuses.is_empty() {
                return Err("unexpected constant check".into());
            }
            self.precheck = status == Some(true);
            return Ok(());
        }
        if let Some(path) = index {
            if self.index.get_or_insert_with(|| path.to_owned()) != path {
                return Err("generated index path changed".into());
            }
            let bytes = fs::read(path)?;
            let _: Vec<(String, String)> = serde_json::from_slice(&bytes)?;
            if status.is_some() {
                self.after.push(bytes);
            } else {
                self.before.push(bytes);
            }
        }
        if let Some(ok) = status {
            self.statuses.push(ok);
            self.diagnostic = !ok
                && fs::read_to_string(log)?
                    .lines()
                    .any(|s| policy::diagnostic(s.as_bytes()));
        }
        Ok(())
    }

    fn valid(&self, split: bool, collision: bool) -> bool {
        if !split {
            return !self.precheck && self.index.is_none() && self.statuses == [!collision];
        }
        match (&self.before[..], &self.after[..], &self.statuses[..]) {
            ([a, b], [c, d], [ok1, ok2]) if self.precheck => policy::split_trace(
                collision,
                a == b"[]",
                *ok1,
                serde_json::from_slice::<Vec<(String, String)>>(c).is_ok_and(|v| !v.is_empty()),
                b == c,
                *ok2,
                b == d,
            ),
            _ => false,
        }
    }
}

fn artifact(row: &[String; 6], bytes: Vec<u8>) -> Result<(Vec<u8>, Vec<u8>)> {
    let mut zip = ZipArchive::new(Cursor::new(bytes))?;
    let mut raw = Vec::new();
    zip.by_name("raw-lean-report.json")?.read_to_end(&mut raw)?;
    let data: Value = serde_json::from_slice(&raw)?;
    let module = &data["modules"][0];
    let templates = &module["information_templates"];
    let records = templates["records"]
        .as_array()
        .ok_or("missing typed records")?;
    let source = Path::new(&row[2]).strip_prefix(&row[0])?;
    let sha = format!("sha256:{:x}", Sha256::digest(fs::read(&row[2])?));
    if !policy::evidence(
        records.len(),
        records.iter().all(|v| {
            let key = &v["key"];
            let matches = |field: &str| {
                templates[field]
                    .as_array()
                    .is_some_and(|a| a.as_slice() == std::slice::from_ref(key))
            };
            policy::occurrence(
                key["root"] == row[1],
                ["theorem", "catalog", "object_arena"]
                    .iter()
                    .all(|k| key[*k].as_str().is_some_and(|s| !s.is_empty())),
                matches("inventory"),
                matches("registered"),
            ) && policy::binding(
                v["state"] == "declared_validated",
                v["bridge_kind"] == "source-equivalence",
                v["key"]["registration_module"] == row[1],
                v["registration_source_path"] == module["source_path"],
            )
        }),
        module["module"] == row[1],
        module["source_path"] == utf8(source)?,
        module["source_sha256"] == sha,
    ) {
        return Err(format!("invalid source-bound assessment for {}", row[1]).into());
    }
    let mut materials = Vec::new();
    zip.by_name("raw-lean-report.json.materials.zip")?
        .read_to_end(&mut materials)?;
    // The batch validator has checked the material bindings. Consume every
    // member again from the published bytes, including its CRC.
    let mut nested = ZipArchive::new(Cursor::new(&materials))?;
    let declarations = module["declarations"].as_array().map_or(0, Vec::len);
    if !policy::populated(declarations, nested.len()) {
        return Err(format!("empty declarations or materials for {}", row[1]).into());
    }
    for i in 0..nested.len() {
        io::copy(&mut nested.by_index(i)?, &mut io::sink())?;
    }
    Ok((raw, materials))
}

pub(crate) fn run(host: &Path) -> Result<()> {
    let scratch = env::var_os("TRURETURING_JUDGE_SCRATCH").ok_or("missing runtime scratch")?;
    for name in [
        "STRATALINT_NATIVE_WINDOW_SCRATCH",
        "STRATALINT_NATIVE_SOURCE_ROOT",
        "STRATALINT_INSPECTOR_CHILD_STDOUT",
        "STRATALINT_INSPECTOR_CHILD_STDERR",
        "STRATALINT_INSPECTOR_MODULE_WORK",
        "STRATALINT_INSPECTOR_ACTIVITY",
        "STRATALINT_INSPECTOR_PHASES",
        "STRATALINT_NATIVE_DOTNET_CLI",
        "STRATALINT_LEAN_PRODUCER_DLL",
        "LEAN_PATH",
        "LEAN_SRC_PATH",
    ] {
        env::remove_var(name);
    }
    Fixture::prepare(host, PathBuf::from(scratch))?.check()
}
