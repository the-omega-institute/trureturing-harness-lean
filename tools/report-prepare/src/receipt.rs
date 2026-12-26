//! Record only the executables validated in one prepared workspace session.
#![cfg(not(verus_keep_ghost))]

pub(crate) use crate::lake::{fold, input_hash, valid_hash};
use crate::{compiler, lake, link, policy};
use rustix::fs::{access, Access, Mode, OFlags};
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::fs;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdout, Command, Stdio};

pub(crate) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
const PROGRAMS: [(&str, &str); 3] = [
    ("reportWorkspace", "ReportWorkspace"),
    ("reportInspector", "Inspector"),
    (
        "inputDiscovery",
        "LeanInformationAudit.Contract.InputDiscovery",
    ),
];
const DIR: &str = ".lake/build/lean-inspector/producer";
const MEMO: &str = "report-program-hashes.json";

#[derive(Clone, Copy, PartialEq, Eq)]
struct Stamp(u64, u64, u64, i128, i128);

impl Stamp {
    fn of(path: &Path) -> io::Result<Self> {
        let m = fs::metadata(path)?;
        let nanos = |seconds: i64, sub: i64| seconds as i128 * 1_000_000_000 + sub as i128;
        Ok(Self(
            m.dev(),
            m.ino(),
            m.size(),
            nanos(m.mtime(), m.mtime_nsec()),
            nanos(m.ctime(), m.ctime_nsec()),
        ))
    }

    fn record(self, digest: &str) -> Result<Value> {
        Ok(serde_json::to_value((
            (self.0, self.1, self.2, self.3, self.4),
            digest,
        ))?)
    }
}

#[derive(Default)]
pub(crate) struct Snapshot(BTreeMap<PathBuf, Option<Stamp>>);

impl Snapshot {
    fn observe(&mut self, path: &Path, optional: bool) -> Result<Option<Stamp>> {
        let current = match Stamp::of(path) {
            Ok(st) => Some(st),
            Err(e) if optional && e.kind() == io::ErrorKind::NotFound => None,
            Err(e) => return Err(format!("{}: {e}", path.display()).into()),
        };
        if *self.0.entry(path.to_owned()).or_insert(current) != current {
            return Err(format!("changed program input: {}", path.display()).into());
        }
        Ok(current)
    }

    pub(crate) fn track(&mut self, path: &Path) -> Result<()> {
        self.required(path).map(|_| ())
    }

    pub(super) fn track_optional(&mut self, path: &Path) -> Result<()> {
        self.observe(path, true).map(|_| ())
    }

    fn required(&mut self, path: &Path) -> Result<Stamp> {
        self.observe(path, false)?
            .ok_or_else(|| "missing program input".into())
    }

    pub(super) fn retain_observations(&mut self, observations: Self) -> Result<()> {
        for (path, stamp) in observations.0 {
            if *self.0.entry(path).or_insert(stamp) != stamp {
                return Err("inconsistent cached input observations".into());
            }
        }
        Ok(())
    }

    pub(super) fn identities(&self) -> impl Iterator<Item = (u64, u64)> + '_ {
        self.0.values().flatten().map(|stamp| (stamp.0, stamp.1))
    }

    pub(crate) fn includes(&self, file: &fs::Metadata) -> bool {
        self.identities().any(|id| id == (file.dev(), file.ino()))
    }

    pub(crate) fn unchanged(&self) -> Result<()> {
        for (path, seen) in &self.0 {
            match Stamp::of(path) {
                Ok(st) if Some(st) == *seen => (),
                Err(e) if seen.is_none() && e.kind() == io::ErrorKind::NotFound => (),
                _ => return Err(format!("changed program input: {}", path.display()).into()),
            }
        }
        Ok(())
    }

    fn metadata(&mut self, path: &Path, compiler: bool) -> Result<Value> {
        self.required(path)?;
        lake::metadata(&read_file(path)?, compiler)
            .map_err(|e| format!("{}: {e}", path.display()).into())
    }

    fn executable(&mut self, path: &Path) -> Result<Value> {
        self.required(path)?;
        if !path.is_file() || access(path, Access::EXEC_OK).is_err() {
            return Err(format!("missing or non-executable program: {}", path.display()).into());
        }
        let trace = self.metadata(&path.with_extension("trace"), false)?;
        let digest = trace["outputs"]
            .as_str()
            .filter(|s| valid_hash(s))
            .ok_or("invalid program output hash")?;
        let sidecar = path.with_extension("hash");
        self.required(&sidecar)?;
        if read_file(&sidecar)? != digest.as_bytes() {
            return Err(format!("invalid program sidecar: {}", path.display()).into());
        }
        Ok(trace)
    }
}

pub(super) fn regular_file(path: &Path) -> Result<fs::File> {
    let file = fs::File::from(rustix::fs::open(
        path,
        OFlags::RDONLY | OFlags::NONBLOCK | OFlags::CLOEXEC,
        Mode::empty(),
    )?);
    if !file.metadata()?.is_file() {
        return Err(format!("expected a regular file: {}", path.display()).into());
    }
    Ok(file)
}

pub(super) fn read_file(path: &Path) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    regular_file(path)?.read_to_end(&mut out)?;
    Ok(out)
}

pub(super) struct Reader {
    child: Child,
    output: BufReader<ChildStdout>,
    waited: bool,
}

impl Drop for Reader {
    fn drop(&mut self) {
        if !self.waited {
            self.child.stdin.take();
            let _ = self.child.kill();
            let _ = self.child.wait();
        }
    }
}

impl Reader {
    pub(super) fn spawn(command: &mut Command) -> Result<Self> {
        let mut child = command
            .stdout(Stdio::piped())
            .stderr(Stdio::inherit())
            .spawn()?;
        let output = BufReader::new(child.stdout.take().unwrap());
        Ok(Self {
            child,
            output,
            waited: false,
        })
    }

    pub(super) fn output(&mut self) -> &mut BufReader<ChildStdout> {
        &mut self.output
    }
    pub(super) fn input(&mut self) -> Result<&mut std::process::ChildStdin> {
        self.child
            .stdin
            .as_mut()
            .ok_or_else(|| "expected a child input pipe".into())
    }

    fn start(root: &Path, program: &Path, mode: AccessMode) -> Result<(Self, Option<PathBuf>)> {
        let lean = std::env::var_os("LEAN")
            .filter(|s| !s.is_empty())
            .unwrap_or_else(|| "lean".into());
        let configure = |cmd: &mut Command| match mode {
            AccessMode::Read => {
                cmd.env("FULL_BUILD", "0")
                    .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
                    .env_remove("STRATALINT_INSPECTOR_SCOPE_FILE")
                    .env_remove("STRATALINT_INSPECTOR_UTILITY_INPUT");
            }
            AccessMode::Record(inputs) if !inputs.is_empty() => {
                cmd.env("FULL_BUILD", "0").envs(inputs.iter().copied());
            }
            AccessMode::Record(_) => (),
        };
        let mut lean = Command::new(lean);
        configure(&mut lean);
        let prefix = lean
            .arg("--print-prefix")
            .current_dir(root)
            .stdin(Stdio::null())
            .stderr(Stdio::inherit())
            .output()?;
        if !prefix.status.success() {
            return Err(format!("Lean prefix failed: {}", prefix.status).into());
        }
        let sysroot = PathBuf::from(std::str::from_utf8(&prefix.stdout)?.trim());
        if sysroot.as_os_str().is_empty() {
            return Err("missing Lean toolchain prefix".into());
        }
        let loader = if cfg!(target_os = "macos") {
            "DYLD_LIBRARY_PATH"
        } else {
            "LD_LIBRARY_PATH"
        };
        let mut libraries = sysroot.join("lib/lean").into_os_string();
        if let Some(previous) = std::env::var_os(loader).filter(|s| !s.is_empty()) {
            libraries.push(":");
            libraries.push(previous);
        }
        let mut workspace = Command::new(program);
        configure(&mut workspace);
        let mut reader = Self::spawn(
            workspace
                .current_dir(root)
                .arg(root.join("tools/lean-inspector-reg").canonicalize()?)
                .arg(sysroot)
                .env(loader, libraries)
                .stdin(Stdio::piped()),
        )?;
        let layout = reader.read()?;
        let _: Vec<PathBuf> = serde_json::from_value(layout["search_path"].clone())?;
        for key in ["executable", "discovery"] {
            if !matches!(layout.get(key), Some(Value::Null | Value::String(_))) {
                return Err("invalid workspace layout".into());
            }
        }
        Ok((reader, layout["discovery"].as_str().map(PathBuf::from)))
    }

    fn read(&mut self) -> Result<Value> {
        let mut line = Vec::new();
        if self.output.read_until(b'\n', &mut line)? == 0 {
            return Err("workspace reader exited before answering".into());
        }
        lake::parse(&line)
    }

    // All workspace requests already have their replies. An unsolicited
    // byte is conclusive even if the process never closes its output.
    // On failure Drop collects the reader before the caller can proceed.
    fn finish_workspace(mut self) -> Result<bool> {
        self.child.stdin.take();
        if !self.output.fill_buf()?.is_empty() {
            return Ok(false);
        }
        let status = self.child.wait()?;
        self.waited = true;
        Ok(status.success())
    }

    pub(super) fn finish(&mut self) -> Result<bool> {
        self.child.stdin.take();
        let extra = io::copy(&mut self.output, &mut io::sink())?;
        let status = self.child.wait()?;
        self.waited = true;
        Ok(status.success() && extra == 0)
    }
}

enum AccessMode<'a> {
    Read,
    Record(&'a [(&'a str, &'a Path)]),
}

pub(crate) struct Session {
    pub root: PathBuf,
    pub(super) snapshot: Snapshot,
    reader: Reader,
    discovery: Option<PathBuf>,
    locations: BTreeMap<String, Value>,
    pub(super) scoped: BTreeMap<String, crate::compiled::Header>,
}

impl Session {
    // A reader has no commit operation. Only record() keeps the memo records.
    pub(super) fn read_only() -> Result<Self> {
        Ok(open_checked(AccessMode::Read, Snapshot::default())?.session)
    }
    // Only the direct producer consumes layout.discovery. Resolve the
    // workspace spelling against the same program admitted by open_checked.
    pub(super) fn discovery_program(&mut self) -> Result<PathBuf> {
        let path = self
            .discovery
            .as_deref()
            .ok_or("missing prepared input discovery")?
            .to_path_buf();
        let admitted = self.root.join(DIR).join("bin/inputDiscovery");
        let physical = admitted.canonicalize()?;
        if path.canonicalize()? != physical {
            return Err("workspace selected a different input discovery program".into());
        }
        self.track(&path)?;
        self.track(&admitted)?;
        Ok(physical)
    }

    pub(super) fn finish_read(self) -> Result<()> {
        // A failed live check drops and collects the child immediately.
        let live = self.snapshot.unchanged();
        let collected = live.is_ok() && self.reader.finish_workspace()?;
        let final_snapshot = self.snapshot.unchanged();
        if !policy::complete_read(live.is_ok(), collected, final_snapshot.is_ok()) {
            live?;
            final_snapshot?;
            return Err("workspace reader failed at completion".into());
        }
        Ok(())
    }
    pub(super) fn observe_location(&mut self, name: &str, location: Value) -> Result<()> {
        if let Some(original) = self.locations.get(name) {
            if original != &location {
                return Err(
                    format!("module location changed during scope selection: {name}").into(),
                );
            }
        } else {
            self.locations.insert(name.to_owned(), location);
        }
        Ok(())
    }
    pub fn query(&mut self, value: Value) -> Result<Value> {
        let input = self
            .reader
            .child
            .stdin
            .as_mut()
            .ok_or("closed workspace reader")?;
        writeln!(input, "{value}")?;
        input.flush()?;
        self.reader.read()
    }
    pub fn track(&mut self, path: &Path) -> Result<()> {
        self.snapshot.track(path)
    }
    pub fn metadata(&mut self, path: &Path, compiler: bool) -> Result<Value> {
        self.snapshot.metadata(path, compiler)
    }
    pub fn lookup(&mut self, name: &str) -> Result<Value> {
        if let Some(location) = self.locations.get(name) {
            return Ok(location.clone());
        }
        let value = self.query(json!(["lookup", name]))?;
        if !value["workspace"].is_boolean() {
            return Err(format!("invalid workspace location: {name}").into());
        }
        self.locations.insert(name.to_owned(), value.clone());
        Ok(value)
    }
    pub fn olean(&mut self, name: &str) -> Result<PathBuf> {
        let value = self.lookup(name)?;
        let path = value["olean"]
            .as_str()
            .ok_or_else(|| format!("missing compiled module: {name}"))?;
        Ok(Path::new(path).canonicalize()?)
    }
    pub fn hashes(
        &mut self,
        binaries: &[PathBuf],
        texts: &[PathBuf],
    ) -> Result<(Vec<String>, Vec<String>)> {
        for path in binaries.iter().chain(texts) {
            self.track(path)?;
        }
        let (a, b): (Vec<String>, Vec<String>) =
            serde_json::from_value(self.query(json!(["hashes", binaries, texts]))?)?;
        if a.len() != binaries.len()
            || b.len() != texts.len()
            || !a.iter().chain(&b).all(|h| valid_hash(h))
        {
            return Err("incorrect workspace file hashes".into());
        }
        for path in binaries.iter().chain(texts) {
            self.track(path)?;
        }
        Ok((a, b))
    }
}

fn memo_bytes(entries: &BTreeMap<&str, Value>) -> Result<Vec<u8>> {
    // Exactly two fixed ASCII keys, decimal file identities and lowercase
    // hex strings. Preserve the Inspector's sorted, single-space JSON dialect.
    let encoded = serde_json::to_string(entries)?;
    Ok((encoded.replace(',', ", ").replace(':', ": ") + "\n").into_bytes())
}

/// A checked workspace owns the open reader and the original observations.
/// Opening it may consult the memo but never creates or replaces one.
struct CheckedWorkspace {
    session: Session,
    records: BTreeMap<&'static str, Value>,
    verified: usize,
}

fn open_checked(mode: AccessMode, mut snapshot: Snapshot) -> Result<CheckedWorkspace> {
    let root = std::env::current_dir()?.canonicalize()?;
    let dir = root.join(DIR);
    let bin = dir.join("bin");
    let memo = dir.join(MEMO);
    let old = read_file(&memo)
        .ok()
        .and_then(|b| lake::parse(&b).ok())
        .unwrap_or(Value::Null);
    snapshot.required(&root.join("lean-toolchain"))?;
    let workspace = bin.join("reportWorkspace");
    let bootstrap = snapshot.executable(&workspace)?;
    let digest = lake::bootstrap(&read_file(&workspace)?);
    snapshot.required(&workspace)?;
    if !policy::program_matched(true, false, bootstrap["outputs"] == digest) {
        return Err("workspace reader bytes differ from their Lake trace".into());
    }
    let (reader, discovery) = Reader::start(&root, &workspace, mode)?;
    let mut session = Session {
        root,
        snapshot,
        reader,
        discovery,
        locations: BTreeMap::new(),
        scoped: BTreeMap::new(),
    };
    let (configs, overrides): (Vec<PathBuf>, PathBuf) =
        serde_json::from_value(session.query(json!(["configuration-files"]))?)?;
    for path in configs {
        session.track(&path)?;
    }
    session.snapshot.observe(&overrides, true)?;
    let imports = compiler::verify(&mut session, &PROGRAMS.map(|(_, module)| module))?;
    let mut records = BTreeMap::new();
    let mut verified = 0;
    for (name, module) in PROGRAMS {
        let path = bin.join(name);
        let trace = if name == "reportWorkspace" {
            bootstrap.clone()
        } else {
            session.snapshot.executable(&path)?
        };
        let deps = imports
            .get(module)
            .ok_or("missing verified program imports")?;
        link::verify(&mut session, name, module, &path, deps, &trace)?;
        if name != "reportWorkspace" {
            let expected = trace["outputs"]
                .as_str()
                .ok_or("missing executable digest")?;
            let record = session.snapshot.required(&path)?.record(expected)?;
            let cached = old.get(name) == Some(&record);
            let fresh =
                !cached && session.hashes(std::slice::from_ref(&path), &[])?.0[0] == expected;
            if !policy::program_matched(false, cached, fresh) {
                return Err(format!("program bytes differ from their Lake trace: {name}").into());
            }
            records.insert(name, record);
        }
        verified += 1;
    }
    let stable = session.snapshot.unchanged();
    if !policy::checked_programs(verified, records.len(), stable.is_ok()) {
        stable?;
        return Err("incomplete prepared workspace".into());
    }
    Ok(CheckedWorkspace {
        session,
        records,
        verified,
    })
}

pub(crate) fn record(inputs: &[(&str, &Path)], snapshot: Snapshot) -> Result<()> {
    let CheckedWorkspace {
        session,
        records,
        verified,
    } = open_checked(AccessMode::Record(inputs), snapshot)?;
    let dir = session.root.join(DIR);
    let memo = dir.join(MEMO);
    // The writer closes the reader before the final stability check.
    // A change while the child is exiting must still prevent publication.
    let reader_success = session.reader.finish_workspace()?;
    let mut pending = tempfile::Builder::new()
        .prefix("report-program-hashes.json.")
        .tempfile_in(&dir)?;
    pending.write_all(&memo_bytes(&records)?)?;
    pending.flush()?;
    let stable = session.snapshot.unchanged();
    if !policy::publish_programs(verified, records.len(), reader_success, stable.is_ok()) {
        stable?;
        return Err("incomplete prepared program verification".into());
    }
    // PersistError owns the temporary file. Release it here, before the
    // CLI exits with the I/O error and skips destruction of its arguments.
    pending.persist(&memo).map_err(|failure| failure.error)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn optional_override_creation_and_replacement_invalidate_snapshot() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("package-overrides.json");
        let mut absent = Snapshot::default();
        assert!(absent.observe(&path, true)?.is_none());
        absent.unchanged()?;
        fs::write(&path, b"[]")?;
        assert!(absent.unchanged().is_err());
        let mut present = Snapshot::default();
        present.required(&path)?;
        let next = dir.path().join("replacement");
        fs::write(&next, b"[]")?;
        fs::rename(next, &path)?;
        assert!(present.required(&path).is_err());
        assert!(present.unchanged().is_err());
        let mut restored = Snapshot::default();
        restored.required(&path)?;
        restored.unchanged()?;
        Ok(())
    }

    #[test]
    fn memo_preserves_nanoseconds_order_and_spacing() -> Result<()> {
        let stamp = Stamp(
            42,
            1,
            5,
            1_724_000_001_999_999_999,
            1_724_000_002_000_000_001,
        );
        let record = stamp.record("aaaabbbbccccdddd")?;
        let entries = BTreeMap::from([
            ("reportInspector", record.clone()),
            ("inputDiscovery", record),
        ]);
        let bytes = memo_bytes(&entries)?;
        assert_eq!(bytes, b"{\"inputDiscovery\": [[42, 1, 5, 1724000001999999999, 1724000002000000001], \"aaaabbbbccccdddd\"], \"reportInspector\": [[42, 1, 5, 1724000001999999999, 1724000002000000001], \"aaaabbbbccccdddd\"]}\n");
        Ok(())
    }
}
