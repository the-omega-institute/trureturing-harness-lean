#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == 16 && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn lake_hash(key: &[u8]) -> bool {
    if key.len() != 16 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= key.len(),
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] key@[j] <= 57 || 97 <= key@[j] <= 102),
        decreases key.len() - i,
    ))]
    while i < key.len() {
        let c = key[i];
        if !(48 <= c && c <= 57 || 97 <= c && c <= 102) {
            return false;
        }
        i += 1;
    }
    true
}

// Lake returns one hash per staged file in key order, followed by one
// status per local trace. Never apply a partial answer to the checkout.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (
        readings.len() == expected.len() + local
        && forall|i: int| 0 <= i < expected.len() ==>
            (#[trigger] expected@[i])@ == readings@[i]@
    ),
    match result {
        Some(bad) => bad.len() == local && (forall|j: int| 0 <= j < local ==>
            #[trigger] bad@[j] == (readings@[expected.len() + j]@ != "valid".spec_bytes())),
        None => true,
    },
))]
fn reconcile(expected: &[&[u8]], local: usize, readings: &[&[u8]]) -> Option<Vec<bool>> {
    use crate::inspector_rows::equal_bytes;
    if readings.len() < expected.len() || readings.len() - expected.len() != local {
        return None;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= expected.len(), readings.len() == expected.len() + local,
            forall|k: int| 0 <= k < i ==> (#[trigger] expected@[k])@ == readings@[k]@,
        decreases expected.len() - i,
    ))]
    while i < expected.len() {
        if !equal_bytes(expected[i], readings[i]) {
            return None;
        }
        i += 1;
    }
    let mut bad = Vec::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant bad.len() <= local, readings.len() == expected.len() + local,
            forall|k: int| 0 <= k < bad.len() ==>
                #[trigger] bad@[k] == (readings@[expected.len() + k]@ != "valid".spec_bytes()),
        decreases local - bad.len(),
    ))]
    while bad.len() < local {
        let status = readings[expected.len() + bad.len()];
        bad.push(!equal_bytes(status, "valid".as_bytes()));
    }
    Some(bad)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{inputs, report_shard::InstallMask};
    use serde::de::{Deserialize, Deserializer, Error as _, MapAccess, SeqAccess, Visitor};
    use serde_json::{json, Value};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::fs;
    use std::io::{self, BufRead, BufReader, Write};
    use std::path::{Path, PathBuf};
    use std::process::{Child, ChildStdout, Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Names = BTreeSet<String>;
    type Hashes = BTreeMap<String, String>;

    pub struct Reader {
        root: PathBuf,
        child: Child,
        output: BufReader<ChildStdout>,
    }

    impl Drop for Reader {
        fn drop(&mut self) {
            let _ = self.child.wait();
        }
    }

    impl Reader {
        // Drop waits for this child. Do not let a cancelled exchange or
        // installation leave it waiting on a pipe after its owner exits.
        pub(crate) fn stop(&mut self) {
            let _ = self.child.kill();
        }

        fn start(root: PathBuf, mask: Option<&InstallMask>) -> Result<Self> {
            let package = std::env::current_exe()?.canonicalize()?;
            let script = package
                .parent()
                .ok_or("missing runtime")?
                .join("tools/scripts/worktree/ModuleArtifactHashes.lean");
            if !script.is_file() {
                return Err("missing packaged Lake hash reader".into());
            }
            let mut command = Command::new("lean");
            if let Some(mask) = mask {
                mask.restore_in_child(&mut command);
            }
            let mut child = command
                .current_dir(&root)
                .arg("--run")
                .arg(script)
                .arg("--stream")
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let output = BufReader::new(child.stdout.take().unwrap());
            Ok(Self {
                root,
                child,
                output,
            })
        }

        fn readings(&mut self, request: Value, mask: Option<&InstallMask>) -> Result<Vec<String>> {
            let input = self.child.stdin.as_mut().unwrap();
            let mut line = Vec::new();
            if let Some(mask) = mask {
                // Only our ends of the two private pipes are nonblocking.
                // Preserve partial writes and partial lines across polls.
                use rustix::fs::{fcntl_getfl, fcntl_setfl, OFlags};
                use std::os::fd::{AsFd, AsRawFd};
                let output = self.output.get_ref();
                for pipe in [input.as_fd(), output.as_fd()] {
                    fcntl_setfl(pipe, fcntl_getfl(pipe)? | OFlags::NONBLOCK)?;
                }
                let mut data = serde_json::to_vec(&request)?;
                data.push(b'\n');
                let mut rest = data.as_slice();
                while !rest.is_empty() {
                    let n = exchange(mask, input.as_raw_fd(), libc::POLLOUT, || input.write(rest))?;
                    if n == 0 {
                        return Err(io::Error::from(io::ErrorKind::WriteZero).into());
                    }
                    rest = &rest[n..];
                }
                exchange(mask, output.as_raw_fd(), libc::POLLIN, || {
                    self.output.read_until(b'\n', &mut line)
                })?;
            } else {
                writeln!(input, "{request}")?;
                input.flush()?;
                self.output.read_until(b'\n', &mut line)?;
            }
            Ok(serde_json::from_slice(&line)?)
        }
    }

    fn exchange(
        mask: &InstallMask,
        fd: std::os::fd::RawFd,
        events: libc::c_short,
        mut operation: impl FnMut() -> io::Result<usize>,
    ) -> io::Result<usize> {
        let mut pipe = libc::pollfd {
            fd,
            events,
            revents: 0,
        };
        loop {
            mask.check()?;
            match operation() {
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => (),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                result => return result,
            }
            // SAFETY: one initialized pollfd for the owned reader pipe.
            if unsafe { libc::poll(&mut pipe, 1, 25) } < 0 {
                let e = io::Error::last_os_error();
                if e.kind() != io::ErrorKind::Interrupted {
                    return Err(e);
                }
            }
        }
    }

    pub fn read(reader: &mut Option<Reader>, request: Value) -> Result<Value> {
        read_with_mask(reader, request, None)
    }

    pub(crate) fn read_with_mask(
        reader: &mut Option<Reader>,
        request: Value,
        mask: Option<&InstallMask>,
    ) -> Result<Value> {
        let (root, stage, live, expected, local, invalid): (
            PathBuf,
            PathBuf,
            PathBuf,
            Hashes,
            Vec<String>,
            Names,
        ) = serde_json::from_value(request)?;
        let hashes: Vec<_> = expected.into_iter().collect();
        Ok(json!(read_ordered(
            reader, root, &stage, &live, &hashes, local, invalid, mask
        )?))
    }

    pub(crate) fn read_ordered(
        reader: &mut Option<Reader>,
        root: PathBuf,
        stage: &Path,
        live: &Path,
        expected: &[(String, String)],
        local: Vec<String>,
        mut invalid: Names,
        mask: Option<&InstallMask>,
    ) -> Result<Names> {
        if !root.is_absolute()
            || !stage.is_absolute()
            || !live.is_absolute()
            || !expected
                .iter()
                .map(|(name, _)| name)
                .chain(&local)
                .all(|name| inputs::report_name(name))
        {
            return Err("invalid report hash request".into());
        }
        if expected.is_empty() && local.is_empty() {
            return Ok(invalid);
        }
        let paths = |dir: &Path, name: &str, suffix: &str| {
            dir.join("lean-inspector/modules")
                .join(format!("{name}.zip{suffix}"))
        };
        let request = json!({
            "files": expected.iter().map(|(n,_)|paths(stage,n,"")).collect::<Vec<_>>(),
            "traces": expected.iter().map(|(n,_)|paths(stage,n,".trace")).collect::<Vec<_>>(),
            "localTraces": local.iter().map(|n|paths(live,n,".trace")).collect::<Vec<_>>()
        });
        let values = artifact_readings(reader, root, request, mask)?;
        let hashes: Vec<_> = expected.iter().map(|(_, h)| h.as_bytes()).collect();
        let readings: Vec<_> = values.iter().map(String::as_bytes).collect();
        let bad = super::reconcile(&hashes, local.len(), &readings)
            .ok_or("Lake artifact hash mismatch")?;
        for (name, rejected) in local.into_iter().zip(bad) {
            if rejected {
                invalid.insert(name);
            }
        }
        Ok(invalid)
    }

    pub(crate) fn artifact_readings(
        reader: &mut Option<Reader>,
        root: PathBuf,
        request: Value,
        mask: Option<&InstallMask>,
    ) -> Result<Vec<String>> {
        // A failed exchange discards the stream. The next archive starts fresh.
        let mut stream = match reader.take() {
            Some(stream) if stream.root == root => stream,
            _ => Reader::start(root, mask)?,
        };
        let values = stream.readings(request, mask).inspect_err(|_| {
            if mask.is_some() {
                stream.stop();
            }
        })?;
        *reader = Some(stream);
        Ok(values)
    }

    // A plain JSON Value would discard repeated keys, including keys in nested diagnostics.
    struct Unique(Value);

    impl<'de> Deserialize<'de> for Unique {
        fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
            d.deserialize_any(TraceVisitor)
        }
    }

    struct TraceVisitor;

    impl<'de> Visitor<'de> for TraceVisitor {
        type Value = Unique;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("JSON with unique object keys")
        }
        fn visit_bool<E>(self, v: bool) -> std::result::Result<Unique, E> {
            Ok(Unique(v.into()))
        }
        fn visit_i64<E>(self, v: i64) -> std::result::Result<Unique, E> {
            Ok(Unique(v.into()))
        }
        fn visit_u64<E>(self, v: u64) -> std::result::Result<Unique, E> {
            Ok(Unique(v.into()))
        }
        fn visit_f64<E>(self, v: f64) -> std::result::Result<Unique, E> {
            Ok(Unique(v.into()))
        }
        fn visit_str<E>(self, v: &str) -> std::result::Result<Unique, E> {
            Ok(Unique(v.into()))
        }
        fn visit_unit<E>(self) -> std::result::Result<Unique, E> {
            Ok(Unique(Value::Null))
        }
        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> std::result::Result<Unique, A::Error> {
            let mut items = vec![];
            while let Some(Unique(v)) = seq.next_element()? {
                items.push(v);
            }
            Ok(Unique(Value::Array(items)))
        }
        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<Unique, A::Error> {
            let mut rows = serde_json::Map::new();
            while let Some((key, Unique(v))) = map.next_entry()? {
                if rows.insert(key, v).is_some() {
                    return Err(A::Error::custom("duplicate trace key"));
                }
            }
            Ok(Unique(Value::Object(rows)))
        }
    }

    pub(crate) fn staged_trace(
        directory: &Path,
        name: &str,
        bytes: &[u8],
        trusted: bool,
    ) -> Result<(Value, Option<String>)> {
        let Unique(published) = serde_json::from_slice(bytes)?;
        let dep = published["depHash"]
            .as_str()
            .ok_or("invalid dependency hash")?;
        if trusted {
            return Ok((published, None));
        }
        let hash = published["outputs"]
            .as_str()
            .and_then(|v| v.strip_suffix(".zip"))
            .ok_or("invalid trace output")?;
        if !super::lake_hash(hash.as_bytes())
            || !super::lake_hash(dep.as_bytes())
            || hash.as_bytes() != fs::read(directory.join(format!("{name}.zip.hash")))?
        {
            return Err("invalid Lake report hash".into());
        }
        let hash = hash.to_owned();
        Ok((published, Some(hash)))
    }

    pub(crate) fn identity(row: &Value) -> [Value; 3] {
        ["schemaVersion", "depHash", "outputs"].map(|key| row[key].clone())
    }

    pub(crate) fn matches_trace(live: &[u8], published: &[Value; 3]) -> bool {
        serde_json::from_slice::<Unique>(live)
            .is_ok_and(|Unique(row)| row.is_object() && &identity(&row) == published)
    }

    pub fn inspect(request: Value) -> Result<Value> {
        let (stage, root, names, trusted): (PathBuf, PathBuf, Names, bool) =
            serde_json::from_value(request)?;
        let mut hashes = Hashes::new();
        let mut local = Vec::new();
        let mut invalid = Names::new();
        let directory = root.join("lean-inspector/modules");
        if root.is_symlink() || root.join("lean-inspector").is_symlink() || directory.is_symlink() {
            return Err("unsafe trace directory".into());
        }
        for name in names {
            if !inputs::report_name(&name) {
                return Err("invalid trace name".into());
            }
            let trace = format!("{name}.zip.trace");
            let path = directory.join(&trace);
            if path.is_symlink() {
                return Err("unsafe trace".into());
            }
            let exists = path.is_file();
            if trusted && !exists {
                continue;
            }
            let staged = stage.join("lean-inspector/modules");
            let bytes = fs::read(staged.join(&trace))?;
            let (published, hash) = staged_trace(&staged, &name, &bytes, trusted)?;
            if let Some(hash) = hash {
                hashes.insert(name.clone(), hash);
            }
            if exists {
                let live = fs::read(path)?;
                if !trusted || live != bytes {
                    local.push(name.clone());
                }
                if !matches_trace(&live, &identity(&published)) {
                    invalid.insert(name);
                }
            }
        }
        Ok(json!([hashes, local, invalid]))
    }
}
