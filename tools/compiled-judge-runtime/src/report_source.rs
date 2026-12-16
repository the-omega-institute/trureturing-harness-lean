#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (source && expected == present && (!expected || bound)),
))]
pub fn report_source(source: bool, expected: bool, present: bool, bound: bool) -> bool {
    source && expected == present && (!expected || bound)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::inputs;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::env;
    use std::fs::{self, OpenOptions};
    use std::io::{self, BufRead, BufReader, Write};
    use std::os::unix::fs::OpenOptionsExt;
    use std::path::{Path, PathBuf};
    use std::process::{Child, ChildStdout, Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // Keep the pinned Inspector's canonical row, declaration and origin checks.
    // Only the binding fields leave its process. Never import from the checkout.
    const READER: &str = r#"
    import json, sys, tempfile, zipfile
    sys.path.insert(0, sys.argv[1])
    import publication as public

    for line in sys.stdin:
        try:
            with tempfile.TemporaryDirectory() as directory:
                report = public.unpack(json.loads(line), directory, ('', '.materials.zip', '.provenance.json'))
                rows = public.validate_rows(report, public.member(report, '.materials.zip'))
                public.validate_origin(report, rows)
                row, = rows
                binding = [row['module'], row['source_path'], row['source_sha256'], row.get('utility_refutation')]
        except (KeyError, TypeError, ValueError, OSError, RuntimeError, zipfile.BadZipFile):
            binding = None
        print(json.dumps(binding), flush=True)
    "#;

    pub struct Inspector {
        child: Child,
        output: BufReader<ChildStdout>,
    }

    impl Drop for Inspector {
        fn drop(&mut self) {
            let _ = self.child.wait();
        }
    }

    impl Inspector {
        fn start() -> Result<Self> {
            let exe = env::current_exe()?.canonicalize()?;
            let directory = exe
                .parent()
                .ok_or("missing installation")?
                .join("tools/lean-inspector");
            let mut child = Command::new("python3")
                .args(["-I", "-B", "-c", READER])
                .arg(directory)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let output = BufReader::new(child.stdout.take().unwrap());
            Ok(Self { child, output })
        }

        fn read(&mut self, archive: &Path) -> Result<(String, String, String, Value)> {
            let input = self.child.stdin.as_mut().unwrap();
            writeln!(input, "{}", serde_json::to_string(archive)?)?;
            input.flush()?;
            let mut line = String::new();
            self.output.read_line(&mut line)?;
            Ok(serde_json::from_str(&line)?)
        }
    }

    fn matches_file(root: &Path, name: &str, expected: &str) -> Result<bool> {
        let mut path = root.to_owned();
        for part in name.split('/') {
            if matches!(part, "" | "." | "..") {
                return Ok(false);
            }
            path.push(part);
            if fs::symlink_metadata(&path)?.is_symlink() {
                return Ok(false);
            }
        }
        let mut file = OpenOptions::new()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        if !file.metadata()?.is_file() {
            return Ok(false);
        }
        let mut hash = Sha256::new();
        io::copy(&mut file, &mut hash)?;
        Ok(format!("sha256:{:x}", hash.finalize()) == expected)
    }

    fn claim_matches(
        root: &Path,
        name: &str,
        path: &str,
        utility: &Value,
        row: &Value,
    ) -> Result<bool> {
        if utility["resultModule"] != name || utility["modulePath"] != path {
            return Ok(false);
        }
        for (key, field) in [
            ("claimGid", "claim_gid"),
            ("claimSourcePath", "claim_source_path"),
            ("claimSourceSha256", "claim_source_sha256"),
            ("resultGid", "result_gid"),
        ] {
            if !row[field].is_string() || utility[key] != row[field] {
                return Ok(false);
            }
        }
        matches_file(
            root,
            row["claim_source_path"].as_str().unwrap(),
            row["claim_source_sha256"].as_str().unwrap(),
        )
    }

    pub fn verify(inspector: &mut Option<Inspector>, request: Value) -> Result<bool> {
        let (root, archive, name, path, utility): (PathBuf, PathBuf, String, String, Value) =
            serde_json::from_value(request)?;
        if !root.is_absolute() || !archive.is_absolute() || !inputs::report_name(&name) {
            return Ok(false);
        }
        if inspector.is_none() {
            *inspector = Some(Inspector::start()?);
        }
        let (module, source, digest, evidence) = inspector.as_mut().unwrap().read(&archive)?;
        let source_ok = name == module && path == source && matches_file(&root, &path, &digest)?;
        let expected = !utility.is_null();
        let present = !evidence.is_null();
        let bound = source_ok
            && expected
            && present
            && claim_matches(&root, &name, &path, &utility, &evidence)?;
        Ok(super::report_source(source_ok, expected, present, bound))
    }
}
