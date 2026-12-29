//! The publication process owns artifact selection and acknowledgment.
//! The Actions SDK only transports individual upload and download requests.
use crate::publication_bytes::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

enum Operation {
    Build,
    Upload,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Build) == (name@.len() == 0 || name@ == "build".spec_bytes()),
    (result is Upload) == (name@ == "upload-current-products".spec_bytes()),
    (result is Refuse) == (name@.len() != 0 && name@ != "build".spec_bytes()
        && name@ != "upload-current-products".spec_bytes()),
))]
fn operation(name: &[u8]) -> Operation {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("build");
        reveal_strlit("upload-current-products");
        vstd::string::is_ascii_spec_bytes("build");
        vstd::string::is_ascii_spec_bytes("upload-current-products");
    }
    if name.is_empty() || equal_bytes(name, "build".as_bytes()) {
        Operation::Build
    } else if equal_bytes(name, "upload-current-products".as_bytes()) {
        Operation::Upload
    } else {
        Operation::Refuse
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    value@.len() > 0 && forall|i: int| 0 <= i < value@.len() ==> 48 <= #[trigger] value@[i] <= 57
)))]
fn digits(value: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= value.len(),
            forall|j: int| 0 <= j < i ==> 48 <= #[trigger] value@[j] <= 57,
        decreases value.len() - i,
    ))]
    while i < value.len() {
        if !matches!(value[i], 48..=57) {
            return false;
        }
        i += 1;
    }
    i > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == if count < 500 { count } else { 500usize },
))]
fn upload_count(count: usize) -> usize {
    if count > 500 { 500 } else { count }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (fields == 1 && id > 0),
))]
fn confirmed(fields: usize, id: u64) -> bool {
    fields == 1 && id != 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (fields == 1 && mismatch == Some(false)),
))]
fn downloaded(fields: usize, mismatch: Option<bool>) -> bool {
    fields == 1 && matches!(mismatch, Some(false))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Operation, confirmed, digits, downloaded, operation, upload_count};
    use crate::{layer_build, unique_json};
    use serde_json::{Value, json};
    use std::{
        cell::RefCell,
        env,
        ffi::OsString,
        fs,
        io::{BufRead, BufReader, Read, Write},
        path::{Path, PathBuf},
        process::{Child, ChildStdin, ChildStdout, Command, ExitCode, Stdio},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    struct Client {
        child: Child,
        input: Option<ChildStdin>,
        output: BufReader<ChildStdout>,
    }

    impl Client {
        fn start(node: &Path, script: &Path) -> Result<Self> {
            let mut child = Command::new(node)
                .arg(script)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            Ok(Self {
                input: child.stdin.take(),
                output: BufReader::new(child.stdout.take().expect("piped SDK output")),
                child,
            })
        }

        fn request(&mut self, message: &Value) -> Result<Value> {
            let input = self.input.as_mut().ok_or("closed artifact transport")?;
            let mut line = serde_json::to_vec(message)?;
            line.push(b'\n');
            input.write_all(&line)?;
            input.flush()?;
            line.clear();
            const MAX: u64 = 65536;
            let size = self
                .output
                .by_ref()
                .take(MAX + 1)
                .read_until(b'\n', &mut line)?;
            if size as u64 > MAX || line.last() != Some(&b'\n') {
                return Err("missing, oversized or incomplete artifact response".into());
            }
            unique_json::decode(&line)
        }
    }

    impl Drop for Client {
        fn drop(&mut self) {
            drop(self.input.take());
            let _ = self.child.wait();
        }
    }

    pub(crate) struct Adapter {
        node: PathBuf,
        script: PathBuf,
        client: RefCell<Option<Client>>,
    }

    impl Adapter {
        fn request(&self, message: Value) -> Result<Value> {
            let mut slot = self.client.borrow_mut();
            if slot.is_none() {
                *slot = Some(Client::start(&self.node, &self.script)?);
            }
            let client = slot.as_mut().unwrap();
            let response = client.request(&message);
            if response.is_err() {
                // A broken stream cannot acknowledge another batch. Do not
                // repeat this request, even if the server already published it.
                let _ = client.child.kill();
                slot.take();
            }
            response
        }

        pub(crate) fn download(&self, id: u64, directory: &Path, digest: &str) -> Result<()> {
            let response = self.request(json!({
                "op":"download", "id":id, "directory":directory, "digest":digest
            }))?;
            if !downloaded(
                response.as_object().map_or(0, |obj| obj.len()),
                response["digestMismatch"].as_bool(),
            ) {
                return Err(format!(
                    "progress artifact {id} failed download or digest verification"
                )
                .into());
            }
            Ok(())
        }

        pub(crate) fn upload(
            &self,
            name: &str,
            directory: &Path,
            files: [&str; 2],
            retention: u8,
        ) -> Result<u64> {
            let response = self.request(json!({
                "op":"upload", "name":name, "directory":directory, "files":files, "retention":retention
            }))?;
            receipt(&response)
        }
    }

    fn receipt(response: &Value) -> Result<u64> {
        let id = response["id"].as_u64().unwrap_or(0);
        if confirmed(response.as_object().map_or(0, |fields| fields.len()), id) {
            Ok(id)
        } else {
            Err("artifact upload was not confirmed".into())
        }
    }

    fn batch<'a>(name: &'a str, prefix: &str) -> Result<&'a str> {
        let suffix = name.strip_prefix(prefix).and_then(|s| s.strip_prefix('-'));
        suffix
            .filter(|value| {
                value.split_once('-').is_some_and(|(wave, index)| {
                    digits(wave.as_bytes()) && digits(index.as_bytes())
                })
            })
            .ok_or_else(|| "unexpected current compiler artifact name".into())
    }

    fn publish(adapter: &Adapter) -> Result<()> {
        let attempt = env::var("GITHUB_RUN_ATTEMPT")?;
        if !digits(attempt.as_bytes()) {
            return Err("invalid current workflow attempt".into());
        }
        let prefix = format!("current-omega-product-{attempt}");
        let root = PathBuf::from(env::var("CURRENT_PRODUCT_DIR")?);
        let output = env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?;
        let mut names = fs::read_dir(&root)?
            .map(|item| item.map(|entry| entry.file_name()))
            .collect::<std::io::Result<Vec<_>>>()?;
        // Match the Actions producer's UTF-16 order before applying the job cap.
        names.sort_by(|a, b| {
            a.to_string_lossy()
                .encode_utf16()
                .cmp(b.to_string_lossy().encode_utf16())
        });
        let selected = upload_count(names.len());
        let mut batches = Vec::new();
        for name in &names[..selected] {
            let name = name
                .to_str()
                .ok_or("invalid current compiler artifact name")?;
            let batch = batch(name, &prefix)?;
            match adapter.upload(
                name,
                &root.join(name),
                ["manifest.json", "compiler.tar.gz"],
                1,
            ) {
                Ok(id) => {
                    eprintln!(
                        "Current compiler artifact confirmed for Omega batch {batch}, id={id}"
                    );
                    batches.push(batch);
                }
                Err(error) => eprintln!(
                    "Current compiler artifact unavailable for Omega batch {batch}: {error}"
                ),
            }
        }
        eprintln!(
            "Current compiler products selected={selected} confirmed={} skipped={}",
            batches.len(),
            names.len() - selected
        );
        let result = format!(
            "prefix={prefix}\nbatches={}\n",
            serde_json::to_string(&batches)?
        );
        fs::OpenOptions::new()
            .create(true)
            .append(true)
            .open(output)?
            .write_all(result.as_bytes())?;
        Ok(())
    }

    fn execute(node: &Path, script: &Path) -> Result<()> {
        if !node.is_absolute() || !script.is_absolute() {
            return Err("expected absolute Node and artifact SDK paths".into());
        }
        let adapter = Adapter {
            node: node.to_owned(),
            script: script.to_owned(),
            client: RefCell::new(None),
        };
        let op = env::var_os("INPUT_OPERATION").unwrap_or_default();
        match operation(op.as_encoded_bytes()) {
            Operation::Build => layer_build::runtime::run(&adapter),
            Operation::Upload => publish(&adapter),
            Operation::Refuse => Err("unknown compiler artifact operation".into()),
        }
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let [node, script] = args else {
            eprintln!("usage: layer-action NODE ARTIFACT_SDK");
            return ExitCode::from(2);
        };
        match execute(Path::new(node), Path::new(script)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("Compiler layer action failed: {error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn only_live_operations_dispatch() {
            assert!(matches!(operation(b""), Operation::Build));
            assert!(matches!(operation(b"build"), Operation::Build));
            assert!(matches!(
                operation(b"upload-current-products"),
                Operation::Upload
            ));
            for value in ["interrupt", "changed", "upload", "build "] {
                assert!(matches!(operation(value.as_bytes()), Operation::Refuse));
            }
        }

        #[test]
        fn selected_names_bind_the_exact_attempt_and_two_decimal_parts() {
            let prefix = "current-omega-product-1";
            assert_eq!(
                batch("current-omega-product-1-02-0", prefix).unwrap(),
                "02-0"
            );
            for suffix in [
                "0-1-2", "-1-2-3", "-1-", "--", "--3", "-x-1", "-0-３", "-3-0\n",
            ] {
                assert!(batch(&format!("{prefix}{suffix}"), prefix).is_err());
            }
            assert_eq!([0, 499, 500, 501].map(upload_count), [0, 499, 500, 500]);
        }

        #[test]
        fn downloads_require_an_explicit_digest_result() {
            assert!(downloaded(1, Some(false)));
            assert!(!downloaded(2, Some(false)));
            assert!(!downloaded(1, Some(true)));
            assert!(!downloaded(1, None));
        }

        #[test]
        fn require_a_single_positive_receipt() {
            assert_eq!(receipt(&json!({"id":51})).unwrap(), 51);
            for value in [
                json!({"id":0}),
                json!({"id":-1}),
                json!({"id":"1"}),
                json!({"id":7,"error":"failed"}),
                Value::Null,
            ] {
                assert!(receipt(&value).is_err());
            }
        }
    }
}
