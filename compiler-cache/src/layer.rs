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

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (requested != 0 && received == requested),
))]
fn acknowledged(requested: u64, received: u64) -> bool {
    requested > 0 && requested == received
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Operation, acknowledged, confirmed, digits, downloaded, operation, upload_count};
    use crate::{layer_build, unique_json};
    use serde_json::{Value, json};
    use std::{
        cell::RefCell,
        env,
        ffi::OsString,
        fs,
        io::{self, BufRead, BufReader, Read, Write},
        path::{Path, PathBuf},
        process::{Child, ChildStdin, ChildStdout, Command, ExitCode, Stdio},
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    const TRANSFER_TIMEOUT: Duration = Duration::from_secs(900);
    const SHUTDOWN_TIMEOUT: Duration = Duration::from_secs(2);

    // Both directions share one deadline, including fragmented replies.
    fn transfer<T>(until: Instant, mut attempt: impl FnMut() -> io::Result<T>) -> io::Result<T> {
        loop {
            if Instant::now() >= until {
                return Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    "artifact transport timed out",
                ));
            }
            match attempt() {
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => {
                    std::thread::sleep(Duration::from_millis(2))
                }
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                result => return result,
            }
        }
    }

    fn reply(output: &mut impl BufRead, until: Instant, seq: u64) -> Result<Value> {
        const MAX: usize = 65536;
        let mut line = Vec::new();
        transfer(until, || {
            let capacity = MAX + 1 - line.len();
            output
                .by_ref()
                .take(capacity as u64)
                .read_until(b'\n', &mut line)
        })?;
        if line.len() > MAX || line.last() != Some(&b'\n') {
            return Err("missing, oversized or incomplete artifact response".into());
        }
        let mut answer = unique_json::decode(&line)?;
        let received = answer
            .as_object_mut()
            .and_then(|o| o.remove("seq"))
            .and_then(|v| v.as_u64())
            .unwrap_or(0);
        if !acknowledged(seq, received) {
            return Err(format!("artifact response mismatch for request {seq}").into());
        }
        Ok(answer)
    }

    fn reap(child: &mut Child, until: Instant) {
        while Instant::now() < until {
            match child.try_wait() {
                Ok(Some(_)) => return,
                Ok(None) => std::thread::sleep(Duration::from_millis(2)),
                Err(_) => break,
            }
        }
        let _ = child.kill();
        let _ = child.wait();
    }

    struct Client {
        seq: u64,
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
            let this = Self {
                seq: 0,
                input: child.stdin.take(),
                output: BufReader::new(child.stdout.take().expect("piped SDK output")),
                child,
            };
            use rustix::fs::{OFlags, fcntl_setfl};
            fcntl_setfl(
                this.input.as_ref().expect("piped SDK input"),
                OFlags::NONBLOCK,
            )?;
            fcntl_setfl(this.output.get_ref(), OFlags::NONBLOCK)?;
            Ok(this)
        }

        fn request(&mut self, mut message: Value) -> Result<Value> {
            let until = Instant::now() + TRANSFER_TIMEOUT;
            self.seq = self
                .seq
                .checked_add(1)
                .ok_or("artifact sequence exhausted")?;
            message["seq"] = json!(self.seq);
            let input = self.input.as_mut().ok_or("closed artifact transport")?;
            let mut line = serde_json::to_vec(&message)?;
            line.push(b'\n');
            let mut bytes = line.as_slice();
            while !bytes.is_empty() {
                let n = transfer(until, || input.write(bytes))?;
                if n == 0 {
                    return Err("closed artifact transport".into());
                }
                bytes = &bytes[n..];
            }
            reply(&mut self.output, until, self.seq)
        }
    }

    impl Drop for Client {
        fn drop(&mut self) {
            drop(self.input.take());
            reap(&mut self.child, Instant::now() + SHUTDOWN_TIMEOUT);
        }
    }

    enum Session {
        Idle,
        Open(Client),
        Broken,
    }

    pub(crate) struct Adapter {
        node: PathBuf,
        script: PathBuf,
        client: RefCell<Session>,
    }

    impl Adapter {
        fn request(&self, message: Value) -> Result<Value> {
            let mut slot = self.client.borrow_mut();
            if matches!(*slot, Session::Idle) {
                *slot = Session::Broken;
                *slot = Session::Open(Client::start(&self.node, &self.script)?);
            }
            let Session::Open(client) = &mut *slot else {
                return Err("artifact transport is unavailable".into());
            };
            let response = client.request(message);
            if response.is_err() {
                // No acknowledgment after loss of framing can be trusted.
                // Valid SDK error replies still allow the next optional batch.
                *slot = Session::Broken;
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
            client: RefCell::new(Session::Idle),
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
        fn only_the_current_reply_may_confirm_a_request() {
            let mut input = &b"{\"seq\":1,\"id\":3}\n{\"seq\":1,\"id\":3}\n"[..];
            let until = Instant::now() + Duration::from_secs(10);
            assert_eq!(reply(&mut input, until, 1).unwrap(), json!({"id":3}));
            assert!(reply(&mut input, until, 2).is_err());
            for bytes in [
                r#"{"id":3}"#,
                r#"{"seq":0}"#,
                r#"{"seq":"2"}"#,
                r#"{"seq":1,"seq":2}"#,
            ] {
                assert!(reply(&mut format!("{bytes}\n").as_bytes(), until, 2).is_err());
            }
            assert!(reply(&mut &b"{\"seq\":2}"[..], until, 2).is_err());
            assert!(reply(&mut &[b' '; 65537][..], until, 2).is_err());
        }

        #[test]
        fn stalled_upload_and_partial_reply_share_a_deadline() {
            use rustix::fs::{OFlags, fcntl_setfl};
            let (reader, mut writer) = io::pipe().unwrap();
            fcntl_setfl(&reader, OFlags::NONBLOCK).unwrap();
            fcntl_setfl(&writer, OFlags::NONBLOCK).unwrap();
            writer.write_all(b"{\"seq\":1").unwrap();
            let mut output = BufReader::new(reader);
            let result =
                reply(&mut output, Instant::now() + Duration::from_millis(25), 1).unwrap_err();
            assert_eq!(
                result.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::TimedOut
            );
            let block = [0; 4096];
            while let Ok(n) = writer.write(&block) {
                assert_ne!(n, 0);
            }
            assert_eq!(
                transfer(Instant::now() + Duration::from_millis(25), || writer
                    .write(&block))
                .unwrap_err()
                .kind(),
                io::ErrorKind::TimedOut
            );
        }

        #[test]
        fn sdk_wait_is_bounded_after_stdin_closes() {
            const MOCK: &str = "LAYER_STALLED_SDK_TEST";
            if env::var_os(MOCK).is_some() {
                std::thread::sleep(Duration::from_secs(20));
                return;
            }
            let mut child = Command::new(env::current_exe().unwrap())
                .args([
                    "--exact",
                    "layer::runtime::tests::sdk_wait_is_bounded_after_stdin_closes",
                ])
                .env_clear()
                .env(MOCK, "1")
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .spawn()
                .unwrap();
            reap(&mut child, Instant::now() + Duration::from_millis(100));
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(child.try_wait().unwrap().unwrap().signal(), Some(9));
        }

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
