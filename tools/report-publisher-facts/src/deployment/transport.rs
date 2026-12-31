//! GitHub operations used by the protected deployment observer.
#![cfg(not(verus_keep_ghost))]
use super::{Api, ApiFailure, Result, REPO};
use crate::child::Managed;
use serde_json::Value;
use std::{
    io::{self, Read, Seek, Write},
    process::{ChildStdout, Command, Stdio},
    thread,
    time::Duration,
};

pub(super) struct GitHub;

impl GitHub {
    // Temporary files keep stdin, stdout and diagnostics independent, including
    // large paginated job lists. Close every file when the observation ends.
    fn gh(&self, args: &[&str], body: Option<Value>, seconds: u64) -> Result<Vec<u8>> {
        let mut output = tempfile::tempfile()?;
        let mut diagnostics = tempfile::tempfile()?;
        let input = if let Some(request) = body {
            let mut stream = tempfile::tempfile()?;
            serde_json::to_writer(&mut stream, &request)?;
            stream.rewind()?;
            Stdio::from(stream)
        } else {
            Stdio::null()
        };
        let job = Managed(
            Command::new("gh")
                .arg("api")
                .args(args)
                .stdin(input)
                .stdout(output.try_clone()?)
                .stderr(diagnostics.try_clone()?)
                .spawn()?,
        );
        let status = job
            .wait_for(seconds)?
            .ok_or("GitHub observation timed out")?;
        diagnostics.rewind()?;
        let mut stderr = String::new();
        diagnostics.read_to_string(&mut stderr)?;
        if !stderr.is_empty() {
            io::stderr().lock().write_all(stderr.as_bytes())?;
        }
        if !status.success() {
            // Error text participates in the retry decision. Never copy the
            // response body or the request JSON into the retry diagnostic.
            return Err(Box::new(ApiFailure {
                stderr,
                operation: format!("{} ({status})", args[0]),
            }));
        }
        output.rewind()?;
        let mut bytes = Vec::new();
        output.read_to_end(&mut bytes)?;
        Ok(bytes)
    }
}

// Drop the transfer immediately after the manifest, even when the origin
// ignored Range. No Report bodies or private GitHub API headers are needed.
struct Prefix {
    stream: ChildStdout,
    transfer: Managed,
}

impl Read for Prefix {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let n = self.stream.read(buf)?;
        if n == 0 && !buf.is_empty() && !self.transfer.0.wait()?.success() {
            return Err(io::Error::other("Report asset transfer failed"));
        }
        Ok(n)
    }
}

impl Api for GitHub {
    fn api(&mut self, path: &str, body: Option<Value>, pages: bool) -> Result<Value> {
        let endpoint = format!("repos/{REPO}/{path}");
        let mut args = vec![endpoint.as_str()];
        if body.is_some() {
            args.extend(["--method", "POST", "--input", "-"]);
        }
        if pages {
            args.extend(["--paginate", "--slurp"]);
        }
        Ok(serde_json::from_slice(&self.gh(&args, body, 120)?)?)
    }

    fn quota(&mut self) -> Result<Value> {
        Ok(serde_json::from_slice(&self.gh(
            &["rate_limit", "--jq", ".resources.core"],
            None,
            30,
        )?)?)
    }

    fn download(&mut self, path: &str, release_asset: bool) -> Result<Vec<u8>> {
        let endpoint = format!("repos/{REPO}/{path}");
        let mut args = vec!["--allow-escape-sequences"];
        if release_asset {
            args.extend(["-H", "Accept: application/octet-stream"]);
        }
        args.push(&endpoint);
        self.gh(&args, None, 120)
    }

    fn prefix(&mut self, url: &str) -> Result<Box<dyn Read>> {
        let mut transfer = Managed(
            Command::new("curl")
                .args([
                    "--disable",
                    "--silent",
                    "--fail",
                    "--location",
                    "--proto",
                    "=https",
                    "--max-time",
                    "20",
                    "--range",
                    "0-8388607",
                    "--url",
                    url,
                ])
                .env_remove("GH_TOKEN")
                .env_remove("GITHUB_TOKEN")
                .stdin(Stdio::null())
                .stdout(Stdio::piped())
                .stderr(Stdio::null())
                .spawn()?,
        );
        let stream = transfer
            .0
            .stdout
            .take()
            .ok_or("missing Report asset stream")?;
        Ok(Box::new(Prefix { stream, transfer }))
    }

    fn sleep(&mut self, seconds: u64) {
        thread::sleep(Duration::from_secs(seconds))
    }
}
