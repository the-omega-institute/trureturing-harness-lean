#![cfg(not(verus_keep_ghost))]
//! Shared lookup and streaming byte verification for Report cache I/O.
use super::transport::{Failure, Remote, Result};
use crate::cache::Hit;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::io::{self, Read, Write};

pub(super) struct Location {
    pub key: String,
    pub url: String,
}

pub(super) fn lookup(
    remote: &impl Remote,
    key: &str,
    version: &str,
    restore: Option<&str>,
) -> Result<Option<Location>> {
    let mut args = json!({"key":key, "version":version});
    if let Some(prefix) = restore {
        args["restore_keys"] = json!([prefix]);
    }
    let reply = remote.rpc("GetCacheEntryDownloadURL", args)?;
    if reply["ok"] != true {
        return Ok(None);
    }
    let field = |snake: &str, camel: &str| {
        let v = if reply[snake].is_null() {
            &reply[camel]
        } else {
            &reply[snake]
        };
        v.as_str().unwrap_or_default().to_owned()
    };
    Ok(Some(Location {
        key: field("matched_key", "matchedKey"),
        url: field("signed_download_url", "signedDownloadUrl"),
    }))
}

// Never publish or install a prefix of an archive. A PUT may stop reading
// after Content-Length bytes, so check EOF on the same file handle as well.
struct Measured<R> {
    inner: R,
    sha256: Sha256,
    bytes: u64,
    limit: u64,
}

impl<R: Read> Measured<R> {
    fn new(inner: R, expected: &Hit) -> Self {
        Self {
            inner,
            sha256: Sha256::new(),
            bytes: 0,
            limit: expected.bytes,
        }
    }
    fn finish(mut self, expected: &Hit) -> Result<()> {
        if self.bytes != self.limit
            || self.inner.read(&mut [0])? != 0
            || !expected.verified(self.bytes, &format!("{:x}", self.sha256.finalize()))
        {
            Err(Failure::invalid(
                "Report cache payload differs from its protected digest or size",
            ))
        } else {
            Ok(())
        }
    }
}
impl<R: Read> Read for Measured<R> {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let len = (self.limit - self.bytes).min(buf.len() as u64) as usize;
        if len == 0 {
            return Ok(0);
        }
        let n = self.inner.read(&mut buf[..len])?;
        self.sha256.update(&buf[..n]);
        self.bytes += n as u64;
        Ok(n)
    }
}

pub(super) fn download(
    remote: &impl Remote,
    url: &str,
    expected: &Hit,
    mut output: impl Write,
) -> Result<()> {
    let mut stream = Measured::new(remote.get(url)?, expected);
    io::copy(&mut stream, &mut output)?;
    stream.finish(expected)
}
pub(super) fn upload(
    remote: &impl Remote,
    url: &str,
    expected: &Hit,
    input: impl Read,
) -> Result<()> {
    let mut stream = Measured::new(input, expected);
    remote.put(url, expected.bytes, &mut stream)?;
    stream.finish(expected)
}
