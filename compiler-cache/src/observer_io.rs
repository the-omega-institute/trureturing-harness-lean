//! Shared publication I/O and prebuilt Report reader encoding.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use serde_json::Value;
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// A close failure takes precedence even if the body write also failed.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Ok) == (frame is Ok && closed is Ok),
    closed is Err ==> result == closed,
    closed is Ok ==> result == frame,
))]
pub(crate) fn ready<E>(
    frame: std::result::Result<(), E>,
    closed: std::result::Result<(), E>,
) -> std::result::Result<(), E> {
    match closed {
        Err(error) => Err(error),
        Ok(()) => frame,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn close_file(file: std::fs::File) -> std::io::Result<()> {
    use std::os::fd::IntoRawFd;
    // SAFETY: consume the sole owner and close exactly once. The descriptor
    // may have been reused by the time a close error reaches this caller.
    unsafe { rustix::io::try_close(file.into_raw_fd()) }.map_err(Into::into)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn catch_file_limit() -> Result<()> {
    // Get EFBIG instead of a fatal SIGXFSZ so Report writers can
    // remove their temporary files without publishing partial output.
    use std::sync::{Arc, atomic::AtomicBool};
    signal_hook::flag::register(
        signal_hook::consts::SIGXFSZ,
        Arc::new(AtomicBool::new(false)),
    )?;
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(escape => ensures escape == (codepoint >= 0x7f)))]
fn needs_ascii_escape(codepoint: u32) -> bool {
    codepoint >= 0x7f
}

#[cfg(not(verus_keep_ghost))]
// Python's compact JSON encodes non-ASCII scalars as UTF-16 escape sequences.
pub(crate) fn wire_json(value: &impl serde::Serialize) -> Result<String> {
    let serialized = serde_json::to_string(value)?;
    let mut encoded = String::with_capacity(serialized.len());
    for character in serialized.chars() {
        if needs_ascii_escape(character as u32) {
            use std::fmt::Write;
            for word in character.encode_utf16(&mut [0; 2]) {
                write!(encoded, "\\u{word:04x}")?;
            }
        } else {
            encoded.push(character);
        }
    }
    Ok(encoded)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn fingerprint(value: &Value) -> Result<String> {
    Ok(format!("{:x}", Sha256::digest(wire_json(value)?)))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn digest(mut reader: impl std::io::Read) -> Result<String> {
    let mut hash = Sha256::new();
    std::io::copy(&mut reader, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Scratch(pub(crate) std::path::PathBuf);
#[cfg(not(verus_keep_ghost))]
impl Scratch {
    pub(crate) fn named(parent: &std::path::Path, prefix: &str) -> Result<Self> {
        let path = parent.join(format!("{prefix}-{}", std::process::id()));
        Ok(Self::create(&path)?)
    }
    pub(crate) fn create(path: &std::path::Path) -> std::io::Result<Self> {
        use std::os::unix::fs::DirBuilderExt;
        std::fs::DirBuilder::new().mode(0o700).create(path)?;
        Ok(Self(path.to_owned()))
    }
}
#[cfg(not(verus_keep_ghost))]
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

// Both Report paths send already-built inputs to Lake. Every requested
// report is also an input, even if it is absent from the second list.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == (requested || prior == Some(true)),
))]
fn report_member(prior: Option<bool>, requested: bool) -> bool {
    requested || matches!(prior, Some(true))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Ok) == (count > 0),
    result is Err ==> result->Err_0@ == "missing prebuilt reports"@,
))]
fn require_reports(count: usize) -> std::result::Result<(), &'static str> {
    if count == 0 {
        Err("missing prebuilt reports")
    } else {
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn lake_members(input: impl std::io::Read, mut out: impl std::io::Write) -> Result<()> {
    use std::collections::BTreeMap;
    let (reports, inputs): (Vec<String>, Vec<String>) = serde_json::from_reader(input)?;
    require_reports(reports.len())?;
    let mut members = BTreeMap::new();
    for (names, requested) in [(reports, true), (inputs, false)] {
        for name in names {
            let report = report_member(members.get(&name).copied(), requested);
            members.insert(name, report);
        }
    }

    // The reader writes stdout verbatim to members.json. Only the names use
    // the compact encoder. The document has fixed separators and no newline.
    let mut reports = Vec::new();
    let mut inputs = Vec::new();
    for (name, report) in members {
        let quoted = wire_json(&Value::String(name))?;
        if report {
            reports.push(quoted.clone());
        }
        inputs.push(quoted);
    }
    write!(
        out,
        r#"{{"reports": [{}], "inputs": [{}], "prebuilt": true}}"#,
        reports.join(", "),
        inputs.join(", ")
    )?;
    out.flush()?;
    Ok(())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::lake_members;
    use std::io::{self, Write};

    #[test]
    fn lake_members_propagates_write_and_flush_failures() {
        struct FailedFlush;
        impl Write for FailedFlush {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                Ok(bytes.len())
            }

            fn flush(&mut self) -> io::Result<()> {
                Err(io::ErrorKind::BrokenPipe.into())
            }
        }

        let input = &br#"[["A"],[]]"#[..];
        let kind =
            |error: Box<dyn std::error::Error>| error.downcast::<io::Error>().unwrap().kind();
        assert_eq!(
            kind(lake_members(input, &mut [0u8; 2][..]).unwrap_err()),
            io::ErrorKind::WriteZero
        );
        assert_eq!(
            kind(lake_members(input, FailedFlush).unwrap_err()),
            io::ErrorKind::BrokenPipe
        );
        let mut out = Vec::new();
        lake_members(input, &mut out).unwrap();
        assert_eq!(
            out,
            br#"{"reports": ["A"], "inputs": ["A"], "prebuilt": true}"#
        );
    }
}
