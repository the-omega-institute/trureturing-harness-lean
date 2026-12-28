//! Shared publication I/O and prebuilt Report reader encoding.
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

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

// The proof uses the standard library ordering contract. String comparison,
// ordered iteration and JSON encoding are exercised by the package tests.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
    ensures
        members@.dom() == old(members)@.dom() + names@.to_set(),
        forall|k: K| (members@.dom().contains(k) && #[trigger] members@[k]) <==>
            old(members)@.contains_pair(k, true) || (requested && names@.to_set().contains(k)),
))]
fn add_members<K: Ord>(members: &mut BTreeMap<K, bool>, names: Vec<K>, requested: bool) {
    let mut iter = names.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), iter@.1 == names@, 0 <= iter@.0 <= names@.len(),
            members@.dom() == old(members)@.dom() + names@.take(iter@.0).to_set(),
            forall|k: K| (members@.dom().contains(k) && #[trigger] members@[k]) <==>
                old(members)@.contains_pair(k, true)
                    || (requested && names@.take(iter@.0).to_set().contains(k)),
        decreases names@.len() - iter@.0,
    ))]
    loop {
        let Some(name) = iter.next() else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(names@.take(iter@.0) =~= names@); }
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let i = iter@.0 - 1;
            names@.lemma_take_succ_push(i);
            names@.take(i).lemma_push_to_set_commute(name);
        }
        let prior = members.get(&name);
        let report = requested || matches!(prior, Some(true));
        members.insert(name, report);
    }
}

// Both Report paths send already-built inputs to Lake. Every report is also
// an input, and a repeated input must not clear a report flag.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures
        result is Ok <==> reports@.len() > 0,
        result is Err ==> result->Err_0@ == "missing prebuilt reports"@,
        result is Ok ==> {
            let index = result->Ok_0@;
            &&& index.dom() == reports@.to_set() + inputs@.to_set()
            &&& forall|k: K| #[trigger] index.contains_pair(k, true) <==> reports@.contains(k)
        },
))]
fn prebuilt_members<K: Ord>(
    reports: Vec<K>,
    inputs: Vec<K>,
) -> std::result::Result<BTreeMap<K, bool>, &'static str> {
    if reports.is_empty() {
        return Err("missing prebuilt reports");
    }
    let mut members = BTreeMap::new();
    add_members(&mut members, reports, true);
    add_members(&mut members, inputs, false);
    Ok(members)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn lake_members(input: impl std::io::Read, mut out: impl std::io::Write) -> Result<()> {
    let (reports, inputs): (Vec<String>, Vec<String>) = serde_json::from_reader(input)?;
    let members = prebuilt_members(reports, inputs)?;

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
