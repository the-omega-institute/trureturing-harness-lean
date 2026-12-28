//! Bind the ordinary report to its selected scope and actual statement bytes.
#![cfg(not(verus_keep_ghost))]

use crate::aggregate::{self, MATERIALS, RAW};
use crate::receipt::{Reader, Result};
use crate::{inspector_directory, inspector_material, inspector_origin, policy, writer};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::io::{BufRead, Read, Write};
use std::path::Path;
use std::process::{Command, Stdio};

fn selector(path: &Path) -> Command {
    let mut child = Command::new(path);
    child.env_remove("STRATALINT_LEAN_PRODUCER_DLL");
    child
}

pub(super) fn check(dir: &Path, program: &Path, current: &Value, origins: &Value) -> Result<()> {
    let ids = aggregate::identities(current)?;
    let archive = writer::read_scope(&dir.join(MATERIALS))?;
    let mut materials = inspector_directory::open(&archive, false)?;
    let mut used = BTreeSet::new();
    let mut verifier = Reader::spawn(
        selector(program)
            .arg("--verify-captured-rows")
            .stdin(Stdio::piped()),
    )?;
    let input = verifier.input()?;
    serde_json::to_writer(&mut *input, &json!({"utilities":current["utilities"]}))?;
    input.write_all(b"\n")?;
    serde_json::to_writer(&mut *input, &ids)?;
    input.write_all(b"\n")?;
    input.flush()?;
    let mut rows = Reader::spawn(
        selector(program)
            .args(["--read-canonical-report", "--"])
            .arg(dir.join(RAW))
            .arg("stratalint-scoped-lean-report-v2")
            .stdin(Stdio::null()),
    )?;
    let mut reply = Vec::with_capacity(9);
    for id in &ids {
        let name = id["module"].as_str().ok_or("missing expected module")?;
        let origin = serde_json::to_vec(&origins[name])?;
        // Reconstruct the single-module envelope for the production digest.
        // Keep the exact canonical row for the captured-row protocol.
        let mut raw = b"{\"modules\": [".to_vec();
        let start = raw.len();
        if rows.output().read_until(b'\n', &mut raw)? == 0 || raw.pop() != Some(b'\n') {
            return Err("incomplete scoped report row".into());
        }
        let end = raw.len();
        raw.extend_from_slice(b"], \"schema\": \"stratalint-raw-lean-report-v4\"}\n");
        let (row, _) = inspector_origin::source_row(&raw, &origin)?;
        if ["module", "source_path", "source_sha256", "imports"]
            .iter()
            .any(|k| row[*k] != id[*k])
        {
            return Err("scoped module binding mismatch".into());
        }
        let source = row["source_path"].as_str().ok_or("missing source")?;
        for decl in row["declarations"]
            .as_array()
            .ok_or("missing declarations")?
        {
            let hash = decl["type_sha256"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .ok_or("invalid type digest")?;
            let key = format!("sha256/{hash}");
            let mut entry = materials.by_name(&key)?;
            let link = (entry.external_attributes() >> 16) & 0o170000 == 0o120000;
            if !policy::material_member(
                entry.is_dir(),
                link,
                entry.encrypted(),
                aggregate::local_name(&archive, entry.header_start(), &key)?,
            ) {
                return Err("invalid scoped statement member".into());
            }
            // Even when another declaration referenced this address the
            // statement identity still depends on this path, kind and key.
            inspector_material::validate(&mut entry, source, decl)?;
            used.insert(key);
        }
        let input = verifier.input()?;
        input.write_all(b"{\"row\":")?;
        input.write_all(&raw[start..end])?;
        input.write_all(b",\"missing_material\":false,\"origin\":")?;
        input.write_all(&origin)?;
        input.write_all(b"}\n")?;
        input.flush()?;
        // Stop at LF even on a short rejection. A verifier may be waiting
        // for the next request and will not close its side of the pipe.
        reply.clear();
        let replies = verifier.output();
        replies.by_ref().take(9).read_until(b'\n', &mut reply)?;
        if reply != b"accepted\n" || !replies.buffer().is_empty() {
            return Err("scoped row rejected".into());
        }
    }
    // A late error from either process invalidates all prior acknowledgements.
    let complete = rows.finish()?;
    let verified = verifier.finish()?;
    if !policy::rows_complete(used.len(), materials.len(), complete, verified) {
        return Err("incomplete scoped rows or unreferenced materials".into());
    }
    Ok(())
}
