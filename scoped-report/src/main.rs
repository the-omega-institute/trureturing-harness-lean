#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
mod facts;
#[cfg(not(verus_keep_ghost))]
mod json_input;
mod policy;

#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// The writer finishes its temporary report only after every requested row
/// has matched. A writer error still propagates before publication.
pub fn finish_scope<T, F: FnOnce() -> T>(request: &[Vec<u8>], observed: &[Vec<u8>], finish: F)
    -> (output: Option<T>)
    requires policy::exact_scope(request@, observed@) ==> finish.requires(()),
    ensures output.is_some() == policy::exact_scope(request@, observed@),
        output.is_some() ==> finish.ensures((), output.unwrap()),
{
    if policy::complete_scope(request, observed) { Some(finish()) } else { None }
}
}

#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize};
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::fs::File;
#[cfg(not(verus_keep_ghost))]
use std::io::{self, BufRead, BufReader, BufWriter, Write};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct Identity {
    module: String,
    source_path: String,
    source_sha256: String,
    imports: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
fn encode(row: &Identity) -> Result<Vec<u8>, serde_json::Error> {
    serde_json::to_vec(row)
}

#[cfg(not(verus_keep_ghost))]
fn assemble(request: &Path, destination: &Path, schema: &str) -> Result<(), Box<dyn Error>> {
    let request: Vec<Identity> = serde_json::from_reader(BufReader::new(File::open(request)?))?;
    if request
        .windows(2)
        .any(|pair| pair[0].module >= pair[1].module)
    {
        return Err("requested modules must be distinct and sorted".into());
    }
    let expected = request.iter().map(encode).collect::<Result<Vec<_>, _>>()?;
    let mut observed = Vec::with_capacity(expected.len());
    let mut scratch =
        tempfile::NamedTempFile::new_in(destination.parent().unwrap_or(Path::new(".")))?;
    {
        let mut writer = BufWriter::new(scratch.as_file_mut());
        writer.write_all(b"{\"modules\": [")?;
        // Inspector supplies one canonical JSON row per line. Preserve its declaration bytes.
        for line in io::stdin().lock().lines() {
            let line = line?;
            if observed.len() >= expected.len() {
                return Err("extra scoped report row".into());
            }
            observed.push(encode(&serde_json::from_str(&line)?)?);
            if observed.len() > 1 {
                writer.write_all(b", ")?;
            }
            writer.write_all(line.as_bytes())?;
        }
        let finished = finish_scope(&expected, &observed, || {
            writeln!(writer, "], \"schema\": \"{schema}\"}}")?;
            writer.flush()
        });
        finished.ok_or("incomplete or mismatched scoped report membership")??;
    }
    scratch.persist(destination)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let result = match args.as_slice() {
        [command, manifest, scope, utilities, build] if command == "protected-facts" => {
            facts::select(
                Path::new(manifest),
                Path::new(scope),
                Path::new(utilities),
                Path::new(build),
            )
            .and_then(|plan| {
                serde_json::to_writer(io::stdout().lock(), &plan)?;
                Ok(())
            })
        }
        [command, request, output] if command == "assemble-protected" => assemble(
            Path::new(request),
            Path::new(output),
            "stratalint-scoped-lean-report-facts-v1",
        ),
        [request, output] => assemble(
            Path::new(request),
            Path::new(output),
            "stratalint-scoped-lean-report-v2",
        ),
        _ => Err("usage: trureturing-scoped-report REQUEST OUTPUT < canonical-rows.jsonl".into()),
    };
    if let Err(error) = result {
        eprintln!("scoped report: {error}");
        std::process::exit(2);
    }
}
