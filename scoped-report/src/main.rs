mod facts;
mod json_input;
mod policy;

use serde::{Deserialize, Serialize};
use std::error::Error;
use std::fs::File;
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::Path;

#[derive(Deserialize, Serialize)]
struct Identity {
    module: String,
    source_path: String,
    source_sha256: String,
    imports: Vec<String>,
}

fn encode(row: &Identity) -> Result<Vec<u8>, serde_json::Error> {
    serde_json::to_vec(row)
}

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
        if !policy::complete_scope(&expected, &observed) {
            return Err("incomplete or mismatched scoped report membership".into());
        }
        writeln!(writer, "], \"schema\": \"{schema}\"}}")?;
        writer.flush()?;
    }
    scratch.persist(destination)?;
    Ok(())
}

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
