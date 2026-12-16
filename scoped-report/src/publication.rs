use crate::{canonical, policy};
use serde_json::value::{RawValue, to_raw_value};
use std::error::Error;
use std::fs::File;
use std::io::{self, BufRead, BufReader, Read, Write};
use std::path::Path;

fn expect(reader: &mut impl Read, expected: &[u8]) -> Result<(), Box<dyn Error>> {
    let mut bytes = vec![0; expected.len()];
    reader.read_exact(&mut bytes)?;
    if !policy::same_bytes(&bytes, expected) {
        return Err("noncanonical raw report bytes".into());
    }
    Ok(())
}

// Reading one object at a time keeps a single module alive. Every separator,
// including the final LF, belongs to the published report's byte contract.
pub fn read(report: &Path, schema: &str) -> Result<(), Box<dyn Error>> {
    let mut reader = BufReader::new(File::open(report)?);
    let mut out = io::stdout().lock();
    expect(&mut reader, b"{\"modules\": [")?;
    let mut first = true;
    while !reader.fill_buf()?.starts_with(b"]") {
        if !first {
            expect(&mut reader, b", ")?;
        }
        first = false;
        if !reader.fill_buf()?.starts_with(b"{") {
            return Err("invalid report module".into());
        }
        let row = serde_json::Deserializer::from_reader(&mut reader)
            .into_iter::<Box<RawValue>>()
            .next()
            .ok_or("missing module")??;
        if !policy::same_bytes(row.get().as_bytes(), &canonical::input(&row)?) {
            return Err("noncanonical raw report row".into());
        }
        writeln!(out, "{}", row.get())?;
    }
    expect(&mut reader, b"], \"schema\": ")?;
    expect(&mut reader, &canonical::input(&to_raw_value(schema)?)?)?;
    expect(&mut reader, b"}\n")?;
    if !reader.fill_buf()?.is_empty() {
        return Err("trailing report bytes".into());
    }
    Ok(())
}
