//! Assemble a complete report from Inspector rows and the previous publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == 1) == (requested && available),
    (result == 2) == (!requested && !available),
    (result == 0) == (requested != available)
))]
fn source(requested: bool, available: bool) -> u8 {
    if requested != available {
        0
    } else if requested {
        1
    } else {
        2
    }
}

#[cfg(not(verus_keep_ghost))]
pub use report::assemble;

#[cfg(not(verus_keep_ghost))]
mod report {
    use serde::Deserialize;
    use std::collections::{HashMap, HashSet};
    use std::fs::File;
    use std::io::{self, BufRead, BufReader, BufWriter, Read, Seek, SeekFrom, Write};
    use std::path::Path;

    const PREFIX: &[u8] = br#"{"modules": ["#;
    const SUFFIX: &[u8] = b"], \"schema\": \"stratalint-raw-lean-report-v4\"}\n";
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Plan {
        modules: Vec<String>,
        reuse: Vec<String>,
    }

    #[derive(Deserialize)]
    struct Row {
        module: String,
    }

    fn expect(input: &mut impl Read, expected: &[u8]) -> Result<()> {
        let mut actual = vec![0; expected.len()];
        input.read_exact(&mut actual)?;
        if actual != expected {
            return Err("incompatible predecessor report encoding".into());
        }
        Ok(())
    }

    // Index byte ranges only. Serde skips nested declarations and handles escaped names.
    fn index(
        input: &mut BufReader<File>,
        wanted: &HashSet<&str>,
    ) -> Result<HashMap<String, (u64, u64)>> {
        expect(input, PREFIX)?;
        let mut spans = HashMap::new();
        loop {
            let start = input.stream_position()?;
            if !input.fill_buf()?.starts_with(b"{") {
                return Err("invalid predecessor row boundary".into());
            }
            let row = Row::deserialize(&mut serde_json::Deserializer::from_reader(&mut *input))?;
            let length = input.stream_position()? - start;
            if wanted.contains(row.module.as_str())
                && spans.insert(row.module, (start, length)).is_some()
            {
                return Err("duplicate predecessor module".into());
            }
            if input.fill_buf()?.starts_with(b"]") {
                expect(input, SUFFIX)?;
                if !input.fill_buf()?.is_empty() {
                    return Err("trailing predecessor data".into());
                }
                return Ok(spans);
            }
            expect(input, b", ")?;
        }
    }

    pub fn assemble(mut input: impl BufRead, destination: &Path, previous: &Path) -> Result<()> {
        let mut line = Vec::new();
        input.read_until(b'\n', &mut line)?;
        let plan: Plan = serde_json::from_slice(&line)?;
        if plan.modules.is_empty()
            || plan.modules.windows(2).any(|w| w[0] >= w[1])
            || plan.modules.iter().any(|m| m.split('.').any(str::is_empty))
        {
            return Err("expected a nonempty ordered module inventory".into());
        }
        let wanted: HashSet<_> = plan.reuse.iter().map(String::as_str).collect();
        if wanted.len() != plan.reuse.len()
            || plan
                .reuse
                .iter()
                .any(|m| plan.modules.binary_search(m).is_err())
        {
            return Err("unexpected reused module".into());
        }
        let mut base = None;
        let mut spans = HashMap::new();
        if !wanted.is_empty() {
            let mut reader = BufReader::new(File::open(previous)?);
            spans = index(&mut reader, &wanted)?;
            base = Some(reader);
        }

        let mut temp =
            tempfile::NamedTempFile::new_in(destination.parent().ok_or("invalid output path")?)?;
        let mut output = BufWriter::new(temp.as_file_mut());
        output.write_all(PREFIX)?;
        for (i, name) in plan.modules.iter().enumerate() {
            if i > 0 {
                output.write_all(b", ")?;
            }
            let span = spans.remove(name);
            match super::source(wanted.contains(name.as_str()), span.is_some()) {
                1 => {
                    let (start, len) = span.ok_or("missing predecessor row")?;
                    let reader = base.as_mut().ok_or("missing predecessor")?;
                    reader.seek(SeekFrom::Start(start))?;
                    if io::copy(&mut reader.take(len), &mut output)? != len {
                        return Err("truncated predecessor report".into());
                    }
                }
                2 => {
                    line.clear();
                    input.read_until(b'\n', &mut line)?;
                    let bytes = line
                        .strip_suffix(b"\n")
                        .ok_or("missing changed module row")?;
                    if !bytes.starts_with(b"{")
                        || !bytes.ends_with(b"}")
                        || serde_json::from_slice::<Row>(bytes)?.module != *name
                    {
                        return Err(format!("invalid changed row for {name}").into());
                    }
                    output.write_all(bytes)?;
                }
                _ => return Err(format!("predecessor lacks requested module {name}").into()),
            }
        }
        if !input.fill_buf()?.is_empty() {
            return Err("unexpected extra changed row".into());
        }
        output.write_all(SUFFIX)?;
        output.flush()?;
        drop(output);
        temp.persist_noclobber(destination)?;
        Ok(())
    }
}
