//! JSON-line protocol used to authorize a private filesystem stage.
#![cfg(not(verus_keep_ghost))]

use serde_json::Value;
use std::io::{BufRead, Write};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub(crate) fn receive(reader: &mut impl BufRead) -> Result<Value> {
    loop {
        let mut line = String::new();
        if reader.read_line(&mut line)? == 0 {
            return Err("cache observation stream closed".into());
        }
        let value: Value = serde_json::from_str(&line)?;
        if let Some(log) = value.get("log").and_then(Value::as_str) {
            print!("{log}");
            std::io::stdout().flush()?;
        } else {
            return Ok(value);
        }
    }
}

pub(crate) fn send(writer: &mut impl Write, value: &Value) -> Result<()> {
    serde_json::to_writer(&mut *writer, value)?;
    writeln!(writer)?;
    writer.flush()?;
    Ok(())
}
