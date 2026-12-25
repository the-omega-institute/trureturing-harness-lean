use crate::{policy, Result};
use serde::de::{value::MapAccessDeserializer, MapAccess, Visitor};
use serde::{Deserialize, Deserializer};
use serde_json::json;
use std::{
    ffi::OsString,
    fmt::{self, Write as _},
    io::{self, Write},
    marker::PhantomData,
    path::Path,
    process::{Command, Output},
};

// Serde's derived structs also accept positional arrays. Accounting records need
// field names, and the original map must reach the struct to detect duplicates.
pub(super) struct Named<T>(pub T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Named<T> {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
        struct Object<T>(PhantomData<T>);

        impl<'de, T: Deserialize<'de>> Visitor<'de> for Object<T> {
            type Value = Named<T>;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object")
            }

            fn visit_map<A: MapAccess<'de>>(
                self,
                map: A,
            ) -> std::result::Result<Named<T>, A::Error> {
                T::deserialize(MapAccessDeserializer::new(map)).map(Named)
            }
        }

        decoder.deserialize_map(Object(PhantomData))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Balance {
    limit: u32,
    remaining: u32,
}

pub(super) fn run(args: &[OsString]) -> Result<()> {
    let [plan, batch, timer, allocation, destination] = args else {
        return Err("expected charge PLAN BATCH TIMER ALLOCATION DESTINATION".into());
    };
    record_usage(
        crate::origin::read_origin(Path::new(plan))?,
        batch.to_str().ok_or("invalid batch identifier")?,
        timer.as_ref(),
        allocation.as_ref(),
        destination.as_ref(),
        Command::output,
    )
}

pub(super) fn record_usage(
    (origin, attempt): (crate::origin::Origin, u64),
    batch: &str,
    timer: &Path,
    allocation: &Path,
    destination: &Path,
    execute: impl FnOnce(&mut Command) -> io::Result<Output>,
) -> Result<()> {
    let result = execute(
        Command::new("chrono-ci")
            .args(["budget-seconds", "charge"])
            .arg(timer)
            .arg("7200")
            .arg(allocation),
    )?;
    if !result.status.success() {
        return Err(format!(
            "invalid remaining Omega compute time: {}",
            String::from_utf8_lossy(&result.stderr).trim()
        )
        .into());
    }
    let Named(balance): Named<Balance> = serde_json::from_slice(&result.stdout)?;
    if !policy::admit_usage_balance(balance.remaining, balance.limit) {
        return Err("invalid Omega charge response".into());
    }
    let record = json!({"attempt": attempt, "batch": batch, "limit": balance.limit,
                        "plan": origin.plan, "plan_attempt": origin.attempt,
                        "remaining": balance.remaining, "repository": origin.repository,
                        "run": origin.run, "sha": origin.sha});
    write_receipt(destination, &record)
}

pub(super) fn write_receipt(destination: &Path, record: &serde_json::Value) -> Result<()> {
    let parent = destination
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut staged = tempfile::NamedTempFile::new_in(parent)?;
    // Existing receipts escape non-printable ASCII and Unicode as UTF-16 code units.
    let mut encoded = String::new();
    for unit in serde_json::to_string(record)?.encode_utf16() {
        if unit < 0x7f {
            encoded.push(char::from(unit as u8));
        } else {
            write!(encoded, "\\u{unit:04x}")?;
        }
    }
    encoded.push('\n');
    staged.write_all(encoded.as_bytes())?;
    staged.persist(destination)?;
    Ok(())
}
