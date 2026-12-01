mod policy;

use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, Write};
use std::process::{Command, ExitCode, Stdio};

type Error = Box<dyn std::error::Error>;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    rows: BTreeMap<String, Value>,
    catalogs: BTreeMap<String, Vec<Value>>,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
struct Pin {
    name: String,
    size: u64,
    sha256: String,
}

#[derive(Serialize)]
struct Inventory<'a> {
    expected: &'a [Pin],
    assets: &'a [Value],
}

fn compare(expected: &[Pin], assets: &[Value]) -> Result<Vec<String>, Error> {
    let mut child = Command::new("chrono-host-release")
        .arg("match-release-assets")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let input = child.stdin.take().ok_or("missing matcher stdin")?;
    let sent = serde_json::to_writer(input, &Inventory { expected, assets });
    let result = child.wait_with_output()?;
    if !result.status.success() {
        return Err(format!("release asset comparison failed: {}", result.status).into());
    }
    sent?;
    Ok(serde_json::from_slice(&result.stdout)?)
}

#[derive(Deserialize)]
struct Shard<'a> {
    version: &'a str,
    asset: &'a str,
    bytes: u64,
    sha256: &'a str,
}

impl Shard<'_> {
    fn pin(&self) -> Pin {
        Pin {
            name: self.asset.to_owned(),
            size: self.bytes,
            sha256: self.sha256.to_owned(),
        }
    }
}

// Different logical shards can refer to the same filename. Submit each distinct
// length/digest once, keeping conflicting claims in separate matcher requests.
fn batches(pins: &BTreeSet<Pin>) -> Vec<Vec<Pin>> {
    let mut result: Vec<Vec<Pin>> = Vec::new();
    let mut counts = BTreeMap::new();
    for pin in pins {
        let round = counts.entry(&pin.name).or_insert(0);
        if *round == result.len() {
            result.push(Vec::new());
        }
        result[*round].push(pin.clone());
        *round += 1;
    }
    result
}

fn confirm(request: Request) -> Result<BTreeMap<String, Value>, Error> {
    let mut releases: BTreeMap<&str, BTreeSet<Pin>> = BTreeMap::new();
    for row in request.rows.values() {
        let shard = Shard::deserialize(row)?;
        releases
            .entry(shard.version)
            .or_default()
            .insert(shard.pin());
    }
    let mut confirmed = BTreeMap::new();
    for (version, pins) in releases {
        let assets = request
            .catalogs
            .get(version)
            .ok_or_else(|| format!("missing catalog observation for {version}"))?;
        let mut identities = BTreeMap::new();
        for batch in batches(&pins) {
            let mut selected: BTreeSet<_> = BTreeSet::new();
            for name in compare(&batch, assets)? {
                if !selected.insert(name) {
                    return Err("release matcher returned a duplicate name".into());
                }
            }
            for pin in &batch {
                if selected.remove(&pin.name)
                    && identities.insert(pin.name.clone(), pin.clone()).is_some()
                {
                    return Err(
                        "release matcher confirmed conflicting identities for one asset".into(),
                    );
                }
            }
            if !selected.is_empty() {
                return Err("release matcher returned a name outside the request".into());
            }
        }
        confirmed.insert(version.to_owned(), identities);
    }

    let mut result = BTreeMap::new();
    for (key, row) in request.rows {
        let shard = Shard::deserialize(&row)?;
        let receipt = confirmed
            .get(shard.version)
            .and_then(|assets| assets.get(shard.asset));
        if receipt.is_some_and(|pin| {
            policy::matches_claim(
                shard.bytes,
                shard.sha256.as_bytes(),
                pin.size,
                pin.sha256.as_bytes(),
            )
        }) {
            result.insert(key, row);
        }
    }
    Ok(result)
}

fn run() -> Result<(), Error> {
    if std::env::args_os().len() != 1 {
        return Err("usage: trureturing-cache-inventory < request.json".into());
    }
    let result = confirm(serde_json::from_reader(io::stdin().lock())?)?;
    let mut out = io::stdout().lock();
    serde_json::to_writer(&mut out, &result)?;
    writeln!(out)?;
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("cache inventory: {error}");
            ExitCode::from(2)
        }
    }
}
