mod canonical;
mod capture;
mod origin;
mod policy;
mod preparation;
mod provenance;
mod publication;
mod report_row;
mod utility;

use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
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

fn requested(request: &[Identity]) -> Result<Vec<Vec<u8>>, Box<dyn Error>> {
    if request
        .windows(2)
        .any(|pair| pair[0].module >= pair[1].module)
    {
        return Err("requested modules must be distinct and sorted".into());
    }
    Ok(request.iter().map(encode).collect::<Result<_, _>>()?)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProtectedRequest {
    identities: Vec<Identity>,
    roots: BTreeSet<String>,
    trusted_rows: BTreeMap<String, String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ProtectedRow {
    identity: Identity,
    digest: String,
    missing_material: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct OriginRow {
    identity: Identity,
    digest: String,
    missing_material: bool,
    origin: origin::Origin,
    utility_refutation: Option<utility::Evidence>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UtilityRequest {
    utilities: Vec<utility::Obligation>,
}

enum Verification {
    Identity,
    Origin,
    Bundle,
    ReportRows { captured: bool },
}

fn verify_rows(protected: bool, verification: Verification) -> Result<(), Box<dyn Error>> {
    let mut lines = io::stdin().lock().lines();
    let utilities = if matches!(
        verification,
        Verification::Bundle | Verification::ReportRows { .. }
    ) {
        let inputs = lines.next().ok_or("missing scoped utility request")??;
        let request: UtilityRequest = serde_json::from_str(&inputs)?;
        Some(utility::Utilities::new(request.utilities)?)
    } else {
        None
    };
    let header = lines.next().ok_or("missing scoped request")??;
    let (request, roots, trusted_rows) = if protected {
        let request: ProtectedRequest = serde_json::from_str(&header)?;
        let members: BTreeSet<_> = request.identities.iter().map(|row| &row.module).collect();
        if request.roots.is_empty() || !request.roots.iter().all(|name| members.contains(name)) {
            return Err("protected roots must belong to the independent scope".into());
        }
        (request.identities, request.roots, request.trusted_rows)
    } else {
        (
            serde_json::from_str(&header)?,
            BTreeSet::new(),
            BTreeMap::new(),
        )
    };
    let expected = requested(&request)?;
    let mut observed = Vec::with_capacity(expected.len());
    let mut previous = None;
    let mut output = io::stdout().lock();
    for line in lines {
        let line = line?;
        let (identity, material) = if !matches!(verification, Verification::Identity) {
            let row: OriginRow = if let Verification::ReportRows { captured } = verification {
                report_row::decode(&line, captured)?
            } else {
                serde_json::from_str(&line)?
            };
            row.origin.check(&row.identity.module, &row.digest)?;
            if let Some(utilities) = &utilities {
                utilities.check(&row.identity.source_path, row.utility_refutation.as_ref())?;
            } else if row.utility_refutation.is_some() {
                return Err("utility evidence requires bundle verification".into());
            }
            if !protected && row.missing_material {
                return Err("missing ordinary report material".into());
            }
            (
                row.identity,
                protected.then_some((row.digest, row.missing_material)),
            )
        } else if protected {
            let row: ProtectedRow = serde_json::from_str(&line)?;
            (row.identity, Some((row.digest, row.missing_material)))
        } else {
            (serde_json::from_str(&line)?, None)
        };
        let position = request
            .binary_search_by(|member| member.module.cmp(&identity.module))
            .map_err(|_| "scoped source/import membership mismatch")?;
        let bytes = encode(&identity)?;
        if previous.is_some_and(|index| position <= index)
            || !policy::same_bytes(&expected[position], &bytes)
        {
            return Err("scoped source/import membership mismatch".into());
        }
        previous = Some(position);
        observed.push(bytes);
        let reply = match material {
            None => "accepted",
            Some((digest, missing)) => {
                let selected = trusted_rows.get(&identity.module).map(String::as_bytes);
                match policy::protected_materials(
                    selected,
                    digest.as_bytes(),
                    roots.contains(&identity.module),
                    missing,
                ) {
                    policy::MaterialCheck::Reject => {
                        return Err(format!(
                            "protected row or required material mismatch: {}",
                            identity.module
                        )
                        .into());
                    }
                    policy::MaterialCheck::Full => "full",
                    policy::MaterialCheck::Digest => "digest",
                }
            }
        };
        writeln!(output, "{reply}")?;
        output.flush()?;
    }
    if !policy::complete_scope(&expected, &observed) {
        return Err("incomplete scoped report membership".into());
    }
    Ok(())
}

fn assemble(request: &Path, destination: &Path) -> Result<(), Box<dyn Error>> {
    let request: Vec<Identity> = serde_json::from_reader(BufReader::new(File::open(request)?))?;
    let expected = requested(&request)?;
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
        writer.write_all(b"], \"schema\": \"stratalint-scoped-lean-report-v2\"}\n")?;
        writer.flush()?;
    }
    scratch.persist(destination)?;
    Ok(())
}

fn verify_native_captions() -> Result<(), Box<dyn Error>> {
    let rows: Vec<(String, String)> = serde_json::from_reader(io::stdin().lock())?;
    let rejected = rows.iter().position(|(label, literal)| {
        !policy::matches_file_caption(label.as_bytes(), literal.as_bytes())
    });
    serde_json::to_writer(io::stdout().lock(), &rejected)?;
    Ok(())
}

fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let result = match args.as_slice() {
        [flag, separator, root] if flag == "--capture-inputs" && separator == "--" => {
            capture::capture(Path::new(root))
        }
        [flag] if flag == "--protected-rows" => capture::protected_rows(),
        [flag, separator, report, schema]
            if flag == "--read-canonical-report" && separator == "--" =>
        {
            match schema.to_str() {
                Some(schema) => publication::read(Path::new(report), schema),
                None => Err("invalid report schema".into()),
            }
        }
        [flag] if flag == "--preparation-targets" => preparation::print_targets(),
        [flag] if flag == "--verify-native-captions" => verify_native_captions(),
        [flag, separator, report] if flag == "--verify-provenance" && separator == "--" => {
            provenance::verify(Path::new(report), false)
        }
        [flag, separator, report] if flag == "--verify-captured-inputs" && separator == "--" => {
            provenance::verify(Path::new(report), true)
        }
        [flag, separator, report] if flag == "--write-scoped-sidecars" && separator == "--" => {
            provenance::write(Path::new(report))
        }
        [flag] if flag == "--verify-identities" => verify_rows(false, Verification::Identity),
        [flag] if flag == "--verify-protected-identities" => {
            verify_rows(true, Verification::Identity)
        }
        [flag] if flag == "--verify-origins" => verify_rows(false, Verification::Origin),
        [flag] if flag == "--verify-protected-origins" => verify_rows(true, Verification::Origin),
        [flag] if flag == "--verify-bundle" => verify_rows(false, Verification::Bundle),
        [flag] if flag == "--verify-protected-bundle" => verify_rows(true, Verification::Bundle),
        [flag] if flag == "--verify-report-rows" || flag == "--verify-captured-rows" => {
            verify_rows(
                false,
                Verification::ReportRows {
                    captured: flag == "--verify-captured-rows",
                },
            )
        }
        [flag]
            if flag == "--verify-protected-report-rows"
                || flag == "--verify-protected-captured-rows" =>
        {
            verify_rows(
                true,
                Verification::ReportRows {
                    captured: flag == "--verify-protected-captured-rows",
                },
            )
        }
        [request, output] => assemble(Path::new(request), Path::new(output)),
        _ => Err("usage: trureturing-scoped-report REQUEST OUTPUT < canonical-rows.jsonl".into()),
    };
    if let Err(error) = result {
        eprintln!("scoped report: {error}");
        std::process::exit(2);
    }
}
