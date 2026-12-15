use crate::{Identity, OriginRow, origin::Origin, utility::Evidence};
use serde::Deserialize;
use serde_json::value::RawValue;
use sha2::{Digest, Sha256};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Message<'a> {
    #[serde(borrow)]
    row: &'a RawValue,
    missing_material: bool,
    origin: Origin,
}

// Ignore declaration bodies during decoding. Their original bytes still bind the origin.
#[derive(Deserialize)]
struct Fields {
    module: String,
    source_path: String,
    source_sha256: String,
    imports: Vec<String>,
    utility_refutation: Option<Evidence>,
}

pub(super) fn decode(line: &str) -> Result<OriginRow, serde_json::Error> {
    let message: Message<'_> = serde_json::from_str(line)?;
    let row = message.row.get();
    let fields: Fields = serde_json::from_str(row)?;
    // Preserve canonical spacing and escaped supplementary characters in the raw v4 report.
    let digest = Sha256::new()
        .chain_update(b"{\"modules\": [")
        .chain_update(row.as_bytes())
        .chain_update(b"], \"schema\": \"stratalint-raw-lean-report-v4\"}\n")
        .finalize();
    Ok(OriginRow {
        identity: Identity {
            module: fields.module,
            source_path: fields.source_path,
            source_sha256: fields.source_sha256,
            imports: fields.imports,
        },
        utility_refutation: fields.utility_refutation,
        missing_material: message.missing_material,
        origin: message.origin,
        digest: format!("{digest:x}"),
    })
}
