//! Match Report addresses and decide how the host should process one cache page.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The deployed Report reader processes one page at a time. A short page
// always replaces the listing, even if its last row crosses the cursor.
enum AddressPage {
    Next,
    Merge,
    Replace,
}

#[cfg_attr(verus_keep_ghost, verus_spec(page => ensures
    (page == AddressPage::Replace) <==> (rows < 100),
    (page == AddressPage::Merge) <==> (rows >= 100 && has_cursor && older),
    (page == AddressPage::Next) <==> (rows >= 100 && !(has_cursor && older)),
))]
fn address_page(rows: usize, has_cursor: bool, older: bool) -> AddressPage {
    if rows < 100 {
        AddressPage::Replace
    } else if has_cursor && older {
        AddressPage::Merge
    } else {
        AddressPage::Next
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept <==> (dev && version && size),
))]
fn address_matches(dev: bool, version: bool, size: bool) -> bool {
    dev && version && size
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::addresses;

#[cfg(not(verus_keep_ghost))]
pub(crate) mod native {
    use crate::policy::report_digest;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};

    pub(crate) struct Domain {
        pub(crate) prefix: &'static str,
        pub(crate) version: String,
    }

    impl Domain {
        pub(crate) fn new(units: bool) -> Self {
            let (prefix, format) = if units {
                ("lean-report-unit-v1-", "raw-unit-tar.gz")
            } else {
                ("lean-report-facet-v1-", "raw-singleton-tar.gz")
            };
            let wire = format!("{}/{format}", prefix.trim_end_matches('-'));
            Self {
                prefix,
                version: format!("{:x}", Sha256::digest(wire)),
            }
        }

        pub(crate) fn parts<'a>(&self, key: &'a str) -> Option<(&'a str, &'a str)> {
            let mut parts = key.strip_prefix(self.prefix)?.split('-');
            let (identity, digest, size, source) =
                (parts.next()?, parts.next()?, parts.next()?, parts.next()?);
            (parts.next().is_none()
                && report_digest(identity.as_bytes())
                && report_digest(digest.as_bytes())
                && source.len() == 40
                && source
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
                && !size.is_empty()
                && !size.starts_with('0')
                && size.bytes().all(|b| b.is_ascii_digit()))
            .then_some((identity, size))
        }
    }

    // Preserve response order and duplicate identities. The host keeps the
    // first key across pages and owns the clock, REST calls and saved state.
    pub fn addresses(request: Value) -> Option<Value> {
        let [units, since, rows] = request.as_array()?.as_slice() else {
            return None;
        };
        let domain = Domain::new(units.as_bool()?);
        let rows = rows.as_array()?;
        let mut matches = Vec::new();
        for row in rows {
            if !row.is_object() {
                return Some(json!(["invalid", "key"]));
            }
            let Some(key) = row.get("key") else {
                return Some(json!(["missing", "key"]));
            };
            let Some(key) = key.as_str() else {
                return Some(json!(["invalid", "key"]));
            };
            let Some((identity, size)) = domain.parts(key) else {
                continue;
            };
            // Match Python's short-circuit field access for partial rows.
            let Some(reference) = row.get("ref") else {
                return Some(json!(["missing", "ref"]));
            };
            let dev = reference == "refs/heads/dev";
            if dev && row.get("version").is_none() {
                return Some(json!(["missing", "version"]));
            }
            let version = row["version"] == domain.version;
            if dev && version && row.get("size_in_bytes").is_none() {
                return Some(json!(["missing", "size_in_bytes"]));
            }
            // The host encodes integral sizes as decimal strings on this pipe.
            let size_matches = row["size_in_bytes"] == size;
            if super::address_matches(dev, version, size_matches) {
                matches.push((identity, key));
            }
        }
        let has_cursor = !since.is_null() && since != "";
        let older = if has_cursor && rows.len() >= 100 {
            let Some(created) = rows.last()?.get("created_at") else {
                return Some(json!(["missing", "created_at"]));
            };
            let (Some(created), Some(time)) = (created.as_str(), since.as_str()) else {
                return Some(json!(["invalid", "created_at"]));
            };
            created < time
        } else {
            false
        };
        let action = match super::address_page(rows.len(), has_cursor, older) {
            super::AddressPage::Next => "next",
            super::AddressPage::Merge => "merge",
            super::AddressPage::Replace => "replace",
        };
        Some(json!([action, matches]))
    }
}
