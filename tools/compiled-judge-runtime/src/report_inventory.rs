//! Read a single newest-first GitHub cache listing. The host owns credentials
//! and transport retries. Nothing is published until the walk has succeeded.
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

enum Step {
    Retry,
    Next,
    Merge,
    Replace,
}

#[cfg_attr(verus_keep_ghost, verus_spec(step => ensures
    (step == Step::Replace) <==> (consistent && rows < 100 && unique == initial),
    (step == Step::Merge) <==> (consistent && rows == 100 && unique <= initial && crossed),
    (step == Step::Next) <==> (consistent && rows == 100 && unique <= initial && !crossed),
    (step == Step::Retry) <==> (!consistent || rows > 100 || unique > initial
        || (rows < 100 && unique != initial)),
))]
fn finish_page(
    consistent: bool,
    rows: usize,
    unique: usize,
    initial: usize,
    crossed: bool,
) -> Step {
    if !consistent || rows > 100 || unique > initial || (rows < 100 && unique != initial) {
        Step::Retry
    } else if rows < 100 {
        Step::Replace
    } else if crossed {
        Step::Merge
    } else {
        Step::Next
    }
}

// When writers insert at the head, the start of this page must repeat
// exactly the suffix shifted off the preceding page.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() <==> (previous <= total && total < previous + 100 && total <= previous + rows),
    result.is_some() ==> result.unwrap() == total - previous,
))]
fn overlap(previous: usize, total: usize, rows: usize) -> Option<usize> {
    if total < previous || total - previous >= 100 || total - previous > rows {
        None
    } else {
        Some(total - previous)
    }
}

// Head inserts can only explain a repeated suffix when no new row
// shares its boundary timestamp. A tie can displace an unseen entry.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (repeated == 0 || !tied),
))]
fn valid_shift(repeated: usize, tied: bool) -> bool {
    repeated == 0 || !tied
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{addresses, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{finish_page, overlap, Step};
    use crate::policy::report_digest;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, HashSet};
    use std::error::Error;
    use std::io::{self, BufRead, Write};

    struct Domain {
        prefix: &'static str,
        version: String,
    }

    impl Domain {
        fn new(units: bool) -> Self {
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

        fn parts<'a>(&self, key: &'a str) -> Option<(&'a str, &'a str)> {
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

        fn address<'a>(&self, row: &'a Value) -> Option<(&'a str, &'a str)> {
            let key = row["key"].as_str()?;
            let (identity, size) = self.parts(key)?;
            (size == row["size_in_bytes"].as_u64()?.to_string()
                && row["ref"] == "refs/heads/dev"
                && row["version"] == self.version)
                .then_some((identity, key))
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

    fn scan(
        domain: &Domain,
        since: Option<&str>,
        mut fetch: impl FnMut(usize) -> Result<Value, Box<dyn Error>>,
    ) -> Result<Option<Value>, Box<dyn Error>> {
        let mut seen = HashSet::new();
        let mut addresses = BTreeMap::new();
        let mut previous = Vec::new();
        let mut head = Vec::new();
        let (mut initial, mut total) = (0, 0);
        let (mut newest, mut oldest) = (String::new(), String::new());
        let mut page = 1;
        loop {
            let reply = fetch(page)?;
            let rows = reply["actions_caches"]
                .as_array()
                .ok_or("missing cache rows")?;
            let count =
                usize::try_from(reply["total_count"].as_u64().ok_or("missing cache count")?)?;
            if page == 1 {
                initial = count;
                total = count;
            }
            // Even a continuous stream of inserts must not keep this scan alive.
            if page > 2 * (initial / 100 + 1) {
                return Ok(None);
            }
            let Some(repeated) = overlap(total, count, rows.len()) else {
                return Ok(None);
            };
            total = count;
            let mut ids = Vec::with_capacity(rows.len());
            let mut consistent = rows.len() == 100.min(count.saturating_sub((page - 1) * 100));
            let tied = page > 1
                && rows
                    .get(repeated)
                    .is_some_and(|r| r["created_at"] == oldest);
            if !super::valid_shift(repeated, tied) {
                return Ok(None);
            }
            for (offset, row) in rows.iter().enumerate() {
                let id = row["id"]
                    .as_u64()
                    .filter(|i| *i > 0)
                    .ok_or("missing cache ID")?;
                ids.push(id);
                if offset < repeated {
                    consistent &= previous[previous.len() - repeated + offset] == id;
                    continue;
                }
                let created = row["created_at"]
                    .as_str()
                    .filter(|s| !s.is_empty())
                    .ok_or("missing cache time")?;
                if newest.is_empty() {
                    newest = created.to_owned();
                }
                consistent &= seen.insert(id) && (oldest.is_empty() || created <= oldest.as_str());
                oldest = created.to_owned();
                if let Some((identity, key)) = domain.address(row) {
                    addresses
                        .entry(identity.to_owned())
                        .or_insert_with(|| key.to_owned());
                }
            }
            let crossed = since.is_some_and(|time| oldest.as_str() < time);
            let step = finish_page(consistent, rows.len(), seen.len(), initial, crossed);
            if page == 1 && matches!(step, Step::Next) {
                head = ids.clone();
            }
            // At a tied boundary an eviction and insertion may cancel out in
            // the count. Confirm membership before relying on the old page.
            let boundary = tied && matches!(step, Step::Replace | Step::Next);
            let confirm_head = page > 1 && initial == total && matches!(step, Step::Replace);
            for index in [
                boundary.then_some(page - 1),
                (confirm_head && !(boundary && page == 2)).then_some(1),
            ]
            .into_iter()
            .flatten()
            {
                let check = fetch(index)?;
                let mut again = check["actions_caches"]
                    .as_array()
                    .ok_or("missing cache rows")?
                    .iter()
                    .map(|r| r["id"].as_u64().ok_or("missing cache ID"))
                    .collect::<Result<Vec<_>, _>>()?;
                let original = if index == 1 { &mut head } else { &mut previous };
                original.sort_unstable();
                again.sort_unstable();
                if check["total_count"] != count || *original != again {
                    return Ok(None);
                }
            }
            match step {
                Step::Next => {
                    previous = ids;
                    page += 1;
                }
                Step::Retry => return Ok(None),
                Step::Merge | Step::Replace => {
                    return Ok(Some(json!({
                        "complete": matches!(step, Step::Replace), "newest": newest, "addresses": addresses
                    })))
                }
            }
        }
    }

    pub fn run() -> Result<(), Box<dyn Error>> {
        let mut input = io::stdin().lock().lines();
        let mut output = io::stdout().lock();
        let (units, since): (bool, Option<String>) =
            serde_json::from_str(&input.next().ok_or("missing inventory request")??)?;
        let domain = Domain::new(units);
        for _ in 0..2 {
            let result = scan(&domain, since.as_deref(), |page| {
                writeln!(output, "{}", json!({"page": page}))?;
                output.flush()?;
                Ok(serde_json::from_str(
                    &input.next().ok_or("missing cache page")??,
                )?)
            })?;
            if let Some(snapshot) = result {
                writeln!(output, "{snapshot}")?;
                return Ok(());
            }
        }
        Err("unstable report cache inventory".into())
    }
}
