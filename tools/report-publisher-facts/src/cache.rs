//! Protected Report cache selection. The transport feeds service pages in
//! request order and keeps the signed URLs outside this module.
use crate::inspector_rows::equal_bytes;
use crate::report_inventory::{address_matches, address_page, AddressPage};
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*, string::StringSliceAdditionalSpecFns};

#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub(crate) enum Family {
    Facet,
    Unit,
    Catalog,
}

#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub(crate) enum Plan {
    Prefix,
    Whole,
    PerInput,
    Probe,
}

/// Plan unassigned unit and facet reads after the transport deduplicates inputs.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (out == Plan::Prefix) <==> unique <= 128,
    (out == Plan::Probe) <==> unique > 128 && final_lane && family == Family::Facet,
    (out == Plan::PerInput) <==> unique > 128 && pull_request && !(final_lane && family == Family::Facet),
    (out == Plan::Whole) <==> unique > 128 && !pull_request && !(final_lane && family == Family::Facet),
))]
pub(crate) fn plan(family: Family, unique: usize, pull_request: bool, final_lane: bool) -> Plan {
    if unique <= 128 {
        Plan::Prefix
    } else if final_lane && matches!(family, Family::Facet) {
        Plan::Probe
    } else if pull_request {
        Plan::PerInput
    } else {
        Plan::Whole
    }
}

// Actions compares Number values. The address-page pipe keeps decimal strings.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok <==> 0 < n <= 9_007_199_254_740_991))]
fn safe_size(n: u64) -> bool {
    n > 0 && n <= 9_007_199_254_740_991
}

/// A full scan reuses the probe page. The total never ends a scan.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (out == Plan::PerInput) <==> (total.is_some() && total.unwrap() <= 9_007_199_254_740_991
        && total.unwrap() > 100 * unique),
    out == Plan::PerInput || out == Plan::Whole,
))]
pub(crate) fn after_probe(unique: usize, total: Option<u64>) -> Plan {
    match total {
        Some(n) if safe_size(n) && n as u128 > 100 * unique as u128 => Plan::PerInput,
        _ => Plan::Whole,
    }
}

#[derive(Clone, Copy)]
#[cfg_attr(not(verus_keep_ghost), derive(Debug, Eq, PartialEq))]
pub(crate) enum Stage {
    Reserve,
    Upload,
    Finalize,
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> stage == Stage::Reserve || stage == Stage::Finalize
        || (stage == Stage::Upload && status == Some(409u16)),
))]
pub(crate) fn recover(stage: Stage, status: Option<u16>) -> bool {
    match stage {
        Stage::Reserve | Stage::Finalize => true,
        Stage::Upload => status == Some(409),
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug))]
pub(crate) struct Hit {
    pub(crate) id: String,
    pub(crate) key: String,
    pub(crate) sha256: String,
    pub(crate) bytes: u64,
    pub(crate) source: String,
    pub(crate) reuse: bool,
}

impl Hit {
    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
        ok <==> matched.is_some() && matched.unwrap().spec_bytes() == vstd::utf8::encode_utf8(self.key@),
    ))]
    pub(crate) fn exact(&self, matched: Option<&str>) -> bool {
        let expected = self.key.as_str();
        match matched {
            Some(key) => equal_bytes(expected.as_bytes(), key.as_bytes()),
            None => false,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
        ok <==> self.bytes == actual_bytes
            && actual_sha256.spec_bytes() == vstd::utf8::encode_utf8(self.sha256@),
    ))]
    pub(crate) fn verified(&self, actual_bytes: u64, actual_sha256: &str) -> bool {
        let expected = self.sha256.as_str();
        self.bytes == actual_bytes && equal_bytes(expected.as_bytes(), actual_sha256.as_bytes())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> dev && version && 0 < bytes <= 9_007_199_254_740_991 && observed == Some(bytes)
        && prefix.len() <= key.len() && key@.subrange(0, prefix.len() as int) == prefix@,
))]
fn protected(
    dev: bool,
    version: bool,
    key: &[u8],
    prefix: &[u8],
    bytes: u64,
    observed: Option<u64>,
) -> bool {
    address_matches(dev, version, safe_size(bytes) && observed == Some(bytes))
        && prefix.len() <= key.len()
        && equal_bytes(&key[0..prefix.len()], prefix)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> 0 < bytes <= 9_007_199_254_740_991 && id@ == requested@ && (family != Family::Catalog
        || (pin.is_some() && source.spec_bytes() == pin.unwrap().spec_bytes())),
))]
fn bound(
    family: Family,
    requested: &[u8],
    id: &[u8],
    bytes: u64,
    source: &str,
    pin: Option<&str>,
) -> bool {
    safe_size(bytes)
        && equal_bytes(id, requested)
        && (!matches!(family, Family::Catalog)
            || match pin {
                Some(value) => equal_bytes(source.as_bytes(), value.as_bytes()),
                None => false,
            })
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (family == Family::Unit || family == Family::Catalog) && bytes == file_bytes,
))]
fn writable(family: Family, bytes: u64, file_bytes: u64) -> bool {
    !matches!(family, Family::Facet) && bytes == file_bytes
}

enum Search {
    Inputs,
    Sources,
    First,
    Prefer(String),
}

impl Search {
    // Whole inventories and prefix probes run to the short page. A requested
    // input or a complete set of catalog origins can finish on a full page.
    #[cfg_attr(verus_keep_ghost, verus_spec(stop =>
        requires obeys_cmp::<String>(), !hit.reuse,
        ensures match *self {
            Search::Inputs =>
                !stop && pending@ == old(pending)@.remove(hit.id)
                && hits@ == if old(pending)@.contains(hit.id) { old(hits)@.push(hit) } else { old(hits)@ },
            Search::Sources =>
                pending@ == old(pending)@.remove(hit.source) && stop == pending@.is_empty()
                && hits@ == if old(pending)@.contains(hit.source) { old(hits)@.push(hit) } else { old(hits)@ },
            Search::First => stop && pending@ == old(pending)@ && hits@ == old(hits)@.push(hit),
            Search::Prefer(candidate) => {
                let same = vstd::utf8::encode_utf8(hit.key@) == vstd::utf8::encode_utf8(candidate@);
                let entry = Hit { reuse: same, ..hit };
                !stop && pending@ == old(pending)@ && hits@ == if old(hits)@.len() == 0 {
                    old(hits)@.push(entry)
                } else if same { old(hits)@.update(0,entry) } else { old(hits)@ }
            },
        },
    ))]
    fn visit(&self, pending: &mut BTreeSet<String>, hits: &mut Vec<Hit>, mut hit: Hit) -> bool {
        match self {
            Self::Inputs => {
                if pending.remove(&hit.id) {
                    hits.push(hit);
                }
                false
            }
            Self::Sources => {
                if pending.remove(&hit.source) {
                    hits.push(hit);
                }
                pending.is_empty()
            }
            Self::First => {
                hits.push(hit);
                true
            }
            Self::Prefer(candidate) => {
                hit.reuse = hit.exact(Some(candidate.as_str()));
                if hits.is_empty() {
                    hits.push(hit);
                } else if hit.reuse {
                    hits[0] = hit;
                }
                false
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{assigned, upload, Selection};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::*;
    use crate::policy::{report_digest, report_hex};
    use crate::report_inventory::native::{Address, Domain};
    use serde_json::Value;

    type Result<T> = std::result::Result<T, &'static str>;

    impl Family {
        pub(crate) fn domain(self) -> Domain {
            match self {
                Self::Facet => Domain::new(false),
                Self::Unit => Domain::new(true),
                Self::Catalog => Domain::with_format("lean-report-catalog-v1-", "raw-json"),
            }
        }

        pub(crate) fn prefix(self, id: &str) -> Result<String> {
            request_prefix(&self.domain(), id)
        }
    }

    fn request_prefix(domain: &Domain, id: &str) -> Result<String> {
        if !report_digest(id.as_bytes()) {
            return Err("Invalid report input key");
        }
        Ok(format!("{}{id}-", domain.prefix))
    }

    fn hit(key: &str, row: Address<'_>, bytes: u64) -> Hit {
        Hit {
            id: row.id.into(),
            key: key.into(),
            sha256: row.sha256.into(),
            bytes,
            source: row.source.into(),
            reuse: false,
        }
    }

    pub(crate) fn assigned(
        family: Family,
        id: &str,
        key: &str,
        source: Option<&str>,
    ) -> Result<Hit> {
        parse(&family.domain(), family, id, key, source).ok_or("Invalid assigned report address")
    }

    fn parse(
        domain: &Domain,
        family: Family,
        id: &str,
        key: &str,
        source: Option<&str>,
    ) -> Option<Hit> {
        let row = domain.address(key)?;
        let bytes = row.size.parse().ok()?;
        if !bound(
            family,
            id.as_bytes(),
            row.id.as_bytes(),
            bytes,
            row.source,
            source,
        ) {
            return None;
        }
        Some(hit(key, row, bytes))
    }

    pub(crate) fn upload(
        family: Family,
        id: &str,
        sha256: &str,
        bytes: u64,
        source: &str,
        file_bytes: u64,
    ) -> Result<Hit> {
        let error = "Invalid report upload address";
        if !writable(family, bytes, file_bytes) {
            return Err(error);
        }
        let domain = family.domain();
        let key = format!("{}{id}-{sha256}-{bytes}-{source}", domain.prefix);
        parse(&domain, family, id, &key, Some(source)).ok_or(error)
    }

    pub(crate) struct Selection {
        domain: Domain,
        prefix: String,
        search: Search,
        pending: BTreeSet<String>,
        hits: Vec<Hit>,
        done: bool,
    }

    impl Selection {
        pub(crate) fn whole(family: Family, ids: &[String]) -> Result<Self> {
            if ids.iter().any(|id| !report_digest(id.as_bytes())) {
                return Err("Invalid report input key");
            }
            let domain = family.domain();
            Ok(Self {
                prefix: domain.prefix.into(),
                domain,
                search: Search::Inputs,
                pending: ids.iter().cloned().collect(),
                hits: vec![],
                done: ids.is_empty(),
            })
        }

        pub(crate) fn one(family: Family, id: &str) -> Result<Self> {
            let domain = family.domain();
            Ok(Self {
                prefix: request_prefix(&domain, id)?,
                domain,
                search: Search::First,
                pending: BTreeSet::new(),
                hits: vec![],
                done: false,
            })
        }

        pub(crate) fn prefix(family: Family, id: &str, matched: &str) -> Option<Self> {
            let mut sel = Self::one(family, id).ok()?;
            if !equal_bytes(sel.domain.parts(matched)?.0.as_bytes(), id.as_bytes()) {
                return None;
            }
            sel.search = Search::Prefer(matched.into());
            Some(sel)
        }

        pub(crate) fn catalog(id: &str, sources: Option<&[String]>) -> Result<Self> {
            let mut sel =
                Self::one(Family::Catalog, id).map_err(|_| "Invalid Report catalog lookup")?;
            if let Some(sources) = sources {
                if sources.iter().any(|s| !report_hex(s.as_bytes(), 40)) {
                    return Err("Invalid Report catalog lookup");
                }
                sel.search = Search::Sources;
                sel.pending = sources.iter().cloned().collect();
                sel.done = sources.is_empty();
            }
            Ok(sel)
        }

        pub(crate) fn request_prefix(&self) -> &str {
            &self.prefix
        }

        pub(crate) fn done(&self) -> bool {
            self.done
        }

        pub(crate) fn finish(self) -> Vec<Hit> {
            self.hits
        }

        /// Consume a service page in page-number order. True ends the walk.
        /// A later transport error leaves earlier matches available to non-catalog reads.
        pub(crate) fn page(&mut self, page: &Value) -> Result<bool> {
            if self.done {
                return Ok(true);
            }
            let rows = page["actions_caches"]
                .as_array()
                .ok_or("Invalid protected inventory page")?;
            for row in rows {
                let dev = row["ref"] == "refs/heads/dev";
                let version = row["version"] == self.domain.version;
                let Some(key) = row["key"].as_str() else {
                    if row.is_null() || (dev && version) {
                        return Err("Invalid protected inventory key");
                    }
                    continue;
                };
                let Some(address) = self.domain.address(key) else {
                    continue;
                };
                let Ok(bytes) = address.size.parse::<u64>() else {
                    continue;
                };
                let size = row["size_in_bytes"]
                    .as_f64()
                    .filter(|n| *n > 0.0 && n.fract() == 0.0)
                    .map(|n| n as u64);
                if !protected(
                    dev,
                    version,
                    key.as_bytes(),
                    self.prefix.as_bytes(),
                    bytes,
                    size,
                ) {
                    continue;
                }
                self.done =
                    self.search
                        .visit(&mut self.pending, &mut self.hits, hit(key, address, bytes));
                if self.done {
                    return Ok(true);
                }
            }
            self.done = matches!(address_page(rows.len(), false, false), AddressPage::Replace);
            Ok(self.done)
        }
    }
}

#[cfg(any(test, verus_keep_ghost))]
mod tests;
