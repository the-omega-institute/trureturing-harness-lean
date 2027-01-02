//! Read one Report catalog at a time, preserving the order of its unit rows.
#![cfg(not(verus_keep_ghost))]
use super::{
    batch::{self, Attempt, Batch, Outcome},
    catalog_policy as policy, request,
    transport::Http,
};
use crate::{
    catalog::{Units, SCHEMA},
    operation_budget,
    policy::{report_digest, report_hex},
};
use serde::{
    de::{MapAccess, Visitor},
    Deserialize, Deserializer,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    env, fmt, fs,
    io::{self, Write},
    process::Command,
    thread,
    time::{Duration, Instant},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// A baseline may have come from memory or from a sorted cache file. Keep
// exactly the encountered row order when several live units cover a name.
pub(super) struct Ordered(pub(super) Units);

impl<'de> Deserialize<'de> for Ordered {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        struct Rows;
        impl<'de> Visitor<'de> for Rows {
            type Value = Ordered;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("a Report unit map")
            }
            fn visit_map<M: MapAccess<'de>>(
                self,
                mut map: M,
            ) -> std::result::Result<Ordered, M::Error> {
                let mut rows = Vec::new();
                while let Some(pair) = map.next_entry()? {
                    rows.push(pair);
                }
                Ok(Ordered(rows))
            }
        }
        d.deserialize_map(Rows)
    }
}

#[derive(Deserialize)]
#[serde(tag = "mode", rename_all = "kebab-case", deny_unknown_fields)]
enum Request {
    Read {
        mathlib: String,
        source: Option<String>,
        for_publication: bool,
    },
    History {
        mathlib: String,
        sources: Vec<String>,
    },
    Recovery {
        mathlib: String,
        source: String,
        remaining_ms: u64,
    },
}

pub(super) fn identity(mathlib: &str, source: Option<&str>) -> String {
    let parts = match source {
        Some(s) => json!([SCHEMA, mathlib, s]),
        None => json!([SCHEMA, mathlib]),
    };
    format!("{:x}", Sha256::digest(parts.to_string().as_bytes()))
}

pub(super) fn commit(s: &str) -> Result<&str> {
    if !report_hex(s.as_bytes(), 40) {
        return Err("Invalid Report catalog commit".into());
    }
    Ok(s)
}

#[derive(Deserialize)]
struct Header {
    schema: String,
    mathlib: String,
    source: String,
}

pub(super) struct Catalog {
    source: String,
    pub(super) body: Vec<u8>,
}

// A syntactically valid non-mapping fails the hosted worker's mapping
// access outside the recoverable read errors. Keep this distinct from a
// truncated payload without changing the public reader diagnostic.
#[derive(Debug)]
pub(super) struct InvalidMapping;
impl fmt::Display for InvalidMapping {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Invalid Report catalog payload")
    }
}
impl std::error::Error for InvalidMapping {}

impl Catalog {
    fn decode(mut body: Vec<u8>, mathlib: &str, source: Option<&str>, hit: &Value) -> Result<Self> {
        if !policy::starts_object(&body) {
            if serde_json::from_slice::<serde::de::IgnoredAny>(&body).is_ok() {
                return Err(InvalidMapping.into());
            }
            return Err("Invalid Report catalog payload".into());
        }
        let header: Header =
            serde_json::from_slice(&body).map_err(|_| "Invalid Report catalog payload")?;
        if !policy::accept_catalog(
            header.schema == SCHEMA,
            header.mathlib == mathlib,
            source.is_none_or(|s| s == header.source),
            hit["source"] == header.source,
            hit["sha256"]
                .as_str()
                .is_some_and(|s| report_digest(s.as_bytes())),
            report_hex(header.source.as_bytes(), 40),
        ) {
            return Err("Report unit catalog differs from its protected source".into());
        }
        // A validated JSON string never contains literal CR/LF. Remove only
        // those separators, without sorting or decoding nested mappings.
        body.retain(|b| !matches!(*b, b'\n' | b'\r'));
        Ok(Self {
            source: header.source,
            body,
        })
    }
}

fn payload(row: &Option<Catalog>) -> &[u8] {
    row.as_ref().map_or(b"null", |r| r.body.as_slice())
}

pub(super) struct Reader<'a, 'b, F> {
    pub(super) mathlib: &'a str,
    pub(super) attempt: &'a mut Attempt<'b>,
    pub(super) environment: &'a F,
}

impl<F: Fn(&str) -> String> Reader<'_, '_, F> {
    fn fetch(
        &mut self,
        id: &str,
        source: Option<&str>,
        strict: bool,
        assignment: Option<&Value>,
    ) -> Result<Option<Catalog>> {
        let dir = tempfile::Builder::new()
            .prefix("report-unit-catalog-")
            .tempdir()?;
        let batch = Batch {
            operation: if strict {
                "get-catalog-base"
            } else {
                "get-catalog"
            }
            .into(),
            directory: dir.path().to_owned(),
            entries: match assignment {
                Some(key) => json!({(id):key}),
                None => json!([id]),
            },
            source: source.map(str::to_owned),
        };
        let hits = batch.execute(self.attempt, thread::sleep, self.environment)?;
        let Some(hit) = hits.get(id) else {
            return Ok(None);
        };
        let body = fs::read(dir.path().join(format!("{id}.tar.gz")))?;
        let catalog = Catalog::decode(body, self.mathlib, source, hit)?;
        if !strict {
            eprintln!(
                r#"Report selected protected catalog {{"source":"{}","key_sha256":"{id}","content_sha256":{}}}"#,
                catalog.source, hit["sha256"]
            );
        }
        Ok(Some(catalog))
    }

    fn specific(&mut self, source: &str, strict: bool) -> Result<Option<Catalog>> {
        let id = identity(self.mathlib, Some(commit(source)?));
        self.fetch(&id, Some(source), strict, None)
    }

    pub(super) fn read(&mut self, source: Option<&str>, strict: bool) -> Result<Option<Catalog>> {
        let found = match source {
            Some(s) => self.specific(s, strict)?,
            None => None,
        };
        if policy::probe_shared(source.is_some(), found.is_some()) {
            return self.fetch(&identity(self.mathlib, None), source, strict, None);
        }
        Ok(found)
    }

    fn assigned(&mut self, id: &str, missing: &[&str]) -> Result<Value> {
        request::authorize("list-catalog-sources", false, self.environment)?;
        let dir = tempfile::Builder::new()
            .prefix("report-unit-catalog-")
            .tempdir()?;
        let request = dir.path().join("requested.json");
        let receipt = dir.path().join("keys.json");
        batch::prepare(&request, json!({"id":id,"sources":missing}), &receipt)?;
        let args = [
            "list-catalog-sources".into(),
            request.to_str().ok_or("Invalid Report path")?.into(),
            receipt.to_str().ok_or("Invalid Report path")?.into(),
        ];
        if (self.attempt)(&args, 120)? != Outcome::Complete {
            return Err("Historical Report catalog listing interrupted".into());
        }
        let keys: Value = serde_json::from_slice(&fs::read(receipt)?)?;
        let requested: BTreeSet<_> = missing.iter().copied().collect();
        if !keys
            .as_object()
            .is_some_and(|k| k.keys().all(|s| requested.contains(s.as_str())))
        {
            return Err("Unexpected historical Report catalog keys".into());
        }
        Ok(keys)
    }

    pub(in crate::report_cache) fn history(
        &mut self,
        sources: &[String],
        mut emit: impl FnMut(Catalog) -> Result<()>,
    ) -> Result<()> {
        let mut missing = Vec::new();
        for source in sources {
            if let Some(catalog) = self.specific(source, true)? {
                emit(catalog)?;
            } else {
                missing.push(source.as_str());
            }
        }
        if missing.is_empty() {
            return Ok(());
        }
        let id = identity(self.mathlib, None);
        let keys = self.assigned(&id, &missing)?;
        for source in missing {
            if let Some(key) = keys.get(source) {
                let row = self
                    .fetch(&id, Some(source), true, Some(key))?
                    .ok_or("Listed protected catalog unavailable")?;
                emit(row)?;
            }
        }
        Ok(())
    }

    pub(super) fn recovery(
        &mut self,
        source: &str,
        deadline: Instant,
    ) -> Result<(Option<Catalog>, bool)> {
        self.recover(source, &mut Github(deadline))
    }

    fn recover(
        &mut self,
        source: &str,
        facts: &mut impl Release,
    ) -> Result<(Option<Catalog>, bool)> {
        let env = self.environment;
        if !policy::recovery_allowed(
            request::publisher(env, &env("GITHUB_EVENT_NAME")),
            env("REPORT_PUBLISHED_BACKFILL") == "true",
        ) {
            return Err("Report catalog recovery requires protected published backfill".into());
        }
        commit(source)?;
        let latest = self.read(None, true)?;
        let current = facts.marker()?.as_deref() == Some(source);
        let origin = latest.as_ref().map(|c| c.source.as_str());
        let comparison = if policy::needs_compare(current, origin.is_some(), origin == Some(source))
        {
            let previous = origin.ok_or("Missing Report catalog source")?;
            Some(facts.ancestor(previous, source)?)
        } else {
            None
        };
        if policy::write_shared(current, comparison) {
            return Ok((latest, false));
        }
        Ok((self.read(Some(source), true)?, true))
    }
}

trait Release {
    fn marker(&mut self) -> Result<Option<String>>;
    fn ancestor(&mut self, latest: &str, target: &str) -> Result<bool>;
}

fn marker_response(ok: bool, body: &[u8], diagnostic: &[u8]) -> Result<Option<String>> {
    let value = serde_json::from_slice::<Value>(body).ok();
    if !ok {
        // An explicit status takes precedence over a textual CLI diagnostic.
        let status = value
            .as_ref()
            .and_then(|r| r.get("status"))
            .map(|s| s == "404" || s == 404);
        let diagnostic = {
            let text = String::from_utf8_lossy(diagnostic);
            let word = |c: char| c.is_alphanumeric() || c == '_';
            text.match_indices("HTTP 404")
                .any(|(i, s)| !text[..i].ends_with(word) && !text[i + s.len()..].starts_with(word))
        };
        if policy::marker_missing(status, diagnostic) {
            return Ok(None);
        }
        return Err("Report publication marker unavailable".into());
    }
    let row = value.ok_or("Invalid Report marker response")?;
    if row["ref"] != "refs/heads/lean-modules-published-report" {
        return Err("Invalid published Report ref".into());
    }
    Ok(Some(
        commit(row["object"]["sha"].as_str().unwrap_or_default())?.into(),
    ))
}

struct Github(Instant);
impl Release for Github {
    fn marker(&mut self) -> Result<Option<String>> {
        let out = operation_budget::output_until(
            Command::new("gh").args([
                "api",
                "repos/the-omega-institute/trureturing/git/ref/heads/lean-modules-published-report",
            ]),
            self.0,
        )?;
        marker_response(out.status.success(), &out.stdout, &out.stderr)
    }
    fn ancestor(&mut self, latest: &str, target: &str) -> Result<bool> {
        let row = Http::new().report_comparison(latest, target, self.0)?;
        let base = row["merge_base_commit"]
            .get("sha")
            .ok_or("Missing Report merge base")?;
        Ok(base == latest)
    }
}

pub(crate) fn run() -> Result<()> {
    let start = Instant::now();
    let request: Request = serde_json::from_reader(io::stdin().lock())
        .map_err(|_| "Invalid Report catalog request")?;
    let mathlib = match &request {
        Request::Read { mathlib, .. }
        | Request::History { mathlib, .. }
        | Request::Recovery { mathlib, .. } => commit(mathlib)?,
    };
    let mut reader = Reader {
        mathlib,
        attempt: &mut batch::invoke,
        environment: &|k: &str| env::var(k).unwrap_or_default(),
    };
    let mut out = io::stdout().lock();
    match &request {
        Request::Read {
            source,
            for_publication,
            ..
        } => {
            out.write_all(payload(&reader.read(source.as_deref(), *for_publication)?))?;
            writeln!(out)?;
        }
        Request::History { sources, .. } => reader.history(sources, |row| {
            write!(out, "[\"{}\",", row.source)?;
            out.write_all(&row.body)?;
            writeln!(out, "]")?;
            out.flush()?;
            Ok(())
        })?,
        Request::Recovery {
            source,
            remaining_ms,
            ..
        } => {
            let raw = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
            let max =
                operation_budget::operation_timeout(raw.as_ref().map(|v| v.as_encoded_bytes()))
                    .ok_or("Invalid Report Release budget")?;
            let budget = Duration::from_millis(*remaining_ms).min(Duration::from_secs(max.into()));
            let (catalog, source_only) = reader.recover(source, &mut Github(start + budget))?;
            out.write_all(b"{\"catalog\":")?;
            out.write_all(payload(&catalog))?;
            if source_only {
                out.write_all(b",\"source_only\":true")?;
            }
            writeln!(out, "}}")?;
        }
    }
    out.flush()?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::service_tests::{environment, Service};
    use super::*;

    const MATHLIB: &str = "56a005855ea17e0b0958f73ec801ae140b0a1679";
    const MODERN: &str = "ad653c9183be609d7bd58c80280216b288550a80";
    const OLD: &str = "1111111111111111111111111111111111111111";

    fn publisher(key: &str) -> String {
        if key == "REPORT_PUBLISHED_BACKFILL" {
            "true".into()
        } else {
            environment(key)
        }
    }

    fn seed(service: &Service, id: &str, source: &str) {
        let raw = format!(
            r#"{{
"schema":"{SCHEMA}","source":"{source}","mathlib":"{MATHLIB}","units":{{"z":{{}},"a":{{}}}}}}"#
        );
        service.seed_catalog(id, source, raw.into_bytes());
    }

    #[test]
    fn modern_hits_precede_one_shared_walk_and_bound_legacy_reads() {
        let remote = Service::default();
        let modern = identity(MATHLIB, Some(MODERN));
        let common = identity(MATHLIB, None);
        assert_eq!(
            modern,
            "504090c2d8be840f2e9a6d9f79ba5b8267ae959be82f3425db9a5866700749ea"
        );
        assert_eq!(
            common,
            "8ebc6e51dbb175e7516f2cf0f10ddf5ed40eef89c6bcbcb4910f78f7fbda96b4"
        );
        seed(&remote, &modern, MODERN);
        seed(&remote, &common, OLD);
        let mut calls = vec![];
        let mut attempt = |args: &[String], seconds: u64| {
            assert_eq!(seconds, 120);
            calls.push((args[0].clone(), args.get(3).cloned()));
            request::dispatch(&remote, args, publisher)?;
            Ok(Outcome::Complete)
        };
        let mut reader = Reader {
            mathlib: MATHLIB,
            attempt: &mut attempt,
            environment: &publisher,
        };
        let mut found = vec![];
        let missing = "2".repeat(40);
        reader
            .history(&[OLD.into(), missing.clone(), MODERN.into()], |item| {
                assert!(item.body.ends_with(br#""units":{"z":{},"a":{}}}"#));
                assert!(!item.body.contains(&b'\n'));
                found.push(item.source);
                Ok(())
            })
            .unwrap();
        assert_eq!(found, [MODERN, OLD]);
        let read = |s: &str| ("get-catalog-base".into(), Some(s.into()));
        assert_eq!(
            calls,
            [
                read(OLD),
                read(&missing),
                read(MODERN),
                ("list-catalog-sources".into(), None),
                read(OLD)
            ]
        );
    }

    struct Facts(Option<&'static str>, Option<bool>);
    impl Release for Facts {
        fn marker(&mut self) -> Result<Option<String>> {
            Ok(self.0.map(str::to_owned))
        }
        fn ancestor(&mut self, previous: &str, source: &str) -> Result<bool> {
            assert_eq!((previous, source), (MODERN, OLD));
            self.1.ok_or_else(|| "Comparison unavailable".into())
        }
    }
    #[test]
    fn shared_publication_requires_both_marker_and_ancestry() {
        let remote = Service::default();
        seed(&remote, &identity(MATHLIB, None), MODERN);
        seed(&remote, &identity(MATHLIB, Some(OLD)), OLD);
        let mut attempt = |args: &[String], _| {
            request::dispatch(&remote, args, publisher)?;
            Ok(Outcome::Complete)
        };
        let mut reader = Reader {
            mathlib: MATHLIB,
            attempt: &mut attempt,
            environment: &publisher,
        };
        for mut facts in [
            Facts(None, None),
            Facts(Some(MODERN), None),
            Facts(Some(OLD), Some(false)),
        ] {
            let (item, source_only) = reader.recover(OLD, &mut facts).unwrap();
            assert_eq!(item.unwrap().source, OLD);
            assert!(source_only);
        }
        assert!(reader.recover(OLD, &mut Facts(Some(OLD), None)).is_err());
        let (item, source_only) = reader
            .recover(OLD, &mut Facts(Some(OLD), Some(true)))
            .unwrap();
        assert_eq!(item.unwrap().source, MODERN);
        assert!(!source_only);
    }

    #[test]
    fn marker_errors_cannot_grant_shared_publication() {
        let missing = b"gh: Not Found (HTTP 404)";
        for raw in [
            b"{}".as_slice(),
            br#"{"status":"404"}"#,
            br#"{"status":404}"#,
        ] {
            assert_eq!(marker_response(false, raw, missing).unwrap(), None);
        }
        for raw in [
            br#"{"status":null}"#.as_slice(),
            br#"{"status":"403"}"#,
            br#"{"status":403}"#,
        ] {
            assert!(marker_response(false, raw, missing).is_err());
        }
        for msg in ["HTTP 4040", "HTTP 404x", "aHTTP 404", "HTTP 429"] {
            assert!(marker_response(false, b"", msg.as_bytes()).is_err());
        }
        let mut good =
            json!({"ref":"refs/heads/lean-modules-published-report","object":{"sha":MODERN}});
        let check = |r: &Value| marker_response(true, r.to_string().as_bytes(), b"");
        assert_eq!(check(&good).unwrap().as_deref(), Some(MODERN));
        good["object"]["sha"] = json!(MODERN.to_uppercase());
        assert!(check(&good).is_err());
        good["object"]["sha"] = json!(OLD);
        good["ref"] = json!("refs/heads/dev");
        assert!(check(&good).is_err());
    }

    #[test]
    fn a_digest_bound_array_cannot_stand_in_for_a_catalog() {
        let remote = Service::default();
        let id = identity(MATHLIB, Some(MODERN));
        let content = json!([SCHEMA, MATHLIB, MODERN]).to_string();
        remote.seed_catalog(&id, MODERN, content.into_bytes());
        seed(&remote, &identity(MATHLIB, None), MODERN);
        for strict in [false, true] {
            let mut calls = 0;
            let mut attempt = |args: &[String], _| {
                calls += 1;
                request::dispatch(&remote, args, publisher)?;
                Ok(Outcome::Complete)
            };
            let mut reader = Reader {
                mathlib: MATHLIB,
                attempt: &mut attempt,
                environment: &publisher,
            };
            let error = reader
                .read(Some(MODERN), strict)
                .err()
                .expect("array must fail");
            assert_eq!(error.to_string(), "Invalid Report catalog payload");
            assert_eq!(calls, 1);
        }
    }

    #[test]
    fn a_bad_hit_or_interrupted_base_never_falls_back() {
        for outcome in [Outcome::Complete, Outcome::Interrupted, Outcome::Timeout] {
            let mut calls = 0;
            let mut attempt = |args: &[String], _| {
                calls += 1;
                let dir = std::path::Path::new(&args[2]);
                let id = identity(MATHLIB, Some(MODERN));
                fs::write(
                    dir.join("hits.json"),
                    json!({(id.clone()):{"source":OLD,"sha256":"0".repeat(64)}}).to_string(),
                )?;
                fs::write(
                    dir.join(format!("{id}.tar.gz")),
                    json!({"schema":SCHEMA,"source":OLD,"mathlib":MATHLIB}).to_string(),
                )?;
                Ok(outcome)
            };
            let mut reader = Reader {
                mathlib: MATHLIB,
                attempt: &mut attempt,
                environment: &publisher,
            };
            assert!(reader.read(Some(MODERN), true).is_err());
            assert_eq!(calls, 1);
        }
    }
}
