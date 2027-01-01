//! Read a promoted Report index under the worker's two original read budgets.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((mode@ == "seed".spec_bytes() && has_keys)
        || (mode@ == "paired".spec_bytes() && !has_keys)),
))]
fn accepts(mode: &[u8], has_keys: bool) -> bool {
    if has_keys {
        equal_bytes(mode, "seed".as_bytes())
    } else {
        equal_bytes(mode, "paired".as_bytes())
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == if compiler { compiler_deadline } else { report_deadline },
))]
fn budget(compiler: bool, report_deadline: u64, compiler_deadline: u64) -> u64 {
    if compiler {
        compiler_deadline
    } else {
        report_deadline
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(fits => ensures
    fits == (used as int + incoming as int <= 65_536),
))]
pub(super) fn line_fits(used: usize, incoming: usize) -> bool {
    used <= 65_536 && incoming <= 65_536 - used
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{run, Unavailable};

#[cfg_attr(verus_keep_ghost, verus_spec(soft => ensures soft == !catalog_framing))]
fn optional_read(catalog_framing: bool) -> bool {
    !catalog_framing
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Reader,
        evidence::{History, Result},
        evidence_base::worker_baseline,
        inherit,
        listing_session::remaining,
        request::publisher,
        transport::Failure,
    };
    use crate::{operation_budget, policy, poll, publication_policy, unique_json};
    use serde::Deserialize;
    use serde_json::Value;
    use std::{
        collections::BTreeSet,
        env,
        io::{self, Read, Write},
        time::{Duration, Instant},
    };

    // Exit 3 is the only read failure the host can treat as optional.
    // A rejected command, interrupted body or broken output is terminal.
    #[derive(Debug)]
    pub(crate) struct Unavailable(Box<dyn std::error::Error>);

    impl std::fmt::Display for Unavailable {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Display::fmt(&self.0, f)
        }
    }
    impl std::error::Error for Unavailable {}

    fn read_error(error: Box<dyn std::error::Error>) -> Box<dyn std::error::Error> {
        let framing = error
            .downcast_ref::<Failure>()
            .is_some_and(|e| e.catalog_framing);
        if super::optional_read(framing) {
            Box::new(Unavailable(error))
        } else {
            error
        }
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        mode: String,
        mathlib: String,
        report_deadline_ns: u64,
        compiler_deadline_ns: u64,
        keys: Vec<(String, String)>,
    }

    struct Worker<'a> {
        query: &'a Query,
        cap: u64,
        reader: Option<Reader>,
    }
    impl Worker<'_> {
        // A Report miss or a paired parent lookup switches to the compiler
        // budget. Neither reader renews its deadline between requests.
        fn reader(&mut self, compiler: bool) -> Result<&mut Reader> {
            let deadline = super::budget(
                compiler,
                self.query.report_deadline_ns,
                self.query.compiler_deadline_ns,
            );
            let start = Instant::now();
            let left = remaining(poll::monotonic_ns()?, deadline, self.cap)
                .ok_or("Release operation deadline exhausted")?;
            Reader::for_worker(&mut self.reader, start + Duration::from_nanos(left))
        }
    }
    impl History for Worker<'_> {
        fn latest(&mut self, compiler: bool) -> Result<Option<Value>> {
            self.reader(compiler)?.latest(compiler)
        }
        fn published(&mut self, tag: &str) -> Result<Option<Value>> {
            self.reader(true)?.published(tag)
        }
        fn confirmed(&mut self, _: bool, _: &str, _: &Value) -> Result<bool> {
            Err("worker baseline cannot confirm individual shards".into())
        }
    }

    pub(crate) fn run() -> Result<()> {
        let get = |k: &str| env::var(k).unwrap_or_default();
        let role = get("INPUT_OPERATION");
        let allowed = poll::authorized(
            publisher(&get, &get("GITHUB_EVENT_NAME")),
            get("SOURCE").as_bytes(),
        );
        if !inherit::worker(allowed, role.as_bytes()) {
            return Err("Report baseline requires a protected publish or reuse worker".into());
        }
        let raw = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds =
            operation_budget::operation_timeout(raw.as_ref().map(|s| s.as_encoded_bytes()))
                .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let mut input = Vec::new();
        io::stdin().read_to_end(&mut input)?;
        let value = unique_json::decode(&input)?;
        if !value.is_object() {
            return Err("expected a Report worker baseline object".into());
        }
        let query: Query = serde_json::from_value(value)?;
        let mut seen = BTreeSet::new();
        if !super::accepts(query.mode.as_bytes(), !query.keys.is_empty())
            || !publication_policy::commit_id(query.mathlib.as_bytes())
            || !query.keys.iter().all(|(name, key)| {
                !name.is_empty() && seen.insert(name) && policy::report_digest(key.as_bytes())
            })
        {
            return Err("invalid Report worker baseline request".into());
        }
        let mut worker = Worker {
            query: &query,
            cap: u64::from(seconds) * 1_000_000_000,
            reader: None,
        };
        let reply = worker_baseline(&mut worker, &query.mode, &query.mathlib, &query.keys)
            .map_err(read_error)?;
        let mut out = io::stdout().lock();
        serde_json::to_writer(&mut out, &reply)?;
        writeln!(out)?;
        Ok(())
    }
}
